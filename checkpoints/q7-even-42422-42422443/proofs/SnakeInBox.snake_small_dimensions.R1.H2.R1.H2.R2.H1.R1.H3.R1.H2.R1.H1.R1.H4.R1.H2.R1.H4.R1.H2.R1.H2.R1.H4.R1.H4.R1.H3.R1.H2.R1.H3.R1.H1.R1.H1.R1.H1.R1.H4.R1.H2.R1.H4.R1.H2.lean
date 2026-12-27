import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s20040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495530520) (lf 57349) (lf 57349)) (node (lf 64325524299797) (lf 134148203995156) (lf 64325524299797) (lf 64325524299797)) (node (lf 108807751488355205487820840) (lf 1099008059235991572) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195235)) (node (node (lf 1171595) (lf 113255738097704) (lf 1171595) (lf 1171595)) (node (lf 137451705688234) (lf 129755190755388) (lf 137451705688234) (lf 137451705688234)) (node (lf 16846332147) (lf 828753594928267302) (lf 16846332147) (lf 16846332147)) (lf 107214597963816)) (node (node (lf 1564823) (lf 1080973873409556526) (lf 1564823) (lf 1564823)) (node (lf 113263322349706) (lf 9002749773083725561864) (lf 113263322349706) (lf 113263322349706)) (node (lf 68727732019261) (lf 1098976173398458418) (lf 68727732019261) (lf 68727732019261)) (lf 107215269347392)) (node (node (lf 59926403964965) (lf 1080977173689270350) (lf 59926403964965) (lf 59926403964965)) (node (lf 136903762043081) (lf 1098968476816801812) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326245) (lf 134148204068932) (lf 3326245) (lf 3326245)) (lf 7896017190651223769104))) (node (node (node (lf 1597575) (lf 6040158248) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407757334) (lf 860280998456541222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846250155) (lf 7969759141945038684196) (lf 16846250155) (lf 16846250155)) (lf 3277173)) (node (node (lf 13892722831) (lf 963865983540641836) (lf 13892722831) (lf 13892722831)) (node (lf 516151) (lf 909835989198389318) (lf 516151) (lf 516151)) (node (lf 136905641320629) (lf 1062940778772856870) (lf 136905641320629) (lf 136905641320629)) (lf 107214597963820)) (node (node (lf 24741763391493) (lf 1080962874132234292) (lf 24741763391493) (lf 24741763391493)) (node (lf 1071970524325265550) (lf 8707628889501600137224) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2105595) (lf 1098979471933341752) (lf 2105595) (lf 2105595)) (lf 113262784528460)) (node (node (lf 8781505959233624260750) (lf 1117024657037197388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942187) (lf 1062942977795899412) (lf 942187) (lf 942187)) (lf 3326259) (lf 100059182333976))) (node (node (node (lf 1351813) (lf 1080962874132037672) (lf 1351813) (lf 1351813)) (node (lf 35737953558553) (lf 945860936517435434) (lf 35737953558553) (lf 35737953558553)) (node (lf 131957302051044) (lf 90164517371940) (lf 131957302051044) (lf 131957302051044)) (lf 3539325)) (node (node (lf 14161436819) (lf 105558217064492) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 118754235899992) (lf 614467) (lf 614467)) (node (lf 16577650871) (lf 828755796904312874) (lf 16577650871) (lf 16577650871)) (lf 10939760684)) (node (node (lf 88859811120682653817520134) (lf 864791190053584950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973368853) (lf 909801896486076424) (lf 5973368853) (lf 5973368853)) (node (lf 17249018097) (lf 115454224400444) (lf 17249018097) (lf 17249018097)) (lf 136352529055834)) (node (node (lf 63225878470707) (lf 105012487749640) (lf 63225878470707) (lf 63225878470707)) (node (lf 1597603) (lf 1062950674377408532) (lf 1597603) (lf 1597603)) (lf 3547567) (lf 117653515894808))) (node (node (node (lf 22541666164743) (lf 105558217064488) (lf 22541666164743) (lf 22541666164743)) (node (lf 136901614297269) (lf 1062954527366152242) (lf 136901614297269) (lf 136901614297269)) (node (lf 8855513644349823500462) (lf 8707809048879858073636) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13086556184)) (node (node (lf 84628054252200188107210772) (lf 8322121772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486430125394151096454) (lf 74770817384456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141303956283577) (lf 8707809052178392956970) (lf 141303956283577) (lf 141303956283577)) (lf 109964250497078)) (node (node (lf 57728185999369) (lf 109964048302144) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748167) (lf 945830695518486536) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 134148204068924) (lf 3293449) (lf 3293449)) (lf 109960826781712)) (node (node (lf 31339638579221) (lf 105015306240020) (lf 31339638579221) (lf 31339638579221)) (node (lf 134156258156708) (lf 945864778902454292) (lf 134156258156708) (lf 134156258156708)) (lf 3211601) (lf 109964048203800)))) (node (node (node (node (lf 90119) (lf 1080981565829988376) (lf 90119) (lf 90119)) (node (lf 134702322573477) (lf 860288694903832612) (lf 134702322573477) (lf 134702322573477)) (node (lf 13282196226605860028456) (lf 747687702660694052) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178857)) (node (node (lf 13624270987) (lf 117653784674344) (lf 13624270987) (lf 13624270987)) (node (lf 68723570860085) (lf 108858027065412) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577880243) (lf 8707691956389057855526) (lf 16577880243) (lf 16577880243)) (lf 113260637044776)) (node (node (lf 4362346521) (lf 9150422829054728552500) (lf 4362346521) (lf 4362346521)) (node (lf 7315497035) (lf 747672309497905160) (lf 7315497035) (lf 7315497035)) (node (lf 14020102025499227619388) (lf 9003074055346641010738) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 107215269625920)) (node (node (lf 25841409253391) (lf 1117010368754810966) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626072694811) (lf 91263491948564) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326247) (lf 9002956974950468698186) (lf 3326247) (lf 3326247)) (lf 810727106085814288))) (node (node (node (lf 1335443) (lf 810743593928343592) (lf 1335443) (lf 1335443)) (node (lf 101717107859607) (lf 91265841004582) (lf 101717107859607) (lf 101717107859607)) (node (lf 62129722712141) (lf 801730897652367396) (lf 62129722712141) (lf 62129722712141)) (lf 3424633)) (node (node (lf 13892968591) (lf 109963242799148) (lf 13892968591) (lf 13892968591)) (node (lf 1564855) (lf 1098987168514957382) (lf 1564855) (lf 1564855)) (node (lf 136355885498548) (lf 8707773021182350671910) (lf 136355885498548) (lf 136355885498548)) (lf 13423108140)) (node (node (lf 88255274414891845003001860) (lf 9150512901047276126260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7583932433) (lf 7969795155348894924808) (lf 7583932433) (lf 7583932433)) (node (lf 2056439) (lf 909828286778523704) (lf 2056439) (lf 2056439)) (lf 131952334995532)) (node (node (lf 16174817425) (lf 1080981565830021206) (lf 16174817425) (lf 16174817425)) (node (lf 1990885) (lf 97861098684436) (lf 1990885) (lf 1990885)) (lf 3506487) (lf 113254932480024))) (node (node (node (lf 4765048839) (lf 109963377033256) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136281) (lf 1062954526829281322) (lf 66524279136281) (lf 66524279136281)) (node (lf 16108069092) (lf 90166933291044) (lf 16108069092) (lf 16108069092)) (lf 3506559)) (node (node (lf 5838675991) (lf 1116998268757737516) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 1098997064119607384) (lf 1728707) (lf 1728707)) (node (lf 66528306077753) (lf 93465468174378) (lf 66528306077753) (lf 66528306077753)) (lf 819750800632234030)) (node (node (lf 1035923583015338118) (lf 1080973873946427446) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852466245) (lf 1098953083654209544) (lf 7852466245) (lf 7852466245)) (node (lf 17248952513) (lf 134148203774012) (lf 17248952513) (lf 17248952513)) (lf 131954482577520)) (node (node (lf 92487031319406406334308386) (lf 909832137216704520) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852597349) (lf 111055640952852) (lf 7852597349) (lf 7852597349)) (lf 3260741) (lf 8321859608))) (node (node (node (lf 9740061023700435124228) (lf 13422395432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1116998273120780468) (lf 909832140437930040) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7584194665) (lf 1062939679261524004) (lf 7584194665) (lf 7584194665)) (lf 107214463729688)) (node (node (lf 6107389979) (lf 1080981565829988396) (lf 6107389979) (lf 6107389979)) (node (lf 14497161414) (lf 74773770174472) (lf 14497161414) (lf 14497161414)) (node (lf 1153058410315284664) (lf 1062942977796407338) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 100066497888310)) (node (node (lf 58827831877675) (lf 1117002671636545600) (lf 58827831877675) (lf 58827831877675)) (node (lf 118211661586583) (lf 1062924286098735112) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375385) (lf 972888576092618820) (lf 3375385) (lf 3375385)) (lf 1116971880478474256)) (node (node (lf 64325524299827) (lf 6375899156) (lf 64325524299827) (lf 64325524299827)) (node (lf 7986798631) (lf 111057654333460) (lf 7986798631) (lf 7986798631)) (lf 3391829) (lf 1116998268757737496)))) (node (node (node (node (lf 1106053) (lf 98959536521256) (lf 1106053) (lf 1106053)) (node (lf 134152768102578) (lf 891817740586237988) (lf 134152768102578) (lf 134152768102578)) (node (lf 7181262891) (lf 7969741127546529169444) (lf 7181262891) (lf 7181262891)) (lf 3178861)) (node (node (lf 9664807044) (lf 131948912263208) (lf 9664807044) (lf 9664807044)) (node (lf 68723839311917) (lf 115455096930372) (lf 68723839311917) (lf 68723839311917)) (node (lf 2007157) (lf 909818389160493094) (lf 2007157) (lf 2007157)) (lf 131954482479144)) (node (node (lf 352291) (lf 9150449850652492824628) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 8707610875103090622472) (lf 5302214727) (lf 5302214727)) (node (lf 1056887) (lf 101162049568824) (lf 1056887) (lf 1056887)) (lf 113263121031246)) (node (node (lf 11142328850567594819598) (lf 13422788698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778331) (lf 91266444738580) (lf 778331) (lf 778331)) (node (lf 3326251) (lf 8707836095766389784658) (lf 3326251) (lf 3326251)) (lf 1080973871396290576))) (node (node (node (lf 1409359877) (lf 1116988373152940072) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925142) (lf 1098983323579875366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68727060930605) (lf 828752495416639524) (lf 68727060930605) (lf 68727060930605)) (lf 3187075)) (node (node (lf 1187983) (lf 864791188308672556) (lf 1187983) (lf 1187983)) (node (lf 11806492703664705601592) (lf 1062960569982378058) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121147479) (lf 9002983976757023670310) (lf 8121147479) (lf 8121147479)) (lf 113260637044780)) (node (node (lf 1026919682161262724) (lf 1116991671688183860) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107619411) (lf 7305739390291907379208) (lf 6107619411) (lf 6107619411)) (node (lf 2023615) (lf 9002956965054864048184) (lf 2023615) (lf 2023615)) (lf 13087244364)) (node (node (lf 131954281660560) (lf 12818571284) (lf 131954281660560) (lf 131954281660560)) (node (lf 1990887) (lf 1098976173398310932) (lf 1990887) (lf 1990887)) (lf 3178813) (lf 95660598984728))) (node (node (node (lf 13355786375) (lf 1116992771199516712) (lf 13355786375) (lf 13355786375)) (node (lf 31339638497305) (lf 105015306387506) (lf 31339638497305) (lf 31339638497305)) (node (lf 16175194347) (lf 945846087204765732) (lf 16175194347) (lf 16175194347)) (lf 878307490117713936)) (node (node (lf 12282159239) (lf 117661166649388) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106338197510) (lf 134148204068959) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 113643749955258445950812216) (lf 945849385739649066) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107214061273134)) (node (node (lf 22542605918217) (lf 963870381587398710) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531287650886631492) (lf 74773770567688) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 3219847) (lf 111057654333500) (lf 3219847) (lf 3219847)) (lf 79169937670160)) (node (node (lf 133603213615283) (lf 105012488110088) (lf 133603213615283) (lf 133603213615283)) (node (lf 7315693637) (lf 129749620326420) (lf 7315693637) (lf 7315693637)) (lf 3211591) (lf 109963242799128))) (node (node (node (lf 900799099506311300) (lf 136352864600104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136352328261812) (lf 1062954527768805432) (lf 136352328261812) (lf 136352328261812)) (node (lf 17248952557) (lf 765703200144965670) (lf 17248952557) (lf 17248952557)) (lf 13086851096)) (node (node (lf 778273) (lf 136347495645228) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 1153058410180837560) (lf 97861098766386) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1080966176089964602)) (node (node (lf 90068884532266470469812234) (lf 9150666030031676768320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1108003719927611542) (lf 765702099425329172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277083) (lf 972892974139195460) (lf 3277083) (lf 3277083)) (lf 963849490866208784)) (node (node (lf 33538930286629) (lf 111057050353684) (lf 33538930286629) (lf 33538930286629)) (node (lf 16577781959) (lf 115455700910100) (lf 16577781959) (lf 16577781959)) (lf 3490135) (lf 13422510104)))) (node (node (node (node (lf 1597573) (lf 13422133288) (lf 1597573) (lf 1597573)) (node (lf 31339772796967) (lf 105014367158308) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906726059) (lf 765702100633337892) (lf 15906726059) (lf 15906726059)) (lf 3441009)) (node (node (lf 5301985295) (lf 131949717749800) (lf 5301985295) (lf 5301985295)) (node (lf 11658900734477227950124) (lf 129755190755396) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 68727597867061) (lf 909818389160558630) (lf 68727597867061) (lf 68727597867061)) (lf 13087244328)) (node (node (lf 1400995) (lf 109963243388980) (lf 1400995) (lf 1400995)) (node (lf 130855776895174) (lf 765686708007419912) (lf 130855776895174) (lf 130855776895174)) (node (lf 1007711) (lf 945857082321043512) (lf 1007711) (lf 1007711)) (lf 131954818703472)) (node (node (lf 11745419407) (lf 113255738097740) (lf 11745419407) (lf 11745419407)) (node (lf 2097368) (lf 828755793682972692) (lf 2097368) (lf 2097368)) (node (lf 3162419) (lf 1098997064119681112) (lf 3162419) (lf 3162419)) (lf 1116971880478769168))) (node (node (node (lf 4630683653) (lf 98961147199528) (lf 4630683653) (lf 4630683653)) (node (lf 35737953558581) (lf 105014769516586) (lf 35737953558581) (lf 35737953558581)) (node (lf 110016824881924623630630956) (lf 7969822192339821985828) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3416479)) (node (node (lf 3422773267) (lf 102259682132012) (lf 3422773267) (lf 3422773267)) (node (lf 17248559289) (lf 115455701016658) (lf 17248559289) (lf 17248559289)) (node (lf 16712130775) (lf 828755793951522858) (lf 16712130775) (lf 16712130775)) (lf 131952334995500)) (node (node (lf 56628540153895) (lf 7084387493895012302902) (lf 56628540153895) (lf 56628540153895)) (node (lf 1089988771729391762) (lf 8707691939896383438856) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8658067569) (lf 1062950674377801784) (lf 8658067569) (lf 8658067569)) (lf 1080981571400237142)) (node (node (lf 32439284441139) (lf 860277697908342792) (lf 32439284441139) (lf 32439284441139)) (node (lf 1925315) (lf 909828284765110292) (lf 1925315) (lf 1925315)) (lf 3408193) (lf 105557411594264))) (node (node (node (lf 13355901063) (lf 1080966172666970152) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 945860937054306354) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040943823) (lf 1098968476817063972) (lf 16040943823) (lf 16040943823)) (lf 927848735286345744)) (node (node (lf 13745439023113) (lf 13422788652) (lf 13745439023113) (lf 13745439023113)) (node (lf 118210990497927) (lf 747672307484491784) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905775554777) (lf 1098971775351947306) (lf 136905775554777) (lf 136905775554777)) (lf 837768497676632116)) (node (node (lf 57727112241161) (lf 109963645648954) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834326425623) (lf 9002902895471056437256) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 1098993765584617532) (lf 3326211) (lf 3326211)) (lf 1080943082922508304)) (node (node (lf 8929061901273685835922) (lf 105014366601236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6778560549) (lf 118753161936916) (lf 6778560549) (lf 6778560549)) (lf 3195211) (lf 109963377033240))) (node (node (node (lf 1138699) (lf 6040420392) (lf 1138699) (lf 1138699)) (node (lf 138001260109995) (lf 108864469516348) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986896947) (lf 8707628905994274553894) (lf 7986896947) (lf 7986896947)) (lf 13087244312)) (node (node (lf 778263) (lf 6715425586424339398702) (lf 778263) (lf 778263)) (node (lf 99739700883462732043010058) (lf 7453223270889304653832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255135803) (lf 909824986230325298) (lf 8255135803) (lf 8255135803)) (lf 105564055633984)) (node (node (lf 1053937981793255562) (lf 131954818023500) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426882073) (lf 90164517175316) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195173) (lf 118754235842628) (lf 3195173) (lf 3195173)) (lf 7084360451406527102992)) (node (node (lf 64325255864357) (lf 6980100116) (lf 64325255864357) (lf 64325255864357)) (node (lf 66528037642343) (lf 1062968266563715092) (lf 66528037642343) (lf 66528037642343)) (lf 3490139) (lf 113254932774936))))) (node (node (node (node (node (lf 90117) (lf 8322121752) (lf 90117) (lf 90117)) (node (lf 64324987297813) (lf 860278799299035172) (lf 64324987297813) (lf 64324987297813)) (node (lf 13282160193960349040680) (lf 6272640672762163413028) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260771)) (node (node (lf 1400971) (lf 1080977167783411752) (lf 1400971) (lf 1400971)) (node (lf 35738222026797) (lf 134153237332028) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443662547) (lf 828753595465138214) (lf 16443662547) (lf 16443662547)) (lf 102265520603176)) (node (node (lf 1564815) (lf 6863008549512073887796) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 6272640657369000624136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329366077) (lf 9002902918560800620594) (lf 68727329366077) (lf 68727329366077)) (lf 1080971125838446656)) (node (node (lf 59927477723179) (lf 113263120449614) (lf 59927477723179) (lf 59927477723179)) (node (lf 16711885001) (lf 765703198936973332) (lf 16711885001) (lf 16711885001)) (node (lf 3162407) (lf 1099008059235991620) (lf 3162407) (lf 3162407)) (lf 810727103804112912))) (node (node (node (lf 1204363) (lf 131948911886376) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 860285396503117862) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772246187) (lf 765702103586127908) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 11745222795) (lf 819754091852234796) (lf 11745222795) (lf 11745222795)) (node (lf 516143) (lf 108864469794886) (lf 516143) (lf 516143)) (node (lf 136905641205941) (lf 1098969576328691750) (lf 136905641205941) (lf 136905641205941)) (lf 102265520603180)) (node (node (lf 55528357437477) (lf 1116991671688069172) (lf 55528357437477) (lf 55528357437477)) (node (lf 7583948877) (lf 9002776794681489833992) (lf 7583948877) (lf 7583948877)) (node (lf 2105591) (lf 7969885253729721565240) (lf 2105591) (lf 2105591)) (lf 117658683621452)) (node (node (lf 12953444497) (lf 131949717749836) (lf 12953444497) (lf 12953444497)) (node (lf 106994141370981130044981282) (lf 1098971775351734292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031) (lf 105557411561496))) (node (node (node (lf 1105927) (lf 1116991671687872552) (lf 1105927) (lf 1105927)) (node (lf 66524816023607) (lf 972882534281707562) (lf 66524816023607) (lf 66524816023607)) (node (lf 131957302051044) (lf 891802890870947876) (lf 131957302051044) (lf 131957302051044)) (lf 3359103)) (node (node (lf 3556974613) (lf 963875879145439276) (lf 3556974613) (lf 3556974613)) (node (lf 680003) (lf 1062968272133914712) (lf 680003) (lf 680003)) (node (lf 9150697582724241866934) (lf 93463052255274) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 8322048044)) (node (node (lf 127005875364007) (lf 9150449851752004452406) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852417093) (lf 972852292208787464) (lf 7852417093) (lf 7852417093)) (node (lf 2105593) (lf 118753161936956) (lf 2105593) (lf 2105593)) (lf 13087244378)) (node (node (lf 63225610002451) (lf 105012487815176) (lf 63225610002451) (lf 63225610002451)) (node (lf 8929278100447367282850) (lf 1098979471933243412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821) (lf 6040158232))) (node (node (node (lf 22541666230281) (lf 1080969471201902632) (lf 22541666230281) (lf 22541666230281)) (node (lf 136902151184567) (lf 1098983324385181746) (lf 136902151184567) (lf 136902151184567)) (node (lf 1974385) (lf 9002956954059747770404) (lf 1974385) (lf 1974385)) (lf 10939105304)) (node (node (lf 84628054252196339615170568) (lf 963883575726948396) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8486466154191170060422) (lf 74771354255368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905641107641) (lf 9002956957358282653738) (lf 136905641107641) (lf 136905641107641)) (lf 107214598144054)) (node (node (lf 1400875) (lf 927851487286640704) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 9002956938666584981512) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 1099008059235991612) (lf 3326217) (lf 3326217)) (lf 79169937801232)) (node (node (lf 64325255864371) (lf 105015708942356) (lf 64325255864371) (lf 64325255864371)) (node (lf 1892455) (lf 108858631045140) (lf 1892455) (lf 1892455)) (lf 3244369) (lf 105558217064472)))) (node (node (node (node (lf 155659) (lf 131948912263192) (lf 155659) (lf 155659)) (node (lf 134702591025317) (lf 105014366797860) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925227) (lf 7305658340891777351716) (lf 1925227) (lf 1925227)) (lf 3211625)) (node (node (lf 13624500363) (lf 1080981565829988392) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860077) (lf 111063492804676) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846315731) (lf 9002839861568947552294) (lf 16846315731) (lf 16846315731)) (lf 113262784528424)) (node (node (lf 4362346513) (lf 900825490670485556) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 7453232278088559411208) (lf 59928551710789) (lf 59928551710789)) (node (lf 14020102025499227553852) (lf 101159633649720) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 13423108172)) (node (node (lf 61026049810471) (lf 117661166960726) (lf 61026049810471) (lf 61026049810471)) (node (lf 12765696389844703002698) (lf 91264028819476) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162411) (lf 9002983996548232970314) (lf 3162411) (lf 3162411)) (lf 109960827076624))) (node (node (node (lf 1597587) (lf 109962840096808) (lf 1597587) (lf 1597587)) (node (lf 135802102669479) (lf 945860936248999974) (lf 135802102669479) (lf 135802102669479)) (node (lf 62129722712109) (lf 801730898189238308) (lf 62129722712109) (lf 62129722712109)) (lf 3449251)) (node (node (lf 7600842263877932630150) (lf 1080962874132037676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564847) (lf 972888583004946506) (lf 1564847) (lf 1564847)) (node (lf 1117027414004498612) (lf 945847188192903206) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 13423370284)) (node (node (lf 88255274414894044026257412) (lf 8855401024664405458996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 184725470298188) (lf 9002812823478508863496) (lf 184725470298188) (lf 184725470298188)) (node (lf 2056431) (lf 8707773031077955321912) (lf 2056431) (lf 2056431)) (lf 131954482479180)) (node (node (lf 12886327440) (lf 1117010363385856086) (lf 12886327440) (lf 12886327440)) (node (lf 1876163) (lf 909824986230177812) (lf 1876163) (lf 1876163)) (lf 3522871) (lf 131948911853592))) (node (node (node (lf 9597689991) (lf 100060658843688) (lf 9597689991) (lf 9597689991)) (node (lf 35737953542185) (lf 1098983323848310826) (lf 35737953542185) (lf 35737953542185)) (node (lf 7584211023) (lf 1062939679261163556) (lf 7584211023) (lf 7584211023)) (lf 3539327)) (node (node (lf 5838921751) (lf 105561438289964) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 129755190755432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500640313) (lf 1062942977796046890) (lf 66527500640313) (lf 66527500640313)) (lf 837765199141748782)) (node (node (lf 1035927981061849222) (lf 1117002670965456950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973254165) (lf 909801896486141960) (lf 5973254165) (lf 5973254165)) (node (lf 2105537) (lf 108858631045180) (lf 2105537) (lf 2105537)) (lf 136352529088632)) (node (node (lf 92487031319405306755432466) (lf 945860934235734024) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7047258181) (lf 115454224334868) (lf 7047258181) (lf 7047258181)) (lf 3293509) (lf 95662612267032))) (node (node (node (lf 9740061028098481635332) (lf 113263120072744) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1116998273120780468) (lf 945860937456959544) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8657969257) (lf 1098968476817358884) (lf 8657969257) (lf 8657969257)) (lf 107214597963800)) (node (node (lf 10404369013426299748362) (lf 1117010363385823276) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 118760746303624) (lf 1062924286098046984) (lf 118760746303624) (lf 118760746303624)) (node (lf 9445854497302812229816) (lf 828760191998033970) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 107214598537270)) (node (node (lf 90067113590792198824411146) (lf 109964048695360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108004270019068102) (lf 1098953083654569992) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3408153) (lf 111057654333508) (lf 3408153) (lf 3408153)) (lf 837748699420786704)) (node (node (lf 29140480991253) (lf 108864469516308) (lf 29140480991253) (lf 29140480991253)) (node (lf 6912794663) (lf 1062960569982205972) (lf 6912794663) (lf 6912794663)) (lf 3359063) (lf 13422395416)))) (node (node (node (node (lf 1138821) (lf 100059182366760) (lf 1138821) (lf 1138821)) (node (lf 134152566751396) (lf 909832139095752740) (lf 134152566751396) (lf 134152566751396)) (node (lf 16040960235) (lf 747687705076613156) (lf 16040960235) (lf 16040960235)) (lf 3244397)) (node (node (lf 1171471) (lf 136347495645224) (lf 1171471) (lf 1171471)) (node (lf 68723570810925) (lf 118753631862852) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121131123) (lf 91266444918822) (lf 8121131123) (lf 8121131123)) (lf 136350381572136)) (node (node (lf 417827) (lf 109963242995764) (lf 417827) (lf 417827)) (node (lf 7449731147) (lf 9002758780282980319240) (lf 7449731147) (lf 7449731147)) (node (lf 1056863) (lf 1062950674377441336) (lf 1056863) (lf 1056863)) (lf 117661167542358)) (node (node (lf 11745452199) (lf 1117024662405972080) (lf 11745452199) (lf 11745452199)) (node (lf 778327) (lf 1062940778772611092) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 9002984000946279481426) (lf 3359023) (lf 3359023)) (lf 109960827469840))) (node (node (node (lf 2483101701) (lf 837768490630152232) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651826838) (lf 860285396771553322) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62129722466349) (lf 828752495953510436) (lf 62129722466349) (lf 62129722466349)) (lf 3219847)) (node (node (lf 1187977) (lf 109963377033260) (lf 1187977) (lf 1187977)) (node (lf 96718788228421268288241696) (lf 1098989372571549770) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121147447) (lf 1062940778773151782) (lf 8121147447) (lf 8121147447)) (lf 113262784528428)) (node (node (lf 1368103) (lf 9150666023434607001652) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 7453313342881852227592) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1958079) (lf 972878681561825336) (lf 1958079) (lf 1958079)) (lf 1080977173353726030)) (node (node (lf 131954281660560) (lf 12818571332) (lf 131954281660560) (lf 131954281660560)) (node (lf 1892547) (lf 101159096746004) (lf 1892547) (lf 1892547)) (lf 3277117) (lf 98959536521240))) (node (node (node (lf 11208351879) (lf 109963645501480) (lf 11208351879) (lf 11208351879)) (node (lf 66524279119913) (lf 97862910771250) (lf 66524279119913) (lf 66524279119913)) (node (lf 16175194343) (lf 972867685371641892) (lf 16175194343) (lf 16175194343)) (lf 109964250185744)) (node (node (lf 14429642887) (lf 13422510124) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 1099008064269221996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 113643491687329514818043960) (lf 972870983906525226) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 1080959579020197934)) (node (node (lf 57727112241189) (lf 1080963973643862070) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531272257321074708) (lf 1062924286098440200) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3285391) (lf 1062960569982206012) (lf 3285391) (lf 3285391)) (lf 927820693310210064)) (node (node (lf 6863008549520194945170) (lf 1062954524547579912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7315693605) (lf 134148203708436) (lf 7315693605) (lf 7315693605)) (lf 3227975) (lf 98961147199512))) (node (node (node (lf 109960357789828) (lf 13422788648) (lf 109960357789828) (lf 109960357789828)) (node (lf 1531963) (lf 1098983324787834936) (lf 1531963) (lf 1531963)) (node (lf 140753663541484) (lf 7305676356389798494246) (lf 140753663541484) (lf 140753663541484)) (lf 117658683621400)) (node (node (lf 221207) (lf 1117024657037197356) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 6789140484234552836104) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056315) (lf 97863514685490) (lf 2056315) (lf 2056315)) (lf 102265521143866)) (node (node (lf 90068884532267569981440010) (lf 113263120072780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1777753) (lf 801730896981164052) (lf 1777753) (lf 1777753)) (node (lf 3408159) (lf 115455700910148) (lf 3408159) (lf 3408159)) (lf 79170877358096)) (node (node (lf 33538930286613) (lf 115461539381268) (lf 33538930286613) (lf 33538930286613)) (node (lf 16577781927) (lf 1062964968028782612) (lf 16577781927) (lf 16577781927)) (lf 3359067) (lf 131954818023448)))) (node (node (node (node (lf 1138823) (lf 5100634152) (lf 1138823) (lf 1138823)) (node (lf 30239992635415) (lf 1062954526426628132) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040943819) (lf 765702101170208804) (lf 16040943819) (lf 16040943819)) (lf 3457393)) (node (node (lf 9731956875) (lf 136347764326440) (lf 9731956875) (lf 9731956875)) (node (lf 1564735) (lf 129749620613188) (lf 1564735) (lf 1564735)) (node (lf 8121131061) (lf 945847186716393510) (lf 8121131061) (lf 8121131061)) (lf 95668450738220)) (node (node (lf 1466531) (lf 927840484519936052) (lf 1466531) (lf 1466531)) (node (lf 113813011087502) (lf 7305676339897124077576) (lf 113813011087502) (lf 113813011087502)) (node (lf 974959) (lf 972878680487919672) (lf 974959) (lf 974959)) (lf 136352865214584)) (node (node (lf 16040452263) (lf 117653784674380) (lf 16040452263) (lf 16040452263)) (node (lf 843877) (lf 93462515236884) (lf 843877) (lf 843877)) (node (lf 3227955) (lf 9003074076237361938520) (lf 3227955) (lf 3227955)) (lf 79173159321616))) (node (node (node (lf 4630814725) (lf 927840484519739432) (lf 4630814725) (lf 4630814725)) (node (lf 31339772813337) (lf 93464864260138) (lf 31339772813337) (lf 31339772813337)) (node (lf 110016382146554406048989228) (lf 828752498369429540) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3441021)) (node (node (lf 5570453523) (lf 102260621656108) (lf 5570453523) (lf 5570453523)) (node (lf 140750441922744) (lf 1062964973599031378) (lf 140750441922744) (lf 140750441922744)) (node (lf 16712130743) (lf 828755794488393770) (lf 16712130743) (lf 16712130743)) (lf 131954482479148)) (node (node (lf 30239724199943) (lf 837769591349788726) (lf 30239724199943) (lf 30239724199943)) (node (lf 133055068520594) (lf 9002839845076273135624) (lf 133055068520594) (lf 133055068520594)) (node (lf 8658067521) (lf 1098979471933636664) (lf 8658067521) (lf 8658067521)) (lf 1117010368419266646)) (node (node (lf 63225610018867) (lf 860280996443275272) (lf 63225610018867) (lf 63225610018867)) (node (lf 1925283) (lf 945857082320945172) (lf 1925283) (lf 1925283)) (lf 3440961) (lf 13422133272))) (node (node (node (lf 13356032135) (lf 1116994970222805032) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023577) (lf 972882534818578482) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911055) (lf 909817291662245924) (lf 16040911055) (lf 16040911055)) (lf 1080971122617221136)) (node (node (lf 18143619751945) (lf 113254932774956) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023109831) (lf 765686706262409224) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905775554745) (lf 891806191687614506) (lf 136905775554745) (lf 136905775554745)) (lf 109964250480692)) (node (node (lf 31338833158153) (lf 1080973874214862906) (lf 31338833158153) (lf 31338833158153)) (node (lf 103366625961301253300994070) (lf 8707773004689676255240) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3350935) (lf 1062968266563715132) (lf 3350935) (lf 3350935)) (lf 1116971880478343184)) (node (node (lf 1482805) (lf 90166329114644) (lf 1482805) (lf 1482805)) (node (lf 16443613413) (lf 6979878932) (lf 16443613413) (lf 16443613413)) (lf 3244363) (lf 100060658843672))) (node (node (node (lf 2885902347) (lf 131948912148520) (lf 2885902347) (lf 2885902347)) (node (lf 104466155454634) (lf 115461539381308) (lf 104466155454634) (lf 104466155454634)) (node (lf 8255332403) (lf 801731997163995174) (lf 8255332403) (lf 8255332403)) (lf 10939105320)) (node (node (lf 516111) (lf 6862999539014284247086) (lf 516111) (lf 516111)) (node (lf 99740291179273090748661770) (lf 7969732104954111623176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315707) (lf 945853783786160178) (lf 16846315707) (lf 16846315707)) (lf 107215269232704)) (node (node (lf 1053944578863022218) (lf 136352864600140) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120901657) (lf 945846087204503572) (lf 8120901657) (lf 8120901657)) (node (lf 3227941) (lf 1062968266563715140) (lf 3227941) (lf 3227941)) (lf 900818891184701456)) (node (node (lf 64325255864341) (lf 129755190755348) (lf 64325255864341) (lf 64325255864341)) (node (lf 62129454243881) (lf 1098997064119549972) (lf 62129454243881) (lf 62129454243881)) (lf 3318163) (lf 117653516156952))))) (node (node (node (node (node (lf 155653) (lf 1080977167783411736) (lf 155653) (lf 155653)) (node (lf 101716973740197) (lf 860280998322323492) (lf 101716973740197) (lf 101716973740197)) (node (lf 13282196222757368004648) (lf 6789149506826970382372) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309923)) (node (node (lf 1663115) (lf 1117005965339246632) (lf 1663115) (lf 1663115)) (node (lf 68723839311931) (lf 134148203995196) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443662515) (lf 7969822193439333613606) (lf 16443662515) (lf 16443662515)) (lf 13423370280)) (node (node (lf 12751913102) (lf 7084369478396991160372) (lf 12751913102) (lf 12751913102)) (node (lf 128656485138570) (lf 6789149491433807593480) (lf 128656485138570) (lf 128656485138570)) (node (lf 14020102025499227619436) (lf 9002920932959310135346) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1116999922857476160)) (node (node (lf 59927477723173) (lf 117661166682198) (lf 59927477723173) (lf 59927477723173)) (node (lf 136354006221000) (lf 801731996492808212) (lf 136354006221000) (lf 136354006221000)) (node (lf 3260711) (lf 9002956972751445442630) (lf 3260711) (lf 3260711)) (lf 8855247882485865283600))) (node (node (node (lf 1335435) (lf 136347495268392) (lf 1335435) (lf 1335435)) (node (lf 101717107957911) (lf 860288695038050342) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224444023324234301610) (lf 8707628904894762926116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481)) (node (node (lf 11745222791) (lf 837768490630152236) (lf 11745222791) (lf 11745222791)) (node (lf 1581247) (lf 1062958376529264710) (lf 1581247) (lf 1581247)) (node (lf 136355885498596) (lf 891803992664358950) (lf 136355885498596) (lf 136355885498596)) (lf 102259078152236)) (node (node (lf 88255274414894044227608610) (lf 98964368621620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302231057) (lf 801715504489578504) (lf 5302231057) (lf 5302231057)) (node (lf 2105583) (lf 891813888269008952) (lf 2105583) (lf 2105583)) (lf 117660831105100)) (node (node (lf 16174817455) (lf 136347764326476) (lf 16174817455) (lf 16174817455)) (node (lf 1892581) (lf 828760191729549332) (lf 1892581) (lf 1892581)) (lf 3424567) (lf 13422100504))) (node (node (node (lf 2617319431) (lf 98964368425000) (lf 2617319431) (lf 2617319431)) (node (lf 31339772715033) (lf 105014769811498) (lf 31339772715033) (lf 31339772715033)) (node (lf 16108069098) (lf 909817289648865316) (lf 16108069098) (lf 16108069098)) (lf 3383707)) (node (node (lf 10182836929063844724740) (lf 105559156588588) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1630403) (lf 1062968266563772504) (lf 1630403) (lf 1630403)) (node (lf 2039929) (lf 891806189405831210) (lf 2039929) (lf 2039929)) (lf 13087244332)) (node (node (lf 819750800901554310) (lf 109963377213494) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5570600981) (lf 74773770502152) (lf 5570600981) (lf 5570600981)) (node (lf 17249018049) (lf 6979878972) (lf 17249018049) (lf 17249018049)) (lf 1117024662070427760)) (node (node (lf 63225878437907) (lf 74773166587912) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876069) (lf 4563894292) (lf 1876069) (lf 1876069)) (lf 3195205) (lf 131948911886360))) (node (node (node (lf 79790579942186610048679940) (lf 1116998268757737512) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 136902151184565) (lf 105015708975160) (lf 136902151184565) (lf 136902151184565)) (node (lf 62129856946281) (lf 972867686445547556) (lf 62129856946281) (lf 62129856946281)) (lf 13086588952)) (node (node (lf 84628054252200188107210760) (lf 1117005965339246636) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8486466157489704943750) (lf 909801896485748744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303956054201) (lf 8707836073776157229098) (lf 141303956054201) (lf 141303956054201)) (lf 927848737836482614)) (node (node (lf 32438747504683) (lf 109964048416832) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415303) (lf 972852293282758664) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440913) (lf 1062958370958917700) (lf 3440913) (lf 3440913)) (lf 927820693310341136)) (node (node (lf 33538661834789) (lf 12818284564) (lf 33538661834789) (lf 33538661834789)) (node (lf 7047274567) (lf 1098987168514752532) (lf 7047274567) (lf 7047274567)) (lf 3227987) (lf 105559156588568)))) (node (node (node (node (lf 548875) (lf 1117024657037197336) (lf 548875) (lf 548875)) (node (lf 101167217918116) (lf 105014366863396) (lf 101167217918116) (lf 101167217918116)) (node (lf 7315742795) (lf 7453232293481722200100) (lf 7315742795) (lf 7315742795)) (lf 3309929)) (node (node (lf 1187979) (lf 1117010363385823272) (lf 1187979) (lf 1187979)) (node (lf 35738221977645) (lf 111057050353732) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846315699) (lf 91264028999718) (lf 16846315699) (lf 16846315699)) (lf 117660831105064)) (node (node (lf 303139) (lf 864790089602433076) (lf 303139) (lf 303139)) (node (lf 7315497029) (lf 7969741112153366380552) (lf 7315497029) (lf 7315497029)) (node (lf 14020102025498824900668) (lf 909828284765143096) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 13423370316)) (node (node (lf 11142112669538808283150) (lf 131954818023514) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12765696389844703002650) (lf 945847186716147732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244331) (lf 1062960569982451786) (lf 3244331) (lf 3244331)) (lf 927851484065415184))) (node (node (node (lf 7158066364012550996100) (lf 927837185984806952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617327796375) (lf 972882534013272102) (lf 100617327796375) (lf 100617327796375)) (node (lf 59930564993069) (lf 801730900605157412) (lf 59930564993069) (lf 59930564993069)) (lf 3506553)) (node (node (lf 1187857) (lf 1116991671687872556) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 111063493050442) (lf 1581121) (lf 1581121)) (node (lf 134706416615604) (lf 9002956955159259398182) (lf 134706416615604) (lf 134706416615604)) (lf 10939367468)) (node (node (lf 98967120789636) (lf 9150548929844295155764) (lf 98967120789636) (lf 98967120789636)) (node (lf 1513271052682756112) (lf 828737102253850632) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 2056383) (lf 945857083797553208) (lf 2056383) (lf 2056383)) (lf 136350381572172)) (node (node (lf 16107700398) (lf 117656066408534) (lf 16107700398) (lf 16107700398)) (node (lf 1876131) (lf 97863514603540) (lf 1876131) (lf 1876131)) (lf 3359035) (lf 136347495235608))) (node (node (node (lf 10134560903) (lf 927841584031383592) (lf 10134560903) (lf 10134560903)) (node (lf 35737953542169) (lf 860288695843356722) (lf 35737953542169) (lf 35737953542169)) (node (lf 7584210991) (lf 1098968476816998436) (lf 7584210991) (lf 7584210991)) (lf 95668450910254)) (node (node (lf 12282159251) (lf 13422395436) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 129749620686943) (lf 1630279) (lf 1630279)) (node (lf 113643749955258445950943320) (lf 891806189405896746) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 109964250431534)) (node (node (lf 8486322024707295297670) (lf 109963377606710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852466197) (lf 945830694041976840) (lf 7852466197) (lf 7852466197)) (node (lf 3162371) (lf 1062958370958917692) (lf 3162371) (lf 3162371)) (lf 810727101253746704)) (node (node (lf 102816619602099) (lf 945830694914506760) (lf 102816619602099) (lf 102816619602099)) (node (lf 7047258149) (lf 118753161871380) (lf 7047258149) (lf 7047258149)) (lf 3342661) (lf 819754091852234776))) (node (node (node (lf 79174032212100) (lf 13422510120) (lf 79174032212100) (lf 79174032212100)) (node (lf 136351858475188) (lf 972882535221231672) (lf 136351858475188) (lf 136351858475188)) (node (lf 13577380161132323242088) (lf 9003074047650059616292) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 13423370264)) (node (node (lf 270363) (lf 117656066375724) (lf 270363) (lf 270363)) (node (lf 13490503816) (lf 1098953083653881864) (lf 13490503816) (lf 13490503816)) (node (lf 1121531563521802424) (lf 7969822200036403380274) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 864793393975787578)) (node (node (lf 90068884532267570048622626) (lf 1116998268757835840) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1108004270019068054) (lf 9003074032256896827400) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3424537) (lf 1062960569982206020) (lf 3424537) (lf 3424537)) (lf 109960826814480)) (node (node (lf 64324987412517) (lf 108858027065364) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040911047) (lf 1098989367538040852) (lf 16040911047) (lf 16040911047)) (lf 3408215) (lf 113263120072728)))) (node (node (node (node (lf 1204357) (lf 102258474057768) (lf 1204357) (lf 1204357)) (node (lf 134152768102564) (lf 945860936114782244) (lf 134152768102564) (lf 134152768102564)) (node (lf 16846266603) (lf 8707610890496253411364) (lf 16846266603) (lf 16846266603)) (lf 3285391)) (node (node (lf 3154255887) (lf 8322236456) (lf 3154255887) (lf 3154255887)) (node (lf 11658630518499585720364) (lf 12818645060) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 66528306159669) (lf 1062940778772791334) (lf 66528306159669) (lf 66528306159669)) (lf 136352529055784)) (node (node (lf 1351843) (lf 1080973873812209716) (lf 1351843) (lf 1351843)) (node (lf 100949364644899552838074382) (lf 6789167505832317108232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1007735) (lf 1098979471933276216) (lf 1007735) (lf 1007735)) (lf 13423108186)) (node (node (lf 11745452175) (lf 131954818121840) (lf 11745452175) (lf 11745452175)) (node (lf 778319) (lf 1098969576328445972) (lf 778319) (lf 778319)) (node (lf 3440943) (lf 1098993765584797778) (lf 3440943) (lf 3440943)) (lf 79170877620240))) (node (node (node (lf 4630585349) (lf 864790088797028392) (lf 4630585349) (lf 4630585349)) (node (lf 9076653868811560468630) (lf 860288695306485802) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68726792233005) (lf 7305739405685070168100) (lf 68726792233005) (lf 68726792233005)) (lf 3375485)) (node (node (lf 1204243) (lf 1080963973643681836) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705601568) (lf 1098989367538212938) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986667575) (lf 1098969576328986662) (lf 7986667575) (lf 7986667575)) (lf 117658683621420)) (node (node (lf 30239724216359) (lf 1080962874937835572) (lf 30239724216359) (lf 30239724216359)) (node (lf 133055269986498) (lf 7969822176946659196936) (lf 133055269986498) (lf 133055269986498)) (node (lf 1153058960071049406) (lf 8707836081472738623544) (lf 1153058960071049406) (lf 1153058960071049406)) (lf 1117005970372755534)) (node (node (lf 16107700368) (lf 129755190755423) (lf 16107700368) (lf 16107700368)) (node (lf 1892515) (lf 101159633616916) (lf 1892515) (lf 1892515)) (lf 3350935) (lf 100059182366744))) (node (node (node (lf 13355835527) (lf 102259682132008) (lf 13355835527) (lf 13355835527)) (node (lf 66524279119897) (lf 891817741525762098) (lf 66524279119897) (lf 66524279119897)) (node (lf 16175194319) (lf 90166933356580) (lf 16175194319) (lf 16175194319)) (lf 89619861962768)) (node (node (lf 14429905047) (lf 131954818023468) (lf 14429905047) (lf 14429905047)) (node (lf 118211393167559) (lf 1099008059235991647) (lf 118211393167559) (lf 118211393167559)) (node (lf 113643749955258445145505848) (lf 93465468239914) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1116988376039227438)) (node (node (lf 31338833174537) (lf 1116992771199696950) (lf 31338833174537) (lf 31338833174537)) (node (lf 1531287650886631444) (lf 1098953083654275080) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 3293443) (lf 1098989367538040892) (lf 3293443) (lf 3293443)) (lf 963849490866044944)) (node (node (lf 8929061901273753084066) (lf 1098983321566609416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7852564549) (lf 111055641018388) (lf 7852564549) (lf 7852564549)) (lf 3293511) (lf 1116991671687872536))) (node (node (node (lf 109960827576454) (lf 113254932774952) (lf 109960827576454) (lf 109960827576454)) (node (lf 33539064487979) (lf 12818350140) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990771) (lf 7453250308979743342630) (lf 1990771) (lf 1990771)) (lf 117660831105048)) (node (node (lf 221199) (lf 131949717749804) (lf 221199) (lf 221199)) (node (lf 58829174300683) (lf 738665109706276872) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389615707) (lf 1062947375842558002) (lf 8389615707) (lf 8389615707)) (lf 109964049014848)) (node (node (lf 837765199679471754) (lf 117661166649420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8120901719) (lf 828752495148040212) (lf 8120901719) (lf 8120901719)) (node (lf 3490079) (lf 1062964968028782660) (lf 3490079) (lf 3490079)) (lf 1116971880478507024)) (node (node (lf 64325524332597) (lf 118753631862804) (lf 64325524332597) (lf 64325524332597)) (node (lf 15503777959) (lf 1098993765584617492) (lf 15503777959) (lf 15503777959)) (lf 3391835) (lf 136352864600088)))) (node (node (node (node (lf 1204359) (lf 113254932512808) (lf 1204359) (lf 1204359)) (node (lf 65424633258023) (lf 1098983323445657636) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040943787) (lf 7305676355290286866468) (lf 16040943787) (lf 16040943787)) (lf 3482023)) (node (node (lf 9731956871) (lf 837765192095219756) (lf 9731956871) (lf 9731956871)) (node (lf 532543) (lf 134153237332036) (lf 532543) (lf 532543)) (node (lf 8389566517) (lf 972868784883269670) (lf 8389566517) (lf 8389566517)) (lf 98966985670700)) (node (node (lf 1351717) (lf 963869282075770932) (lf 1351717) (lf 1351717)) (node (lf 130855776895118) (lf 7453250292487068925960) (lf 130855776895118) (lf 130855776895118)) (node (lf 974943) (lf 101162049634360) (lf 974943) (lf 974943)) (lf 13423370364)) (node (node (lf 96218744414351) (lf 1117010363385823308) (lf 96218744414351) (lf 96218744414351)) (node (lf 876647) (lf 93463052107796) (lf 876647) (lf 876647)) (node (lf 3277107) (lf 1099008059235991656) (lf 3277107) (lf 3277107)) (lf 2953117720))) (node (node (node (lf 1122437) (lf 963869282075574312) (lf 1122437) (lf 1122437)) (node (lf 66524279136309) (lf 891817740988891178) (lf 66524279136309) (lf 66524279136309)) (node (lf 110016824868412175078228012) (lf 8707691955289546227748) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473789)) (node (node (lf 12013723795) (lf 1080966172666970156) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 1098993765584617535) (lf 565315) (lf 565315)) (node (lf 16577880247) (lf 7453313361573549899818) (lf 16577880247) (lf 16577880247)) (lf 136350381572140)) (node (node (lf 56628540203047) (lf 837769594571014198) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973368901) (lf 74771354583048) (lf 5973368901) (lf 5973368901)) (node (lf 8658034801) (lf 108856349327420) (lf 8658034801) (lf 8658034801)) (lf 117660831416406)) (node (node (lf 63225878454323) (lf 860285394489851912) (lf 63225878454323) (lf 63225878454323)) (node (lf 1990851) (lf 972878680487821332) (lf 1990851) (lf 1990851)) (lf 3506497) (lf 5100634136))) (node (node (node (lf 7305658333200028598407) (lf 102262903357480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279021593) (lf 105015306682418) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911023) (lf 8707773020082839044132) (lf 16040911023) (lf 16040911023)) (lf 1116999919636250640)) (node (node (lf 31337759285257) (lf 117653516156972) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489772093634) (lf 801715503818244104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905775325369) (lf 8707755008982864412714) (lf 136905775325369) (lf 136905775325369)) (lf 98966986260532)) (node (node (lf 57728185999397) (lf 109963646042170) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038939215151126) (lf 9002920909869565952008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 1098997064119550012) (lf 3178761) (lf 3178761)) (lf 79173158895632)) (node (node (lf 33538930286643) (lf 105014500835348) (lf 33538930286643) (lf 33538930286643)) (node (lf 15906676901) (lf 129749620391956) (lf 15906676901) (lf 15906676901)) (lf 3490127) (lf 100061598367768))) (node (node (node (lf 5033385995) (lf 136347495530536) (lf 5033385995) (lf 5033385995)) (node (lf 1126004372998078634) (lf 118760074313788) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7718199347) (lf 801731997700866086) (lf 7718199347) (lf 7718199347)) (lf 95668450738216)) (node (node (lf 86441664369572614215221262) (lf 9150395804158429397038) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 738665112659066888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250171) (lf 972875381953036338) (lf 16846250171) (lf 16846250171)) (lf 927848738507571264)) (node (node (lf 8633913991695749628042) (lf 13422788684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564384969) (lf 90166933094420) (lf 14564384969) (lf 14564384969)) (node (lf 3260709) (lf 1098997064119550020) (lf 3260709) (lf 3260709)) (lf 810727102864588816)) (node (node (lf 33538661720085) (lf 129749620613140) (lf 33538661720085) (lf 33538661720085)) (node (lf 66528037642281) (lf 129749620686868) (lf 66528037642281) (lf 66528037642281)) (lf 3514795) (lf 6040420376))))) (node (node (node (node (node (lf 548869) (lf 117653784674328) (lf 548869) (lf 548869)) (node (lf 134702591025331) (lf 860285396368900132) (lf 134702591025331) (lf 134702591025331)) (node (lf 13282196226605860044840) (lf 747687702123823140) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342691)) (node (node (lf 11476787339) (lf 113258019799080) (lf 11476787339) (lf 11476787339)) (node (lf 33539064504365) (lf 108864469516356) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577880275) (lf 828753597881057318) (lf 16577880275) (lf 16577880275)) (lf 10939367464)) (node (node (lf 2214797329) (lf 9150404814656219037748) (lf 2214797329) (lf 2214797329)) (node (lf 5167996997) (lf 747672308961034248) (lf 5167996997) (lf 5167996997)) (node (lf 114852675792889672658419772) (lf 1098976173398753330) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 105564056027200)) (node (node (lf 1433647) (lf 1080981571735781462) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 828753594659684372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 7969939306820854759498) (lf 3309863) (lf 3309863)) (lf 9150395787665754980368))) (node (node (node (lf 1597579) (lf 8321859624) (lf 1597579) (lf 1597579)) (node (lf 135802102669491) (lf 105014501081126) (lf 135802102669491) (lf 135802102669491)) (node (lf 1941613) (lf 6789203550022498926628) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 13892706439) (lf 864790088797028396) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 1098987173548294214) (lf 1564859) (lf 1564859)) (node (lf 1117027414004498612) (lf 909818391173873702) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 105564055535660)) (node (node (lf 88255274378863047984037892) (lf 8855364995867386429492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7583948817) (lf 801715505026449416) (lf 7583948817) (lf 7583948817)) (node (lf 2105535) (lf 7969903268128231079992) (lf 2105535) (lf 2105535)) (lf 13086965836)) (node (node (lf 16174669969) (lf 963883575995449422) (lf 16174669969) (lf 16174669969)) (node (lf 1925349) (lf 97860561813524) (lf 1925349) (lf 1925349)) (lf 3473719) (lf 5100601368))) (node (node (node (lf 4764803079) (lf 864791188308672552) (lf 4764803079) (lf 4764803079)) (node (lf 66524279136297) (lf 93465468461098) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906717924) (lf 972867685371576356) (lf 15906717924) (lf 15906717924)) (lf 3441023)) (node (node (lf 3691192343) (lf 1080969471201902636) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 1098997064119550015) (lf 1663171) (lf 1663171)) (node (lf 66528306077785) (lf 972870983906459690) (lf 66528306077785) (lf 66528306077785)) (lf 810743601377476654)) (node (node (lf 1035927981531652258) (lf 109963377328182) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7852417045) (lf 1062924286098374664) (lf 7852417045) (lf 7852417045)) (node (lf 2105585) (lf 129749620391996) (lf 2105585) (lf 2105585)) (lf 131952335093872)) (node (node (lf 92484965266054652776169490) (lf 891817738707189768) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7315726437) (lf 108856349261844) (lf 7315726437) (lf 7315726437)) (lf 3227973) (lf 136347495268376))) (node (node (node (lf 9739988966106397196292) (lf 105561438289960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105565532897460) (lf 105015709040696) (lf 105565532897460) (lf 105565532897460)) (node (lf 70926084186217) (lf 8707836070477622345764) (lf 70926084186217) (lf 70926084186217)) (lf 95668450738200)) (node (node (lf 84628054252200188107194376) (lf 117653784674348) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 119310502125705) (lf 945830694041583624) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153058410315284696) (lf 9002983978956046925866) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1080971125167358006)) (node (node (lf 32438613270539) (lf 1080973874617516096) (lf 32438613270539) (lf 32438613270539)) (node (lf 119311441649815) (lf 9002983960264349253640) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293461) (lf 945866977925742660) (lf 3293461) (lf 3293461)) (lf 1080943082922639376)) (node (node (lf 33538661834773) (lf 12818350100) (lf 33538661834773) (lf 33538661834773)) (node (lf 7047274535) (lf 945866977925742612) (lf 7047274535) (lf 7047274535)) (lf 3375445) (lf 1080969471201902616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131949717749784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098979476296319140) (lf 90166329376804) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7315742763) (lf 7748380198661611896868) (lf 7315742763) (lf 7315742763)) (lf 3342697)) (node (node (lf 1187973) (lf 117656066375720) (lf 1187973) (lf 1187973)) (node (lf 68723839311925) (lf 115461539381316) (lf 68723839311925) (lf 68723839311925)) (node (lf 16309182643) (lf 891803990382575654) (lf 16309182643) (lf 16309182643)) (lf 131952334995496)) (node (node (lf 319523) (lf 7600923348458071916596) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 747672311913824264) (lf 1695823) (lf 1695823)) (node (lf 1056891) (lf 972878680487854136) (lf 1056891) (lf 1056891)) (lf 113263120072739)) (node (node (lf 11142328850567594852366) (lf 136352864600154) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825607806998102042) (lf 972868784883023892) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309867) (lf 9003074068540780544074) (lf 3309867) (lf 3309867)) (lf 109960827191312))) (node (node (node (lf 1089541) (lf 1080959575597105192) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925158) (lf 91266445205542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68727060930637) (lf 9002812838871671652388) (lf 68727060930637) (lf 68727060930637)) (lf 3539321)) (node (node (lf 1224996691971784712) (lf 837769590141796396) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11806208975238779568160) (lf 111057654505546) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136355885383860) (lf 972868785957175334) (lf 136355885383860) (lf 136355885383860)) (lf 13086851116)) (node (node (lf 125355399856260) (lf 1080962874132348980) (lf 125355399856260) (lf 125355399856260)) (node (lf 184725470281744) (lf 828737102790721544) (lf 184725470281744) (lf 184725470281744)) (node (lf 2023663) (lf 8707809059874974351416) (lf 2023663) (lf 2023663)) (lf 136352529055820)) (node (node (lf 16107552912) (lf 1117024657305698416) (lf 16107552912) (lf 16107552912)) (node (lf 1925351) (lf 1062947375842476052) (lf 1925351) (lf 1925351)) (lf 3391803) (lf 8321826840))) (node (node (node (lf 11208302727) (lf 1080963973643681832) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023605) (lf 105015306321970) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449731119) (lf 909817289648930852) (lf 7449731119) (lf 7449731119)) (lf 783715955024183312)) (node (node (lf 14429642899) (lf 113263120072748) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504854511682) (lf 134153237332072) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 113643749955258445950943288) (lf 909820588183814186) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 95668450983982)) (node (node (lf 31338833174565) (lf 927841584031563830) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852302357) (lf 972852292208853000) (lf 7852302357) (lf 7852302357)) (node (lf 3187075) (lf 945866977925742652) (lf 3187075) (lf 3187075)) (lf 109960826650640)) (node (node (lf 102816485367955) (lf 972882532000006152) (lf 102816485367955) (lf 102816485367955)) (node (lf 7852630117) (lf 6979813396) (lf 7852630117) (lf 7852630117)) (lf 3162439) (lf 864790088797028376))) (node (node (node (lf 900799099506311300) (lf 131954818023464) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136352328261814) (lf 105015709335608) (lf 136352328261814) (lf 136352328261814)) (node (lf 16175194349) (lf 6789167522324991524902) (lf 16175194349) (lf 16175194349)) (lf 10939367448)) (node (node (lf 270359) (lf 131948912263212) (lf 270359) (lf 270359)) (node (lf 14497161352) (lf 6125057697579801018376) (lf 14497161352) (lf 14497161352)) (node (lf 1153058410315055288) (lf 9002839868166017318962) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 102265520750650)) (node (node (lf 90068884478223274941366282) (lf 963875879414054976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1108004270018969750) (lf 747687700647411732) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490073) (lf 1098989367538040900) (lf 3490073) (lf 3490073)) (lf 79169937834000)) (node (node (lf 64324987412501) (lf 111063492804628) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040911015) (lf 972892974139195412) (lf 16040911015) (lf 16040911015)) (lf 3424599) (lf 117661166649368)))) (node (node (node (node (lf 1335429) (lf 105557411594280) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 972882533879054372) (lf 1499191) (lf 1499191)) (node (lf 15906726091) (lf 9002758795676143108132) (lf 15906726091) (lf 15906726091)) (lf 3408241)) (node (node (lf 3154239499) (lf 1117024657037197352) (lf 3154239499) (lf 3154239499)) (node (lf 95509714830349899919687724) (lf 6980100164) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8389599349) (lf 1098969576328626214) (lf 8389599349) (lf 8389599349)) (lf 10939760680)) (node (node (lf 1368227) (lf 1117002670831239220) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 765686707470549000) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007727) (lf 909828284765208632) (lf 1007727) (lf 1007727)) (lf 13423370330)) (node (node (lf 16040452267) (lf 136352864632952) (lf 16040452267) (lf 16040452267)) (node (lf 2105561) (lf 801734195516096532) (lf 2105561) (lf 2105561)) (node (lf 3457327) (lf 9003074072938827055186) (lf 3457327) (lf 3457327)) (lf 1080943082922934288))) (node (node (node (lf 2483200005) (lf 109963242799144) (lf 2483200005) (lf 2483200005)) (node (lf 1515577) (lf 105014769451050) (lf 1515577) (lf 1515577)) (node (lf 110016824881924623630630988) (lf 7453313358275015016484) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391869)) (node (node (lf 3422724115) (lf 109963645501484) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 115461539561554) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712130791) (lf 9002812842170206535722) (lf 16712130791) (lf 16712130791)) (lf 10939482156)) (node (node (lf 30239321546759) (lf 1116991671956865076) (lf 30239321546759) (lf 30239321546759)) (node (lf 117661905731730) (lf 828737105206640648) (lf 117661905731730) (lf 117661905731730)) (node (lf 8658067577) (lf 9002983986652628320312) (lf 8658067577) (lf 8658067577)) (lf 113262784905294)) (node (node (lf 1466419) (lf 105012487421960) (lf 1466419) (lf 1466419)) (node (lf 1990891) (lf 891813885987192852) (lf 1990891) (lf 1990891)) (lf 3375425) (lf 102258474057752))) (node (node (node (lf 11208417415) (lf 927843783054671912) (lf 11208417415) (lf 11208417415)) (node (lf 35737953443865) (lf 909832140035276850) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175194287) (lf 1062939679261229092) (lf 16175194287) (lf 16175194287)) (lf 107212048007184)) (node (node (lf 963870385950048390) (lf 136352864600108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 113812943986823) (lf 738665108095533064) (lf 113812943986823) (lf 113812943986823)) (node (lf 113643749955257345633878072) (lf 1062942977796112426) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 95668451377198)) (node (node (lf 57728185999399) (lf 900825491073138746) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 7969885227341442498568) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 1062964968028782652) (lf 3318163) (lf 3318163)) (lf 79170877194256)) (node (node (lf 8929043885775664726162) (lf 1098953083654496264) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852564517) (lf 115454224400404) (lf 7852564517) (lf 7852564517)) (lf 3162443) (lf 864791188308672536))) (node (node (node (lf 109960827576452) (lf 117653516156968) (lf 109960827576452) (lf 109960827576452)) (node (lf 94905178124558541550600218) (lf 6375899196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852679219) (lf 765703203097755686) (lf 7852679219) (lf 7852679219)) (lf 136352529055768)) (node (node (lf 516123) (lf 136347764326444) (lf 516123) (lf 516123)) (node (lf 99740291233317385855918146) (lf 738665110243147784) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389615675) (lf 1098976173398392882) (lf 8389615675) (lf 8389615675)) (lf 109964250579008)) (node (node (lf 1053944579064422562) (lf 13422510156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5973401625) (lf 90163980304404) (lf 5973401625) (lf 5973401625)) (node (lf 3178789) (lf 1098993765584617540) (lf 3178789) (lf 3178789)) (lf 79173159059472)) (node (node (lf 31339638464533) (lf 12818645012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108016365720617126) (lf 118754235842580) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440987) (lf 13422788632)))) (node (node (node (node (lf 1335431) (lf 117653515894824) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407855638) (lf 1098968476817285156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846250187) (lf 7453250307880231714852) (lf 16846250187) (lf 16846250187)) (lf 3178869)) (node (node (lf 11745239183) (lf 109962840096812) (lf 11745239183) (lf 11745239183)) (node (lf 516155) (lf 134148203995204) (lf 516155) (lf 516155)) (node (lf 112434676557187077582389300) (lf 91266444984358) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 100066497314860)) (node (node (lf 29140078370853) (lf 98962086920244) (lf 29140078370853) (lf 29140078370853)) (node (lf 130855776862350) (lf 765686710423339016) (lf 130855776862350) (lf 130855776862350)) (node (lf 115457138689183988937637950) (lf 1062950674377506872) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 113260637044812)) (node (node (lf 131403384971407) (lf 136347495645260) (lf 131403384971407) (lf 131403384971407)) (node (lf 942183) (lf 93465468026900) (lf 942183) (lf 942183)) (lf 3309875) (lf 98959536488472))) (node (node (node (lf 11074084997) (lf 98962086723624) (lf 11074084997) (lf 11074084997)) (node (lf 35737953558569) (lf 909832139498405930) (lf 35737953558569) (lf 35737953558569)) (node (lf 131957302051044) (lf 9002839860469435924516) (lf 131957302051044) (lf 131957302051044)) (lf 3506557)) (node (node (lf 14161207443) (lf 109964048203820) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 1098993770618060882) (lf 581699) (lf 581699)) (node (lf 16577781943) (lf 7969822195638356869162) (lf 16577781943) (lf 16577781943)) (lf 136352529055788)) (node (node (lf 88859811084653856798556166) (lf 900825490804703286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852466259) (lf 891787497708158984) (lf 7852466259) (lf 7852466259)) (node (lf 8658034753) (lf 111055641018428) (lf 8658034753) (lf 8658034753)) (lf 131954482479194)) (node (node (lf 32439284424723) (lf 860288693024784392) (lf 32439284424723) (lf 32439284424723)) (node (lf 1990819) (lf 101162049536020) (lf 1990819) (lf 1990819)) (lf 3522881) (lf 113254932512792))) (node (node (node (lf 1122313) (lf 109964048203816) (lf 1122313) (lf 1122313)) (node (lf 106115288719541) (lf 97863514972210) (lf 106115288719541) (lf 106115288719541)) (node (lf 16040714415) (lf 945846088681275428) (lf 16040714415) (lf 16040714415)) (lf 89619862355984)) (node (node (lf 48929945329673) (lf 136347495530540) (lf 48929945329673) (lf 48929945329673)) (node (lf 7896134315035445444742) (lf 828737101985120264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141303956283609) (lf 909820590197129258) (lf 141303956283609) (lf 141303956283609)) (lf 837769597188259894)) (node (node (lf 57727112224777) (lf 963872580879171642) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215052822) (lf 7969939270536971042824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 129749620686908) (lf 3211529) (lf 3211529)) (lf 810727101253877776)) (node (node (lf 31339638579237) (lf 105014769303572) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443547813) (lf 134148203773972) (lf 16443547813) (lf 16443547813)) (lf 3178833) (lf 1116992771199516696))) (node (node (node (lf 5033517067) (lf 8322121768) (lf 5033517067) (lf 5033517067)) (node (lf 137451705688242) (lf 12818645052) (lf 137451705688242) (lf 137451705688242)) (node (lf 16577896691) (lf 9002812839971183280166) (lf 16577896691) (lf 16577896691)) (lf 98966985670696)) (node (node (lf 1237135) (lf 109962840342574) (lf 1237135) (lf 1237135)) (node (lf 128656686538946) (lf 8707601867903835865096) (lf 128656686538946) (lf 128656686538946)) (node (lf 138004951548090) (lf 1062947375842623538) (lf 138004951548090) (lf 138004951548090)) (lf 963877535526600768)) (node (node (lf 33538124898341) (lf 113263120171086) (lf 33538124898341) (lf 33538124898341)) (node (lf 16711885015) (lf 1062939679260966932) (lf 16711885015) (lf 16711885015)) (node (lf 3309861) (lf 129749620686916) (lf 3309861) (lf 3309861)) (lf 7600869285471334072336)) (node (node (lf 64325524299813) (lf 134153237331988) (lf 64325524299813) (lf 64325524299813)) (node (lf 13282196226605860044900) (lf 134148204068884) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162467) (lf 131948912148504))))))
set_option maxRecDepth 524288 in
private def p20040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6420c6c2a303190bee16082fa825304340944125821a04920b5c11102d504ae086812a8397044c0e541c982260722159c29d05650ac614e82b0855f0a7415742cb857a0b2a168c2bf05a10b0e161833287170e441c545bf8b8216fa2d5c5c10b5503f62fe80fc8bbb17f42ee45b58bfa17e22b7c5fd0add003e2da800e8b0316d42c045638b6a158a2d0c5b50b4115562fd85548c37187430d45978c3a165a2f7c62b0bdd185631c86368beb18e42fa45e98c7217a22d7c6390b5d180632286008be719142f945eb8c8a17aa2d1c6450b4503ae30a80ea8c0f185431045b38c2a16ca2f1c6230bc5176e31185da8bc318cc2f045758c6215d22a6c6310a99147e325851e8c0b192428f46038c8e147a300c6430a3d0e8e30183a28bff18041d145758bfe0e8a2b8c6070745156630283a281fb15d407e40eb8ae203aa007c559001d15562aa800e8a9b15340074277853e09da1c7c391071d0e361c8838c86bb0e4c1ae435b87260d6a1afc39306bd0c561ca831485f30b0417c42f785820bda64ec1191939373e1fa8dce825b04540964de78822379a6e6c2c71b9937161638dc483430aac0d04175823205d20bcc11902f105de08c817686030b1c18042ff858e0bfa117c2a9045d08ce1548232846b0aa411a433585920cd213ec2a704f909ee153827a8297045c0a54147822e051a0a6c117029905ee08c817a83a7046c0e941d78236075a19bc2c9066d051608b814485c70b141714231855208c20ecc11b03b1075608d81d482fb04640be42e5858a0b92170c2c505c10b7616282dc85bf0b1416f4303858e0c0a182c2c706090cee164833a85770a9415d40a5858a02926f4c3dd1b8536fe08c8de887830f046fa4daf823636fa6b8c2a91b5d15b6315856c8ae715cc07e45f18bfa17c22d2c62b0b4932b614888ac908f211c6564c9d832a021c0bc40a580b60fd417240a3814a028c0164bef80320eac0974bd9876600840a44b8f971e0cfc1a6834917ad2e3e5c7834706862f625c7cbef069e35c23eccb8f0fb21e9412088488fb3095c3ec4b8f8fc224fc122885e86730b2419c4b8d971a32741a78b8e971b0d341a48b8a908f211c5c6834f1935211e1a3834317151f5e1a783471ae513e607484f906620e32314c62b0c511e863eb88470f46090c3d0484784b6092442347d784ba091c12c87d690a32f7c6be83411aed0ce624783388fbf21443ef4cad972a32b41a28ca29bf32f4c6ac83451a910ce606083389bef1a5433b80630cb937d61d98021029509fe153827e928700fc027806c8b2316d42c848519286095c12088509287219412289428fbf1f7c3d6823f0fd137ce00c802100d937c600e806c87e70fcc1f7853491d723ac19888f09bdf0b2419c47d98fb208fc3f04ded87ba04ba6f5c3e5008e101403585618c1a156e2fd856087d30fa423c821d074605042ad860685030a9c1404de98846022c0bd4131822a0f7c1048130920f0f2c20247cd8a8e0e6211cc2390f9a37a4482825b120d37a6120824912211f3611c87d50f9a090c3e74de7822201fc0b84de5822a37922e5c5fb0b95159e2fd85669bcb01040984de3874e0ea427f40fb87ea03ea6f0c0a10639377e152854b0575185e31b86390c2d377629d82b29bb70b2c21784029bb30af418683d10595375e2a583989bab01fc0b745998c6216626e9cdd307ae0f4c6c14dd398ae0f3c62c421f8542087a033c0350596019c2afc55f0b89374601a82ca9b9f088c07d4dcd810a0c026e5c449020937262db85938c8a164a0a4c117029103ee08b80fa9b8f113409a81909b4f02a46d34dc5810a0c126e1c041025d370615384fd08a214d26dfc48f0182075a6dec3cd025136ee0348d378af2157e319855e845b08b469944f1816601b2116cd1b045a34dc1a78bbc825b010409644ed89e2148c2764db98bd619142b44db782be049a6dac3a30c2218c42ff4db3807a02cc0484db1821a07fc0bf812a99db171c309c6230c2529b60c380ad08c606ba2abc3ad074e05e2116c3db1a6a155c1ef8c391a3600ec08683c5075a0e945368db10256049c0a9815f190a2cd4027814b029206645de81eb19da08b40824db187be30e41ed8d35030a343a2abc57f0aae172c1ef8c391a3600ec15e83c5061a0b2a6d7c4c101aa08c22ebc5d70c6215da6d6c4c101aa0db203bc56f0bfa18b203ac077002201d26d5c2c70846022c1814da997a6082c5d9460b8106064c0bc45838c16160a6d3c45f0639311622f8320983f307c0c18c448b130164016455b8ab616222eac5fb0ba9368e0c981ae8b9f18c42eb454f8a9e173a305c6310c11162e318858a800f103c2068cce8003001c000859d87ca0b422a8c5510c15154e2a9859c8ba315442e84cef87ba35fa2d6c115025904be08a812e8b3718c42c1458d8b36188c2c644af822a04c2224c0cf01a600b2222c449074e1112254c0d1019a00b207dc05b029503d607d80f509ee09dc28585ad0c8a18d215ac29d056908f625783a9095108e611c8cef04aa08f43eb4cef8472250c11d87e88473093c11c824d0fbd049e086812683c733bc6d181e3189a077c67b4cef99de07d40ee81f1185d3696293852104fd078e0f181f91851368e6d18cef99de07a40ff8c2699df30fc0f28cee9b4730c467581ed1a29368668884691a25367e02980570209) (ReplayFast.packedGroup 6 0x109470589c8884b0aa41558145028e006c1d78304837b389415482ab028a051c705804300360ebc4e389c906060c3c2ce41bb80760af449d811305e20c2c2068425037a06ec51385589277389415482ab07c60f940a6804f138d109629682a70a660aa41558a3d075e10940a6801b02e906f61858a2c83770a9c15481bd037624ea51ec2a7055606040bb8e0b137526e60e2826b9c1626e20e2c1131c4a0a9c15482ab04d6057c0a28147141a284450d804300360ebc1d883e3057a00d40be8a05081e070c5098303061e16742e885ff08fa38fc50a41c3881e0af408982a705520c2c03f82cb0b8615d42a681c5038624ea135ce2504d62a1c5088aa5007628f4550830b059617342c085c103ca29e251ec03b1c4a38cc51e81811c6e049a135c05f1c4a14cc293826b141a286c23982ed08d20c344bc4e3f85520aac042833b060a007471ec3af029938ee01a8e378afe172c6ec426b87ca011c019826b1c6e15dc2bf85790a9e156c2a88e398b3a01a419384029c6f170471ac1e514e909ae71a826b0bf938d601983e5008e0aac15285cd0b8a158c2a881b380d206cc201426b861a00cc023826b0a9e167471a857f0ab60c940344e358b820794540426b80660f9402382a9054a15742bb860900d6170420281db04aa13141358a709c670a9c1558423011605f2718c3a5028d38be01981ed0b8138b6184843a9bff37fc2014e2b88220bea714c3cd1c021702713c395013203f2712c2a905560fd402d814c9c47105c6e249dd85560a940d548f991f22772518c3d9145b00ec0958a2b8afe289e2e582ca859f0f9416748f991f228c41a78a2691f323e4516834b144d23e647c82a9054a138c13748f99c2a23e451383451456387c1064e21861a10f270fc2a705521636060848f03b10016001800502e216340e54e1d87be04ba70dc0b30355386615382ab1c2d3856299852705560a940d68de908e537f615382ab1bf9384e24281d49c230aa41528a2589c609aa511c483095928861f2804705a5280e1f2890691f3280c5118e1111f1280e70a8a0305520a9470988f985520aac51288f9054e240c45181651442385e04181749c2b381c5138a31069e2772134ce1704d1289615482a504ce28920d9c0ad0365289670a82a5144a386411f82450f9d38663cf82411069385e29382a90a620a9413384e89c27077c7094e159c22288c15482a513ba0784709c2671449384615382a903aa074c1d48485002a27742578a310406280a705c2a90556013c0a24cad86f232b2701c28f0c15376e6ed8126891312342444d3780d634dc0944589820a24a42c44df5813602740164dd5897e08d26d8c4b501960882656c0c909620d7249bc1b70922084a499c249018e12cc110493181aa0dc2496c4b109a124a605f8104924710cc21788f6922f10cc407491182120a3c29d824d0565242629d84f51be923f6153810485af029c22a82d6915b05e422c8e0a90a3117c054831e8bef032c2fb484381061f5219fc33f05951f5620c81788f0f0f6c2534141808a0502285c4f50a1516ae10f851f8b56147a07ac16501e917de25a821e8acb01141f38642871b15442ff435b8aaa163a19fc405031f15442e240ed8aca1e1c076818f195a24da0c7c9370aca1e1c49180ed0352244429d88ad086a24c427a8db081db15943c3892312660c8c49480a1126e03b445682910516244448482a50346377c082826d044a09fc13d852b09fa3784045817881db248c4998937126213d42178539047a15943c383231252028448b850b0c7e19042da85bf088a358c0c78dd71ab6244419f82b501da0e320c7c937126213d4285863b0bde0dcc1be87d5125a0cc4064818f06b60bc4166831a8acb248c1948933122e1f3449b837306fa1f544968107019217dc4568291122206946ef88fd046e210c04a8851015f15940574d599baa0ada2fbc923122e0ca449987cd06fa24b44988331126e08f4192892908aa151c45684350bee242470183351ab22f2c1a78d40995b06a465689109c070a9c7014e0f9aba2f341a78d429c1b012c0364e0b88460c726d8cdb11be938261d383b70955381e1ef8de48aaf16b46f280130aad0b5e16b831e9c0b0df419a41b388c606ca6e5c08f1b95380e27d827f0913122429a4e01880a37fe2a885789bfb10640bb4dfb8a7637d615a850b1bbb18542dc427782ca09da2b2c0e50ada15926edc5810b99375632580e48c6b12a411945f789ee0dcc1be87d5125a032419884f90bee17cc2f7863506ba14442854dd187ba37926dec3f505c536c608487d4831f24c427a83310a160e2c2da863e81eb13dc28580f50c6a164c0c7485180c61f523efc45708e5192e2b785bc8c93113c0c8464789ea0e32322c2f3071516462c88570809b021c045831c8097012c02681048c8715542ac463981fa181231bc455063d18ce00d806c8c631154239436f85aa0dba315c03f0b59188e1e38dda87d3043c1f44067857a019a310cb8f10a113e61c884f88c3b1e843ef460b853a37722fec2bd1ba117ee2088dd48b3b0afc2ce45f987ae36c22e0c10d1b790cce08c860a838f044c0e342b7853a0ada0c7c2a3031d05b6088816c82e304440b84173822205ca0b7c11102dd0bf616082fc859f0afc16742d3857e0b4a110c2a1044105060878140827f043c09f41918546)) (q (ReplayFast.packedGroup 6 0x2aec5618a490906138c4e781b093a3274471981b115662aac53483a7076e138c25549d19496290451a8a43147e120c6e284e3139f0e9c25549cb89c608f2482ce1913bd240e0f2814d054e0aa4155858e91f716fc317442580ca281c5068905084a276450581e7029a0a9c15482ab1c3228142c7c27511f6240c09a8832884b27645058a09140e084c50884e3084a38645028183139e286a212c425139e286c1e8803904ea272c25283a71b8a284c1858de7144e163a2d0c1cb0b4215c24e7c3db094a272e2418345142927262cc85b0938f14fc49ec4d10c5e16fc15b4939913a04d440a4905940e053410c82a705520a945058e19140a09d449c893d052222ba451c903120a0a0c4514425940a06c40d9c3a7076e1292032c0650366387c50a8a0d068a27620d9c1b31c3e1094547834713cd10961a7834313e506ce4e380651c3e10940d989fe938f0a9c154848504120752212c1b7141a10941048a9c80cb04740be806513b926fe00a8023012126f6207843a824b006c0484065824a27dc4e389bd024a053401d80ad029e07dc094857f0ab601944df49c7937a04944e48a6f1c3e271c55b8347159d272670f89f313c6271c1a189fe938f0a9c1548485040e07524e1c14d02a226fe05989d0937b387c54789e713ba0d1c05681b7137a00dc0a68425153a081c533814f025215fc2ad80650166270a032c04501ba01924dec1db040610924ddc3a9076e111a0d8c2a7055605da092c125007605340a98e1f054e0aa40d889f3068627fc24281d503b6081c2e089e30af215440a683e705520a943d08906836304944dd834f007605340a985c11c3e0a9c1548345157e12140ea820714d606c44e58045038906c62bc8551029a0f9c0d884029377049470f82a70552076c10181d5090a06ce1a28abe824b06dc09281db084a080c4f34125829a054c0d981251c3229920d9c1b313860aac1528e1a8363118c15582a5016606c20d9c5790aa215fc2ad814d07ce054c15582a5008a00cc0d949b987ca011c71c49b780d21584201400584ea001249dc3e5080523e62418dee8b2328ac09441bd83f204a20a6c8f9037a05322acc5d50ab114c620885911bcd06f615482ab1c6206f2135c3af088d06f615482ab028a06ee008812e829b05340bec17d079a0f2c506417d952a0f6450c414d91f205347058e2515462a5408182a905560a940a2814700360ebc0d6863706060bb45568311060e25ca0a6c8f904d606ec0a685270a6206f4262817d09d20f6c49d8a55127600ec09485790aa229cc204493b82ba057c70589be82fb23e40be84c505520aac705814707c626e449d815f13aa138c4e7834b136d24ee01d893a93730aac47c82a9028e0e9470589c302be29520bec4c505520aac705814703860f8c0be89c314a2057c7008e2e82fb00ec0be893b8252077e2bc8551120d06f647c826b0376053450e89c9007605f409485770afe15e42a785cb0aa206f42fe834f1276100c0ef88f91c4a27aa49dc2a905560f8c0a341df808e28f20dec1bb029a09ac0be8e0b0922389415482a5138e26e413781de82fb00ec15e810d054e0aa4155815f028a051c70581c31276006c1d789bd02fa11dc4dd8a2d0aee153c2ba8411037928b615382ab02fa26ec2fc89c0939323e44e488f914f228b40944a798af2154447c8e25150e0f9420282a9054a13241378a669393057c4e44a5591f2389454383e514aa15e42a8840314e7118c2224a5585520aac09480331386111c0278e3c943b23e413581bb029a295450e860f0b0204a4092803b1bfa299651c817f14e9295615482a502ba057c705826f137d287647c8e25143a2a1c1f2840311f206ec54e8463148b0f6c25283b7087d28b601989c8943b23e40dd8e25145a28745534a2d87ca28b42014a3d86460b42519c3a5075e110a516c8f90376053413583e5007604a42bf855b0aee153c5168e0b143a2752516c04700d20c9c1684a0380ee0382135ca0d04d6280a50ec3db05520aac51e84a4942f0f6c2524a0385520a9430e826f141109ae1358a03143a138c4ec8a118696285a501c34f13b109ae2628e2514222864504826b006a05846f580dd13b126e601d89b9025109a6023806a83bf275426489be838b00dc06e815b1a6d05360ed814d038a283471a8a50838b076c0a681c5140e077c504826903b60f6c52241df83ba282a0e2c1db145a07140f281df14060f6c5194a4585520aac51e84ac946729947088a7d067a12b42418a7a940709a453941c5829a389453181c514ba280c0af8e0b1379280e519803b1406049a519cdfd146605fc5274a038af2154450184c5047928b60ed814d092207b40fc8a4d04d30aa41528268937315e42a88a0283870a9c15482ab148a05120ddc2a705520aac0dd81c3137228b4522c01d03b228f61d88146945b0aa4155814493a7011c06e806a93730aa41558a51140e29840a289b9075e00ec15382ab0036013c0be89bd1466057c71d8181024d26e615482ab028d053615382a9055607540e983b1003a0532212c2a705522a747098a50838b0a9c1548a551c262a9a0e1ca9514ba387c55b834513ed06ee0dd8a9514322b2c70589d11c4a2a8c023803b05520aac2128aad028e0a9c15583af07c6070c0bb8a44837707144dc81bb1393382c4e141bb8376382c4e941bb8376) (q (ReplayFast.packedGroup 6 0xc8c46649898492280a3f7c929066d186e3f7837b06ee26222b7c3d90add169e30d846c85d70b141754077819201dc49645978b2e169a53ec60114f92ab65d98ceb03d630c2555c6150a090306060833a8acf11dc2b34aa7870a1f32552c0bd02092a8e1f682e4954312140eb4a9d81420c6a54ac3d1061a28723f7c7ef06ea1fd2547c3ed05b92a2e1e88a04950f0204082405580aa0b82540c41d02f117de0dc85f694ff106c17f435581860cc41aa44d7819212c41bd825509ad29f63128a6294f708f46cd41d183a209fa230c3b1076e1182501c0c70966280a53cc24d01d927264e48298846308c411780d1029129c61c1839894df073413f4a6b822e046c1174a69883a190a1aac37b195a0d542f485ec94cf104c2214a65806636ec23c4a638a6e125c2684a6197e60cf45ee451191ae0dec3dd44d78186126c501436b85920b141b540e781860ff429e837b0936039a269c4d70a22134a52ec28509ee296e24b850894b3021c0bc4a57934a126c49245af893a03b22b9c5af0ae5143629b84970a19280e50184d094ab008c00e80aa8433031c10c4a4f86fa1f32526c1cd1ae1292e06a82349493032c1ae4a4386620d72520c37b132528fe6dc80e4940f031c1248077140d087e063821e947b192c33a4a3789620d7a50ac60b1bba142a2b0c0470ac224ea4d8c0a1136101de03b80e4936302144d88a15063528d6072807709a128b606a823280df0074037456f807615ba515c5f50b7115be6ed89d081df06dc2fb40e789ae18b42b780e381ce03bc0714a09860e28223f3c25d0fcd289e218843312f9289602d81489423015c5084a23886210cc43f4a1d808a281250dc3e70a02160e2c18402943312644964a1580b20d9c1714a13861617f2508c2290295282e2d28db094130bfc62e45618ac201a2503c4b309a9281601a80690abf157c2fe49f7810602424f0c5a313c127ce411887b086a22624f7c05105c127ae23b80b70395087610e82ca93cf081413f49e38c02278631284d093bb006c0bc433f87960cfa062c47d018914c61608530838b07dc0e2489d879a22720c4c3c7031127661518e2693ab0a8c6e349d187b2274223cc03308f104f60ac813c8bf704442fd49d3814218da4e8c03b0595273e1e585fc8d4b0f2c01d86a4843f12cc10f42df80b20b7a4e1c05502090c5604c844f0629027604e810493630284082467582120382339c6730cea0f0a498c4850949241e041817a920b081c0eb4903925a17ac312440187be100245dc3df1145229e01889d2914b37fc09448a3807e04ba44ec15f025110de2e38613086d1a960ae81288c87020c0bc462388320cca2d5c0451a6d13c6027803d09e1163e18889808af7010470e418f831e241a2b3c0bb03950126188804887f70fec2ba450187ce01140ac813e88f30f346db443d879a049a07ec3d901f910061058de4809301241f582d084d70e94135438f830e02b40d5435b85d201ca159c03f1bd90a6e02d8dbc852b1504277421d831e100a10dc9291bdd086625985aa83bf14bc23941c787061f320d8c3af0291062e2118304831310342348e2c82db0f9402382d082d7088c0a5413d87ce050209dc3e5080904e611181d6826f130449840fd807604aa062c0bb03ca072c062812a81d70acc47d84d0818b16642bb40b9821e04dc09c864280f71094032807b14ea02e470c8a368173279405c8a8100760f6452781eb043215e42a8857b0c2615fc2e582bd029a06042078e2114fe054c1f386228173279405c8345069e29ec4e78a828173279452781eb05520a94106826f007605342628a7f02a60f9c0ef85c080f71094032807b0172019452881e5029a0a9c15482ab1c32163c51c40b993ce00dc52881e51366083410980eb15320f4c0c282190aee15fc2be858b0b32159c09e85b3046e02dc0a6829b04ea103c07e81cb038e05b423c821b0316062405c80c481d702dc01b814d021e0a9c15482ab1bfa28e40bf827501d61a94457889d151604ec03f835b1bcd04f670c8a3881fb09d414c407b80760f640d881db041a084c10c857f0b9601ec4f083450696296452d848309c612941d383db1b8a29842008a5680f700ec1ec81db043215f42d985770b32162c2c0843d00f605fc482407b920a09d403d816d02d60e84005c00b039501ee13a8de713de0af407589fb081e01ec0b8800b038d01ee13a829904ea01ec14a40eb87b6105c223407b8a76053409e821d031609d46f389b1021e0a9c14d840f0a0205c42b8860500f611f42da838f117502e613a85b3052a042429d82b70b7a16dc07e8601017201ec27a80ea887b00ec1ec81db043215dc2cc858b016e10f40bf8275038e072c1d088a302d903160ed80c49147053409a82a7102910f601d83d903b608642bf85cb1c320d2c1a28a411486120c27184a507b200ec1d383db1b8a292451f840186160b2a10cc14d05560a940948153138606aa0d8c2a9054a06c44f0834f0696298c52d8219144a293210cc9e1069e298c1a28a59090607f41ec803b029a053c09485790aa2053411e84ad098a0f6c52e8a6107ce11a420041b1829a0a9c15482a503ca240c4828345069e0d2c0d88219114506c64ea83d900760a9c15289d103620614206830b025615ec309843d114a0a1445349d59bfa292c52089cf87b6288a0d8cad314e2) (ReplayFast.packedGroup 6 0xf0a195c5e30ba5000e4e2800313ae0d3c4fe400393ae000c1838e231cb50bde23785348007275c00183950722111c222840b082e118c19585df0b9e0bdc72d49c5953628a44e242fd872a0e4403f841105f928a64eb83910726111452781c7141f26b424b89aa93d311546f049c5953637a44eb8a0f11b627145548a0f02be00cc4eb83c9072615dc2bf85790a9e156c2a882cf151227a45498a8515220d844ba829b14520f9c0228403065201a24f4ce4913ad236e05980748bf30e541848a01065617662f085d880f3151c239400393ae000c46d807915360e9c1848e548baf2a14548407994ee0f7450781ff153e27141ca83911b6601e4042808313d22a3451d8037082217e42eb82fc953f0f745078a97074e0f141ca839102be22742bb85790b9e15447308a8d153e0ca4201839d07ce0bf4514807f066628ea54fca9707ba283c44e85770b9e057c1d383c5072a0e446dd8129145200241998a9f05f9236e0018e5d14ee0f745078a97074e0f1446d817f088a28ec231808310860ccc6d98187145227140a98a1a91b70e541c988dd119a2b4446d4e61874e37120dec15d037939760018395153639742ef832b1cbf11a454b4e5d874e173c5008e559b8a2a324f7c2e712f227bc1cb84729c930d344f44ad5802601b2554c89d03fe29da4fcc0850121276e1ca830d1ca90f861b083348007275c1f0800307ba0d3c4ed400393ae27e41d38003061a0be61838aa880070d3c1ca8003065611a44fe4003874e0f141ca83910bbe17842e785c50596000c17c8ad487c3275c08e83e11c920c1c1d38dc51cb70d3c4f84e4994e6392272cc37d1bad2b566e289f0892b12542ba49f993ae0d3c4fc4ad185aa0df41744ab5830e06ba554cdc515612a7e2088a3a950b0d1c4f449ed869e27b24ebc9d7153e0c341838ad51c462ad250fc081010a0c724ebc9d7153d28061ca8391081a0bda167c39507260b3a4ebca0113ae0d2c56449d7940200e472c8e5b072a170c2e685c50a9e16042f0832b15a20e541c9846915aa37a450f8a8513ae0b9c5544a85940222740fe8a849cb70e444bb4e5985960f2c5684e57807e01ca72ac46906552aa61678aa89c930e54724404d88aa01343ea44398a060f3c21c4e53855212ec29a418b8116062a727c05b1c9d394600b802501211f463e880630ef5393e1fa82e09c9b2364454849911ad392e24481d48b5f125c2d744878916121c29a4e4993a239141954e478fd61e2c0318868865f0cbc722c5e30b8d390e240847f0a6913f66e284fd08460a02720c4f50a09192604c86489c7f10644834e3d8a8a099415d44d589620de426a436f85aa0dbc07f831e8ceb0324258853f056e16ec2b685ef0c5219d4656834709a128de0648379146d38ee054845f1b7e369a300c2371bbd0e2622782a3072216ec2de85b70bde2764300838906b938e601283049c6f0da402c82e2951f0b7454783f187e214d271ac49b01da127444d4e33822e06826dfcdbf034136566ca8d809c63242c45488bf051e2362485ce3112160a4448c4e31851a0a4c4b546a98d521aac0164c239846060c6244e2d882a110270dc52b0a4211ca698c54307312b2e1ec8e1a94e3109c565421f8492087a44ec033113928b62a18a7083a313ec0e84a25898228b24a5c3f51449162616285888b43044c2d0493f9c5a252c1238259127d252e4a5823f12d125b66988e331c6225b2719c25904ba1f8a68bc3091a2d322e6458153187d38c612b88008e731ce4198873e97eb054c6ca433d8c422e3c1a5833d17e9192e072864b055d27be1f6831713dd16461ec803b0b2136566ca834517fd2dee1a1834f16f6054c5f84b7996f2054c3eb8d8098c72dec6318b8096f70d0c1a78b7a96f32de45c5815317b538be102823487df0fbc0a34e2d90be21c41218848997b217c438825b0f4932ce206840f19792ace4678ab311a92da640b879d04b62092588ccb316d2055c5884cb382c205546594c13982632cc634815116d1304e6098aff02a62c42609c15f182538ae44b886304b61eaa713c07f1c5537ae42381511bd5389616282ec9c430f546354d318f4e21f412d8860981b316c0ac8c0c982730540ac8c6897772ed45e1834317752c3e10a822304252bbe6098b0f15fa2bbc0ab8af2961f34c40ae814f161d34c66988b36982738840b0815502b6304a710ce21180a056461d4e2182be05446434e1f860e0c345ad4e1b87a20f2c6344e1396fa0d1462f4e11879a0f4c1ec8d7e99530c1c6544e0b87de0522698c1531609346668c834f068a34c268ccd21068e34625b1cc89030231ba573cb6315c62b9c1a18aec96c7382c1a7834516c5382e5aa83471699318e1a28c629b7705446dd4a8b861a2a2a700cc551812056457b4b03963e054c5814dff9bfe2d1457a8153160d37fe6ff8c4902b2301a6ffc15102be324a6f5c84702b231ac3eb8b7c98a331445bc834718b136de0a88db69bcf2cd461c81511909377622c8dc51539376e437886b1b8f0c8c4344dbd9b7a05640af8c029b7b308c0a88c769b7701140944db7808a36da6dcc3cd025136de1e98129806636ec0944d5b98ae335c0bf8d46891f05fc6ad40c1891e030269bc03715c5329e1e98128959f0c446534acb87a2374a561cc13030231da55fcb1503022bca55dccbb030230ca55bc8cf1567)))) (q (q (ReplayFast.packedGroup 6 0x20d23b2c32906461d924b8ca2b07150db61b68c57060e31721b6c30d0612313a067c0cf06d925be7088acb18ae0f1c62a49659c1e25945e2834917a525961a5834d1a91257e4af8bf9069230024afc34b069e366a4a3c17902ea108413f49418aa2090a49ec30d061235aa1b6c4b906d924e649e8939041634cc1a58bbe927b0d241a78bf692732ffc1a58d9892632df40f38c2c924700e416548fb88ee072a457c3cb07ce0872444c3db1261002e13a800b02e121b61bc80c9147e28da403c4551545185e2a1837f073111b630b846c8fe320643b680630f751f9e2608a4a831f063c4e74423883e0c12045c08b084605e23f2c487067507b60f681ff04062e9a3eec7dd03d607f467b47dd97a607945d8478f83b638d2256c3a7076e12b238ac0b5067519c624481d88cdf06640a4445b810a3784292853308b626c41cc41b1832606c419946418706375a317c3731bad17fe0a38145075e27722a2c545057517962a282ce810f021c08241c988ee09d40e444ef897613ba2f1cbc1068a347a2edcd191775174e24b88448ba316bc52b45bf818204da28ec6710cde00b228cc4170609145e084867485b70eec1d68446841f0b6c107451387a20f2c1ea8d9c887f0f2c710439584b21f9a1c8c80d04ae25c21b7c92311e610d44d74341868226741bb880086830dd41bd87fa85fb0ee41d5843e85f3046471942c38556151c22b853480cb0b0c0328a511c3228e413a8a7485870be40a682a705560b0c49c42f985520a9c45782c394ea3854506818502fe2a646fe8a3884870f9c20140f981f22fe46bd83451b2103e6530834b068235d2078c01b15a903ae283851708d902ee2fa85ec80070e5405d839100060e4c2f1400381760e541c88393134e25fc6988a4f0176000c1ca8391133229144e68dcd017702ec2a580eb04860e4407c82c306fa03c207cc0bb0a9603ac1218391072603e42a5836f01e31fc412d896481d7090c1c980bb0a8e0e4407889a90a9625bc17c800301d60f6c56683fd111103c605d8547072203c44c6837d06dd03c605d854b0486000c248851d0722144c17e837306fa134431785bf12ca03c428982b685fb02ec2a5824300060e441b7896501d60f6c4f882f98006124428e80f10a2611a417e40eb8486131407584a50005090e05d824307220e4c2a189aa848702ec1c8854304860dbc4c742438176150c1c8837d131d03ae05d85250a46000c2488391090a120c2a1854b0a320dcc07582f905aa263c28c8003092202ec24285430a960dcc07583910ba208dc6b885d304b6090c3ee45d38fca09244a045d18176150c0018519092212142a5837301d6148c292848305f20b541c885d112c903ae28e839101e2144c1c989ad12de26ac2ed82c301d5146605d854b0a8614642e945db87220e4c1428da512bd174e1c98391135625bc40382c306f6000c2e8c4910a3a03c4289893c8a3302ec2a385430006120c292852305f20b546d680030922147428c83910a26263c4c68991128e1fc4124837b09a22b04313846915550be64c2831e859f098c15d42c387220e4c07cc96f04b6201a05dc39301f202ec1c889ac820718ec3148a6281f30e4405d83931336000c07c84c50ba2129423f8481076e0be422a853502060b3c71182c285f30e441c9899b000626a4522842f05f22a6a2e8c0bb07220e4c1d3899b1b8a275a22cc25f1bbd0c5e32085bf056903e605d80f907320e441c98383135503e62e880bb872202ec1cc837d06fe263a05dc0bb07320dcc1be80a10006124428e839101e203e428987f10f1e116451a806310d90bf615b88fb099d0b6e1d683bf09490b3e4d9830d13690b0e18e89ed13ae115453382ce81770e641c880bb063a0c6c22a82d506fe263c1bf83730722263416187f081770e641be80ba8587116417e40bb800602ec161839906e60e441bf8715131e1fc42e982db062e116417e84731319116611b825b0576259217ec391131e000c248851d0a32144c26886270c2a26444bb89ef0a090b6e18f84591b890b0e22d82db063d02ee05d83b71b8902ee001848507320dcc248851d0a320e442898da7063a0c6c22a82d5017626341bf84690fe2263c16184d10c4e18542828990858708dc1248d71128d02ee0018483090a11d42ff839107262abc52f8ab901760b0c2f285db14020bf45668843148d27c654d8ac5069627f22e9c2c707b6174a4f7c30d1cbd275e00183db139b27b4167cab1060e2a6a001c9d700060b3c4e649ed86120c34546436f8a4a148c1b749cd939a2b024edce39078527361a48a96938b0c6418d852f130b03fc1b842cf930a0e0c16785d0930b0b3c4eb83910726283a2ffcaaf060e2a5a167c9d706fa0dfc1c882ce8bc3028418f45d7890e0cd22e8c39107262612167c991092e263a001c9d7000617844e682cf0ba20c2454680850bf2175c54845f986c20c141db83348baf178454245d1859e27344eb80030bc227142eb44938326252a167c9d700061784544800308d217e44eb85e107920afc1f282cf0a9e174430483ff0bae0f245468dc50182102c5298493022617fa4e6c003139a275c2f08e48939b275c0018a930bc311a421383c9061a276c2fc83490bbe17842a785c5059e0d3c4f889f5068617f44f689c513de27324e2c36107220e4c4cd45e3934e0df44bf45d3882e) (ReplayFast.packedGroup 6 0x19b209bc54109cd00ae1988676804f0bf4190826104c60b1416481370a1a157c38c86db075600642578651058a19944e981a70bca009c08484f90056008400c82c705921a1438986a90d9a1c44064828d023e0abc38b85bd0b6e27642c9864902b2317c1c38c5a8bcb042427c836b0056008401380190e261aa406485e48ccb194408484f906d619942dd856d0cf2039406487128cf3194c03186848ccb194408484f91c061c72330c06315cd1796146864a86430bf41ad832107061c62190c66105fa19941dc8bd9064237cc2f246659be603fc4d685e58bca1a14336866500c6194a332c4f9058a0b1c598868b166519861ad82fd07060064010807317de069c5ec8aef0d09197655f8b3886b70dac1ad4659896a1a02302cbef15dd17961628df305d913e627c855f85fa28b4336450d945a0bf227cc4f904ae0ef617e8a2d0d090ee625d823286bb00d42af4313866203ce1ae80f30c8d0bf61dc8003077a0eac25282fd0cba0dac16282c705921cc43938537092e13d428683310e4a04dc4e286e30e42198415084b304920c4c4f1450d80060bf432e82c5058e0b246c28abd06221c842f289c50e561c9433086050be232b21dcc3bd0756129416482c7077236241b58d8b05fa1c9c386833106fa1c921dcc2fd0cba125c39842fd85fa0ef41d584a50a8e197416382c907320ee428686590cca362232cc2c705920d0c33c450d858e0b246b38d6f092e1d0c19886590e390ee617e83bd075612942f2865d07720c1c184850d092e111c6c14665868a2fb2286c74305e61cda17ec2c90a1a19741de83ab0cca1ce4252874905fa125c6cb830d1aed199628686650d221cca332c50d058e1cfc1b583bd07560bcc34a87390d1a19942528d8a8d2b143416482c70cba0ef41d58d67094a1d2417e830d092e363a348c2c5058e0b244e2468d86fa1c62286c65d077a0eac16384a505fa143424b842f1b1e0c1c6c1450d804e006416282c706461cdc54e80908207040c28646699a8e0c1c6a944f9846e377c32840bb8d0202ec27c465986fa1cf2302c53d058a0b243348605096212cc32c87248d030cc4524465d8cba1cba33bc2c5058e0b245f3831117c1197632e85e50e6a0ef41d582c705921f3433b871b06fa1cec3a084a505e60cc46c48679869e2f9a33bc7410cba1f342f28735058e0b241798d670e360cc41be873a8cbb1cbc3a282c5058e197454e83230e691976397874506521972128c25104ba03b2339c54905750dae1b5867306ee19b2339c375145a19da1b5c36b077a0eac1dc83b30ce60dec39d8a2d0e2519de1bb86768cc300ac0108027003214721b5c37306d614262918398894f13d429d850886b70bac0108019058a0d6a1acc4bb045d0bae33c84a705d60d641e086810cc21a14657815502a224e463246618d0a057c0b08159190a1984608468185d61a145868b6502a6055c57d866116690d6617586850d020d645b2815d17de2bea1acc2c516ae0bac16481370e262d7c1ac84a7166a097c13086510cda1c6c084853f1ab11a0617582c5059204dc38984a717de1a04346825f04c2194433685170e351a3617586810d0a0b141638d271a46379c5ec83210d170c4438846818d0a056c0b08c648cc3082c330467985d62d3c3428d7902be2fbc62944a785d619e4340868b0cf21a343428691094e2f64608815918c91a4636d828f0e391a3633c8c468d172bec340c2eb0db61a1408f86aa8cf30eac00c84ae8cd70f44509412787b2049a334c44d08961b4419087208ccb0b1c1648d690686361a2afc55f00d519861648b8f1afa196e5fd83451b25195e16282c7153919463288708867b0dcc19e40f5851603d2328c6fb0cae196c38182c5058e194232dc7030df60c8c37e46578df61c041de83ab058e0b242f286fd05e61bdc52781c70dfe1c142528331092e3622328ca9d065219422f2c2c5058e26aa253c4a703460c8437e81a70e060c8c37d44a7935e179425341ed83da1f722f2c1a50cae085c1908021076637cc0a585e50d162fbc1d583b90882304c32d8431085e1aba2f2c021042e0ecc0a58bef07560ee422087490d221aec60984350e55129e4d78657094e116419086e5064e069437344a78bca377c1de83ab003212bc332866b04c619e433486610cee129c1498499023e31322f2c65706420ef41d58019095e26d42f284c5094e1a5412a84c5075600642578df30d1a1a84340826d00c6047c579468d8a6e041c16282c9026e1a6403184d70d191a6624c82c5058e2d745ac869905262d2234cc3110d651a5612a810706420b1416382c90e6e1b1437581370e7a37cc34c8063023e21b41888af88bcb26d41d58019095e195c6f985e50d8a1bac34c874b023e018c128826315e517964da86571be61a5403185e51bed1a5635f86950bcb179434046bf8756006425789cd0d42179435f49cd823e0a4c57a49b59be60b1417686da8cb70c9c39b4659826e1b8a32bc3210cb2069432d83230cad1a2e193868a9367125c72049b189720dfc1b549af858a37cc17686f68643117c16282c701520c824d6c2c5058e115419049ab88aa0c624d4c0a91889269e24b837b140526765e88c4b0406358a4cdc99b03fe1f724cdc99b170207a45b9499b83ce080461749999c8a0cb24c8cbbf1a3a0d14696498f8826105429a498584aa)) (q (ReplayFast.packedGroup 6 0x372a1c7c0190c690e1e00c8df486830064254433580321122016c01900590be600c83c285e32efc0a98b7485b702dc23b85a0841f36f45818af083d3042432541c996c630120e3c1e9039106f61e681bc824f00ec09341c189160cd2051c3d9087d005e00c8187002e028a0dfcddd0bc105a60af8a6481cf097407341238a762972090c1110a6100a62948234804b0e1c0b480290246009421a86ee804b048408d8115004a045c16d8c4b19ea32547288db317a202b45a381eb0642351a091c1210052005c08c816502460b6c6654123802e048c0c381ab0052048400b816502d210d405981bf03821a1a090c1690052048c08d8119052209ec09041698052048c08d81190e0e05a4141827b0de505a634b81690756197a0b4c01702460e3a014c02905e2048c00b81871ca206b435686b713d20bcc3584029870e048c35386c10d460a1408d8117002e19ec0b481350d3e1f9c35a8019077e00a41d683bb076a0cec4ed86b70662353a0b4c019077e0eb41dd8117076a276c64840c58a720d02002c47d000a0312091c11b023209ec1de81690d8214e400b81c70cf604d408d81170d4613dc10781230d3a06e463d420f802e19ec09a844d0546045c71e86bd0cc60ff42598933145e147a0b4c1c7077a0eb41dd8e510352110400b8115022e04641c382f908620f040b48135041d0be61c381c7075a0eec72881a90882005c08a811702321a5c379813502ca31c463c81851805083e60a817f18f1071e08d811904f60ef41d683bb1ca206a4220820f0dd21a7c0e384310781083e00b83bd089a0a8c08d81170fce083c33d86c10cc61a8c35a853909ee0e4c17c86bd0962180c31483fd04ba135217cc11b022e0be2107ce5107ee1a5c1d5811b022a083a1fbc3ad077639440d48441077a046c08a84310782083e0918e3d04be083a1e0c017022a045c08c8c951896332c0598165168e054434143bd9ca206a434787470d720e1c378828b07550ece145839d82ca332a1a0c46d0a150be61318358838f1ba414586de8383045408b811918e2054460c41bf802e04641458165162d05a608d81190cf60a2c13d86828247048c34e86d905161b72091c12305120a4c35141238d820a1c37941218d4e1c1c14586ec8173375c0da40178172005c72883bb02420eb40d384430166048c0b481bf0d7210d43a341bf886610bc3604169822a045c60941238d1e0c8c34440178172048c0d1809f05f2149437c8029003e009400b839906e61c2c516837d0e5a25b428e85170e45048e3858655017205a4091872882d302e409083270e3d048e014801f004a005c0d281c7149e1be44b6851d0e5a0d04391810b0ce90486054845f05f102ee25a80ba81730b6c1ff81150172312c34d86cf086a1b5a05cc0b90356045c1ff869b0246060464a80b302422d1a091c0b903560ffc08c811718e202cc58b812182a219f205cc69b0cfa199c1e086c907fe0e1c365864d048a101405c83ff04ca0fdc36340b98cce0ffc00f8115002e02e41ce81a9077a193a05cc3ff003e045c08c8017017231c40a88b17076601b205cc121024619341c386cb07fe0f04364816902ce10dc0a984af038206fc05c44af823633ca21bc66707fe007c08b80170766193c0368063160d101608d8115022e04646188ceb1972101464043c18d3610dc12f86c70cfa047c1ff83b3078110de08d8117045e148c15d440582d2059c0e081bf0246048405c43ff8dae0e1c365828b0d350fde33e811f070e1b2c08d811504c61b240dc8c28878319f4327801f022a005c33383bd80da018c57a43b38cfa0eae08a8117016637fa1cec67d0daa045436983fd18910e1e08d811904f50dae64b8c4d02a22d2209bc13709da12ec133435b84be0aea19ec4b30b4a18a410f893709a10c861ec8dba85fb0d8414d42eb84fe09ec169c4210c850b260c981ac858f136426f8534858b0e7421b419187ce0f340a9840480e712dc1fb4071971e188419e865a805705644234027835209ba010c32906461d4a00cc50d0d560d6c17e83830abe2fbc1ad802b05fa00841d982c90d0a1b6c2a18071003219e40ac815f0cae1c4401384e304c2052c6048c0f0686305a013cbef09f20b141638c35062230da00cc6850032008403983ab004e118c5f784f905fa064457783c117b2066c0c98e531c5a19720c8c019004201cc1ad82fd0592138c573407186b60bf400c802100e613e41648071166e2d845a884e306862daa038c02b0db61a142af84f9058a0b1c33c86570e2201c469483111a4901c65f7835b05fa00841d982c909c609840a58dea80570bf4698802705fa00ac1c1865306521c32015c2c5058e2a7417e89b107061c4c3368711018600ac38b40619bd62b9a013c071004e071c17e402780e201841de802709f20bf416286e10ca6274c0d387110d9a02642278135032216542d28db113621c4a038c50d0e3101860568df31c4a006401080ad00e20ef403080270766052c302836b00320084056807105d60bf42718019004202b403882c915cd018602f8e250642008401383b302960b1438c86850cda1b840d380610d9a04d41698ca502be2fbc60542d3804e1b8438c81a70d9a04d416289d30e220b1c1c38acf07960b4a1c3c2c706223262169c13509f20bf426283e507fe1824324854f0b2a282c16943218cf2) (q (ReplayFast.packedGroup 6 0x69c033894b015a2b0c6db8c2283bf093c059869e8393093c0598129034e019c4a58463015a072408a8dc300820e941e281df07ee0cac19641df944a08cc1c78059010a27a417241c9849e02cc09481a700ce252c0d48463015a0c440e481df0c39072632e8c3d05fe07221cfc3cd0a150c4605981a700ce252c57781a9062225b421a88671136096c3d743118166069c033894b15de093c056865d03920114188432d991234e459c86ad1a3d009e717802686570cac196832f030631bc3568cba865f32043568d0a865b33040c18d1086572c540c18b2c85ff0bfc69c431195162aea17fc3cd0d39093e0d386430252385c2a38dc083bf2894119805900f3201c03c41298a46077a033c1a9034e151c239852b016629a4188806705da1a646a6406781660c442a38473034e29a4228852b13a606a423180ad025204b46e182ed07be0cac17f8067040a093a033c52f076a019a17fc0ad16a60bfc70f832d16b50cae5348533015a1a0c2f08ce902b21a5c63c412981660c442a38473034e11444e98463015a0e7c09486af18ae2824197412994d225bc195812918d10e7e534896f0d220cae0568c250d06158467443118a8e11cc0d380b308a214cc4e98463015a18dc6e183c506560c441cf8183167e34f401a850b0d2e323a1cfcdc3078a29a42998b1b199a00d4285869718e50c4623181a713a6151c2398451016618dc1958dc3078a14cc0568311073e1a5c0c1852505fe32443568d3e873f069c2a384730a661a5c1cf432f865e273a1cfc0ad034e151c2398a690c6e02cc6e1846313a611441958311078a149417f8c750d5a333a188c3e51b860f14176811d14d20c440c1839e8d472cf4350cae1069e2d221cfca690d410c4605682ff073e0c44387432b94d20cac66d81831a950cae534853306561a5e6cf8e0a865702b4195818305fe1aa46a8432b815a31dc66a830d06560bfc66f46378a8e11cc0d38a690d5602b423180b30a8e11cc0d38a690c6e274c228869f05fe14943578c1e8c6f118c0d3854708e602cc53480ad0c6e1a9c611466d9836060c62044d980760f9c0a9821c849f09f4141866c846331a4674812982fe357a033c2ed008e04a40968dc3074a0f141d38067049e1364118424f927e051c68f86a31911019e6bf8d3900ce0c1c17f8d8c825325bc0948c69187a1a5c62b4129808e158469c815b025221c4127885e8d231a4457f46b18d222c82357c3cd0ac11ab601a850a8d571aac0c0818519891aae60e818318850e7e15f8b1d06221034184839e8d4f06041e986a68d530c2419646a7830a1584664469f8d3e2bc40c18af48d4705642ef46a1815a2bd458b8b3d1b860c341d3832d05fe2d0234fc18503022c5a2b0c0330ac11a76019850b82b2142a292c3090a491a6e6068af88d330a0414144d9839a0a0c26c469782c2177a34ac3a5076212922b0c15f0ac11a460bf8b4686232c741888b1a891f123c672468f995232822ecce1f16a50cb6188832d0bb2389a346c4ed0d170d04137432b80920c441954067940a019c344c25d04ae25a2343cc030306301a342cc7902fe3252341c0b316411a060228151151519f609a89448cf7011c0228c8e8cf3108429a46778982035411982050fcd19b66b18d47069e2f420ddc3a50375199e64a8b4702b2357a332c79f0f46093c3d6423581aa13040e68234870f0a0c1c3827e8cc70d846f74283850625ac145895685070a44141895c870f242c0e7808f070e23f232fc3070439196e721848904250f561ea83d914e231b200cc08d003111061ed8e090881195e72187868c43006c31042319b860e94118465587da0b8a329cd9f02891946047855c87030e04176464f876237ba1c0c2ef07022a8a326c3f30295192e11585348c6b01044fb44bf875e18d2243c487043512f621a891685f312fc25e82f88c6f2c7c0c08afc8c6b0edc2614633874e241a270c4db09c214d2310c02301ad139626e84e50a69181632185e5874e370a2f0cb2119ae33a466e85df806a0f2c2b044d989b2344a2d5cd0b060e34322cecc8d17120d3c64b4595931e111a2b9c2ed06ce0bba2afc083128d136626c8d5e8abb052c2acc341020914c6294852109d10e7e19685df0a9e173c1cf85748a4b0c440b6832b86560cb228fc999139d14761ed84468a1b34541018bb2843b0f2c10e450b808a0f9c4db41fb83f6313227cca87012113de183859080030f2c183831100020b2a276c0b1020913ae00e8dee89cf02f406b43c38912075a0f6c1ed07862dda26fc193011513665e88b4702c2353402384d90aba158c2a785cd0c1e16746a38b47139e0f2c191893a89b3058445344d5815218da25bc4af11aa233421788d8895f289c4bc8435132912a629b8a5a8947369c45643a187da0b821cfc3a1073e0bec00482d0894300f4245c0b308fb18cc048446d8af2154449d4449806638a221fc03302a216aa21bc02302f5001613a800484ef15cc13b412580220492204c63f0b6a18ec2f78312880f097c537852105750bde23882f6880b00f470643ff8946128417c43f7835218721f8c4b909d50fb602c89c2805329bc0e6834100510f0e62681ef18510f0629d8435052228521dec94b1b4e393a1ddc55905a10ed6297852509d10936061824d06ee032451e82ae873710241cd840687570fb41f840198032) (ReplayFast.packedGroup 6 0x2104191883a894b129419483230efd12963c28325124d120e43a887b064e1d8a128c2510cca120c12d8a788907261443244539ca61932228c421083a1382227c2a90976263a1ffc44f01150e56211853480cf019c1ff43919c560e541c8444f90a236aa033c067116209143dc4449897e14d21f9c215111208321dac86912f60ff44bc43af894a32f20f4c2f903d10e4e00a8df0871f0ff43cc41eb83d607f40f28bac83d733cc0f58bce8713057c22442f38a6e0bca16bc10905ad0cbe2428904862b04cc1f942f38492269a16bc3750ce90ac60ac8a1a853b369c4a542599a360c1c693424b83fa07fc5e1424184b22da211fc30d060e34aa118c3af003605220f4ca6b071d073e0e7827a80bb0cd41b0805c83bf24a43f241bb851e209a0d4c147037605120d3cd9f029105f6241821282ab0234047802c80f70c245a5406784ae08fc3da402780ce01ec413815500ce06a403d8817034e009c1478285102205f440a415580f6019c409879d104e1f341b98067035201ec40b82410212009c012853b050a0adc40a85bb054e20842f78659103e023c046833509d901ee03381a900f622fc03381df03d206a412c807b02aa009c0d38aa704621eec08482b70b6e164c44f88d9119e0a3c1428649115222dc09a8a4d1165077e2a38155004e019c01281df04ae092c11f829d0f661ed415383b5097611cc22984e883bf1f341bf806700f608c43dd810911a2236446788cd11a614ec19884f505e625c415b407b8352019c3e68a2d06e60df412c807b11921ee446184b1056218b453188ca80f7019c0d48a2d04b21f341be8373034e02cc0f4823103be042415b85bb0b7a16dc2b686290b6a17742c982d7062a0cbc03d867511d90cbe0848675114101ee12c864905da0b3403d8159092e134a18ac1090cea238a16bc8f711ca237c47888eb09ea1912158c5f1195a0cc4462429d8f920a143db415583520554126c26f05520094046808f0d1901ee03d80e50192228447382f3062908c62a389e908aa18c450f851883d314fc29d88f683bf0a743e087b10f8e1efc3e487c3072612c429f844f09ea29f20aaca2d0352019c45f81df02aa274c2938a2d004e069c0338237113e1eec46888cf11b20424064828f0a76234c45482b70712098425a88b282ab05540efc37f0f990556516854102aa077c13582dc83bf388c4f4415583be386c118402780ce009c40c802708a2009c0338a2d1031009e0598027034e118c05681e9004e06a40338463015a22fc0aa87bb04ae09320f4c15512960bb20e4c1c902b707a4624815b168907a60ae816115e907266888c3102be2cb20aac1c903d22d140aa8c9283d305840ab8b06839334446858b2d07960cba013c1e9035209c401380b3046e09346ff820b03910abe1a783471a81034629f82b0804f02cc17681a7016607a44a58dff034e252c0d4826f04e219dc157802701a20b941d28dc2804f06a41388205034e252c1378677004e375409482e5002237b2157c1a904de069c4a5802508aa0b5c15780cd0082287c01642af93d206a413880270252105c1ee844683d308dc0f487cd09c628b40e4824d8352069c03381331296274c46787bb117e0abc44f41e9945a1f340f482610352019c1bf824c83d3017c293823700ce06a451681e888a7263c28e42af821219246e482ae88a31f345278067104a06a440b83730f3a096c228425984b2232412b87c684b3096412e87b888a3205c412879d0a2e207a0f4c8bf116607a43dd43ff902e1e741208812876b114422983ff07690fce0a683f2849b1eec45f88a9049a23422acc3af076e130c6e0452f87561952296c26b08e5149e1b987cc849b0424126407b8f7a230446e88df021221b2033c07b1bd2019a252c6890fc209643fa44258d3605fc6de8b1c870f0234047852682fb07341754101942213b203dc07b013b0aa4012808d011e0d04276407b80ce02cc0d3826b028e0274577807b0352118c056887310be1f641488d0b165a30c468883d9065d027603d80b303520094056826703b602742968101029a10940be83871b76270204ec067004a11c413581a904de099c04e81a7028e01ec23787cd09ca0dfc27980670352109c29784a50a6721cc148885e8a5f084c19c80b300c1136e109833900e1129643987a510be04246fd409d89b6129203dc07b01660bbc1768a2d06fa019c4dd826b08de130c17b809d05ca27a450f8422813b016404e4527855215621c0c3db070107a606381e8894b263c1ff404d809a1f5400d82e48703390c252425390d219f447f425184a20e0412582530fd10e061c080ec8a4b320c61981531a390fde0ab815d18110e860a78cb48703097412c87ce83931a8c0e481590b3907266a28d61069e2f3a033c1c90a8211cc229863103be02cc03383ed07020e82127cc23030a308c0c08cc8846318c454741df8a4e14cc23941c98252069c033894b03520724137827103be04546e18041004e19dc1d280590d160b944038a1e83bf06a40e4827103b609bc10b824f0166069c033894b015a077c60982ff04620cb4022813d0b0e166c2ad857700d222740188b7e865b1a1460a42ff8d622bfa0efc1a9039209bc10b824f034e019c4a5846303be0bfc1e3831102b20cae1f3858302790c463438181030a31c217fc1df0352072413881db049e))))) (q (q (q (ReplayFast.packedGroup 6 0x298a2aecae71b76211a289c05901ad14361b789a50862268225ec027097a009c31b44498c421434224817886c70d8c10d44eb89d60b92273c515099d0b8e1d582e28937126c2e94471972232ac1a28c9e88c316fc6b844118c86157c1db81d487ab0f546e943d78336192a1c0caa507010f0e28983c31b020f3c6bf43c3878e0f246c143818cee11840784355829e327a16cc1eb1262160a002c40f00090a1e143829310b90b560c08cc2854f304c10781831bfd01ee03d8b5284e30c2c34d41738c922b9c01980a30bc104e61488dfa81e30a9c1e1402f805e03c4320801681e3178c017c44508de00bc0d58380815710440b9402f88fa00ba026c0f1102100be176804d04e20694152802f05aa15cc16c8105010202aa017c2ed009a09c42a481a5129611bc1528dd105de0dcc1668463046e109c13585d7024a388c1728a1f012200bc07884710f1e04e41aa82931ac2325c6aa8d4907ce197a1aac78f0f5e226c4478355112904e63ce83d7104e04e440f447181da211441e883f0a6e16bc1f9c4b107e504e629b81388553109418385aa809b013413782a91bd2084c11381cd08e20bdc6f1859480572b9c0158436809b0bb417782a50a92097c4dd846f0aba111c1ee83c5034a09ac07d81db08c60df435982f9009a13fc1f6827b09ce13e401780f10bc3192421b8645108d16ae700817f0d2d157620a85ab131d14fe22b8e0a8a3314dc282445d95c22f3c0af8b76800b05fc0024443804e110a039c45d00e50b5e12d82d6833f10740cf433d822e157202ec24906790046008805c87770afc1dd407786f201da16dc1ef05b500160f2800487af20943e386610ee909e613c8534855714fc118424b886e19240af8ae6833f067c52c40898112146211cc2390bb507ee12581f583f207d40fd8b7683eb07d40f98b8084970aac1258c3f04022dd20fcc1f703e207e45e943b1954a074a010c0210ce90d7e07d85e0814f369c4a580a682730de425880c912060d7a037c139076205aa00ac01500dd028e1eb80a318b20f2462a46b78966031c51a42a7854e074a35ac3750ea90bf617e8d3c872b0e5c1ca46b38672084a053c31b0632029c70540a586c20292358c22502091aae35581ff0d5b2dac0a88cb48d5707fc354c15f02a62c4a353c15315b11a76226844b10591a661bf82708d2f36f458c4691964e31f40a88c2a8d1b2c240a98b508d17123414045d786c2175a1ebc0a307ae0f346c04685818209ea0e1c1c30ca519c65808c6b02b2305a332cb7d040231aa0eac1d503ad189642880fb046105f6060817d067510ee332843a886f36543eb8bf106862f6a13cc42104f210dc338461b861a0c2469f444f830e0ac21f9c4091c8100e601c803515c106ee6ef854707e6178c34281bb089e0f6c27484bb0fb1113e223844f0fb1178e1c182ee8b570d9417c439390fa0e4c3d343f38d0a37a40dd8ddf07e609420ddc6850c36178c2a383991c46377c2d581bb0a650a0e14188bf116e0a1446c45338a6620620ddcddf070637a41f981ba8c371a142f184630c36377c312468990c221a443e87a706fa0b5c43b468580520a366ef81368177204c40a88210176207a0ddc28d102206ec40b42ff8d3e0bfa33cce190cf2241a332cced0595178e6f48aee81130224082428d8bc6219c14688448c4b206c430829110fd186e6888b2d1a16320401a88ae8bc70a4c1488834858b0b2c162821c899b1894266451198c20d145bf44858bc634ba120cb391912056469c423f847e345c68f40679a62019c1778dd70c361444120866480cf0bbc013861b0fe2375c3428485052a019c25c8b350f760ddc46846858c36009c17786848d0f208c413842f10351a163f882410a222cd2341c76f1036018c3de461b9a62186a33ec7ff0ceb1d4419387f8848f091c3ed461b8cea377c09b809f004e06ac012808f011a11140828341066a1874177861b095e34d233bcaa503ad19d66ef87cd036902a622f89a9015236fa332c1431a650d261a48bb5069a34822ffc4690735130e0bf8d0e891f016419a84e68463117c11843938492212a122c245091e06140c08cc6848b0e4c6334231815206820bbc24512a905d60c984c3026e101c0bb823102e9130e0c985fe85f314d41d584c2845f0be41174655806a00e456f434986920d2c5e146378ffe10c440145e18632369c1f741d9954a076214ec29d014917760d2894a8a4f020c286c19715010e4e6108183188d06ae15281aa85d311a443742c3813e2962155c50d186106b651189f2802f005c0d5c2ab026f06b40d54017802e236a078c0f10c91005e2b0801700a3009c2934017802e01442b08027035604dc22b8380826f138c17440f1908e177431b4017802e09c42b08383026d005e05981ab0ac2005c014c1291c360b0a00bc5610bc209bc059839301e2009423781ab007a13c400b81a1005238fa324cc6318a119161f388a48c6f2de442345e180a20e0c17445dd96f62fd22dec1ab0fbe06d20d6c0270359167613a883283db266c0f6458383d63122028c0510ac302cc0da453f8316369a028c051004e00f403645278252386c16181aa870311c41c0447d807a11f228bc28103b113be5fe8cef069e3672242c54309dd050e40c88d707fa2352039c14300e5107e550848503ab02f447e81d48837106c20f84e4896b) (ReplayFast.packedGroup 6 0x1a74416813f004a02b41528ccb02ca215c13d80b101660234047888109da2a940e28225065e070c5a3802d00b2312c4ce867b1b720312201c86b004e371c43742cd9bae0b34191887706fa21a21abc2cd0572009c445839905d30df443742cd880617bc51b82cd06f204fc129824506ae131417444038c76009c201843b0a7a0c8c43f89b310f110ee44c8891092e14dc7204403804e06b2129c02710462074191881a813325e44b988ff128a094c4ba809913aa165c6d843cd8a1e139a002c3d300090d8e1b181048023006c00843bd81660bba029c0530cdd0d7608b8650858b0f1c162401f87a210ea008c01f002105e619483251301021e043817886ab14f429c899685d30d741c241a786c213aa0b7c4451bae04fc03a886908de0a940f181a50a9226fc13587e5034e00aa09fc0270889010e29c804281730d5462a40a78a8e1654239403f807a02cc4fc400197fe2f7c01f8b8108d60f3460083d10172029c57680b3007a2f4c0c2800102a62e546d1816e824f0c342df4001807e2f4c000807113ee1a140608ba3028207b4109859c814f00fc5c083cd18022f7c0af813f00db0c342b7403f80020f3460080b9007e2bb40368b9517fe056417782e880db0f3460085571746103c01f800108d62f7c1e88067046e100c5ff4001879a30045ff8469087e2fb45ef830d06e602e4000806d15da063c5ca83bd014e049a000cbff08da0f346008bdf061a0dcc0008aed031e2e5423c8b810aae111a23cc3cd180204fc236c3cd180210fc5f6840d17be0c3423583d10b7e2ffa235cbdf007600d45c0803f15d910fe5ff83cd18022f7c18683d1087e11b457685fd0b8e184c1b98469031e2e5426f8ba308d626f2236cbdf01720b9c036443f88da10fc1e68c0101722ffc176846911a911b61e68c0117be0c3421f8aed06e62ffc0c78b9509be111e2358ba2887f2f7c05c843e86bb02cc176418f808a00d41e889cf02b20f9c2e188af140a0d740c7859b08ce041c4c4813c887f000403643cd81721112093c58f17c902e61e68c01024e2e8c2078bdf07a202e4576803508c60c342444127879a300405c8aed08c62ffc21f8b81024e124c5f2813f08d910fe5ef80b915da2ffc1e68c0107a2118c2ab8b950562061c3024403825a0c346d481830b7d0f3605c8aed079a2ffc0af8de917010f365ff80b915da118c6f48b81024e0f343118ba3087e100c3078581088e11e221fcbff01722bb46f48b81024e0f945f2843f1295111e0bf8bd28173009c05c443f804e118c05c8aed03262e8c08e8bd302fe2ffc0af846d17ca03ec587881103da088c0fd40b9800201d2036cbff0166111c4bc8469088a3002000cbdf01662ffc01f8b81079a01b4600802f1786057405c82e717ca0004539893a800302e41738be501662ffc304860d0a9e172c000843e817300fc5c08bff016601b4600802f178602e4307858103f61a9205cc03f17022ffc059806d180200bc5e1815d17f6132c1cd8463017101b6036803f027e2e020b7c30d02de2e8a036c03d016600fc5c08bff061a01b42b7804f02a62e5201fc03f016627fc7064489887611ae0c18bd2888f0c1c21fcbed02d300f44fc413f830a2f4a093cb9517be00cc0ac83e7008a10fc09f8187024e15bc457846918022f4c421817f1745049e022815907ce10fc09f8187079a0c34600884317462f4c0bf812702d215e41948940887f01140af83cd0066161c2cd855b0b96182403485fd0652090a0a6c133029a367a21ec1b9164910562538890882735d46c1834717b90fde1fb852483ab12240ea43c5881e36d44de4389804e208a0b7c40f0b7d010e226843101e90026004804302de061c0a4422b8a52148c18a822a83c714744dd841303c6285a163c33302ea12b20f1c3db058e105422341c5840a04b20a0cbb1078a30bc683862118fe078c59581ed008a0f340e283e702a6227421f83890aee15e406f859b0aa20504201821f096611ac4f041e3878a30bc0f1803b1a01078e3108c7f1a0e0f9c1e28c2f02a60f340f18d0908d2100c3078581087a061467b41e3807a0f146178d070c4231fc0a986370bc627e46828d0103c613da31bc0b3078a30bc056862118fe341c1e68b2b03da36ea0f1c3c503c518866838621032632dc1e28c2f0c6e05fc67b4637878a30bc2788b2b0c42064c65b818708f215dc2c585fb1a0a15fc2e580331c4634246ec8d0088db0f340af846d08f118861e281ed09e22cac68383c5185e22742bc85510afe156c2bb854f02be00cc1e6894b1372340a2fac263026d122e1b0829c878b37a42458b2b176200c467b8d091b86341c1e28d010bea02b4234830d1bb2142c2e38c7f0c26155c65b8183137917d6020848b165633dc68485f5030627dc65b45f59a02010404880851a0a0c2c34145ed81663832245c03f0915178e46d80b3005d17861b2852e8ba72eac1858ba883ab1ac40ea45bf88d210ea24fc2a5080b02cc20243f9804e01d207bc4b109ea0cc465685ed0bde17d430180f70c8d05c62078170853f0fe424f4277853e025413b431980ea019a044c319063e03fc04441ef83de27aa2abc19302ea155a2d5c1db098a126432b8b488b0725e43c5832712e508ae1158146835b06b434344fb884205e2208c3b103aa13ec20882808ae7020c45642e585c20df4172455f8a2a)) (q (ReplayFast.packedGroup 6 0xc40b8800f0416370c1d2804115062844090400f9bd2003c003834f1a8d003e09380070132076c0a081a7004635141a68d43081e0f3c23b8031016e044c1a38d41038e34fc30d8167191a003c17e41c7810a17e41808d3d061e011c1f283ba8047050420781a7079e049c23b8007013200c405b8113021e0bb41a3834d1a8635146a08361004634fc14e8c8d02cf0b0403f85648283001c1a78007069a0d1c6a18065198635046e18635074e0ea40e34099800e043c1058099018b059c5a440998132001c093810f041605040628b55061a043c1058007024e02640a080c5164609d40c18ae70d0a22e2062c1db069e140c06241418132050431a8027096d071e16183628133082c6f4810f013105066f4810f0282082c04c41418416043c0a08b49000e059e1a78b3c8283059c2818141024e043c00381db069e01940e380c5963203140cfc275033d071e1028dc30c6a002c1d3827f1b4a0b0c0dbc52b03bd059e0a08007024e043c105816716aa0f4405b81db06962d9c18689230b8616640e584751c09059e093810f041609cc13a800b16450506105810f15cd049e1028de9036e33fc0db820504160504087800702ce019409382ed0082370c09083a9068e03fc1b3821b19f5071604285f8824f08141058141036e33c4281897d0612049c67c4167836e059c1028cfc82cf08140db8cf1040a043c0db8b27040a082c0a08503000e043c1778166836f08141058141034f0d3c0034023866e008c2fc419f939207ba0b8cc9708d2051a0b3c0df0fed05960c1827500fe05c20a3c159115d003e2348113057e011c1f285571986103c1e285710b42059c007413d855e37e2088c797071e1d8a055c0b5069a02ac6bd40b599b2060c6c140ab8306334a034c761064a21aa003cde90416000400382050156099400b8bdd17fa2bac5e88baf1b860e941d38dc500d22faa055c0070416000410281db094237a44fd8bfd15d601046e183a5074e0ea405a812102b228445c94069806a0f2418382cb0b8617342c5859b0222158c10b80ab1726056402288af0a0229b4034412189da13e205acaeb17ba00d45fe83c917a22ebc090813d04e637145f5830705960ed42e182ed05de16642b388fb17e602d4331413d97ba241c5d0827510aa0c1c6e28bea824301045e88baf004e386c31a809104fa2e84042827517d60c1c42a40ab8aae051c5d0818704ea01fc05541118b32166c09e81c71726155c5d0410f893e005a005c6331b85001e093820b00020444281810f079e08140ed8165127a174c0898477000e18d46e18027074e241c1398299104e1b0c47a85b108520fea003c4770a060f3c0ed830d17aa2e74003827500160484308861f053e10e20b2c20b00020444281810f11c1002e2c5859908ee002a093c5e51b890446087820b000212840888bc9179e2f1401c812708163712093c3cf024d0446250820b0002043c20683cf178a2f3c01c830b0b7d043e0878bcf021e082c00089e5022205942028ae082cb155c5c483cf0c0a061c23482b0821f04441058001040a076c0d58557021e2e2c5d486051b8611dc0c38bdb074e0ea44838273080a2b8c28085850aa6072c2b380b506762f5a087c1110aae06ac1058001079e08140878477170a18140c38bad080a2b7428085870562172c21989ce821f04442ab81ab0416000428183cf040a076c0b28b850c0a043c0c38bad080a2b740e282b082cb044410580010a060f3c0ed8113033e05940e28557035600043028dc3030e06541d482b1108e0d8c5c641658416076c0888557046e370c5c883a7075205941f58be3086e0f8449c4165920e09cc00083cf086e37140b2840d17d1067e0cf81ab080a2ba20cfc1110aae06ac1058001079e076c6e18083074e0ea40bd8273080a2b641f38ae702ca10346e28ae482cb0af438a85a0822301041058001040a370c0b283a5074e0ea40cf8183174e11dc0db8ae1178a0af4207811100020f3c4b28343179637145e4807f061619ac2e185cf0aea0bec1f2830f034e2f1a0dbc9e50bd9067e0cf84a115b5067e1058001040a2e5c23b81131736140c5ce8dc3074a05941e781db033e061c0db81c5857a0f3c219842b139e170c2e485750c0e0a7a0dbc9df05622e0c50880530209067e5ce803502ca0af41058001040a2e5c23b8113079e067c0ac83e7035202b40d78463115e090c216838c835301140ac80350a1610cc502419f970604dc12f81a882cb2f3c0c18b9e818b2cf40c18b1881332bac5b6834f16a5012e1c283988037009c5598027095e0094025801b00460552025c02d027e009411b81a3004e0a940628401009604b46e1804109da097c1d3833501360c0c04c868f0bb20564277404b8096395a062c02d027e068c15280b309da304c04dc2290ca500b60138ddb005a370c1d280b305de0bb415283ed05c900b66eb802d004a0ae40d182a501360314132825f011e02c41698083020a0cd422440c5804e12d441c409b83b6026c4e581ec8137009c062809b033e13ec2728535044e09b2062c6b1070100b61298403005a190406283230f4e0b3443e40c584a600b401387ab06ae225a02cc66d030a0b52016c887034620b4151802711061a743d482370a72000c0168293051620ec42b826504be0a0413d8885109a13cc0db8218805b009c44184310346) (q (ReplayFast.packedGroup 6 0x5fc1a28ce082cf0c44196412f86ca064207bc20d095500660588018810f0914006834b0046021a001c00301ed03c60018276814f000c301400f9a62078c007406f89020402007c26b01e2009c092806f001e066450880a480df01bc04580f10942009c0538137005e37a410d40a7825e14a4037846f034a210c13d8de3014d04be078846f025e34c2078c027024a11bc2a080f080df11bc2a08027024a01bc078c53102ce12840dd406f804e26fc092846f0a8237a401784a1036e01bc0788263026e086e1558e31043506de2378541004e0984132802f04d605ac0db84b909ba136a0dbc137036e08c410d85330182018210dcdff10d61d841928868843313a429884bb0a2d084e0ea81ec8417105c22189f8840b0dfc2a183f082ef05dc12e824682ef05dc40041f58fee095c4b541f38a56108c18e41ab86fa0e6205cc52507ee02e204dc1ab013504860d5812083b306ac0ec40a78356029a0f8c1ab0bc1078e0d581e283df06ac2d54089835602220efc1ab05c507760d586b083ab06ac0ea41d1835610420e5c1ab07ad071e0d583b0836f06ac13c41a783560e520cfc1ab0bad06460d582f8831f06ac5524019835600620c0c1ab083505c60d5845082db06ac10d41678356114a0b2c1ab0cb505860d5852e828b06ac1ae41418356193209dc1ab09c104be0d584e4824f06ac329411383560cf2087c1ab09d904360d583ec820b06ac1d5410183560bda06fc1ab1c95036e0d5898e81b306ac3f740b78356390a05ac1ab125102ae0d58534814b06ac082404d83da0132048c1ab090d022e1098007042100d65e28bcf01222f44234830d006a2b84043804f07a2022c5bb89d10b8e184c04b80a4811700d40458ae0814b06c45cd4087806a2b84043808b8c5622ec087800104220d0c0608bca810f2e240488bd116ee2f3c036c30d015500d601a809117a237640368b770b8a15445e7809117a215ec02c8001176613240b085fe80db00d402f809117a20f4408e8bcf08ba01b40c08b9b0116273c2e185cd0b8a153c2b18551014a2f340438bc709262e24055c46909b102965e7808b139e17142a8811d00be11742c881db01222f440368181173600d401c8373014a2e240c98333035e118c162839b098a12647048000814b273c2e285510b8604341e882bd09b20f9c0c7819108561252045c09117a201b40c08b9b179e0f4418584331792137c045844f171101b608e805f08ba02440368bd0813f017c0334097830226f201cc09117a200e41868bc4807300e40598ae116ee00cc056809117a22f3c22e8469073e1abc5c48bc70712060404f4039815602cc5e2803901222f441e88ae1015a01045e782ef05da11a428f850b061e2e2470e80a5012d02ae5e280ad01222f445e7846901662b8401c851f028e0c3c5c48e4f178e177c22e816100b22eca04fc4931735024604884a115c102660dd84448123017c6f4845d178a0244040809910d1025e04b80008123024404cc3071c462f2204bc343179502460d5805f00ce2ecc6f4845d16ee16440f181f4810f288413483790275020609f802e80ff06ac043407d83e207740f98b7280e3001c6e8406b879a141a032c25514310166003812c808b274416583cb187500c61788b868047008c0c2817f1741008e5bf818316e1003e2fa8144801b01646ad400b804e1eaa003c0070046076c093800f001a00c4005800700460d1c1a78cd100ca010402280ff02410116022800700460d3c032804106c60ea409740318a06060c0cf400b800e008c1a3804501320034018834f00ca081431a800b1b86009c0e882eb074a06b404f8159020a0d8c5088c9a808b076c0038023024e003c0068503069e01941a68de9040a082c03880450c6a002c6d282eb13ce027c0db404599a602ac0cf40318062001c0118045069a35e2022c0230082001c032834700fa35ca006c023000e0d3c0064031834e008a006cde904160f0c093802308ee044c0038d7f069a35ec04081ef0b3e154c209800d006202140e283051aca102c1f282bf074500c600380990062049c05b81131bd235b41608555008a011c650848b1ac900361058de90826008c0038127010207bc2cf85d501320d346bd800d00d635941f2816d05b6102c17a8dc51ad901ae6f48205038a0d846b681c100fe09fc0354081801e049c6f4827304ea01ae0058cd6804701ac1058de90046360c00383451b2e0104569807d9b860ea409080ff06c501ae0358023001e02640038127040a082c02086351b860ea40d58091010209ec03e8cd9068a0d8c671407d830609d43b587b700c62052035cde904160f0c0568007013200c403580651b02370c1d284690a160404651406b808201ac1058099021e04540468dc3074a02b405881ab09da1624508884700562a52035c10f004e0bb425b40238416008c6be810f05de008c003809901be01ac0078de904161eec05a84bd0c6901ae0118de90416360a011cde90416257c11b820b000e043c0938099001e0f4415e8031016e044c1a58939158e2b240118d8b0616103433585c30b9a162c2cd856302ca339c2ab8cb107ce01140a381590a020fa42ba854d08ce119404b847b00fa01ac06d80d90c71008e038818b19ce1a1413a82ef061a2562007c00f041637a46b18d49061a003c1058de91ac602646a48d61000e) (ReplayFast.packedGroup 6 0x14dc0a488e90f8a0de4496862d0be21962032c8f50a6e052447487c506f212c445580650c5a17c405f415785ae231a0a4c7c50292396446a414f84921ada0a4c8c7021223d40a4828f050a22ac45e861711e6096c1bd8497138e12cc45a81cd046a0b2413d414991ea14ec08482b50b7616e43148615029223cc2a181ab11a9052612d84a906f6157a0a3c45903690516356867080870dbc02141358c3619a208fc4b1081100be013800f005e0e1208cc6950295042e6f48547004e04b400386730b7902fe1bb821a812f0f4c04b40878a52021a00bc0c9002d027605f809c81d300ec0db402b804e00aa070c281091a09ea065c3cb0b7d02e60468144810f148c0f8406f81c2042c059806f056603a400b82e7026e13540438383042a09440fd883b0ebe0c94344408780de0acc070801709e2021c065834f0171042e1fc80e98ac203862f18dde810f0774043815d03a1032e00a80cb02ba055c5b740cb96fa053c5c8406f91b60e0c522806f142d032600c807480df11fc03740bd83b2022a04ec3690c9e38da043c3a118d5010e28688de804721c443e8087004620c40d2889703460ca43b440239136209404380230ed2009c44b804310b6061c349854b0356043c01680b102720bac27e80bd0a260c6a011c187104a021c2a58a6d112e375c527888d0f5a21f40648107113610d444984f50662008c42d828b01d1008e1b980ad057608dc04e80c301da04944df802f04be001c06b833718c235d42ac807f0046355a04ec10701c215a42b585f30bd20e2c1838352810f21f443287ad0212226c04e8897085e021c412409d913621f443280270ed2042c4128435010f0a44484889280d71f4441b4031811a023c05088fd04f606fc1a0848e80371fac516808700d61e9c00d87ff10020ff401887bc810f1fac4018497145a2002035c80300361ffc3de84310fd614e45168dd71cb220041b987fb0ffa125c1f940319002200c00d87ff08621f8c4b6829100d5006e01887d30036200c04387a70f7a0a4c0d2805f0a92009c0968dff024a382c2968148810f009c23e87a7100600c43e987bd0526047c0968af4806300c400d81a50f961e9c3f58641149e20043fd84b11bbe116411b87db019604d411085a90be20892018c62f00371f8c01887bd1002009c3a8810b0ffa200c1488497003500c63f58031070604a414a801705dd00c61c18030809b08a40ce80a480730d2401e402b88ae115452a401b8a760c5c253401980b2375c00d8385004a006200dc01b0142068c131814704ca046401c8dd70c2e138c01580d9009900ae46d818f1b5e00ac04340398072068c00d80a10ae500e60598038810f20dc06081ec8073068c00d80a1013a051c0438039054e083c0bf8e011c461094183816e8073068c00d80a1013a051c01c80870a560a04429828b10e5021e0d1801b014202740a38027010e111417f852b1bfe068c0568281001a25bc0c8882b073a214a043c1a30036028404e81470073287c18f8de11c4625bc01c85f9010d051e4a583ef063d04660d185730035027e01a8aad03ee0784614404f823a056a022c2ab0326189201ecd1b1a66027c59a83cb008a00f469a8469023230e44e8806d0b8e3214309804f012e06c465f4119813e2cd411688a2807b011404f8b35045a00f44518c38808b046404f8b3502d2096201ec119013e2cd4116803d0416349c0a38cbf0306118c55a811d007601142e1858b098617ea0c1c09f166a34cc26c84f11909051e04f8b35023200f44fb4119813e02cc59a40c183a61a2c0eb409985ae2472024c1db042607ea01fc1fd03fe0002018c7cd0889008633e8021100a0c943ac402d805a0aea00acbb5002a00c45398bc0806300542348bbe802b00fc5cc801500622efa00ac03f173200543118098807f01245ba803f00922dd401d83d901822f04186840f0b7e2efa060cb75002a2b7c060856f02be2efa060c3071c462ee2024c0c115be00545e08bbf0166250c02440c1818237a45e081831765030602080c1061a0c1c5e08bb907ba082a060cbbf0796273c2e38613137a37a45e04049976a2e1c0368b75114618ac1ef82110182176a018cbc100622ed418684690aae2e1c2508adf0caa051a018cbb5061a11a41e38b7500da27445c385c70c26025c5cc84df1772089c0c44015856613c4018801517322ed41598b75048615bc01fc17f176500565da82b316ea046409f841904862ecc2c881db03f607941ed8ba5007a020c31181e9170e2a8400a8bbf16ea00ec1f3824313a208742c8833f0b86118c2a78245177a0b9c5db8049007d091626281db098e11040004243860e00fe01f8bb8844f06145d940ef81de022a089c3770cb103c61fa805b022503a607480f0844b1ff432c87fa843703245214139811e02341a0810e81d710c409c406b8a7203ac314806b099e18f428d85a681d714e430c863b01d507766458d3a83a3055c60b40d384e2380202ac2e100aa034c05241b7806634da07ac84501ea210440884350f9a20fc41b8641036e03b207ac0f506521d7a07ac67f004e21044228811035a14e40d18829089a03d4419808f011a02c408782eb068207420dbc37309ea0df441e849b0962102428c41a9840e077420f4039815a003417f8191007214420c8c3110352093a01cc02300720d146ab40238046)))) (q (q (ReplayFast.packedGroup 6 0xde30b8a2d0a86009c6ed80a108b607cc0b081be806b02cc577401f967a007c57a80351c0e1a8201ac035003e2bd42bd808a806b007c57a812d003e2bd410486a2803f007c01a8b46803f2cf401d8071001204740368dd9160e17342e281930b02154400f8643006e072459685ff194e06f426281db1c122d2200fcb3d007600240368b07061a11a4038801f08160cca038c009023a2c5c59e803b006a2d1c17f8469081e0c3400f4035805600d4596404f80760c34065403782161a7a01ac035006e2d0c1a58b3c806f013c01b81f7001217042bf85cb018a2cf46ec81e3168d017e0078e1a807b00f43f9805f00ea38f4038407580be01944ca87f3007a38f44b38109012501c60388966807b264c3f98075132601343f98a41132a125c01e83851bbe259c08489c7012e12cc142828f1292256c5268914812f125c3f980d10212271c2dc85150c2a12a2049c97907822632026c9950fe6017c02689671c7a290404b404d8fe6017c0038237021214ec15b85bb0b6e16e42c9861501ba264c52082d700ba048c4c3894912b6073406a823504f623f40998163009a024c0c6890081bb1fcc11b81090a760adc2dd85a51a62017c1308949046e138c1bf80ef130d025e3f9805f1c7a006412f89930f22002c4a48537092e041c031814e80bf017c48a89950526019202fc7f3122a030c01a4047815a2a52019c0b31a3e34e46448b3902b202cc0568b39143a322200ec48508d22642004c4a1006600242228d5e8013040c62483d3168a351418685fd0226170c2e685c70392043c6ff858b0a9e160430980fd024e3324207809700120074193805e803b040c6a28dff0392011c6a582d107c60b6406e822302d6358400e832e808f040c6ff81c91b9e0b62004c04700120fd46a5405f80be04a46e782ed0ed904a608182d8824f040c6a2830d022637fc019805f1b4500ce0818c49168a00cc231800f1abe0f4c6a2830d0bfa044c2e3810f1bfe184c00f89bd08160ccc66441039a8a03742bd8d6081bb0d3c01a405f824e04fc6a2805f015a357c18680dd18921a0464981130392043c0818a31025203ec13382ed003104a611182d8822731242b781130b2103766a2830d0036016468880dd0069049e0598b448227093c624803505b207dc68882031ac2076c0d48c9d02e23822087c1c91bfe00ac6af824f0217064c11580ce8207076c5188175049d0406007812880a3003c028409f8a8e377c04f40c18a8e003c318409f804e003c2de4029801e00a2037c445001f0404007806f05d9003e04f802b1bbe009c03781e31376003c4df810b070a0cec10a8461047101be037810304d61f3401582e7018206ea081c02b00de393c08081ba8183016c172406f8f9a01bc01581bb0bba388c060410180de1f3204fc02700560c6203ec09f00fa00540fe81e7184d03d6324803f027a00d2074ca2506720d6206dc10f0682049a03cc37d00f1033e0418527026e13ec15c80aa817b209c03187c8815f163406781d2814703a4095409b80c6206a000c09b014600040ff8ad6814707f41008b00813700d41b5820315e9025635a875a811305dc1c94005861a2c643488af7000a2d3203dce1f00f5020612f80bc80ff01646ef407584ba002a038c257001500be0bc85828057111401781a5108604fc040802f034a01c403f8dd703c60dcc04d809500ea02bc015808900d100ae040802f027e21cc2a3807f08de01c46eb81e301460dcc03a8463084e036c015883704da008c10b81ef0932325c1958d6081b708dc132825f0046212425981028113020409f802f00ea01c42a3807f1bae026c0d281e306e60254057887308de118c1498089033e05ca057cdff1c460aa204ac075046e1fc440c87bb0eda227c6ff80951166097c13188a91c9a1aac3384095812a041c06380ae813700bc040816e80ff151c01781a501be08ac06d809b00fe09ec4dd80f481bf088c0e1402f8f9a020409f807104d6037c007802f1c4626fc092826f01aa03040be82e109820dc207ac4ff0201037e34c802e8183369c09b4031840e272a016cdff030a304a015c00b1bbe098c013864100ea06942a0802d018200c401580df1c8e215421e884a81bf377c07a8112805700ac06f40f5810a03d2089c00f026903d618281810f99030607a883880630a1c4138289102900b62a08027001e26fc175847314d20302005c899022621040a388990f56055c42781131082002c3b3810701860bcc0118031005a218a018c8990f56055c4278113108208ec0058767020e030c1798023055a099c01841578f562264089884102b6218c48885b90c2a055c24e841482b7152c167800b02261eac4208899093a08f43b38107004614dc26b888b06f6055c1748d5c82af22640898841028f0a4c41141138226002c0a341138226008c0058e3d0369044e42788990f5614dc24b837b0966092426886271122185427a81ad0a0900c644c87ab00161d9c083860b0b7218542dd85ef1122129c24882050226222a016c64110dd002e00588631bbe002c431813f113200940d182b9005a20bc03280a1035a15cc01883b310b1002e0ab8899055a0e440058109112221ec1e0882282af28b443741499bbe1872015c1d30056071a032c8d500ca28b44794065829223a43e281570c0223d4477849700ca152c1ad88b511ea) (ReplayFast.packedGroup 6 0x244a013c0151bbd009602a8c12802b19046eb82651396236c00a802b00b2009409a807b06da00fc03540258302371200ac0b50036236c132801f002a244c14988cc801b116400d800d10fe008c43c800b109614dc1bd84f500060a84259805d10ee21a40538ad1089621d2006c089003601041bd800d004a025429e8042801b0dec29b80430196003401884d30c4e18540138e408087041c031814f00ee03540684041803626944aa80410182267c06380630a7202bc0218e40815f006c02081070c7615b431780e4809b005c218800e802f1fdc00ac01501d2180400ac06d0c5e031400a804d12ba0314015801712fa13f403d404d818a03ac036804d002e02ba026c00f04ca0d5402640af923203ac03680c5001e030c07185690b4602bc131887301ce265a057c91904e603144a681b90bee087c4c5899706fe02bc594404d809a041c007826504be21cc4cb894d07fa281a075c0c5002903a60fa8872807b377c036400f801e00f2005c00f0015010e007804280cb003c0324021801e0082065c00f019500be007802e81c3003c0d640dd801e050a059c00f016502c600780b08123003c04840db801e203206cc00f1255034e00788088063003c01840d1801e254a067c00f12690336007880a8183003c4d0409f801e248204bc00f101d025600789a28127003c49740819bae01b203cc00f012501b6007809680d3304c281805f8ce21aa40a2400f8942003a028c1650101011e02381a0801f01440078dd680ab034c49e815f02a62c2c1858b08801f015417680c1001e00a60348868801f027c02c805505da03042a380d114fe040401480cf001e017c1538c13012a233202fc14d0a7d0156036805f0a8e030408280548013007c0af800880db02e4007807905d9013e09d8e08802b236c00a80cd1671005600a8b2f01b22cbc186806d084e2cbc0278b2f002a15ec26f8af305fe036a027c57b166e109c579804f058e1972027c2c7009d036e51881fd003d013e659804e80db2c145978b3701b601b457940db802a15ec06cc34f1675009e218802681ab0c9c4a8894f15a2251205fc15f193d000e29b84b1017e000c2048e410bd61194266408d812e0234060890f064a2432068c00f08e502ae09780aa80ab015416e40038a6e000a017c02f007903366ef800f012d026e00d809b004d031643980630099011e0e58140805f00bc0628323008d02561b6807b02be24f2002c005012901ae002806a805f00140174021800a0082065c00502210316002858280d3001403440b9800a049205ac0051c8d02ce00284828163001425240ad800a1d92050c0050fe1027600289be812f00140da4093800a06ba048c0050eb1023e0028788811b00143bc4075800a1dea039c0050f0101c6002874c80cf00143bb405b800a1dd202bc0050ea5014e002875c809b00143c9404b800a1d3a023c0050f1901060028798807700143b94039800a1dc201bc0050ef900d60028754806700143ad4031800a1e5a013c0050edd0096002879a803300143c14011800a1d5a006c795000b00645168011049a0094008802b0346375c72c8373011e023402c80b10272036c4b780d904da00cc0ed80270062001400682eb0175009e0ed8011005601644b781a3004a023404780db0075001605980110056009c1538c131bfe019423482d9016600440158c13015a11c401a8dbb16a2001451840359c263802006c011005602cc05682ff001a059c1538321008e1442019c0110346190c25f80ce80330044013804d0066006401a8037003625dc08484f501d62ada01bc019006a00cc008823706461fb44bf81090782233a01ac983064625f200cc011003206fc22d80a1011e03c415581368067004400c896112d60c8c2178963037e004400c808f08b6028437a802b014a07cc04e810d066a03e41cb81de803b241c20e8678802300740088027006a00f40588033006e37a46d040378022010400e8ddf022a0234718828311fa00dc19a82df0316128a019c03501620074013803d002201046ef813f1b42023425b8e311a72347c1e58283006e155c1ff823f006500de00e8011022a09ec14088fd01c2073c0988521066a08640254035803a377c1d787d90a86004402084bb1c3a13a200ec011025a00441de837d022a010470e808b067228b46ef81390c3a176a008c011003a00d405886950172023c02b8120806b007401a813f042a377c1288027096e38c46894035816602c400882ed00b60fd405c401d851a150c008803500a6185c0cd8091034604fc5168117004e00f400e81390fb100d60088617145a0a6c2a18027062a28cc0e0828d034601cc01e87d90039004601b813f145a00d400880b112de019c01c8071075a046c1df80f680e304e40084067944a05b419c83b707520efc1174039816602b43248ae7108e07e46dd40378166004401b80ff144a019c1c2835902360e1a01ac011144a00d4059802700e200dc066803911f2019c00581e3003900e65128039070a03a42ed4037944a0ee411983850a11004601b8149002201c609f80350166009c03382ed12de002c038823f038a0072038c13f016602b40198469166e321c50e8d1c802304fc01b80350166019c011838500e202c40128027001602cc00e80b500220552038cddf0f4100de01a8036807702cc056855d0c91)) (q (ReplayFast.packedGroup 5 0xfc332400380da0e0c1be84a100160dcc0068065013a001419b8ae70026026c194803900b6000c01d400d8062377c02c802b07060df4250800b06e6124411e86950366097c6e280bb001a02e40a58024802702f40334003892e000a005c00b00d9004615c81d4801f003c03c400b8016007400c8079002600c40108011032a065c041817b009210840274011801600842508031002601bc00a82a7003201bc070828713962672005c00b1c7a01e40098031032a065c041817b03660042005c079094200c400b801300de0054153800a803b0ae40104017802a38ea009c0590079003e007806d002a00a411880131bad003e036800f009a00dc00b400f801e008c1fe806f002a013469c84a11621004e00e806d1bbe001c2d68de500260e9c018817a803b020c0ca88db007a065c01184c500da0ae40188011003a05ec294802f04be3822017c06d057202dc01184c5002a02ac0548029009a0102011c4a100da009c021804d005e008a021c017009a01b40138023006f010c250803680870324020403780de00540038036808301bc00a8c12806f00641498666805f01bc00a8b110481006e0cc841e802b00f400d806d002a097c1af802f007a01b400a825f01f613c41764015807a01b401b801504d900de01e8079033208a40524035841a01f400c401180220ae4019c04900a2006200dc4df00da01e40cd8199007a0ae404280b90846011a002c005003500862a2812d004100c603f84a1006a009c04e80b909fa01e46d38337006e101c06b88fd0066066401880610017002c05680b2806f009c00c823d01e900d672c80791bae00bc22f88511b4e287c04381a680670bac0ca827a804308f4008c1fb042a0062002c0050022036c0328097086a033427a84970a3218ec31f85ef0b6a00cc069800f15a20082019c4b106ea0c4a002c329000900c62a582bb040e08f2008c02700d90016025806d004e00c400c80530066126401b80910a72006c217850500220c8c02b8ad1006a001408f403780a613d4008403180360244036845900f20c8c02280568033006404f8031011a009c00c80cf0b5e375c1b980ed0162003c56880d90962024c27a833108121464021830d0bce0d42018c2ad00d9006601b801901da009c018808c806f01d400c8a2d01d90066020805500e6023c01b806f085e006426285af06ea29ea00cc08f098a0dcc03885af0006006202ac041006e02c45688074808717ac2f980f28083010419484c5124a00c448e808d1bae0dcc00d85d10006247a020c3270652246c1948ad1122500c61948031145a244a018c327065203b4018801b12362b4404c40318652) (q (ReplayFast.packedGroup 3 0x4c036800d00320994006800b002a01b400c825f0012022c05c8118802b128408e8c13002e0c34518400d801200340af81ea801b0024250801f03fa079456e40098012004c005c06f002a128408e802c801301e400580130012007400c81fd007e006c006401d80160064009800903fa00f4111800c80131284004400d89420474006400b823a00f4015807903b6081c03682ad0572097c009800b0332066c0188032802f005c0a880be802f1284346400d801a057c353400b894204741ea80a30afa16cc6ff800b052e09cc2c6824a802701b400980031bad004e0078818801b2df45c8815115d1002e0348dfe800b) (ReplayFast.packedGroup 2 0x1e84a10006076c036800500b201b400181db03da001c0004005804e08f2000c013001237fc002800100be05641008b6e800f037c0cc819b0021000e00c84a100da09940038003001e002a001c0030101002e00480dd01422bf2004c06f0016002408e80348017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20040 : (runProg 6 (evenMask 217) (s20040,get4 s20040 0) p20040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h70 h76 h78 h84 h86 h88 h94 h98 h104 h106 h110 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u110 (R u78 (R u70 Z706 70) 78) 110)
  have u80 := (R u110 (R u78 (R u70 Z712 70) 78) 110)
  have u74 := (R u110 (R u78 (R u70 Z715 70) 78) 110)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5027 u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R Z6167 u74 74),Z1307,Z1307⟩,⟨Z2669,(R Z7172 u74 74),Z2669,Z2669⟩,Z3767⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5287 u84 84) u109 109),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z6526 u94 94),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u113 Z2943 113),(R Z7332 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u79 Z752 79),(R Z5470 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6763,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3186,(R Z7596 u98 98),Z3186,Z3186⟩,(R Z4536 u109 109)⟩,⟨⟨Z1083,(R Z5765 u36 36),Z1083,Z1083⟩,⟨Z2276,(R Z7052 u74 74),Z2276,Z2276⟩,⟨Z3496,(R (R Z7767 u98 98) u116 116),Z3496,Z3496⟩,Z4820⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5203 u84 84) u86 86) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1366,Z6234,Z1366,Z1366⟩,⟨(R u113 Z2744 113),Z7197,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3847⟩,⟨⟨(R u79 Z335 79),(R Z5321 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6570,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2995,(R Z7360 u98 98),Z2995,Z2995⟩,(R Z4264 u86 86)⟩,⟨⟨Z876,(R Z5556 u102 102),Z876,Z876⟩,⟨(R Z2029 u111 111),Z6791,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3248 127),(R Z7651 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4592 u102 102)⟩,⟨⟨Z1181,(R Z5814 u102 102),Z1181,Z1181⟩,⟨(R u49 Z2518 49),(R Z7080 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3561,(R (R Z4924 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5232 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1400,Z6326,Z1400,Z1400⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z7238 u94 94) u98 98),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3879⟩,⟨⟨(R u65 Z452 65),(R (R Z5364 u86 86) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6679 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3063 127),(R Z7431 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4310 u86 86) u126 126)⟩,⟨⟨Z941,(R Z5603 u109 109),Z941,Z941⟩,⟨(R u42 Z2140 42),(R Z6831 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3295 127),(R (R Z7691 u94 94) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z4704 u109 109)⟩,⟨⟨Z1248,(R Z5986 u94 94),Z1248,Z1248⟩,⟨(R u113 Z2539 113),(R Z7116 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3620,(R (R Z4946 u76 76) u86 86)⟩⟩,⟨⟨⟨Z149,(R (R Z5259 u84 84) u102 102),Z149,Z149⟩,⟨Z1424,Z6442,Z1424,Z1424⟩,⟨Z2855,Z7281,Z2855,Z2855⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨Z588,(R (R (R Z5389 u86 86) u102 102) u126 126),Z588,Z588⟩,⟨Z1814,(R (R Z6737 u74 74) u94 94),Z1814,Z1814⟩,⟨Z3110,Z7477,Z3110,Z3110⟩,(R Z4432 u36 36)⟩,⟨⟨Z990,(R (R Z5708 u36 36) u102 102),Z990,Z990⟩,⟨Z2217,(R Z6871 u116 116),Z2217,Z2217⟩,⟨Z3357,(R (R Z7731 u94 94) u116 116),Z3357,Z3357⟩,(R (R Z4774 u36 36) u84 84)⟩,⟨⟨Z1291,(R Z6118 u74 74),Z1291,Z1291⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7139 u74 74),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3690,(R (R Z5002 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5044 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1323,Z6186,Z1323,Z1323⟩,⟨(R Z2673 u36 36),(R Z7178 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3793⟩,⟨⟨(R u65 Z233 65),(R (R Z5298 u84 84) u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1507,(R Z6535 u98 98),Z1507,Z1507⟩,⟨(R u113 Z2953 113),Z7341,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4222 u84 84)⟩,⟨⟨(R u15 Z764 15),Z5530,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1927 40),(R Z6769 u98 98),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z3200 u46 46),Z7632,(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R Z4552 u126 126)⟩,⟨⟨Z1141,(R Z5777 u36 36),Z1141,Z1141⟩,⟨Z2314,(R (R Z7057 u74 74) u94 94),Z2314,Z2314⟩,⟨Z3506,Z7807,Z3506,Z3506⟩,(R Z4825 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5208 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1375,(R Z6255 u98 98),Z1375,Z1375⟩,⟨Z2756,(R Z7216 u94 94),Z2756,Z2756⟩,Z3860⟩,⟨⟨(R u79 Z346 79),(R (R Z5330 u36 36) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6599,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z3014 u106 106) u126 126),Z7375,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,(R (R Z4274 u36 36) u86 86)⟩,⟨⟨Z888,Z5564,Z888,Z888⟩,⟨(R u40 Z2046 40),Z6813,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3253 127),(R Z7664 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4610 u102 102)⟩,⟨⟨(R u88 Z1228 88),(R Z5854 u109 109),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u113 Z2527 113),(R (R Z7097 u74 74) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3578,(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5237 u36 36) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1404,Z6342,Z1404,Z1404⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R Z7245 u94 94) u116 116),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3885⟩,⟨⟨(R u15 Z519 15),(R Z5371 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6687,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3086,(R (R Z7441 u94 94) u116 116),Z3086,Z3086⟩,Z4318⟩,⟨⟨(R Z966 u84 84),(R Z5614 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2150 42),(R Z6838 u94 94),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3299 127),(R (R Z7696 u94 94) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R Z4728 u126 126)⟩,⟨⟨Z1257,Z5998,Z1257,Z1257⟩,⟨(R u49 Z2543 49),(R (R Z7120 u74 74) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3637,(R (R (R Z4951 u76 76) u86 86) u126 126)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5268 u36 36) u84 84) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1442 u84 84),Z6462,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u40 Z2871 40),(R Z7290 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4068 u76 76)⟩,⟨⟨(R u15 Z634 15),(R Z5405 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z6745 u74 74) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R Z3119 u116 116),(R Z7486 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4466 u126 126)⟩,⟨⟨Z1032,(R Z5715 u36 36),Z1032,Z1032⟩,⟨Z2230,(R Z6881 u116 116),Z2230,Z2230⟩,⟨Z3432,(R Z7743 u98 98),Z3432,Z3432⟩,(R Z4782 u84 84)⟩,⟨⟨Z1295,(R (R Z6131 u74 74) u98 98),Z1295,Z1295⟩,⟨(R u49 Z2609 49),(R (R Z7149 u74 74) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3708,(R Z5010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5194 u84 84) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z6198,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u49 Z2719 49),Z7183,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3810⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),(R (R Z5304 u84 84) u109 109),(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨Z1515,(R Z6547 u98 98),Z1515,Z1515⟩,⟨Z2965,(R Z7345 u94 94),Z2965,Z2965⟩,(R Z4244 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5540,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),Z6777,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3233 63),(R (R Z7640 u94 94) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4560 u36 36)⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5782 u36 36) u109 109) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7065 u74 74) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3525,Z7835,Z3525,Z3525⟩,(R Z4865 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5220 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1390,Z6290,Z1390,Z1390⟩,⟨Z2768,(R Z7227 u94 94),Z2768,Z2768⟩,Z3866⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z5341 u86 86),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1628 u24 24),Z6623,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z3024 63),Z7391,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4282 u86 86)⟩,⟨⟨(R Z915 u86 86),(R Z5579 u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u42 Z2084 42),Z6820,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3259 127),Z7677,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4620 u102 102) u126 126)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z5883 u74 74),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u113 Z2531 113),(R Z7106 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3598,(R (R Z4937 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5245 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,(R Z6410 u98 98),Z1408,Z1408⟩,⟨(R u127 Z2834 127),(R Z7251 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4008⟩,⟨⟨(R u79 Z555 79),(R (R Z5376 u36 36) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u36 36),(R Z6707 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3094,(R Z7447 u98 98),Z3094,Z3094⟩,(R Z4336 u102 102)⟩,⟨⟨Z973,(R Z5619 u102 102),Z973,Z973⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z6845 u98 98) u116 116),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z3320,(R (R Z7709 u94 94) u116 116),Z3320,Z3320⟩,(R (R Z4742 u76 76) u102 102)⟩,⟨⟨Z1268,(R Z6018 u116 116),Z1268,Z1268⟩,⟨(R u49 Z2547 49),(R (R Z7126 u74 74) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3644,(R (R Z4969 u36 36) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5275 u36 36) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6486,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u88 Z2900 88),(R Z7296 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u15 Z730 15),(R (R Z5410 u86 86) u109 109),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,⟨(R Z3123 u116 116),(R (R Z7578 u94 94) u98 98),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4502⟩,⟨⟨Z1048,Z5750,Z1048,Z1048⟩,⟨(R Z2241 u111 111),(R Z7038 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3446,(R Z7754 u98 98),Z3446,Z3446⟩,(R Z4793 u86 86)⟩,⟨⟨Z1299,(R Z6139 u74 74),Z1299,Z1299⟩,⟨(R u113 Z2634 113),(R (R Z7160 u74 74) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3722,(R (R (R Z5016 u36 36) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1343,(R Z6222 u116 116),Z1343,Z1343⟩,⟨(R u113 Z2733 113),(R Z7191 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3828⟩,⟨⟨(R u15 Z320 15),(R (R Z5311 u84 84) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1525 u14 14),(R Z6562 u98 98),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2978,(R Z7354 u98 98),Z2978,Z2978⟩,(R (R Z4252 u84 84) u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5550 u36 36) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6783 u98 98),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3239 63),(R Z7646 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4580 u36 36)⟩,⟨⟨(R u88 Z1161 88),(R (R Z5791 u102 102) u109 109),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R Z7070 u74 74),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨Z3553,(R Z7847 u116 116),Z3553,Z3553⟩,(R Z4874 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5226 u84 84) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1395,(R Z6310 u98 98),Z1395,Z1395⟩,⟨Z2775,Z7233,Z2775,Z2775⟩,Z3875⟩,⟨⟨(R u1 Z423 1),(R (R Z5354 u86 86) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u88 Z1650 88),(R Z6663 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z3050 127),(R Z7423 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4302 u86 86)⟩,⟨⟨Z926,Z5587,Z926,Z926⟩,⟨(R Z2133 u106 106),Z6827,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3266 63),(R Z7685 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4684⟩,⟨⟨Z1236,Z5962,Z1236,Z1236⟩,⟨(R u113 Z2535 113),(R Z7110 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3615,(R (R Z4941 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5255 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,Z6426,Z1412,Z1412⟩,⟨(R u127 Z2846 127),(R Z7256 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4020⟩,⟨⟨Z567,(R (R (R Z5381 u36 36) u86 86) u126 126),Z567,Z567⟩,⟨Z1800,(R Z6732 u74 74),Z1800,Z1800⟩,⟨Z3100,(R Z7452 u98 98),Z3100,Z3100⟩,Z4374⟩,⟨⟨Z980,(R (R Z5663 u36 36) u102 102),Z980,Z980⟩,⟨Z2204,Z6855,Z2204,Z2204⟩,⟨Z3327,(R Z7722 u94 94),Z3327,Z3327⟩,(R Z4748 u76 76)⟩,⟨⟨Z1287,(R Z6102 u74 74),Z1287,Z1287⟩,⟨(R u49 Z2551 49),(R (R Z7132 u74 74) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3663,(R (R Z4981 u36 36) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5280 u84 84) u102 102) u109 109),Z194,Z194⟩,⟨Z1491,(R Z6498 u94 94),Z1491,Z1491⟩,⟨(R u49 Z2927 49),Z7305,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u15 Z737 15),Z5418,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1893,Z6756,Z1893,Z1893⟩,⟨(R u63 Z3140 63),(R Z7589 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4518 u102 102)⟩,⟨⟨(R Z1072 u86 86),(R (R Z5758 u36 36) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2252,(R (R Z7043 u74 74) u98 98),Z2252,Z2252⟩,⟨Z3489,(R (R Z7760 u98 98) u116 116),Z3489,Z3489⟩,Z4815⟩,⟨⟨Z1303,(R (R Z6159 u74 74) u116 116),Z1303,Z1303⟩,⟨Z2652,(R Z7165 u74 74),Z2652,Z2652⟩,Z3739,(R (R Z5021 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5028 u76 76) u102 102) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1308,Z6170,Z1308,Z1308⟩,⟨(R Z2670 u36 36),Z7173,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3771⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5289 u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1502,(R Z6530 u94 94),Z1502,Z1502⟩,⟨(R u113 Z2946 113),(R Z7333 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u79 Z754 79),Z5509,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),Z6764,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3195,Z7604,Z3195,Z3195⟩,Z4544⟩,⟨⟨Z1085,(R (R Z5767 u36 36) u126 126),Z1085,Z1085⟩,⟨(R u112 Z2285 112),(R Z7053 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3498,(R Z7768 u98 98),Z3498,Z3498⟩,(R Z4821 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5205 u84 84) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,Z6242,Z1369,Z1369⟩,⟨(R u113 Z2745 113),(R Z7199 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩,⟨⟨(R u79 Z340 79),(R Z5327 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6590 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z3006,(R Z7361 u98 98),Z3006,Z3006⟩,(R Z4266 u86 86)⟩,⟨⟨Z877,(R Z5557 u102 102),Z877,Z877⟩,⟨(R u40 Z2033 40),Z6792,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3249 127),Z7655,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4598 u102 102)⟩,⟨⟨(R u88 Z1216 88),(R (R Z5815 u102 102) u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u49 Z2524 49),(R Z7081 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572,(R (R Z4926 u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5233 u84 84),Z88,Z88⟩,⟨Z1401,Z6330,Z1401,Z1401⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7239 u94 94),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3880⟩,⟨⟨(R u42 Z475 42),(R Z5367 u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6682,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3068,(R (R Z7434 u94 94) u98 98),Z3068,Z3068⟩,(R (R Z4311 u86 86) u126 126)⟩,⟨⟨Z961,Z5606,Z961,Z961⟩,⟨(R u42 Z2144 42),(R Z6834 u94 94),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7692 u94 94) u98 98),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩,(R (R Z4708 u109 109) u126 126)⟩,⟨⟨Z1251,(R Z5990 u98 98),Z1251,Z1251⟩,⟨(R u113 Z2540 113),(R Z7117 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632,(R (R (R Z4947 u76 76) u86 86) u109 109)⟩⟩,⟨⟨⟨Z158,(R Z5265 u84 84),Z158,Z158⟩,⟨Z1427,Z6446,Z1427,Z1427⟩,⟨Z2859,Z7282,Z2859,Z2859⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z589,(R Z5391 u86 86),Z589,Z589⟩,⟨Z1815,(R (R Z6738 u74 74) u98 98),Z1815,Z1815⟩,⟨Z3113,Z7478,Z3113,Z3113⟩,(R Z4436 u102 102)⟩,⟨⟨Z1023,(R Z5709 u36 36),Z1023,Z1023⟩,⟨Z2219,Z6873,Z2219,Z2219⟩,⟨Z3359,(R Z7732 u94 94),Z3359,Z3359⟩,(R (R Z4775 u84 84) u102 102)⟩,⟨⟨Z1292,(R Z6122 u74 74),Z1292,Z1292⟩,⟨Z2594,(R (R Z7142 u74 74) u116 116),Z2594,Z2594⟩,Z3691,(R (R Z5003 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5048 u76 76) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1329,(R Z6190 u94 94),Z1329,Z1329⟩,⟨Z2700,Z7179,Z2700,Z2700⟩,Z3794⟩,⟨⟨(R u65 Z239 65),(R Z5300 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1509,(R Z6538 u98 98),Z1509,Z1509⟩,⟨(R u113 Z2955 113),Z7342,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4224 u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z5532 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,Z6771,Z1930,Z1930⟩,⟨(R Z3201 u46 46),(R (R Z7633 u94 94) u98 98),(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R (R Z4554 u36 36) u102 102)⟩,⟨⟨Z1142,(R (R Z5778 u36 36) u126 126),Z1142,Z1142⟩,⟨(R Z2316 u46 46),(R (R Z7058 u74 74) u98 98),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3517,Z7811,Z3517,Z3517⟩,(R (R Z4859 u36 36) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5212 u36 36) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1376,Z6270,Z1376,Z1376⟩,⟨Z2757,(R Z7217 u98 98),Z2757,Z2757⟩,Z3861⟩,⟨⟨Z349,(R Z5337 u86 86),Z349,Z349⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6610,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z3015 u106 106),(R Z7385 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R (R Z4276 u36 36) u86 86)⟩,⟨⟨Z889,Z5574,Z889,Z889⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z6817,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3254 127),Z7665,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4612 u102 102)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5855 u109 109),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u113 Z2528 113),(R Z7099 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3579,(R (R Z4934 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5238 u84 84) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1405,Z6346,Z1405,Z1405⟩,⟨(R u63 Z2814 63),(R Z7246 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3886⟩,⟨⟨(R u15 Z531 15),(R (R Z5372 u86 86) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1735 u36 36),(R Z6702 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z3091,(R Z7442 u94 94),Z3091,Z3091⟩,Z4322⟩,⟨⟨(R Z967 u84 84),(R Z5615 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2151 42),(R Z6840 u98 98),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7702 u94 94) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩,(R Z4732 u126 126)⟩,⟨⟨Z1260,Z6006,Z1260,Z1260⟩,⟨(R u49 Z2544 49),(R (R Z7122 u74 74) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3639,(R (R Z4957 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5269 u36 36) u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1443 u76 76),Z6470,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u40 Z2876 40),(R Z7291 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,(R Z4072 u76 76)⟩,⟨⟨(R Z643 u14 14),(R Z5406 u86 86),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6746 u74 74),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z3120,(R Z7567 u94 94),Z3120,Z3120⟩,(R Z4468 u126 126)⟩,⟨⟨Z1044,(R (R Z5716 u36 36) u126 126),Z1044,Z1044⟩,⟨(R Z2236 u111 111),(R Z6882 u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3433,(R (R Z7745 u98 98) u116 116),Z3433,Z3433⟩,(R Z4787 u86 86)⟩,⟨⟨Z1296,(R Z6134 u74 74),Z1296,Z1296⟩,⟨(R u49 Z2610 49),(R Z7150 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3716,(R (R (R Z5012 u36 36) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5195 u84 84) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1339 u74 74) u94 94),Z6202,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u113 Z2727 113),(R Z7185 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3813⟩,⟨⟨Z300,(R (R Z5305 u84 84) u109 109),Z300,Z300⟩,⟨Z1518,(R Z6551 u98 98),Z1518,Z1518⟩,⟨(R u42 Z2968 42),(R (R Z7350 u94 94) u116 116),(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R Z4246 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5542 u36 36) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1980 40),Z6778,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3235 63),(R Z7641 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4568 u36 36)⟩,⟨⟨(R u88 Z1156 88),(R Z5786 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7066 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3536,Z7836,Z3536,Z3536⟩,(R (R Z4867 u36 36) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5223 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1392,Z6298,Z1392,Z1392⟩,⟨Z2769,(R Z7228 u98 98),Z2769,Z2769⟩,Z3868⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z5342 u36 36) u86 86),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1629,Z6626,Z1629,Z1629⟩,⟨(R u63 Z3025 63),(R Z7395 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4284 u86 86)⟩,⟨⟨Z917,Z5584,Z917,Z917⟩,⟨Z2109,Z6821,Z2109,Z2109⟩,⟨(R u127 Z3261 127),(R Z7679 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4640⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5915 u98 98),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u113 Z2532 113),(R (R Z7107 u74 74) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3602,(R (R Z4938 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5248 u36 36) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R Z6411 u98 98),Z1409,Z1409⟩,⟨(R u127 Z2837 127),(R Z7252 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4012 u36 36)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5377 u36 36) u86 86) u109 109),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u36 36),Z6710,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3095,(R Z7448 u98 98),Z3095,Z3095⟩,Z4358⟩,⟨⟨Z974,(R Z5622 u102 102),Z974,Z974⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6846 u98 98),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3324,(R Z7710 u94 94),Z3324,Z3324⟩,(R Z4743 u76 76)⟩,⟨⟨Z1282,Z6022,Z1282,Z1282⟩,⟨(R u49 Z2548 49),(R (R Z7127 u74 74) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3645,(R (R Z4970 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5276 u36 36) u84 84) u126 126),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1447,Z6490,Z1447,Z1447⟩,⟨(R (R Z2906 u104 104) u116 116),Z7298,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z5415 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,Z6752,Z1873,Z1873⟩,⟨Z3124,(R (R Z7585 u94 94) u116 116),Z3124,Z3124⟩,(R Z4510 u126 126)⟩,⟨⟨Z1049,(R (R Z5753 u36 36) u102 102),Z1049,Z1049⟩,⟨Z2242,(R Z7040 u74 74),Z2242,Z2242⟩,⟨Z3462,(R (R Z7756 u98 98) u116 116),Z3462,Z3462⟩,(R (R Z4794 u86 86) u109 109)⟩,⟨⟨Z1300,(R Z6146 u74 74),Z1300,Z1300⟩,⟨(R u113 Z2635 113),(R Z7161 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733,(R (R Z5018 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,Z6226,Z1355,Z1355⟩,⟨(R u113 Z2738 113),(R Z7192 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3829⟩,⟨⟨(R u79 Z328 79),(R (R Z5312 u84 84) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1553,(R Z6563 u98 98),Z1553,Z1553⟩,⟨(R u42 Z2981 42),(R Z7356 u98 98),(R u42 Z2981 42),(R u42 Z2981 42)⟩,(R Z4254 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5551 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6784,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3241 63),(R Z7647 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4584 u36 36)⟩,⟨⟨(R u88 Z1162 88),(R (R Z5802 u102 102) u109 109),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2509 49),(R (R Z7071 u74 74) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3557,Z7848,Z3557,Z3557⟩,(R (R Z4875 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5227 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1397,(R Z6311 u98 98),Z1397,Z1397⟩,⟨Z2776,(R Z7235 u116 116),Z2776,Z2776⟩,Z3876⟩,⟨⟨(R u1 Z426 1),(R (R Z5358 u86 86) u109 109),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6666,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u127 Z3051 127),(R Z7424 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4304 u86 86)⟩,⟨⟨Z934,(R Z5589 u102 102),Z934,Z934⟩,⟨(R (R Z2134 u106 106) u109 109),Z6828,(R (R Z2134 u106 106) u109 109),(R (R Z2134 u106 106) u109 109)⟩,⟨(R u63 Z3268 63),(R Z7686 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4688⟩,⟨⟨Z1239,Z5970,Z1239,Z1239⟩,⟨(R u113 Z2536 113),(R Z7112 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3616,(R (R (R Z4942 u36 36) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5256 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,Z6430,Z1413,Z1413⟩,⟨(R u127 Z2849 127),(R Z7269 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4040⟩,⟨⟨Z576,(R (R Z5382 u86 86) u102 102),Z576,Z576⟩,⟨Z1808,(R Z6733 u74 74),Z1808,Z1808⟩,⟨Z3101,(R Z7458 u116 116),Z3101,Z3101⟩,(R Z4384 u36 36)⟩,⟨⟨Z984,(R Z5669 u36 36),Z984,Z984⟩,⟨Z2211,Z6861,Z2211,Z2211⟩,⟨Z3328,(R Z7725 u94 94),Z3328,Z3328⟩,(R Z4749 u76 76)⟩,⟨⟨Z1288,(R Z6103 u74 74),Z1288,Z1288⟩,⟨(R u113 Z2572 113),(R (R (R Z7134 u74 74) u98 98) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3665,(R (R Z4982 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5282 u84 84) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1494 u77 77) u94 94),(R Z6510 u94 94),(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨(R u49 Z2930 49),(R Z7321 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u15 Z738 15),Z5419,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1894,Z6759,Z1894,Z1894⟩,⟨(R u127 Z3163 127),(R Z7591 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4520 u102 102)⟩,⟨⟨(R Z1074 u86 86),(R (R Z5759 u36 36) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2258 42),(R Z7047 u74 74),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3491,(R Z7761 u98 98),Z3491,Z3491⟩,(R Z4816 u36 36)⟩,⟨⟨Z1304,(R Z6162 u74 74),Z1304,Z1304⟩,⟨Z2654,(R Z7166 u74 74),Z2654,Z2654⟩,Z3756,(R (R Z5023 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5033 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1316,Z6174,Z1316,Z1316⟩,⟨(R Z2671 u36 36),Z7176,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3773⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5290 u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1504,(R Z6531 u94 94),Z1504,Z1504⟩,⟨(R u113 Z2947 113),Z7338,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4216 u36 36) u84 84)⟩,⟨⟨(R (R (R u79 (R Z757 u77 77) 79) u80 80) u111 111),Z5510,(R (R (R u79 (R Z757 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z757 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1922 u102 102) u109 109),Z6767,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R Z3198 u46 46),Z7611,(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4548⟩,⟨⟨Z1094,(R (R Z5774 u36 36) u109 109),Z1094,Z1094⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7055 u74 74),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3503,Z7786,Z3503,Z3503⟩,Z4823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5206 u84 84) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1370,Z6246,Z1370,Z1370⟩,⟨Z2750,Z7200,Z2750,Z2750⟩,Z3858⟩,⟨⟨(R u79 Z343 79),(R Z5328 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6594,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7367 u116 116),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,(R Z4267 u86 86)⟩,⟨⟨Z886,(R (R Z5558 u102 102) u126 126),Z886,Z886⟩,⟨(R u40 Z2034 40),(R Z6807 u94 94),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3250 127),(R Z7657 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4600 u102 102)⟩,⟨⟨(R u88 Z1217 88),(R (R Z5816 u102 102) u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u113 Z2525 113),(R Z7095 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3575,(R (R (R Z4927 u36 36) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5234 u84 84) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1402,(R Z6338 u116 116),Z1402,Z1402⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z7240 u94 94),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3881⟩,⟨⟨(R Z480 u14 14),(R (R Z5368 u86 86) u109 109),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6683,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3071,(R Z7435 u94 94),Z3071,Z3071⟩,(R (R Z4312 u86 86) u126 126)⟩,⟨⟨(R Z964 u84 84),(R (R Z5608 u36 36) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2145 42),(R (R Z6836 u94 94) u116 116),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3297 127),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4724⟩,⟨⟨Z1254,(R Z5991 u98 98),Z1254,Z1254⟩,⟨Z2541,(R (R (R Z7118 u74 74) u94 94) u98 98),Z2541,Z2541⟩,Z3633,(R (R Z4949 u76 76) u86 86)⟩⟩,⟨⟨⟨Z162,(R Z5266 u84 84),Z162,Z162⟩,⟨Z1433,(R Z6450 u94 94),Z1433,Z1433⟩,⟨Z2860,(R Z7284 u116 116),Z2860,Z2860⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z590,(R Z5395 u86 86),Z590,Z590⟩,⟨Z1817,(R Z6740 u74 74),Z1817,Z1817⟩,⟨Z3116,Z7481,Z3116,Z3116⟩,Z4440⟩,⟨⟨Z1025,(R (R Z5712 u36 36) u109 109),Z1025,Z1025⟩,⟨Z2223,(R Z6875 u116 116),Z2223,Z2223⟩,⟨Z3394,(R Z7739 u98 98),Z3394,Z3394⟩,(R Z4776 u84 84)⟩,⟨⟨Z1293,(R (R Z6126 u74 74) u94 94),Z1293,Z1293⟩,⟨(R u49 Z2597 49),(R Z7144 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3701,(R (R Z5007 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5054 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z6194 u98 98),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u49 Z2706 49),Z7180,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3799⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z5301 u84 84),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1511,(R Z6539 u98 98),Z1511,Z1511⟩,⟨(R u113 Z2956 113),(R (R Z7343 u94 94) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4232 u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5533 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1936 40),Z6774,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z3203 u46 46),(R Z7635 u94 94),(R Z3203 u46 46),(R Z3203 u46 46)⟩,(R (R Z4556 u36 36) u102 102)⟩,⟨⟨(R Z1150 u24 24),(R (R Z5780 u36 36) u109 109),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2318 u46 46),(R Z7062 u74 74),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3521,(R Z7815 u116 116),Z3521,Z3521⟩,(R Z4860 u36 36)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5214 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1381,Z6274,Z1381,Z1381⟩,⟨Z2763,(R Z7224 u116 116),Z2763,Z2763⟩,Z3863⟩,⟨⟨Z353,(R Z5338 u86 86),Z353,Z353⟩,⟨Z1606,(R Z6618 u116 116),Z1606,Z1606⟩,⟨(R (R Z3016 u106 106) u126 126),Z7387,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,(R (R Z4278 u86 86) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5575,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6818 u94 94),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u127 Z3256 127),(R Z7675 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4614 u102 102)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5856 u109 109) u126 126),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u113 Z2529 113),(R (R Z7104 u74 74) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3589,(R (R Z4935 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5239 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1406,Z6402,Z1406,Z1406⟩,⟨(R u63 Z2815 63),(R Z7247 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3915⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5373 u36 36) u86 86) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,(R Z6703 u116 116),Z1765,Z1765⟩,⟨Z3092,(R Z7444 u98 98),Z3092,Z3092⟩,(R Z4332 u36 36)⟩,⟨⟨Z969,(R (R Z5616 u36 36) u126 126),Z969,Z969⟩,⟨(R u42 Z2152 42),(R Z6842 u98 98),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3317,(R Z7703 u94 94),Z3317,Z3317⟩,(R Z4737 u76 76)⟩,⟨⟨Z1262,Z6007,Z1262,Z1262⟩,⟨(R u49 Z2545 49),(R (R Z7123 u74 74) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3641,(R Z4966 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5272 u36 36) u84 84) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6474,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2881 u24 24),Z7292,(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R u15 Z726 15),(R (R Z5407 u86 86) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z6747 u74 74),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R Z3121 u116 116),Z7573,(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4470⟩,⟨⟨Z1045,(R Z5723 u102 102),Z1045,Z1045⟩,⟨(R Z2238 u111 111),Z6883,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3434,(R Z7746 u98 98),Z3434,Z3434⟩,(R (R Z4789 u36 36) u86 86)⟩,⟨⟨Z1297,(R Z6135 u74 74),Z1297,Z1297⟩,⟨(R u113 Z2632 113),(R Z7151 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3718,(R (R Z5013 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5196 u84 84) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1340 u74 74) u94 94),Z6210,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u113 Z2731 113),Z7186,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3823⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5306 u84 84) u109 109) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1521 u14 14),(R (R Z6558 u98 98) u116 116),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2969,(R Z7351 u94 94),Z2969,Z2969⟩,(R Z4248 u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5548 u36 36),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2003,Z6781,Z2003,Z2003⟩,⟨(R u63 Z3237 63),(R Z7642 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4570 u36 36) u109 109)⟩,⟨⟨(R u88 Z1158 88),(R (R Z5787 u36 36) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7067 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3539,(R Z7841 u116 116),Z3539,Z3539⟩,(R (R Z4871 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5224 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1393,Z6302,Z1393,Z1393⟩,⟨Z2773,Z7229,Z2773,Z2773⟩,Z3873⟩,⟨⟨Z406,(R Z5349 u86 86),Z406,Z406⟩,⟨(R Z1630 u24 24),Z6627,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z3037 63),(R Z7396 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4290 u86 86)⟩,⟨⟨Z922,(R Z5585 u126 126),Z922,Z922⟩,⟨(R (R Z2130 u106 106) u109 109),Z6824,(R (R Z2130 u106 106) u109 109),(R (R Z2130 u106 106) u109 109)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7680,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,Z4644⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5947,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u113 Z2533 113),(R (R Z7108 u74 74) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3613,(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5249 u84 84) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1410,Z6414,Z1410,Z1410⟩,⟨(R u127 Z2840 127),(R (R Z7254 u98 98) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4014 u102 102)⟩,⟨⟨(R u79 Z557 79),(R (R Z5379 u36 36) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1796,Z6711,Z1796,Z1796⟩,⟨Z3096,(R (R Z7450 u98 98) u116 116),Z3096,Z3096⟩,Z4362⟩,⟨⟨Z978,(R Z5623 u102 102),Z978,Z978⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z6847 u98 98),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3325,(R Z7711 u94 94),Z3325,Z3325⟩,(R Z4745 u76 76)⟩,⟨⟨Z1283,Z6026,Z1283,Z1283⟩,⟨(R u49 Z2549 49),(R (R Z7129 u74 74) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3649,(R Z4977 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5277 u84 84) u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1452,(R (R Z6494 u94 94) u98 98),Z1452,Z1452⟩,⟨Z2912,Z7299,Z2912,Z2912⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z732 15),(R (R Z5416 u86 86) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1887,(R Z6753 u94 94),Z1887,Z1887⟩,⟨(R u63 Z3127 63),(R Z7586 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4514 u36 36)⟩,⟨⟨(R Z1070 u86 86),(R (R Z5755 u36 36) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2245 42),(R Z7041 u74 74),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3465,(R Z7757 u98 98),Z3465,Z3465⟩,(R Z4797 u86 86)⟩,⟨⟨Z1301,(R Z6151 u74 74),Z1301,Z1301⟩,⟨(R u113 Z2636 113),(R Z7162 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3735,(R (R Z5019 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5200 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1356,Z6230,Z1356,Z1356⟩,⟨(R u113 Z2739 113),Z7193,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3830⟩,⟨⟨(R u79 Z331 79),(R Z5315 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6566 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u42 Z2984 42),(R Z7357 u98 98),(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R Z4258 u86 86)⟩,⟨⟨Z864,(R Z5553 u102 102),Z864,Z864⟩,⟨(R (R Z2027 u104 104) u111 111),Z6785,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3242 63),(R (R Z7649 u98 98) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4588 u36 36) u126 126)⟩,⟨⟨Z1167,(R Z5805 u102 102),Z1167,Z1167⟩,⟨(R u49 Z2514 49),(R (R Z7072 u74 74) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3559,(R Z7852 u116 116),Z3559,Z3559⟩,(R (R (R Z4921 u76 76) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5229 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1398,Z6314,Z1398,Z1398⟩,⟨Z2778,Z7236,Z2778,Z2778⟩,Z3877⟩,⟨⟨(R u65 Z446 65),(R Z5360 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6669,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3057 127),Z7426,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4306 u86 86)⟩,⟨⟨Z935,(R Z5597 u126 126),Z935,Z935⟩,⟨(R u42 Z2138 42),(R (R Z6829 u94 94) u98 98),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3269 63),(R (R Z7688 u94 94) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4692 u126 126)⟩,⟨⟨Z1242,Z5978,Z1242,Z1242⟩,⟨(R u113 Z2537 113),(R Z7113 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3618,(R (R (R Z4943 u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z5257 u84 84) u126 126),Z139,Z139⟩,⟨Z1414,(R Z6438 u116 116),Z1414,Z1414⟩,⟨(R u127 Z2850 127),Z7270,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4044⟩,⟨⟨Z579,(R (R Z5384 u86 86) u102 102),Z579,Z579⟩,⟨Z1812,(R Z6735 u74 74),Z1812,Z1812⟩,⟨Z3107,Z7459,Z3107,Z3107⟩,(R Z4418 u126 126)⟩,⟨⟨Z985,(R (R Z5671 u36 36) u126 126),Z985,Z985⟩,⟨Z2212,Z6862,Z2212,Z2212⟩,⟨Z3351,(R Z7726 u94 94),Z3351,Z3351⟩,(R (R Z4750 u76 76) u126 126)⟩,⟨⟨Z1289,(R Z6106 u74 74),Z1289,Z1289⟩,⟨(R u113 Z2574 113),(R (R Z7135 u74 74) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3686,(R (R Z4986 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5283 u84 84) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1495 u94 94),(R Z6514 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2932 49),(R Z7322 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4194 u84 84)⟩,⟨⟨(R u15 Z741 15),Z5429,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z6761 u116 116),Z1897,Z1897⟩,⟨(R u127 Z3165 127),(R Z7592 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4524⟩,⟨⟨Z1075,(R (R (R Z5760 u36 36) u102 102) u126 126),Z1075,Z1075⟩,⟨(R u112 Z2273 112),(R (R Z7050 u74 74) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3493,(R Z7762 u98 98),Z3493,Z3493⟩,(R Z4817 u102 102)⟩,⟨⟨Z1305,(R Z6163 u74 74),Z1305,Z1305⟩,⟨Z2665,(R (R Z7170 u74 74) u116 116),Z2665,Z2665⟩,Z3763,(R (R (R Z5024 u76 76) u102 102) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5042 u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1318,Z6182,Z1318,Z1318⟩,⟨(R Z2672 u36 36),(R Z7177 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3774⟩,⟨⟨(R u65 Z232 65),(R (R Z5291 u84 84) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1505,(R Z6534 u98 98),Z1505,Z1505⟩,⟨(R u113 Z2952 113),(R Z7340 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R u15 Z763 15),Z5519,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1925 40),(R Z6768 u94 94),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3199,(R Z7631 u116 116),Z3199,Z3199⟩,(R Z4550 u126 126)⟩,⟨⟨Z1129,(R Z5776 u36 36),Z1129,Z1129⟩,⟨Z2313,(R Z7056 u74 74),Z2313,Z2313⟩,⟨Z3505,Z7803,Z3505,Z3505⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1371,(R Z6254 u98 98),Z1371,Z1371⟩,⟨Z2753,Z7215,Z2753,Z2753⟩,Z3859⟩,⟨⟨(R u79 Z344 79),(R Z5329 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6598,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z3013 u126 126),(R Z7374 u116 116),(R Z3013 u126 126),(R Z3013 u126 126)⟩,(R Z4270 u86 86)⟩,⟨⟨Z887,Z5563,Z887,Z887⟩,⟨(R u40 Z2040 40),(R Z6808 u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3252 127),Z7662,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4604 u102 102) u109 109)⟩,⟨⟨(R u88 Z1218 88),(R Z5823 u109 109),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u113 Z2526 113),(R (R Z7096 u74 74) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3577,(R (R (R Z4928 u76 76) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5236 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1403,(R Z6339 u116 116),Z1403,Z1403⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z7243 u94 94),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3883⟩,⟨⟨(R u15 Z518 15),(R Z5370 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6685,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3085,(R Z7439 u94 94),Z3085,Z3085⟩,Z4314⟩,⟨⟨(R Z965 u84 84),(R (R Z5612 u36 36) u109 109),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2146 42),(R Z6837 u94 94),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7695 u94 94) u98 98),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩,(R Z4726 u126 126)⟩,⟨⟨Z1256,Z5994,Z1256,Z1256⟩,⟨(R u49 Z2542 49),(R (R Z7119 u74 74) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3635,(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5267 u84 84) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6454 u98 98),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2870,Z7285,Z2870,Z2870⟩,(R Z4062 u76 76)⟩,⟨⟨Z591,(R (R Z5403 u86 86) u109 109),Z591,Z591⟩,⟨Z1853,(R Z6742 u74 74),Z1853,Z1853⟩,⟨(R Z3118 u116 116),Z7482,(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4460⟩,⟨⟨Z1031,(R Z5714 u36 36),Z1031,Z1031⟩,⟨Z2224,Z6877,Z2224,Z2224⟩,⟨Z3418,(R Z7742 u98 98),Z3418,Z3418⟩,(R Z4781 u84 84)⟩,⟨⟨Z1294,(R (R Z6130 u74 74) u98 98),Z1294,Z1294⟩,⟨(R u49 Z2598 49),(R Z7146 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3707,(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5055 u76 76) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1336 u94 94),(R Z6195 u98 98),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u49 Z2707 49),Z7182,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3800⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z5302 u84 84) u126 126),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1513,(R Z6546 u98 98),Z1513,Z1513⟩,⟨(R u113 Z2958 113),(R Z7344 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4242 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5534,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z6776 u116 116),Z1977,Z1977⟩,⟨(R u63 Z3232 63),(R Z7638 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4557 u36 36)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5781 u36 36) u109 109),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2321,(R Z7063 u74 74),Z2321,Z2321⟩,⟨Z3524,Z7817,Z3524,Z3524⟩,(R (R Z4863 u36 36) u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5219 u84 84),Z35,Z35⟩,⟨Z1389,(R Z6283 u116 116),Z1389,Z1389⟩,⟨Z2767,Z7226,Z2767,Z2767⟩,Z3864⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z5340 u86 86),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1627 u24 24),(R Z6619 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z7389 u116 116),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,(R (R Z4280 u86 86) u102 102)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5578 u109 109),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z6819 u98 98),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R u127 Z3257 127),Z7676,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4616 u102 102)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5872 u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u113 Z2530 113),(R Z7105 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591,(R (R (R Z4936 u76 76) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5244 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,(R Z6406 u94 94),Z1407,Z1407⟩,⟨(R u63 Z2826 63),(R Z7249 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3990⟩,⟨⟨(R u79 Z551 79),(R (R Z5374 u36 36) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1786 u36 36),(R Z6706 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3093,(R Z7445 u98 98),Z3093,Z3093⟩,(R Z4334 u102 102)⟩,⟨⟨Z972,(R Z5617 u102 102),Z972,Z972⟩,⟨(R u42 Z2156 42),(R Z6843 u98 98),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3318,(R Z7706 u94 94),Z3318,Z3318⟩,(R (R Z4741 u36 36) u76 76)⟩,⟨⟨Z1267,Z6010,Z1267,Z1267⟩,⟨(R u49 Z2546 49),(R (R (R Z7125 u74 74) u94 94) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3642,(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5274 u36 36) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6482 u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u88 Z2889 88),Z7295,(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u15 Z727 15),(R (R Z5409 u86 86) u109 109),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6748,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R Z3122 u116 116),Z7577,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4478 u102 102)⟩,⟨⟨Z1046,(R Z5738 u109 109),Z1046,Z1046⟩,⟨(R Z2240 u111 111),(R Z7037 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3437,(R Z7747 u98 98),Z3437,Z3437⟩,(R (R Z4790 u86 86) u102 102)⟩,⟨⟨Z1298,(R Z6138 u74 74),Z1298,Z1298⟩,⟨(R u113 Z2633 113),(R Z7158 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3719,(R (R Z5015 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5197 u84 84) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,Z6214,Z1341,Z1341⟩,⟨(R u113 Z2732 113),Z7187,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3827⟩,⟨⟨(R u15 Z314 15),(R Z5310 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1522,(R (R Z6559 u98 98) u116 116),Z1522,Z1522⟩,⟨(R u42 Z2977 42),(R Z7352 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4250 u84 84) u126 126)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5549 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R Z6782 u94 94),Z2015,Z2015⟩,⟨(R u63 Z3238 63),(R Z7644 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4572 u36 36) u109 109)⟩,⟨⟨(R u88 Z1159 88),(R (R Z5788 u36 36) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z7069 u74 74),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3540,Z7842,Z3540,Z3540⟩,(R Z4873 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5225 u36 36) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1394,(R Z6306 u94 94),Z1394,Z1394⟩,⟨Z2774,Z7230,Z2774,Z2774⟩,Z3874⟩,⟨⟨(R u1 Z414 1),(R (R Z5353 u36 36) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1631 u24 24),(R Z6662 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z3049 127),Z7422,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4294 u86 86) u109 109)⟩,⟨⟨Z925,(R Z5586 u126 126),Z925,Z925⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6826 u116 116),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u63 Z3265 63),Z7681,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4648 u126 126)⟩,⟨⟨Z1235,(R Z5958 u74 74),Z1235,Z1235⟩,⟨(R u113 Z2534 113),(R Z7109 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3614,(R (R Z4940 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5250 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,Z6418,Z1411,Z1411⟩,⟨(R u127 Z2841 127),(R Z7255 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4016 u102 102)⟩,⟨⟨(R Z562 u76 76),(R (R Z5380 u36 36) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1798,(R Z6731 u74 74),Z1798,Z1798⟩,⟨Z3097,(R Z7451 u98 98),Z3097,Z3097⟩,(R Z4366 u126 126)⟩,⟨⟨Z979,(R Z5653 u36 36),Z979,Z979⟩,⟨Z2189,Z6851,Z2189,Z2189⟩,⟨Z3326,(R Z7721 u94 94),Z3326,Z3326⟩,(R (R Z4746 u76 76) u109 109)⟩,⟨⟨Z1285,Z6027,Z1285,Z1285⟩,⟨(R u49 Z2550 49),(R (R Z7131 u74 74) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3661,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5279 u84 84) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1471,(R (R Z6495 u94 94) u98 98),Z1471,Z1471⟩,⟨(R u49 Z2921 49),(R Z7304 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4116 u76 76)⟩,⟨⟨(R u15 Z733 15),(R (R Z5417 u86 86) u126 126),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1892,(R Z6754 u98 98),Z1892,Z1892⟩,⟨(R u63 Z3128 63),(R Z7587 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4516 u36 36)⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z5756 u36 36) u102 102) u109 109),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2246 42),(R (R Z7042 u74 74) u94 94),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3488,(R Z7758 u98 98),Z3488,Z3488⟩,(R (R Z4798 u86 86) u126 126)⟩,⟨⟨Z1302,(R (R Z6158 u74 74) u116 116),Z1302,Z1302⟩,⟨(R Z2645 u116 116),(R (R Z7164 u74 74) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3737,(R (R (R Z5020 u36 36) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5202 u84 84) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1364,Z6231,Z1364,Z1364⟩,⟨(R u113 Z2743 113),Z7194,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3842⟩,⟨⟨(R u79 Z334 79),(R (R Z5317 u36 36) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6567 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2987,(R (R Z7359 u98 98) u116 116),Z2987,Z2987⟩,(R Z4262 u86 86)⟩,⟨⟨Z875,(R (R Z5554 u102 102) u109 109),Z875,Z875⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6790 u116 116),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3247 63),(R Z7650 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4590 u102 102)⟩,⟨⟨Z1171,(R (R Z5809 u102 102) u109 109),Z1171,Z1171⟩,⟨(R u49 Z2515 49),(R (R Z7079 u74 74) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3560,(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5230 u84 84) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1399,Z6318,Z1399,Z1399⟩,⟨(R (R Z2800 u102 102) u126 126),Z7237,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3878⟩,⟨⟨(R u65 Z447 65),(R (R Z5363 u36 36) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6670,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3062 127),Z7429,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4308 u86 86)⟩,⟨⟨Z940,(R Z5598 u36 36),Z940,Z940⟩,⟨(R u42 Z2139 42),(R Z6830 u94 94),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3271 63),(R (R Z7689 u94 94) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4700 u109 109)⟩,⟨⟨Z1247,Z5982,Z1247,Z1247⟩,⟨(R u113 Z2538 113),(R (R Z7115 u74 74) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3619,(R (R Z4944 u76 76) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5258 u36 36) u84 84),Z141,Z141⟩,⟨Z1421,(R Z6439 u116 116),Z1421,Z1421⟩,⟨(R u127 Z2852 127),(R Z7280 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4046 u126 126)⟩,⟨⟨Z580,(R (R Z5388 u86 86) u102 102),Z580,Z580⟩,⟨Z1813,(R Z6736 u74 74),Z1813,Z1813⟩,⟨Z3109,(R Z7465 u116 116),Z3109,Z3109⟩,Z4422⟩,⟨⟨Z986,(R Z5693 u109 109),Z986,Z986⟩,⟨Z2214,Z6869,Z2214,Z2214⟩,⟨Z3352,(R (R Z7730 u94 94) u116 116),Z3352,Z3352⟩,(R Z4770 u84 84)⟩,⟨⟨Z1290,(R Z6110 u74 74),Z1290,Z1290⟩,⟨(R u113 Z2576 113),(R (R Z7136 u74 74) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3689,(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5284 u84 84) u102 102) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z6522 u94 94) u116 116),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u113 Z2940 113),Z7331,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4198 u84 84)⟩,⟨⟨(R u79 Z751 79),(R (R Z5464 u36 36) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1918 u102 102) u109 109),Z6762,(R (R Z1918 u102 102) u109 109),(R (R Z1918 u102 102) u109 109)⟩,⟨(R (R Z3175 u109 109) u126 126),(R Z7595 u98 98),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,Z4532⟩,⟨⟨Z1081,(R (R Z5763 u36 36) u109 109),Z1081,Z1081⟩,⟨(R u112 Z2274 112),(R Z7051 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3495,(R (R Z7766 u98 98) u116 116),Z3495,Z3495⟩,Z4818⟩,⟨⟨Z1306,(R Z6166 u74 74),Z1306,Z1306⟩,⟨(R Z2668 u36 36),(R (R Z7171 u74 74) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3765,(R (R Z5026 u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20040 ok20040)
