import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33460 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 121508719730829) (lf 113260637323342) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 7822239236948668891180) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577798375) (lf 7748461254658811691028) (lf 16577798375) (lf 16577798375))) (node (node (lf 756683911430455428) (lf 3342675) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 8265123208911926280208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 116553870213172) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 134151828045866) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 819744752043212816) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 917528) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 8322416704) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1900648) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 963877534184423468) (lf 5838921751) (lf 5838921751)) (node (lf 1107986125593821334) (lf 954848891231698972) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890978005) (lf 1114120) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 108864805060676) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3277107) (lf 1597587) (lf 1597587)) (node (lf 1319055) (lf 79169132363792) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 8117513229723985657876) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624369291) (lf 3162467) (lf 13624369291) (lf 13624369291)) (node (lf 127554691580040) (lf 819747494782369816) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858267791) (lf 1008922871206674484) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 107764488110136) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 107214597963800) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11289920815357093109778) (lf 92369446043676) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 990909030104334484) (lf 123159932829786) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775456441) (lf 9002857882564526833714) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450345582600) (lf 117660831105076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953443865) (lf 1008898681950601256) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709823778976) (lf 107761266884616) (lf 123709823778976) (lf 123709823778976)) (node (lf 17249009888) (lf 114362765934666) (lf 17249009888) (lf 17249009888)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 10805813393) (lf 92368640737296) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 819750798014988334) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1359910) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (node (lf 6862972516324592599178) (lf 1008901980485435416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513271053890756624) (lf 136351656640566) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867123) (lf 120958896275516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 85766403686428) (lf 14161240211) (lf 14161240211)) (node (lf 3557187605) (lf 837755296490618908) (lf 3557187605) (lf 3557187605)) (node (lf 135254360244374) (lf 9150548947436481200212) (lf 135254360244374) (lf 135254360244374)) (node (lf 8255332443) (lf 107764488110136) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 14698111123) (lf 14698111123)) (node (lf 67623924949035) (lf 116559507521576) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 127552744914956) (lf 1892515) (lf 1892515)) (lf 3178765))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 9664200720) (lf 1368103) (lf 1368103)) (node (lf 15638077637) (lf 8265105211006091182126) (lf 15638077637) (lf 15638077637)) (node (lf 15906717924) (lf 8707745999584586399782) (lf 15906717924) (lf 15906717924))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 130304812884139) (lf 1116992771199516696) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605361361107) (lf 13825065024) (lf 133605361361107) (lf 133605361361107)) (node (lf 136355885383892) (lf 129755660517446) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 117108525670547) (lf 11275624488) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 10469507100) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020867820241098) (lf 81372987424776) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852675792889672658419804) (lf 9002893916859104002108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 14228676692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126003273486385306) (lf 1008898683024703528) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 958565) (lf 103364025614356) (lf 958565) (lf 958565)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 8117414157133615939724) (lf 116561319788628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 954857684640202796) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 103364025614356) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3490135) (lf 5033271307) (lf 5033271307)) (node (lf 2751782921) (lf 1116971880747565072) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173196812426) (lf 8322023476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 134151828045866) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389081661512712200) (lf 927831143100301328) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 96218677297294) (lf 1008922871206674456) (lf 96218677297294) (lf 96218677297294)) (node (lf 12544308438262509764628) (lf 123159127523406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9150697582724241866934) (lf 129757136912476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 1116999921515298860) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136309) (lf 94569274638376) (lf 66524279136309) (lf 66524279136309)) (node (lf 123160135155924) (lf 134149546344456) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105473) (lf 8117513256112264724548) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 87971266216078) (lf 6198808649475800924176) (lf 87971266216078) (lf 87971266216078)) (node (lf 680003) (lf 1116987273641852972) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 129752305074196) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944059559947) (lf 3178857) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400875) (lf 1008898681950502936) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656582) (lf 1008926169741606964) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7718199347) (lf 115461069619256) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 548888) (lf 1812111379) (lf 1812111379)) (node (lf 133603213598867) (lf 8264898035527627112476) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653250196) (lf 15033303136) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956185273) (lf 111062620389426) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 10939760692) (lf 3959660571) (lf 3959660571)) (node (lf 94300641405253634983526424) (lf 100066832859176) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 843877) (lf 9003056017858387312648) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 129756331606096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 14430101703) (lf 95665833639982) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 134151559610406) (lf 16846250187) (lf 16846250187))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 102258474123288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 12482773050) (lf 15101206673) (lf 15101206673)) (node (lf 66528305913909) (lf 114362363281476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944596496403) (lf 10940022812) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639445) (lf 1008892084880834588) (lf 3825639445) (lf 3825639445)) (node (lf 67626206978131) (lf 1117009263874408532) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 114361557975096) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 548928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104750433446215706) (lf 11275206696) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1990851) (lf 107761535320076) (lf 1990851) (lf 1990851)) (lf 3293453))) (node (node (node (lf 13745036271623) (lf 3342667) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144907794660253702) (lf 116557896908816) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127557309087940) (lf 100059853537332) (lf 127557309087940) (lf 127557309087940)) (node (lf 130307833233580) (lf 8707854085975643488294) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 129754989961386) (lf 524312) (lf 129754989961386) (lf 129754989961386)) (node (lf 8929206034056162730178) (lf 15033172032) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 129755928952906) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747794) (lf 981877088682983464) (lf 116558702747794) (lf 116558702747794)) (node (lf 11437512781245968597014) (lf 113260167282716) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1126020317460381850) (lf 6936723444023752441864) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852565098911132447113276) (lf 111063291478076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386186381) (lf 14631329882) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 1116985074887098408) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 1212436) (lf 15638241477) (lf 15638241477)) (lf 3391773)))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 1138823) (lf 1138823)) (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 12685099180) (lf 116559775957036) (lf 12685099180) (lf 12685099180)) (node (lf 9076870068535266164902) (lf 107762072190996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3318163) (lf 5033517067) (lf 5033517067)) (node (lf 7046897705) (lf 837755296490422296) (lf 7046897705) (lf 7046897705)) (node (lf 61028331806795) (lf 14630469684) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 108863597101106) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 1008895936393117712) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071952929991475342) (lf 119855089664024) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319301) (lf 117661971955796) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077753) (lf 134156257230956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301641) (lf 13087653934) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 783718701655769128) (lf 31339772715033) (lf 31339772715033)) (node (lf 123160135106716) (lf 101164197019656) (lf 123160135106716) (lf 123160135106716)) (node (lf 8658067521) (lf 134153572876356) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 106501) (lf 3359035) (lf 106501) (lf 106501)) (node (lf 4362346525) (lf 85771570872336) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 95661807009838) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 6936741474914936373286) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218878664843) (lf 94561490010136) (lf 96218878664843) (lf 96218878664843)) (node (lf 1071970524325265550) (lf 8322416692) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 117660831105048) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376418857106) (lf 94568469331996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1540295949585891350) (lf 1015920) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1121531563521933496) (lf 129754318340146) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107127819) (lf 927841589735833654) (lf 6107127819) (lf 6107127819)) (node (lf 136351858475176) (lf 7822257249148155150376) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892581) (lf 93467883945996) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 9003002015344788996178) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 3557105669) (lf 95667175669776) (lf 3557105669) (lf 3557105669)) (node (lf 14430036103) (lf 119858445107246) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 7674674288259443916838) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 3309941) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7315234859) (lf 123151745187864) (lf 7315234859) (lf 7315234859)) (node (lf 63228026216531) (lf 102262903406650) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676543674628493180980) (lf 127556503011396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004497941) (lf 1008913529384468508) (lf 29139004497941) (lf 29139004497941)) (node (lf 7852236853) (lf 100066027552796) (lf 7852236853) (lf 7852236853)) (node (lf 12765696388745191374874) (lf 123153624727648) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1130536563082215610) (lf 127555697705016) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51129237020685) (lf 10939662400) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 927833890537193512) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 129751768203276) (lf 7315726437) (lf 7315726437)) (lf 3440913))) (node (node (node (lf 9740061028098481635332) (lf 3539279) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005338443943) (lf 136349106503696) (lf 127005338443943) (lf 127005338443943)) (node (lf 127557309071496) (lf 1116992771199516724) (lf 127557309071496) (lf 127557309071496)) (node (lf 7584211047) (lf 103365502009386) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 129754989961356) (lf 7516717080) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929206034056095482002) (lf 1008922871206674496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798679) (lf 120960238452816) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 94568939159596) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 123155772080156) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 9002758780282980319240) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 115461338054716) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638229) (lf 1597552) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 94562295382060) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008067021611204) (lf 134150351650836) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 1204363) (lf 1204363)) (node (lf 188431) (lf 10939760752) (lf 188431) (lf 188431)) (node (lf 1441222253865304120) (lf 11543642156) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 66528037642281) (lf 9002902902068126203924) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 1008892084880637976) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 1015860) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242064) (lf 127555295051826) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 720655664502898824) (lf 107213658325016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 63225878454323) (lf 8322416664) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510330671253) (lf 136353669906516) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259417144) (lf 9002839868166017318962) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330320810210796666888) (lf 548916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737953542169) (lf 11274715176) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088807456) (lf 7674692286165279014920) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 8657969249) (lf 9003074065242245660740) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 6509830169) (lf 702640714223419408) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 95665833541678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 103365233573926) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997286160605188) (lf 3342701) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 129204227498123) (lf 94565516541976) (lf 129204227498123) (lf 129204227498123)) (node (lf 62127843434513) (lf 1116992771199598646) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 111063291478076) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 13087244312) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864371) (lf 6715398554930970476572) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 8265123242996786741326) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615731) (lf 103366441533496) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361547) (lf 100066497888310) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 1008898681950699560) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 134156257230956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 1315079681447624708) (lf 954842291477315600) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 13356277897) (lf 11677958190) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930605) (lf 103365233573926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 7315365933) (lf 100059853537304) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020455122562727954) (lf 8265096210403906191418) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136355885498596) (lf 115462009143366) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 46732801187861) (lf 774711505823563816) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 7822257242551085383708) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 7231754255613330292744) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 7748515319844572790844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 13825761358) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 8043744278822639026216) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 8707610881700160389140) (lf 7852630117) (lf 7852630117)) (lf 3178773))) (node (node (node (lf 92918464454789) (lf 3195219) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875364007) (lf 8043735258429244735504) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1008908577555300404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 1392682) (lf 7449731119) (lf 7449731119))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 14227767320) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995624981) (lf 123152819290176) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 1720402) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 837764099630121004) (lf 5838675991) (lf 5838675991)) (node (lf 828762948696850582) (lf 8265069172313467502620) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057749) (lf 103363220307976) (lf 68725987057749) (lf 68725987057749)) (node (lf 1720445434587955310) (lf 129754989428796) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 121508719763613) (lf 1015875) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 1008900880973856812) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274535) (lf 97866467393556) (lf 7047274535) (lf 7047274535)) (lf 3522847))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 6936696433977169445004) (lf 113260637421646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 102266124582956) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 101165002326036) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 981863891926204432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 123151745286196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 101166478721066) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 837759150552727568) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 16643981336) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 136347764326464) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1933420) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 981879287706239020) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 1008892085954936860) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 120955406614536) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 111063828348996) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269911) (lf 9663873040) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 954857687324721196) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 9002956945263654748180) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3195235) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962468488) (lf 92363272028184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967695) (lf 116555749425204) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896947) (lf 108863999754296) (lf 7986896947) (lf 7986896947))) (node (node (lf 936836693155217544) (lf 10939269144) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11289920815357227327506) (lf 7822176177757792567324) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1098999269653364884) (lf 14630649946) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956283625) (lf 107764085456946) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 119859854393396) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 92366493351976) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589652128) (lf 120955406614536) (lf 140752589652128) (lf 140752589652128)) (node (lf 3162371) (lf 134153975529546) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 15100813469) (lf 8043537100045640073232) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 102266258800686) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 120957419880486) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 3441009) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695816810658) (lf 1116988373152940056) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206735) (lf 12214829110) (lf 15101206735) (lf 15101206735)) (node (lf 68727329415221) (lf 127555966140476) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161436819) (lf 107212853116956) (lf 14161436819) (lf 14161436819)) (node (lf 7852171315) (lf 85766202359836) (lf 7852171315) (lf 7852171315)) (node (lf 1108003719927611542) (lf 1008922872280514644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255332411) (lf 8560172056890246201400) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 1008908582051905594) (lf 12550627467) (lf 12550627467)) (node (lf 11584825526706189451290) (lf 117659019165736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1990891) (lf 129751768203276) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (node (lf 30239724216359) (lf 1008885487811166224) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027366537) (lf 963865986091106350) (lf 14027366537) (lf 14027366537)) (node (lf 130307833233580) (lf 8707773021182350671910) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 130303739125901) (lf 100063880069144) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410819158163) (lf 14227767360) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 114362765934666) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 11274838056) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258023) (lf 954848888547180572) (lf 65424633258023) (lf 65424633258023)) (node (lf 990912328639266970) (lf 9002677715489687502856) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792889672658419772) (lf 7674737350748855124028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 14362632278) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126002723126591642) (lf 9150593959243499175976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827461) (lf 107762072190996) (lf 827461) (lf 827461)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 8117414155484147122316) (lf 117658683834454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570745373) (lf 94565516705836) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 8117414150532183326740) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 7046766631) (lf 783712100156669976) (lf 7046766631) (lf 7046766631)) (node (lf 8634058124478159274122) (lf 13825065012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946257) (lf 101167015591986) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 954852740864573456) (lf 79724190736521) (lf 79724190736521)) (node (lf 130853629149350) (lf 1117009263874179096) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510330785989) (lf 13825343566) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 134155183489116) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 94568939749420) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558569) (lf 783718697629237288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008927827197329564) (lf 9002812823478508863496) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 9002956971651933814852) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 73733) (lf 3506487) (lf 73733) (lf 73733)) (node (lf 1318945) (lf 6420169578360718196752) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 94566322405420) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 134150351650836) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 24740152582155) (lf 3211625) (lf 24740152582155) (lf 24740152582155)) (node (lf 10994736874783114616842) (lf 92366493253656) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 936862535504150670) (lf 119854284357684) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577896691) (lf 1507384) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 1597464) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 756690507627036700) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 115460666966066) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107144219) (lf 8322048052) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297257) (lf 9150404808059149271080) (lf 136901614297257) (lf 136901614297257)) (node (lf 942181) (lf 81373255860236) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 134154378182736) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 113261375242286) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 6936777503711955402790) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3539313) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1417261) (lf 4295393304) (lf 1417261) (lf 1417261)) (node (lf 123159329751184) (lf 954865381221597242) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727329169461) (lf 115461874925636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46730922074131) (lf 10469531676) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852204085) (lf 85769423585308) (lf 7852204085) (lf 7852204085)) (node (lf 67626206978123) (lf 1008926170815397978) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 9002947957855609290808) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 1597504) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 136350717116456) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 114358605185036) (lf 1990819) (lf 1990819)) (lf 3326221))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144912192706764806) (lf 119856431841296) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114362498449544) (lf 12214255668) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906668716) (lf 9003056034351061729318) (lf 15906668716) (lf 15906668716))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 129753983303820) (lf 113254932676632) (lf 129753983303820) (lf 129753983303820)) (node (lf 8043744303020015894674) (lf 917568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 134153975529546) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 1008913530189774888) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 116558702215196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 7674593206973476683784) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 114361826410556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 15033720928) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 783720896652492844) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 120956211920916) (lf 16443613413) (lf 16443613413)) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 270351) (lf 123156241973344) (lf 270351) (lf 270351)) (node (lf 12685099164) (lf 117659287601196) (lf 12685099164) (lf 12685099164)) (node (lf 1908841) (lf 8117450179329202356244) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 7046766601) (lf 85766202163224) (lf 7046766601) (lf 7046766601)) (node (lf 44535523139599) (lf 15033172020) (lf 44535523139599) (lf 44535523139599)) (node (lf 111225898279995991999184976) (lf 111062620389426) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697043081) (lf 89619862257680) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 1117015860944044056) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 119860995244116) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515496) (lf 6936804531906789441586) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143619751945) (lf 10939269172) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136297) (lf 819747494782468136) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 8117396129536604045320) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 9003002007648207601732) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 6509830173) (lf 7600761199080276983824) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 11677368366) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 8707628905994274553894) (lf 1925227) (lf 1925227))) (node (node (lf 9887652990688889487364) (lf 3178861) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 819749693805658136) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 12214337590) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 134152767569976) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 123156241842200) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 7822194192156302082076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1540295949585793046) (lf 16644014200) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1153058410315186360) (lf 134152364916786) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475176) (lf 11274813480) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 97865930522636) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 127558113624156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 6778429481) (lf 783705508321542160) (lf 6778429481) (lf 6778429481)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 101166210285606) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907479523460) (lf 3342709) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59927477723179) (lf 7516618776) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 116560715481146) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320661) (lf 129755526299716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46731190542357) (lf 1116999920441557020) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171285) (lf 819740902410338332) (lf 7852171285) (lf 7852171285)) (node (lf 12765696388745191309338) (lf 136347764326512) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727732084845) (lf 129754720993336) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 136350381572160) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 8265096200508301541416) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 134149814779916) (lf 7852597349) (lf 7852597349)) (lf 3457297))) (node (node (node (lf 92918464454791) (lf 3244369) (lf 92918464454791) (lf 92918464454791)) (node (lf 100616656707719) (lf 9664692240) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 100063880069172) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 107763548586026) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 1433647) (lf 136347495432216) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1117009263874179136) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 127557308317776) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910035) (lf 107213926858796) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669479) (lf 10469900316) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 93467615510536) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 9002956967253887303740) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 16644333688) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 11543150636) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 6936777493816350752788) (lf 7449944167) (lf 7449944167)) (lf 3440927)))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 1335435) (lf 1335435)) (node (lf 1288047087359016974) (lf 136352529088632) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 11806492703664571351072) (lf 136350985551916) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 13282160193960349040680) (lf 111060607123476) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 85770228695064) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967755) (lf 1008919572671742004) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323209296) (lf 129754318340146) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7674566190327676371080) (lf 94568939094040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 63225878437907) (lf 136347764326424) (lf 63225878437907) (lf 63225878437907)) (node (lf 134705007206549) (lf 14228095060) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710125199416) (lf 7674692309255023198258) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598996) (lf 1597492) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524816023605) (lf 927833887449972776) (lf 66524816023605) (lf 66524816023605)) (node (lf 141302345474257) (lf 103363220307976) (lf 141302345474257) (lf 141302345474257)) (node (lf 8657969217) (lf 120959567364166) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 4362346513) (lf 756683905725431824) (lf 4362346513) (lf 4362346513)) (node (lf 15369674949) (lf 100067235512366) (lf 15369674949) (lf 15369674949)) (node (lf 7181262891) (lf 107763280150566) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3211631) (lf 86321394720907) (lf 86321394720907)) (node (lf 129205167055019) (lf 95661001654296) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 100063880151094) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 114361826410556) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 756694358065217564) (lf 12013723795) (lf 12013723795)) (node (lf 4094074931) (lf 7822203199355556839452) (lf 4094074931) (lf 4094074931)) (node (lf 135254360342726) (lf 1008919574550937678) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389615723) (lf 8117414170323392626744) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550643867) (lf 107214598537270) (lf 12550643867) (lf 12550643867)) (node (lf 33539064422427) (lf 1116985074618204200) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 9003074085033454960744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 11208351879) (lf 11208351879)) (node (lf 1315106069726691332) (lf 1008885487811067920) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 15638077639) (lf 8265069182209072152622) (lf 15638077639) (lf 15638077639)) (node (lf 13429788193594314408036) (lf 8560136018197622521894) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 7315234829) (lf 12214255640) (lf 7315234829) (lf 7315234829)) (node (lf 120410953392339) (lf 954865383906115642) (lf 120410953392339) (lf 120410953392339)) (node (lf 136355885498580) (lf 1622086) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 83418980732527781374738436) (lf 92369915904040) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 8264979100320919928860) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139083) (lf 81372987424776) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 107764756545596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 13826023502) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846779546229620890) (lf 963862686750916648) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315693637) (lf 93468420816916) (lf 7315693637) (lf 7315693637)) (lf 3277077))) (node (node (node (lf 9731907717) (lf 3227987) (lf 9731907717) (lf 9731907717)) (node (lf 6715398561535624495238) (lf 8265096187314162008080) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 102262098051124) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 110620845065368920025317422) (lf 120957688315946) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 1360112928808026126) (lf 14362001432) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 64327135158341) (lf 1117015860944044096) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 120960372670546) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 94568939257900) (lf 3691175955) (lf 3691175955)) (node (lf 1107986675685277862) (lf 927827292662120476) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555767837) (lf 107761266884616) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 134153036005436) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 1597564) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 94565516607532) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798631) (lf 9002812830075578630164) (lf 7986798631) (lf 7986798631)) (lf 3178789))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3326245) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 8117288054694580748428) (lf 981901280086278228) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33538661785629) (lf 7822257251347178405932) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 9002839851673342902292) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3359063) (lf 1812045835) (lf 1812045835)) (node (lf 1384489) (lf 1008885489690476560) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 7516717108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 107763548586026) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 89619861864464) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384971407) (lf 1015832) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 116562057658446) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 1998964) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 94568939651116) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 6715389554328785485864) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733455517) (lf 127552476479496) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 114362363281476) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 1269903) (lf 1008885487810838544) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 963864885774172204) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 120956211920916) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 11274616856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 116556554731572) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 111063023042616) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 13086752792) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 7895963154052764991516) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 136354072559706) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283577) (lf 9002893911361545863218) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378259) (lf 123156241842228) (lf 1946378259) (lf 1946378259)) (node (lf 66524816023577) (lf 92367298658344) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214430625952) (lf 129751499767816) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3187075) (lf 115462680232016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 15100813457) (lf 8264898028930557345808) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 11677466670) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 127554489745446) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 95665833492504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448465) (lf 9150539923744552026166) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 129754989428796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 819744752848519196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 10469408796) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9002893914660080746552) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 102265521045562) (lf 14698111115) (lf 14698111115)) (node (lf 11585104750433446281258) (lf 119858042454056) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1925315) (lf 134149814779916) (lf 1925315) (lf 1925315)) (lf 3244301))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 79173159223312) (lf 30239724199943) (lf 30239724199943)) (node (lf 15637979273) (lf 95665834033198) (lf 15637979273) (lf 15637979273)) (node (lf 130307833233580) (lf 134151559610406) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 130304812884109) (lf 102258876825624) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410953375891) (lf 14362001472) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147507) (lf 1654858) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771907383428) (lf 927848736896958504) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437233557518980268054) (lf 1008892084880932892) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1126020867820241050) (lf 91268592222216) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658288700) (lf 108864268189756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 14362894422) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 1008898683830009896) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 108861583835156) (lf 15906709733) (lf 15906709733)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 8117414157133615890572) (lf 117660831416406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399599773) (lf 94566322012204) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781927) (lf 9002857866071852417044) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 57727112241161) (lf 85765396856856) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 14227767348) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 103366038880306) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697059469) (lf 963859940119330832) (lf 114908697059469) (lf 114908697059469)) (node (lf 130853629149326) (lf 116556554731544) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705007206611) (lf 136353267253326) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 129757942218856) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870385950048390) (lf 11678277678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558553) (lf 783718698434543656) (lf 35737953558553) (lf 35737953558553)) (node (lf 123160135155868) (lf 7231952413996934955016) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067569) (lf 120959433146436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 2214830105) (lf 702640710196887568) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 819750793317351470) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 9003001981259928535060) (lf 15638241449) (lf 15638241449))) (node (node (lf 15944059559941) (lf 3228009) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994736881380184383498) (lf 1116985074618007576) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1071971074416656526) (lf 123152819290164) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846332147) (lf 120958627840056) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 113262784528408) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 774704901304713244) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1540295949585891398) (lf 15033401440) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9445854497302812360888) (lf 120958225186866) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959644179) (lf 13087244340) (lf 3959644179) (lf 3959644179)) (node (lf 12416630952) (lf 837761893963087912) (lf 12416630952) (lf 12416630952)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 120960372670546) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 774698309066784784) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 116559910174766) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 8707664934791293583398) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 3178869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094009387) (lf 426008) (lf 4094009387) (lf 4094009387)) (node (lf 1728595) (lf 1008908577555349562) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 1605700) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004465171) (lf 13087506460) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 85770228891676) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398212635) (lf 1008926171620704346) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 115461069619256) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944730714125) (lf 119857706909760) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 11275305000) (lf 103916399648923) (lf 103916399648923)) (node (lf 1597603) (lf 115458116829196) (lf 1597603) (lf 1597603)) (lf 3375377))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059377319) (lf 123154966773776) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556637982856) (lf 954863182198259764) (lf 127556637982856) (lf 127556637982856)) (node (lf 1957999) (lf 97867943788586) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3539325) (lf 13892706443) (lf 13892706443)) (node (lf 1062952877763674252) (lf 116553870213144) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 16643981376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896983) (lf 115462680232016) (lf 7986896983) (lf 7986896983))) (node (node (lf 954848892909928580) (lf 107213658914856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 117658213859356) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 8117315064743311228936) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 8117504244514963456060) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730843) (lf 15033983072) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 95669054717996) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 127553281785876) (lf 15906676933) (lf 15906676933)) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 221207) (lf 1117015865977405536) (lf 221207) (lf 221207)) (node (lf 12684984476) (lf 119858310889516) (lf 12684984476) (lf 12684984476)) (node (lf 66528037642343) (lf 9002893894868871446548) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3408225) (lf 10403029131) (lf 10403029131)) (node (lf 101716168335497) (lf 10469212184) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920481182758551566) (lf 917556) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577380161132323242088) (lf 114361155321906) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 114909770817677) (lf 89619862355984) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439284441139) (lf 123153624596504) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 123159530176596) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 7674674294856513683506) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759285257) (lf 13086752820) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 837761893560385576) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088905760) (lf 8560117987306438590472) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 8658034785) (lf 8707908145663846449220) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 172037) (lf 3440955) (lf 172037) (lf 172037)) (node (lf 2214797329) (lf 7822122127965194256400) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259480481796) (lf 954858784151732270) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 97867675353126) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997286160605194) (lf 3195245) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102815948431499) (lf 94562295316504) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192783) (lf 954863182198341686) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 107764756545596) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 10939662360) (lf 10403094675) (lf 10403094675)) (node (lf 3825639475) (lf 774704906136551452) (lf 3825639475) (lf 3825639475)) (node (lf 135804116164807) (lf 8265096221399022469198) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968632) (lf 9003001997752602951730) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85232590957988797898440714) (lf 1008906383028650038) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16644513960) (lf 927833887450071080) (lf 16644513960) (lf 16644513960)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 134155183489116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 3557138437) (lf 837748699420852240) (lf 3557138437) (lf 3557138437)) (node (lf 14027382981) (lf 11677859886) (lf 14027382981) (lf 14027382981)) (node (lf 68726792478765) (lf 8560118003799113007142) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 136347495333912) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 119859250413626) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205973) (lf 134153572876356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29138736029701) (lf 89620667662364) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593337364) (lf 837755296893321244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439179) (lf 5460866824533992112136) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 134152767569976) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569869) (lf 136352529055808) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 9150539916047970631720) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 91269397528596) (lf 7047258181) (lf 7047258181)) (lf 3490065))) (node (node (node (lf 9731907719) (lf 3293521) (lf 9731907719) (lf 9731907719)) (node (lf 127005875314855) (lf 7822347307946563190800) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979639883) (lf 12482723892) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 111062083518506) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 8322023448) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 116556554731584) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 129756331606096) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 819749701120606252) (lf 1677910023) (lf 1677910023)) (node (lf 100617327796375) (lf 136349911810076) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 97865662087176) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 120958896275516) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 16644595832) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860077) (lf 927836086473228332) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986815079) (lf 7231925398996240449556) (lf 7986815079) (lf 7986815079)) (lf 3473695)))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 1319067) (lf 702640708586242064) (lf 1319067) (lf 1319067)) (node (lf 1441222253865304096) (lf 11543740460) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 13282196222757368004648) (lf 114359142055956) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 101166412513416) (lf 774711497837576216) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 113257214492724) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188991568) (lf 134152364916786) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 936828446616682632) (lf 107213926793240) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11289668611578937106450) (lf 756690502795198492) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 134704470204565) (lf 123159664394326) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554793) (lf 103366038880306) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428896601853558792) (lf 116559171977268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 954855485616848936) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890896033) (lf 8117414143935113560072) (lf 123709890896033) (lf 123709890896033)) (node (lf 8657838145) (lf 129755660517446) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 6509830161) (lf 6862945479326081286160) (lf 6509830161) (lf 6509830161)) (node (lf 14295801989) (lf 7896026214343152943150) (lf 14295801989) (lf 14295801989)) (node (lf 16040960235) (lf 111061815083046) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 129204361715851) (lf 95661806960664) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513271053890756686) (lf 116560447045686) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9224480056519836713138) (lf 115461338054716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834773) (lf 783712105391308828) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211594469526) (lf 113258020077646) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389615707) (lf 9002857885863061717048) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 102265520652346) (lf 14698127515) (lf 14698127515)) (node (lf 67624059232299) (lf 92367298756648) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 1146892) (lf 1990887) (lf 1990887)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 1315106070263562244) (lf 79172353818640) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 14027382921) (lf 927837189072076846) (lf 14027382921) (lf 14027382921)) (node (lf 13429734148749317144620) (lf 8707709970787567370278) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723147) (lf 3473785) (lf 5301723147) (lf 5301723147)) (node (lf 59927477723149) (lf 954863182198259736) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092925651) (lf 8265123232001670463546) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117027414004498644) (lf 120959567364166) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840614172431630340) (lf 107213658423336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 837755300114546716) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733373595) (lf 6567707497755597504520) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 8117450201319434911804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 14228414548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126003273486450858) (lf 963862687556223016) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 893029) (lf 97866467393556) (lf 893029) (lf 893029)) (lf 3326229))) (node (node (node (lf 11342520453) (lf 3277139) (lf 11342520453) (lf 11342520453)) (node (lf 8486322024707362447522) (lf 954842293356625936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 102262903357492) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 127554758180906) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143082815497) (lf 878294295977984016) (lf 18143082815497) (lf 18143082815497)) (node (lf 1360147563759878158) (lf 14630469656) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 46734814781461) (lf 123153624596544) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 134154512400466) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175943) (lf 11544059948) (lf 3691175943) (lf 3691175943)) (node (lf 1107986675685277846) (lf 8265096193911231774748) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057693) (lf 111059801817096) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 8560280145480326545468) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 981897979403911246) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 94566321913900) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 6936804515414115024916) (lf 6912794663) (lf 6912794663)) (lf 3195173))))) (node (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615939732) (lf 1008922877850550356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810925) (lf 11543248940) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 7674692292762348781588) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 3825541159) (lf 79173159616528) (lf 3825541159) (lf 3825541159)) (node (lf 1053955576127045770) (lf 136347495432244) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1076488969238724782) (lf 129753781469226) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10035389081661512728584) (lf 10939924496) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 131403384938639) (lf 113258019799064) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 119860592590926) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 127558113624156) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 1116987276527599660) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 774711499179786280) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890928797) (lf 129751499767816) (lf 123709890928797) (lf 123709890928797)) (node (lf 140754267586798) (lf 115461874925636) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 1237135) (lf 79173158895632) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 981879284283686956) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 127553281785876) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (node (lf 127555698237576) (lf 954855485616750616) (lf 127555698237576) (lf 127555698237576)) (node (lf 113813078204559) (lf 117655261069364) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 114361557975096) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 1335320) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 8043537106642709839900) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 14630748250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238713) (lf 9002902918560800620594) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378251) (lf 123158389325876) (lf 1946378251) (lf 1946378251)) (node (lf 66524279021593) (lf 819747495453573160) (lf 66524279021593) (lf 66524279021593)) (node (lf 140752589553824) (lf 8560280116893024223240) (lf 140752589553824) (lf 140752589553824)) (node (lf 3195139) (lf 120960238452816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 123156108116112) (lf 756683910557270032) (lf 123156108116112) (lf 123156108116112)) (node (lf 12027736550504384708614) (lf 1116988373153087534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 129753513033766) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 100059182432280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573265) (lf 1116992771468492854) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867061) (lf 134153036005436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 89620667170844) (lf 1220629) (lf 1220629)) (node (lf 4094107701) (lf 954848888547082268) (lf 4094107701) (lf 4094107701)) (node (lf 51133398278219) (lf 1008922873085821012) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 111063023042616) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 1335360) (lf 14698373275) (lf 14698373275)) (node (lf 11585104750433446281242) (lf 123156577386536) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925283) (lf 8707709956493916209164) (lf 1925283) (lf 1925283)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 113259361976336) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077577) (lf 837769590141796404) (lf 15638077577) (lf 15638077577)) (node (lf 15906717868) (lf 8560280133385698639910) (lf 15906717868) (lf 15906717868))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 103365704237196) (lf 102262903357464) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605361344659) (lf 14630469696) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147495) (lf 120959835799626) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 954855490918711336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512781245968695318) (lf 85770228989980) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126020867820175514) (lf 6789149491433807593480) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672121417788) (lf 8117459208518689669180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 14631067738) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 1116985074618597416) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 114359142055956) (lf 16443580645) (lf 16443580645)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 270363) (lf 119857707090010) (lf 270363) (lf 270363)) (node (lf 103916332482716) (lf 113261241024556) (lf 103916332482716) (lf 103916332482716)) (node (lf 15503777959) (lf 7748515297854340235284) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033385995) (lf 3490139) (lf 5033385995) (lf 5033385995)) (node (lf 3825541129) (lf 819740897712504856) (lf 3825541129) (lf 3825541129)) (node (lf 44535523139655) (lf 14362001460) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186217) (lf 107764085456946) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114908697059465) (lf 981874338628845584) (lf 114908697059465) (lf 114908697059465)) (node (lf 130853629116558) (lf 1008926169741606936) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330785941) (lf 13825441870) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440295481) (lf 134155988795496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13745439023113) (lf 11677491246) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023607) (lf 95668786282536) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510666338460) (lf 7674674271766769500168) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067553) (lf 129755526299716) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1409392645) (lf 1409392645)) (node (lf 2214830097) (lf 702640711002193936) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 837765192095268910) (lf 1663171) (lf 1663171)) (node (lf 16712016041) (lf 93469628776486) (lf 16712016041) (lf 16712016041))) (node (node (lf 24740957921293) (lf 3309929) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082665643) (lf 92367298560024) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071971074416623758) (lf 123153624596532) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443662547) (lf 127555697705016) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 117658683621400) (lf 5570256915) (lf 5570256915)) (node (lf 1089971177395601554) (lf 774704902110019612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1540278906820018198) (lf 16643981424) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1153058410315284664) (lf 127555295051826) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107127827) (lf 100066497396790) (lf 6107127827) (lf 6107127827)) (node (lf 16644513974) (lf 102265856147496) (lf 16644513974) (lf 16644513974)) (node (lf 13060808272824844976194) (lf 91268860657676) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3285391) (lf 134154512400466) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 4764803079) (lf 4764803079)) (node (lf 3557138473) (lf 783705503489703952) (lf 3557138473) (lf 3557138473)) (node (lf 15503909063) (lf 117659421818926) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 7231952430489609371686) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907479523466) (lf 3277173) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3020251149) (lf 116553870114840) (lf 3020251149) (lf 3020251149)) (node (lf 50033618231379) (lf 102262098100282) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434528969722038816768052) (lf 120959433146436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15944596496389) (lf 954870333855924252) (lf 15944596496389) (lf 15944596496389)) (node (lf 4094074901) (lf 819740898383806492) (lf 4094074901) (lf 4094074901)) (node (lf 67626072694859) (lf 119855089844314) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 9002956965054864048184) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 123156241842240) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 927833889731887144) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408145))) (node (node (node (lf 9740061023700435124228) (lf 3490127) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218610196615) (lf 9664593936) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557309087880) (lf 100063074762804) (lf 127557309087880) (lf 127557309087880)) (node (lf 7584211051) (lf 101166478721066) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 1062952877763674252) (lf 123151745286168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206032956583854226) (lf 1015872) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 1704016) (lf 7986896951) (lf 7986896951))) (node (node (lf 116558702747780) (lf 92369916493864) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669491) (lf 119857237147676) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 8560036922513145774088) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 9002947960054632546364) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 1335408) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504365) (lf 837764092583641132) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547845) (lf 129752305074196) (lf 16443547845) (lf 16443547845)) (lf 3359007)))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 1597575) (lf 1597575)) (node (lf 221199) (lf 123158389555296) (lf 221199) (lf 221199)) (node (lf 1441187618913452064) (lf 123156845821996) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 66528037642341) (lf 108861583835156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160359) (lf 981870486713761816) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920481182758518798) (lf 16643981364) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992464) (lf 1458226) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817673) (lf 92369915805720) (lf 114909770817673) (lf 114909770817673)) (node (lf 63225610018867) (lf 136347495825432) (lf 63225610018867) (lf 63225610018867)) (node (lf 134705007206597) (lf 14227996756) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872496543863466164280) (lf 101167015591986) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84626873552489231146975240) (lf 1335348) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953542185) (lf 92363272126504) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976316379168) (lf 7231970428395444469768) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 8658034753) (lf 9003056050843736145988) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 4362346521) (lf 8264843985735028801552) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 95665028235310) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 101166210285606) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997285959254020) (lf 3244397) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129205167038635) (lf 11543085080) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412305) (lf 100063074844726) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 108864268189756) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 136352529055768) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 783712100559470620) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 954876378217087054) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 7674692312553558081592) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 100066497790006) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 954855485616947240) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 103363488743436) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 129757942218856) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 6778429485) (lf 9664102416) (lf 6778429485) (lf 6778429485)) (node (lf 15637995717) (lf 136351119769646) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930661) (lf 7231970444888118886438) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973575) (lf 3375481) (lf 1140973575) (lf 1140973575)) (node (lf 4094009357) (lf 8321925144) (lf 4094009357) (lf 4094009357)) (node (lf 102158438002440724053245970) (lf 12483264570) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 114362497499206) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46732801155093) (lf 107212853706780) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 102265050841116) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 6789032397843495747592) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 8560280143281303289912) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 10939760704) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 954855488301465640) (lf 138001260109995) (lf 138001260109995)) (node (lf 860261) (lf 91269397528596) (lf 860261) (lf 860261)) (lf 3522833))) (node (node (node (lf 11342520455) (lf 3162451) (lf 11342520455) (lf 11342520455)) (node (lf 100617059360903) (lf 927820696397660176) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 954865381221548084) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 114360618450986) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 61026049810471) (lf 13825064984) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045651) (lf 1008926169741606976) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 134154378182736) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691192343) (lf 878301994438541356) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 10469998620) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 101164197019656) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 127555966140476) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 1335420) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 954857684640104492) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 7305712375291212873748) (lf 7047274567) (lf 7047274567)) (lf 3490079)))) (node (node (node (node (lf 1335443) (lf 3227955) (lf 1335443) (lf 1335443)) (node (lf 1319063) (lf 756683904919994384) (lf 1319063) (lf 1319063)) (node (lf 1441222253865271328) (lf 954857686519414828) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 13282196226605860044840) (lf 115458653700116) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476885643) (lf 3539297) (lf 11476885643) (lf 11476885643)) (node (lf 127555698237606) (lf 92362466721816) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 963886874261880884) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679251) (lf 103366441533496) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233932) (lf 13086654488) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11289920813158069854226) (lf 756690503600504860) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1098999269653364932) (lf 14362312790) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554745) (lf 8117414167024857743410) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598984) (lf 116561319460916) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279119897) (lf 963862685005807656) (lf 66524279119897) (lf 66524279119897)) (node (lf 140752589652176) (lf 8560136001704948105224) (lf 140752589652176) (lf 140752589652176)) (node (lf 17249018081) (lf 134153707094086) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 6510092321) (lf 756683906530738192) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 8264961095818015064110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 114360350015526) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293049483) (lf 3375473) (lf 95118293049483) (lf 95118293049483)) (node (lf 129205167022219) (lf 11677319192) (lf 129205167022219) (lf 129205167022219)) (node (lf 1513271052884099088) (lf 12214730806) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2007157) (lf 1540156) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 89620667072540) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299827) (lf 819740897712701468) (lf 64325524299827) (lf 64325524299827)) (node (lf 135254360342678) (lf 1117005965608026190) (lf 135254360342678) (lf 135254360342678)) (node (lf 8389615675) (lf 7748515317645549535288) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 13087752250) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 113260972589096) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 120955675049996) (lf 1892547) (lf 1892547)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 1315106070263595012) (lf 79173159125008) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 15637995657) (lf 954858786836348974) (lf 15637995657) (lf 15637995657)) (node (lf 13429788191944845590572) (lf 107763280150566) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301723143) (lf 3506553) (lf 5301723143) (lf 5301723143)) (node (lf 103915460059277) (lf 100063074762776) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211795902611) (lf 1008908579434659898) (lf 118211795902611) (lf 118211795902611)) (node (lf 134706416615636) (lf 127556637229126) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 83418980840616371454885892) (lf 92369916002344) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424767508503) (lf 837755300919853084) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003407855819) (lf 7231790284410349322248) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 8560172059089269456956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 14227767363) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126003273486450842) (lf 8265123222106065813544) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852564549) (lf 101165002326036) (lf 7852564549) (lf 7852564549)) (lf 3424537))) (node (node (node (lf 11342585993) (lf 3293523) (lf 11342585993) (lf 11342585993)) (node (lf 8486285992611741450374) (lf 954842294161932304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416439435) (lf 524340) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 129753781469226) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 89619861766160) (lf 44531361882121) (lf 44531361882121)) (node (lf 1360147563759845390) (lf 15033171992) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327135158293) (lf 136347495825472) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 1802332) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659591) (lf 13087637548) (lf 5838659591) (lf 5838659591)) (node (lf 1107986675685179542) (lf 954848890426392604) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718556701) (lf 114358336749576) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 9003002003250161090620) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 1008919577168183374) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 819749694476828716) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 7231952420594004721684) (lf 16040927463) (lf 16040927463)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p33460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182418647f18fe2086a881c56b0a3d440601b8436a1ff179c31890fd8b7a1b62444c89d111120a646d8828a1f706ec10148d18d9e10dc42888d0a1f304ac57050f780b643bc13f472d8c1a181439650f58bda10fa879c05700c611b2183c787060e08a2878c0630c1e114a877c0ef01d6008a21bc423086d43b62df801704fd43ae3ce8594a1d337ac76081cf1b7d3f560e18fd4a1cf439c27f84fb1c21439e70f85071f0d13b621884ec9f1313fc7c44bbb838a038c1144ba78466227c0ed87ed908e1fb256cc23f17752a8644b88d991b623621c9c39315b22a8c1c78aa095b30e941ca8ba687270e9c1c983a315b143963028630a1c7015c7d8c03d01013e4e7168f9309fa3ec2570c423006e0574857843689db1aec2764aad95c22ab27b9c431085614927b0ce0d1ee613f47b04cb99daa37c427e8efc89db050c2764bbb8f3a165482e841c975710bc32685ce95e716fc00b828095c32b841d0838d17552b865dd839119712ab65708aad07162bca870c13909dd437e0078017010143760098080a1b7015c14050d98c1a18243c350d7855e0f7286ac431027213b2869c43109d943462fb804f0c3a01c4835c8af0f7b22443de50038492181413e481581b219d43cc84bb20d61a6c8018814a19f036417f50cd8c9a028c16350cb8f161b1c3b250c98482031408f50c798e23f8a862c5d50c39430e18590c18d0619fc2e74fe3810e0ab2643c47108da127c229480d85aa2032638cffd0f812b566bb80ff1b692b1e7f18ac715aa31a41d28c7095ab0e341ca8c86958f3f8c56a8ac7071e2b2a85fc7810ef61cca85ec78d0ec942ee35686b107c542e60198438a16f1ab435883dca16b024415644398bb610e2406c5db0c72108c0438033055a203421c485191222142859c5eb0db142c621181d1204e4144857c8530fbb20e43ee50ad8b7616f43a84fe98c1e3fa2855c15903b542a607484aca14f19d406c82fc9183239c47488c0a14b1e3c11f90a388021072850c7910835427e3cc84bb0b2d3f0e06280bf1f86016c011509d8846176c21a509b9ffa1fea84cc24501a5425e39087290f0d425604882aa903b238c40e4123982e1964696411d8246088408e509381d2046a848c5e10bba3e62847c14309e142363dc884aa11700b421a5089885a01740798452a10f0dac7f45085837a06e424250838cd6008c0db8228a10312ec25a8a66a0ff20ec83ec8f1102941ee1448dd4a0f323a43f450778d36400c43540d381ce0482067c0cf0012034a13fc24904fd41d604c84869fd309247f450738c92121c241801b0e8e173a838c5e70e4e18c2837c217020941b633a869aa0d719d413182fea01b03cc806506981321222833c74709c21592832c5e50c821992831c0e70239418611f905b20bf165c82ec8431137227444d505b847e107a82cc0411ffe008a82bc74503660f1a82ac5870b45414e3a78786841b1aec0a1832e8417082c10e820ca0a30d14283812b02bd413e1d08391196541362eb825ca09717f40288446a093027c2e085bf0b760b240df8022a08f0a24822c25b208701bc820c7fd0f7323943dc503f8082059281ec1370e6b01040fd81648e631cd43be8730a07722dc3ff50398526096a81bc7590cbd40d601380ff016540ce3d28848916716bc45988e3114140c601882db04bd40be1e88228a05b213445bc8d5116d40a60fa811101912036814880c8f5f1ebc46786d0a0571c1c0c5837c90c32184814c8e31091409e2ef80370a0e10e2812c4ff025a057a811c5e106a6097a810c707031614fa80fc15f10021f6e45e87daa03b1c743918786a0371f8444e88de82df088410f830f0f0a0dfa0b4c16f001605a280cc097019140462179010a02f181414b837100be0a0280acfff02c9404e31b865ea02319340518486a01f1d341ee45ad8b5a186a7ffc135026608a2403cfff100d403634284aca0171a142584fc383c607bc05f822902660924065802303c607bc7e1500980c2008a7efc24d1fbd401e405885d91222172802c7790d3623bc801c8f1117d215647188608f4b1e9442a500190aa3ffe47188a890cf10ac4334ffd91c62032431c85710c521f63d7887c915717dc22247a98f5222aa410c7af1041215e3d488569ff71ecc4094ff990c2238c4594ff78f1a1a6a404c8e51011219e2f7851d087d1ece3d988669feb1e4c38a4ff391c6201a417c80711c620ba40fc81f101f23544074ff191321f4e46387d28cd706140c480228ccf19ac2d986669fdf061c0c180229fdb06f42b24feb81b2041a7f4c06305013f9e09b832e9fcb01cc03c80228dc30ac418646db8dc216d436d4fe39fc63f941cf838915b13f967f18cb9070e2bca7f1c39b070a0e645704fe19b620b6c73f43ef87de332a7efc1370d620cba7eec21f044608227edc1b9037a12227e7c1bb03723f3a0f3c1e703e608a27ecc221044a08227ebc36b075d3f2e12485bd064e0a0a78ccf191fae3f2a78acf15068e0cd478d4fd786960cd47904fd58ef60ad41f04f19868e3c627e6c3471f993f4e1a18e8c9fa3151c4f44fcb9e323f2a7e7c137004617241984f1986a20cec78c4fcd86a23aca7e5cf1306863cf27e4ce9b0d223a627e3c399073624da78acf1506763cda7e2c05b1f87017c1144fc1808610fa7dfc04102d935560158035006235527dec23f0835) (ReplayFast.packedGroup 6 0x45d63d88812829b05348ba51ed8f52212a8f5c3df07b61d34162411b84163f64104811b007a01d40dc51e9808643c28f3c74d056e0f828f2c03d212a008a8f1cf7b1c12141c7ad51e1a12a02028efd1130b29477607082a92355476e1128120a3b31f7c41f841ea3af19342565133847e44ca8eac13702d5474e2d985c30db923b616282c10c9a23b28dec2b5237947464438896a39f01b408351cd883a07748e5c7eb1085472606d8104a38f460c21b51c58ce6036c82351c38442169a8e0c78322c146fe44288930b3146f61928022a10703048415195835246520dcc1b70372008a8cac3f7232946ee0bb819ea3730dd419747f38fa61fca8dbc8bf0d3146d6033846ca36706dc0b08206a35319d406c8893113241f43e988c5214e46a408248b98f9622e28d8c6ff0f0d46be33c8494a35b1ad43c351ab8cf20bf28d4c2d50d31469e30e91a58f521ff23d9c7b30fe9468e01980b6a343192c164519f8e9a0f828cec4030f2210728cdc0d9020946662be878f0b2d465e44c88c50fa6224c83e80d90cea41b4867828d020d465639f83c8a32708fc3ce8598a3231e448c7c41d231b1d9c8c5c8cf107944968928698a20f1664883819ea3130dfc56351878f5222d28c2c309061e19fc1635183900a214a8c0cff10b3101e603c80c3023945fe20d9123033d45f67f7837ea2f701fc08e517981c2125a8bbc74f0ad145d60d281daa2e70b9408e5171818602f4011516f8dea0604299516d897644ca898c673226145ae02080caa2d3107489c8104a2cb1d248b2516781ca04828b2c1bf06520f8a8afc67522bd458e0739161855e0c328afd141111744ac34c47e791161f9a476c1c70acd1fc683c87f08fdb1fb4476515d81d204823a2c1b30e8a0f228adc2c905d5456607390c8a2af015c13f506fa0de07728aac60504fd454e0bc819ea2a3090c2d3514f837a159a8a6c6730929452e112811aa29306ac2bb85538e7a154a8a3d03b0cbd451683e82fca287071c3a785668ee31124257869d8f0a150234bc69d0ee21a5a8a0c231227544fe89a913d9086226c2cc513b8f36107289cc7d5108544de073830ca26b1e7420e51338f3a417c20e513181b61252897c8c50d3544b604c80d0a257211446551298992449e12285a6a24b44742cc51238fc2210a890c2430b45447e2cb911d9136232288dc86b0f994466342830ca1cf19e417f4cb9a1ce32e281bc107206e1a6a88bc87d109d442e43b910aa22b1cf42a85113919e2252888d09f220b3fc408350f79086226c87550b182f2066a84ac05300aa08a2845c7b10fe941ce2f28630a0a3086c4525047820a1a6481bc7d7119540a6008808091a3177c4685023889215027f5c0db020d3f3e3c7857d0b293f0e0a186bb06612ab6003801302d923ee053811c91f31d942ec876691ef01047e148f58bd61982479c249220923c6015904691df092487b48e98f2a1652473c5d9206d23961268fce87270e4c5564439884610e2471c4232115236e01b90b091ab18ec84a48ab884a22aa463c0352045227601d9028912310bc839488f806e4142423c23b1fd5111e212844688f3109c23c4435884610d226bc42909ad1116212844489ab10a426a47ef908e1fba422c847108920b6423882c9037211c40d47e3908e1f8a3ebc8470fad086e44e821a8fd722743f5486f913a21ba41cc89d111d1f5644e87d48fc322743f0400590720012402c83910091f2e41c87ca8f7f20e43df48239072208a3d8c8910f6121d644888748f9322443e4487f912221fa462c8c7118921b6463886c904b236c412488791b6221a467c8e911cd2236474888c910723a4441483391d220ca450c8f111411ed647887b4911723c4445488591e22212435c8f110d520c64788830904f23c441348bd917a233a0dac8d5036921ce46a887290cb235443247c591aa1f1233dc8e50cf51fde47187f68f47238c3d1487791c621da3bcc8f70ef122ee47d8778914f23cc3bc48a591f21de2451c8f50ef1228647787788cf722ec33d45af914a16ba3fcc8a30b5d1fde45085ae8feb229c2d7421b8fee086a3f9c7f504351fbe3fc821a8fcb1fcc10d47b58fde086a0dac7e5036900163da80048f631ec400247ad8f5a00123d5c7ab00091e9e3d380048f471e8c00247e98466165c44a88e90fd206a40ed88e70e7e1d9444988f110620d141e350f5808a146421f447b884e11ea23bc42708ed136621484d8a1e310ac87a50eb847e43aa86dc24921b53f062158fc09757092c5d550e188624382843c60f210d427e11e909ea0b71e7482d50b58c7642d2842c42f2109423e35d908ea0d310bc83450278846409a818c5dd206141561219054a0eb10bc83a504b884a412a160c24b05810b1612582c48587092c161443f885610fa245c42f091512162178484890710bc2414fe7849a3f9a274c43109d10a06124828084fb092413e428384920a0a163c24b058d0cae126832a865f093419744f1886213c2275c43109d509ee124827a86670934199432d849a0cb2198c24d06610b2612582c888a710b42294487885e121a244c42f091113be21884ee9fb710bc7ed50cd885a43c2579c24b219917362e68af2841b093410650178492405a433c04510cd443e2f386d8a21b048402d827ea217233436751098336441e44b87df91b61f7a882c27b0502)) (q (ReplayFast.packedGroup 6 0x1eaa9cdc79b083144be8978840a733462c3b2539786ae0ec29cac36b0759423e218908ea7271e3c3b553918e9e071c1f0538f88060fdc572518f8f221cf48c7526b84920a7a54bca9724d62a629c6d1ed0c35452e10e914aa7170dac7e5832ea71301441344d5d8c0a4d9a3edc34306a635720e7c2d7039d1f1e3ed87c6a70f0f2c1b5832aa70b151c68953838596199a9c0c6430cc9407e2de8280839f0d3c0e7901f04bd4dfe3208486a6fb0b149bdc5bb04fd4de63268488a65b17449969377a34a096a9bac08901654dce2c481bd0b214dc62c4859126df06f42b4465d8c6e1a4432e536da0420cba9b5c5f7009e11129b4c0890c6e11e242dc4d910b622aa7f1c63905aa3f8a9b3c36b050148d62fc9234a6cb17dc30e480990121e9a9b1c36b065d4d863ee815c8a871c1c2a1535f88a601642384d598072097a408c031005635622d5c035077204ac15688111ffa20843fd83210b56097a9aec04102da4d6e00c80d0a22f445c21b53598f2e106c9abd3430e294d5600c80cca6a71784350825d063e20743fd5351a33a1ed441d51cd846247329a7c1310d5213629a6d2f111494d2e2f586dea6930fb45f853478bd64b1a9a2c7970e2a107c9a1c84511c14d063cb841ea67f1944174533d8f461f6299dc6390cb94ce600880cca66f002c00c80caa66b006419553338b860cb2998c2db04b5239e31c88e6a65f40ec32e532d8bee4cae348861aa65301bc835861aa64f17dc30d532590c611e2409c8130f924b32991c51d02d54c8612e918308694c7e0fd80d0a63b00b421b908d00dd4c6e17882e70c860b2298cc85d0fe94b9e16192e705814c5e2dd8660a62b07fc0b353138b861982988c17924ce4ac680d819a8daf17ac36b4b93a5622e4a87cc50721f14c1601c930504b94c3e0278070a61b16f413e530b8b861b62984c6af027214548695307800e004c0b553058ffa1ea495d51c7a38e0972981c32d065616f4980c01305054bfe04b82c8a5fb080417452fb810e02ca97cc64d01460b228ffd1ff0c394bde003843ea34f469c66052f5801610fa979c8890a65469e1c6839519d921e626b861d0f5221e242dc87d10b541362eb91a720994106820825aa5834b0430e52f181c2086a977c8570f4d4bb63fd87a5115521fe43f8802a5d71ec440152e98c1e018c14152e78b76004414150138bba097c81d9012a5cb004406552e3a396076a970c5e921e94b7e04492dd90061f2405b52db8932404296cc0910c7611ea96bc089016d4b562f785171f814b4e3208660a5a317a47e052cf8d620cb263ec3eb18f94b3604380b6a59700640b552c98bce1b72963c6af0dbd4b162f692b296832d0c5a083ed16994b0e04b82c0a5831c2c1d752bf8bee4af60278446a57717dc86252b9827205aa95bc25f0d9e4ad645e8800a56700fc21f52b1a5620e2c1c88acaa5632a7c1c68b96a55f015c13d52ad87fa4282955c73f11414aa61f681810dea0c541c2836721424a9e413883aa54b1e6c8b4c23b22d14a8e42288baa543460c12d529f8496092418551ad8d7246b294ec73f0ecd1b8601190ef0dc14a6e186830f056609c42e752998efa150294bc5a7044212b2905c613241611b28d7c0e1235d4a5637481790a654026114813d20114a4e0e3874f0ac9444e3c79112a5231e7c397528f81c60394011528d8b0e4a2e3cf9120a27344e420f528983524a1e39f83c6a50b1c141c051c9847a12dc8e452838dea06041b4528182f21ba4298527f9aee0a4c757527d8b3249dc416889ea4f7343c25a8d30a4f319ac2a05059812e092c82c5277872a05dc3758368a4eb0b6c6e0527385b636d2091c1231a5149c62868568a4df3c0c16d8dbca4db19643b545438316150a935c56f153549a611c819ea4cf1ba438a413d828204f4114526589c61632931c4db0a754986582857d1529497e3ca91078472441a92ec0070022034292dc73d0ae642f292bc23724ad496612185870b41495e1fe87910732106a92ac1bb0451494e0dd83e0a4a315e456c51b99f9646e2927c26d0621475e162867d23ad493634280f3095d492e6db82cf1ce148560c09214a493116422b82a6a48f07c47ff5245a4423c6289ac23f2269490e5388d2b097634ba920c51d0db948fe35886dca47b08ec853879b20fa20ec20f523b835615d485551b7914246da837c22f0faa1fac8374ff19fe204128e2c799047a47123f9c7f30209460611e9181020d48e601d80c8a46f136c29f5229a45207041955235809a09aa90bc685242d48ce1848227070148a61069229065948c632582c6a45f054411681daa45b1cf43b35205a40a076a915c3431b1148a635c8564a44f060c1bc522590da22620dbc1b702c20812911c31520ad488609b832aa43f062c2a051138b2a444c3b2521d86ce20b445d521ba1de0c3a90cc431085e158a90bc0f3061d485637a8366a42740345799118a423004c0b2520f8f1a08bc32c80af208d48360e08228a417019c083511ba236041a904c77d0efe47f2903c7ed03b948163f58836a40719d413090cea40301342fc908aa033010480c47e98afa1fa28ffc7a90ff147ee136830b06121e148fd47b3892e12542fb87b308f547f6136830f23f7089c1bf51f989b640823e1c8570f8547de0d683c6a3eb0abc88cc0f3223147ce05991f18f96214a8f7c2ad009a) (q (ReplayFast.packedGroup 6 0x1c52a63c18b06fd531601c825c9b1700e46c553898bfa4e22a61c21f0b4d3cbe71383411e5d528609f94a0a54308c420190a0911b223441e4d8ba54251026b1c1ab240e48b23edc151032d083e3ed8d630682362a0efc1df041e07820d0c03504b506760d082110339530610a81daa97b0d4ca5e54bf905250a2a5ec507275d1fa63c787e8a97743348448308a973327452e84b7195952de5638eaaa96b080420a54b38f2e45faa58c05f050145fe11b917e8193025406454af81320332a56cfc3070152ae68b86591a3552a632c8ceea94f071c1f154a580c609faa44c05f2911528e32c8bcca9031e0c3bf8785202e0c1a075c0eb2901201e403861aa54f1e5c11b92a68fc308dc1e8c41b26861c620dac6c724cd055611283d10611023e363878b01b608d438a88df11ae1f84437821b255622840cd819f092a04a4047873d02a2055403481b50f5552861e68330a93f1f7c41488d92852066c1a28714a93b1edc037549b8efe1e1439954998f161b1c38a54978dd605dc828549580ae01541c054938f2a524611c8598a91f131409040c983d20322a46c177220d522e0a8931090bb202c42e904aa9130dc414054878efe1e1439583aea90b02540f480d0a63b013c98e52a7a4ee4a9c20d43d187a2027c8c25475846e51d2a41c1ff02d1520604b8308a8ff08042945109a2121662a3ec19b042a075aa3dc23f28e91d063a0847aa8f3089c08c5477a1d641747de54758f3a44f47de5473a0d601baa38c04f211951be34284caa8db1c447dc546b8b0e132aa34c13d09e1519e3bf87850e554e7e136837e81730e9455b40b589364042000c0b9000202d2846c02d211942e6019939f21714236037908d11c533fe07383088d2722644628692962f33fca33839b07322c5aa33cc9728cb0e945694cff99fe32141cf8af0a8c70c0c343546181ce517e1208120a8bb025c066454d81121532a2dcc1d18060fb46035459843a089408c545782760cba9a4c3e124a6070c0684bef97fa4d245f754558226514e01d80cca8a30904101544f893641d2a26c6a102560c829c6d38d0869512e1208118a7f304ac9fc544991ae1c5247bc5b50b620dac9b38013066516ae12488f6867b0cf42d546e1a53e1b8294dd0c125353c9e11d8f269a8700c46a146cd8bb21b32995c5d126554d4e1a19352839f00c40e753058baa4c128dcc05f237149d693a8f0ca4db1e3493651c5897247128afc79b22bd1fa61f987e8a83b17fca0e4ff1847a3fc29d7c5e3275d4cc60189330a20317548805447806610da32ec5d10cb9466e11d919aa2db08f48b654418bc65102a19c2d5286551162869346a837061ca0d544387fe450281cc02b207148d61469234902300e4408528987ee4a228cec231233946661199198a173108c85c4fbd8f3a3ef2a20c039086950fe10e8225023d50f6126824b28771044a1cc41503760f8aa1bc5d511c544b6021912ca86b2efc25b8bc6a867021ca18c639055550be2aa8488a85b4614160411b8482046a90fc707243d50ae2ff86010f0d50962c29424a8531bac1b35427812e024c186542589b63fb2a11c019001604540fb80caa843090c2d0541f8446087c102541d8c7a17942e7405d80ba08a2a0dc27306fd506677794179b0203fc6de5415869e0cec6fc4f27882e41fc8674e19848203941144df79bee0d0c1a08e189bef37dc1a98f26a82746b4198541181d208a2498c237033524be49789310b9d2876118823b046e2872a07d40f282232040a88aeca82305640a98acaa81f2a4c5a1815716c550361f383eb1691502e18a8354a81319f42e74ff181b212ec7f8909ea0c31e7483054078cb21e3434c540581b612e4a01c673092d1576050855d09114ebe01c93aea803025c16353ff8466076a9fec79524cd4fee2478d0aa7f31a8418f51bf8f2a08e48df9280a7ef1abc27853f591b21c529f9c6b126c54cb635886d89a870b6c9964d37a4ce221644288d694fb34dc6a184b714f94fc646393efa13623529f6c85d10054fae2f78fc0a7d30dac7f353e789fe1b3a570c037086e212440e812b063e49dc57052b5a56a09729f2c29521b54f8e2e185b50cd1471e01c91c6a7c3025c16253df8f7e217a9c2c4f527094f761b5832ca7b70cbc1f153d987324f5e0cd93d5a246106a862d1ed21891b363ac86cc91cf108c28088e7205a42e29e9c01902c94f461b5827a91e3013447853cf90a61f2c97d53cd826e05929e5c48f10f94f268f68436a78f00f486e816aa073175c81c53c58bae096a9e1c63b0fed43de11f879d21ee107a9e0d1f108694efe2ea82930c391eb625b80db23011536213934f02621eb22a5c54d0a9641429dec04521e14d3e2a3934ea7771ac49dcc137066135662f18d5888734b348f8843890fb01442fe84448f5b21f43d653b78f5621949b453b595421c6297ac17904721e3c8848594909f16d497a47af8f5e213a9d9cc93168a15c464853b18bda43d29d7c43723063562473c2d511cd4d869b08852a75b0edc20953ab8d620cc206fc4b51601037606e80df0f454ea68c58762962b0f2c2084b118796103a587c039254210da54bca97162a2c3c2be8b10962b15c42bb8b14a35703848d553a7a23a165a845c12d0d3e422a9d2c7c50f754e8e3cd8673047612e49d0d12f083d447688e869aa73f47c49ba539d8f8a) (ReplayFast.packedGroup 6 0x50a410a83c687870c4c1e156038d8a15e488956018b064482affc3f3199157f6363934324ad57ee1fd8e08a6874d0c38b55f9a6865262afbc24b05cd023e1cf86e902f2023a667c3fd199d57d610f85a287e30fc41f98b66abe7160c8a755f18076032a3f6c4090fd907860a881e0aae755cc67755ef854e0dc415055eda686499aaf5c3af1c0528be11b822d145d57a636d8e2a9e2718f43304dfd9bfa0d0478955e7847e1662af2c1bb081a0f7a667c3f3199d578eae78022a76b1e549da55e1a66e40faaefc1f5048d5776224921eabb7050c27755d991b2575e45087530e250f46375838f07a1575625d8ceaa8fb08b40a8947ca7af05449eb821503ad41068208070aba704e428f55d1801a006c06552e5800e4b928efc57d23bd573e09d94d0ab9b0ad405255cb848a03a4263811eab930df414a8380ab8f027cad455c5807200d470855c3a0420eba5b2cb65199a0fdc67e4b57ab862ddc1f68b56ab8753c41f58cd6ab8305dc1b255bf82a23822adecff3246956deadb8568ab771ac419755b981d212aa67cc7950f2e33e21e8c79707a156de2b384e30b2156d60728064ab671e0c16f83df2b5156c620693b8a08b00ac82247e18f2e1f82ad7c05f2b2d56b611f823304722a4aad5c41305d13c8e7c883431e4556a632382c8ab3f09040628118a8f3087ca3c555781ca061c03252798b62567a7e3c0150022001c1398fef00c9275679e8dfd068a3c4a4cad53124f124964928fc7192e0e9448f4925932a27541cf892496bf0f9c1fd83fd16bd503610f955696b7503466f8b5b081231e2ad3c2eb05e210341644a99846e08c411f8a98ab4b2bbc1168b64ab4705e49eb55818d625602ab1c24b05d5321e643860708d907861fd956323960782ad0cceb19d212d4670559f8b661a1aacec5771a41566e2ed908c83af08c41fd95632396075aacccb37080630e25aecb5d16960fac63d4b5d87f60f9c5ae4b3d87f60ff459e55978f061dfcac4559587c6104aac9c645090d55d604a8093045150d6a1a8a4082ab0c0c1828154a05f55d4a8e902eab23001c00480f4ab1f04fc1e6832aab1b0c5490a558b813e08a2ac4d0d90505561e309846c8bff17fc30482a4ab0b078c06851db843a476aac1d52f0a3d5606a978524aaff08941f1556f872a55baaaac21f2aa955f61d2955aaaf705c41c055798356086aa47c0e900fe523a3f6c73d0aee06ac3f655778ade3242abac647058526060bc86e9073e2602ab9c57719cd55be3c5956eaae3196464c556f845a054cab6c6c5256155ae0a98b9caa0f05e4a5944e18b0a1382a4fc1770dd6527aa60c57b29814ed6a8386e9276955a62b58526a467092c124824d24654d7e9af8468aacf0104068556590de210aab1c23107f6106aab0c2490539557e11e84b70b3154262bc9508aabb16f42e18686a51305441fd822d2512106aaadc153046e100c2bf90a1251320fc42187df0fd64a223f6c1db0fda432a958c1770dd64ac2aacc6d91e3152fe1be837b030e09fa3f2d4bf0fc9555e1138120aaab089c08f554daa9a0e029abc3a524ae1b1c9ab555380ce065a26ec4dd0a7d554629d851108d9553e0b48e08aa9b088c1f1554b889214eaa88c1ab2a2248b2aa4c249049a0deaaa3c64727c155167e19020a98308b42ca8897112a1f7c83c9289a982066a902d28907ee06a490255438056410c81c55418c7a1992a04c681281154fe3bf87850c5e1caaa9ec78b0d8a1c52a9dc39927ad2cbe2048b2e89c313847f65539899201fc84c53d7846e4f5a4c0c1570d924ac24bbc431085a26042a18976aa6f09b41d594c6a7af05441fd93d6aa6b09b41d582a4aa6743342375531886210b429d552f849a10c435d85ce8d3b087c34e416f84da05baa96c77f0f0a54ae31787329313246c48e85ce930f261c4c485ce8edf114c236471b8496092467f47178e361dbc38b55298dd21c62a93c4dd0a7554962e7952389ba4082a90c0f50451547e1cc8c96a9df1504a77853aaa3b026c162551b9a661b2464c551982ae2c8aa8bcbc102ae2e62a8ac15702a62cdaa89c73d03561d94a88c7ed03b5543e0bc917eaa1b1b2c64b43c58e7e0f12a85c401074a428294ec5eb0e55477e8ef929ca9f7236446794faa8eb0e94a3a54fb8d8e53eaa84c3fd28ed44368ab910ca7eb054c0ef539da73a02da958d2b10e2923ae9fa88eaaa0f1e542cc55058032004c07a550383160e029ffc151081246642be8897112a1f7c83c8199042a4ffaa1ac59328694e4e8ef93928a630604298518581d64612a80d5032a022d2aa81c15102a6328aa80c15716fd53fe03382a0974f2e9c2cb54fd847208d452253df809e4afc9ef806ea9f71d8c3b98714a9f30164255485d90ba4e22a7bc3b51d5553d610e8564899f133c29854f384825042a78c57d080651daa77c18509dd53b6220921ea9d7088c1c054e982ee50a23d3c7b90f4d539e2b385610382434a82fc79d20be3ef293ec79524f953968918930a4fb08e493e54e38f321662a6fc2a104da537aa70c82906d1537e1d782a682ab055411454dd809e51cc99354db9ffe0632a6cc3d50451535e37583950e3153562248686a9a71e7488353d5846e05441fd93d50339534609f8228a99f09b41d754cd8ea62282a65c1c7037e13ba9f7d3ef04b553260159039009e410a80dc19f2036)))) (q (q (ReplayFast.packedGroup 6 0x1582b69c6410b9d5aae3cf96aaada3160ca1056cf8a1e4382b66c099004521fe3d292be89ab21fc26a56cb9ffa023415681ad0f450c7e354831e88f718dc23d51d1a9c6474429956c98afa100c8b656c78f32165a64dc4bb0972326a82fc23f20bd1f962f593132165049e094812702561f92b62c6fd0f0d4de60519378a6ab002c9aa56c3801a006c06656c19f8a0a0a6fac353068637d284dd09b04bd5afe3818540a4630f4c91856bda35a0cb295bc5e1256d03be0778280aa1b1b14a8656bb85be033ab5cc6b70d661e1ab5bcd1b191a1b1c68c56b58c0a0a02b59c22d045e288aaf6c8731099448e35686ab0f0d439e39386daa14708ec3cb95ed083d216e834874d0c9a0f82352c23b21451a3607090e68a931e7411f841f107e236437487191086226c2cc969f02f2448c1d286e90f3a08fc25a868d21ee107c41f883b0fbe221c4508931252a4a043528549025a013c42d5123874a448a455c83f1086221c44d92952abe4c9c80088aaad631be437b85cead430e84b5046998ce612e434c56af84da0a7ab51c23b2d455ab611d80db0f3619cc25c9036a95b1c1ca5656ab8df61caab54c6fb2d4f11248118227095d5a9611d806d2d4744e408356a180da448e934912320b55a7e0bc86e90f2e107c41f87df110e2364498928109fe1c52b4ec44908dd5a6e891961ead2b1e64b4a569988924932b4bc7770d355a5611e84bb0b315a4e1d2905aad23006c244568f9e2e0d0c7aa568d8df61502273c4e70ad15a2e1cc93d4ad131e7cb32c4c30b3d460e8c182912cc95a1e3058786867f3c1419f8e96ad0b1e7c2d15683a53e008c8778057061d0c461248310ad0308ecb1d53f78a524fdc290567f87e60ff4665567d847610729a1c6cb0ae63dfa63bd1390209302611d934287df0fbc6048bf707ce3012604c3f907d231da1f7cc0907de32029add35b1d995936b268ecf1e16141c6f54ecb8a063b2ab3dc619274559e625c92a4a307460c7574efb9d9e3bec27e8deaacef0ff43c8939924ad59d631f8662aa8b551481554ad8316487c81094a529594bfe97f82e8ace71dec3c0872aa27b08fc89e56718f3e169a445c79b11161062b37c5e50b7618fc84b8630a5d74bac12c41d583a207546f0566d8bda19825b2cb1f177a0fdc5d64b5b96b62d92b35c3032ca159a63cc878f1a0146e609d91b8a8c7191ca3156278ca2589a517c235145d137637f84dc99f31e4c67c55378dfa54daa74c39529d1549e37f9526a2f319e48bc53318bba4cc2b0bc79f225113863a384e0a98f1c1ca6354a58c1e5292a27c645289d482e348920aa01310b48044c87ac2e321ab33c3a1180d45068a094e2accb0a1c7225183851638da818ceb11d4236d4a209183206138067009663acca598c676566587460e9c57445a5848a16929e7d3cf0869598e1d08b02acc30a2c723565f981e305c25a8c18ac43301cb108b30acbb4ebc764565b9e0259661458e40acaf1794332564b9cf23c146f48dbd2c963b92b2ac19f2ca7448c20b565180ae58d2b27c2230ac94c862f180392641370667183ff16d536be6e0828b1b5d3f867f08ec2ac7f58fc5e4564dac9a37c42808de2ac9b14142818ed4ac970b3c9f856499de60a2c71f4fe1851638e2743cfe11d0d591e118961a9ccf039c08c4d6d9ada0a4c1448e66ac7b58f4b0f511f8f32447c34c561bac36587a349c7990d26165aa31c60928c559162eb804f04b9590e5528bb3071a2ea2b20cf0d0526361ab1fcbc7096a2efa743ce87059e374224fc607093e1a1ab1ed12b0d2958ee89d961ba256586a599cc0916660fac6024d6d9ada0a2c6d34e059a2e345425a8d049c032a945e583a5176537fe6ff8e0509f63802b1cc28f1ac939566ac9183288136562f08f109adf175c7dd4d679caa359c14882871add359e6b38d949cab0a3c14982891ca958de2eb85dd0bc63e52b1ac60904fd3d3e78885071bdd359e1458d669e8b0a2c8264f3f9e7e141c27e8f4e9e7f3d1427f8f3eac570a24b1556339cf20b44781535b9e0a141c6f44e5b852236126cfc00b26b51b4634f86d09ad3396c6cf828b1ad1396e14482931cb511e64308478a0870a2482156319b020a24720562f8c324d0a9d3cd811e020a347204e519b020a4c7804d8f8f324e9a6b5cd8f051e35aa6c7ce510512363ab16c67d20d256e26b5c2871ad558ae026825c9fc30b447f05043809a177412ec02b20860972af1c24d2bc558a601b850711a1576e35d95da9abf00d46af56278bb64242b12c2db1b754fee7818edb1e023bbc772869127f5588eb1182d9059a39faad2c6470d0d2a6654c95a4ac4739c41688ec4a2831e6488e512f8f3644bc8a052b1872a4ac2ad6c237074a587aad2d5ad2b4958861f583ff18054d0e3cb9343083d3886006801b01a1384e71084fb1c25587e3cd841eac3b3b346c5c5e31b154d4e0959352ac371e6c34c53859dfe3b3477293851df1066611b8198a27b44f482d56199d563c043888f04a24b1e64892513f847e1e7489f46958f361a52296c6e90a59585e216842b08d95856216842b08d5584e15880bd05d5584615781bb081a0f82b07c73d035615dc2a8560d8862003c21580212c1705942905609a46e1632adbc1c12b6d581e93c8f12aa674084a9954d58c0e5352b02ce0306823c5aae3c6470592571c04d8228878f) (ReplayFast.packedGroup 6 0x23f2be1c5b70b8a1992506c42b086232e24ddc9bb0a862832be0c42d085e1314adc557983fe14927b9c1651ee537eeabc8dfaa39f08d48e750378f26036c25c86730c3240dabdfc37305011fc60bb87f1245d5ef611e9124940f15bc4f449518ce644924a7c94f0afe15f4503494f929e15e44a857bb8d0a10b421780f309615ee6111821f040d3ed637d95309f5b3eb47c684fb1f695ede21584311df55ed60de9218a01703cc8055225a44a2f1a63ec40316812d7e5a08b5f18f95ece2bf8b70ac070fb4b01578f9e960d1c7b75609855e5e3aaf6cc7b190a32c41f6905eab9b58242c844bfabda12fa87dc40d21f556462509590a44b2c84a788bcc976b070cae64ba7846615c45d34b8d971a48945da57b18c960f4c16457afa94a596abd6c5570ea148969129178af570914b3857a98c7a18fc3c3526982ee0e5493457a7aaea548298bc5b1262d2c3e2f18b0ea7271b2c9c94df99c560d0c6fc57a5a182173c321830ca72715e49c957a383720904114811f01763fbabd0c63d0c8644dabcfd00d2e195e7639585f10ef61af45d5579b83fa5082bcad2172b265e52985c5b326155e66909970caf2f0af433f9136af2b40441854cd18f3e454256fcadf19a20e341c38c84af27137cbc8c1852edd5e3e20982f0af1b1abc277551781360274327546da8da3eda572caf507e62b92668cad3070a2bc265bc40919a131bea8b8aa495bf31bc56f8399196d37366e684fb1ba55e2e32583deaf130b2c066460b8c161bec229448b88a616ec24557878dfa0e02bc2c5910b1a5e0e2aa8524a4cb49942c855b7ab6e1632bc0c51b29050ace2e182b2aa4b10b42279524aeff03a40718486aefb1a84190538d8baa17e49c6577ba84e0342bbcc2f1012e0ba2b41d4272d05471e2f191c6aeef1e7cbbac6fb0e655dce073830eaee305a46f5576f8df614fabb6c2d905ae370aa81c7072a053a7674e83411be1431686294369027204c7f1576b88921314b6f5769856e5d9e3a683e285670acc861570dae1a4332badc50d2eb54dee244976326f55d96324855b09115d8e9bc911909095d8604e849d09095d7e140900300b60c32baec5ef0dbd5d6e35797598aaa13baabcc34306a20d4c6f94dfb9bf60d041a78f209bf7383419d8dfa9ff309b4187465f81b608c4b0f93a3108655e442088c5108621bc3ea879b04761a6433980db0ba212540828637015e02a432f8ff908f55d5e1c6961a9ac715dc6b156f38b665bcabaac38d2375532614994c896ab14740b44b4196822d7c1f88b54aea717943304333a35a0ccaba8c5b50cc15d3e25c963aae9b14a4a178524ae9707042718562ae93145cb4bc5ef087d084e1e683328213090410341038206084c08447198f2620fc42088d9118a5a5c38c574782ee1fba441caff01bf037c57b45098b2a14244418894ae8b1e440d58577239959e606d9678ae8708ec88dc0db22365012ba0c5b10b7a1b7a9cbc70b272d0f1e1f983c6a28b084c8a288beae7f0b04ac5c09b2b155cf614382891aed58e6b1c8e36ae771bf439956b78cea46a63cc96950976447279fc7992d2a12ec8d44dff9e7e37faa8dc5bb0b860cc4a5f550dad6e5434a8d492b9396271c01149279256249c0115739ae72547c581573987360e9456651d9846e476218fc131063d59463c2965106fd5cde3208488ad3f08dcb4f573595d232cc1c38c7eae67189431585cea9b7536c11457318b8e16e4334572fa3e202c2b96d72d183a0fb4601572d88020fa466b572b84963a1c4be5729ae3a3c0ab93d7112ac53c96a98853f045204e49474df59bea3c941a08e149e87178c2eb8f429f77176c2ea85df1f755c960198434ae4700cc84e57218bca5c6c330571f9e823d3427e8e02a9ef3804a7b571da9563042b8dc5bb0b6618c2b8cc48f08f15c5e2df85b70c615c562e085b90c615c4e1d983931d555c462e385b90cc15c3e2e285b70cc102e660380b918350c461258310ae1b40847f4570ba43e5294a63570987360ff43638354a9a3060ca6897078dfa0df2404c1b9040509a64048268a65f177499793308c3717e430d53fd807a05aa512c23704762892455c83f11b2221c3ef83a5047e5bf43ca929502f254a49fe96a124d2174c02788aa83ab18e432f41d383aa36ac0e98db6a56b2dac68d857d1a291f1e3e3815ca3e747cc471447988f25102368c5e1256a1b4298fc041263d53ee3c8839b214220fca7d883ca7271e3c9c957058bda4b4ab81c04301955c067fe82aa904f175c1499039234a4d921e3c389062a1bac39f83c711ae52621e3c82710620f1ab7fc57d0466444ab7ed69520ba587ab7dcbb30f362f22b7cc6fb0a755bde0ab823903355bd636a86d30b9d4f4e12080c5041107160e293d2ad9b00ecb6656f38b861b7ab78d6e12da6159a903d2070ec95bbe12285a0addb462c20e56eb82a23282b74d6e10b9e11f42b356e7838e1d3c1ef41e187320782811c6fb20454ace23492b308dd5b4e21785eb2da55a9e3bf877d2d4d5b96022843ea7a70704011526380124f4a240c4db2a4e498c29e87810e06088c33585cf090215a2b71c53d0a76089c3c284aea1270904849518da31a106ab48d6910b9d45de0e39176adc31d1c3a585ceadbf03a425756dd801a007c0b356db8c021bfc2e756d98086026406556d78f3e167ab6ac63f0c82)) (q (ReplayFast.packedGroup 6 0x17142df8973123a261c4a79356937739bc1678db49343272c1fe840112e5267e11e910492ff039c7fc49778f1e1a9482e955e92db1614bda496b8596005a4a7c6e90dd625da4a6c6eb29d25df438a492d885a10c40bc8177137523f633c934c91a719ccba748d19b163a8240fc6a9103d230e3cd869a8d2708cc25a86730d251b3e201922f2396495a27dd2e32cf910be1448d7483b708c40d581da86b31cf43c887648643178ca23431f8dfa4a4212bc0af2399095673c82cf1b79059e27a8ef8826300e42f189e480a30d6412a8051026210ac2188c97133e3ed429089a1028e26b4b06891f2f6a4a344d188fd134d04c6010800f09e605ac2158431129e5edc27c8eca80a3095c00b843100a20b5c018896d0bc623442798a0d29063dc427d8f7a80a310c412b894d125a095400b82cb118600742e28421085616fc216842f02ce01447c08f831f0e3e4409885e10d9e233440e831f06420d5c1db93e5058e397c74285fd278501462f1803900a1059e010842b001e10c42798a0d02ce07f46e68dc880a310c44a6892d04aa005c16588c3003a1714210842b0b7e10b421788d11f023e0c7c38f9102621b3c46688d3103a0c7c1908357076e4f941638e5f00a23a12468c431129a10dc4248853103a23424a6c6a90d423eba468c92d04aa005c16588c3003a171421085bf085a10bc21888d11f463ebc7cf8131063e0c841ab83b727ca0b1c7328e8900a301440488004925b09541ac842b08623d047a68f5500721aa427d88d084af095c1ac8eaa84af008400789db04aa37a42188c97129a1c9c77c8255118610ac2df842d1d9a3b6c78093052202596c42493e5103a0d5c18f425586b2005c2e485b7085610b412a833b049e095c1a0834313d225fc4b5892d1c22380c70b894d0db21c9c71393c9257525ae010800f12d638aa4bfc34112fe253e215842f086238442908e1b1c3e38942a384f5129d25fe218897f1df210ac766801704aa095c007802102d613cc21b884910ee4d3c77f49e9804210ac007842f08623d6c7b88f7b1ed238240b584f30a363dd44f2d117269d276e28d816a92d707fc0b24359866a0d62496c51b12d50d661ac89bf06b20a14461842d085e43b4bdd89cb07423b9476d82911e0224b424785cd88ce3bba1acc96d118610b42188ef91db6178c98294c51e021fec40e831f06ae0d6472082990b9926fe1438e4093371bf41bd481f82620ee4190881f21692186247972510c24da24c8c1bb07b525fe2178ee492db10ac766494f885e10c450292192f6a1584504821d0ef6168c4a7494d8b9216dc27986df141920161a8834f1c55134663e8b5e82b716348bb8412802f0084215800f0862056c2688805002e25b4b0589ed0d7e25341f2842f086227ec2c696ff22ee1cfc4df496d8b9216dc36f4017900a13444a6899b1186172401080170b6e0074215800f12da1b64b0b892721be05441428d8b1c2125b6010800f02c9201626880210856003c218880502ca1492402c021001e27840b68a0c89a3008400784d113da201447289e112cb05ac50648e5885610c42c3851e900b17242db854f8db24a3436f44d192fe27ec20689bf0e7e272c1f2823f09a21afc889856b0ade5ed44f444d1939627ec4cd83e5085610c426883832a1251dc88189e089a31724010842b085e13441a583351e663e8c7c8833128820edc1e5884912ca3a22268c5c9004210ac217968f1e820cc4a2083b7079621247fe8f47216a3a0a0adc4d108563d6ca208853100a35643ee88490f4a362c142803908623dc42168f650042005c00e85bf001e23940ad8f7b069613ec46383431e72278478e93670a3e3964493856b0b0e27ec82592f513d9056e2e485b713f61b7c36c928d13da056cbda8a071ee9056e27986bf039610c47b8842f1ed215ac28d85851c1227a4096815b0a9e08e488948e588563d6c6ac85c90042005c2db801d001e25344728f7b0dbe583428d8e0902a2249a472c021001e231c0b28e0889a313444cd894d07f6272a3facdd70516389a268c8c30042005c215800f085e23942688f831b1651041428853100a35641a8833b069e3e8c79487f51c3523964618021002e10ac00784311f0e362ca20828510a620146ac835106760d3c7d78f2b1c3e1fd6472816b21be146c4b644d19322266c2e48021084210ac216842f08620d1c1a8833b069e276c70894151c06385c2f1944106620cbc424885122ee150c1b587a513d227946eb84d10bfa21f423a87f493b715ac2e48021002e0074007842d086205ac493851b0b0e27ec79989ed065e4bd42a189e493235ed47e888c3002e10ac0078f8d1b1651041428853100a356419d834f1e5a389447290df12db4f4c4bf496b8042003c98a49659ffa42d247ec56f25e9230e215842d08da230c6c0842b1d9a00b414280170b7e0a3c1448eab1c8223f49b38e9691fb10c477c86a908563b342df971720e21c2c78284fb06862342461d615085a10ac23688fd13e218bc30984b313ea25ac3c989652e1e27ec34d8f031186576445f496b8cea19cc4c897bb13b5259637186e92a6227924aec6c71e0924663c0877b0e5d23f6216842b08da585447e89cb12320e644ae48fd8c2625b44e5896511fa5f1411d96fd098625aa4b2c96d13961e6c25997c1099225944b58673223a579abe2c9652746) (q (ReplayFast.packedGroup 6 0x3a3217bc97b2bee275c17b8905018a251c204899285ef275c17b83bf13790bde07b95f7140e5742131c33d04c6275c4bd89bd05ee0efe1f9899285ef092c174895f0b8e0924ba98fe084c7092c5028961067a172c2dc85c7049217044c5897905ea1e4471c82870832210c41d8263046e262217ace1112f5098e188824d0492092c71c8e711d1a098c17b82f5077e25d4955821b0dc655ea1e0c24b14090cf619e896f11fe26e4126824b07b606ec4aa831104c6275c1248e3907f626a219ec24d04960f6c0dd83c1067a251c1fe893e867b0c44126824b07b606ec1e0890111fe240c131892d080610244e6857712165c4449683b7049a16e4124824b1c9a38cc73489091cc618ec04890b5067a3ff46ec87fb21ea3564730490b880625ec125933e9213003c2e585b90b8e1704b484903935e100c4a2490192be100c49d43c186220f044808263120625621e0c24d04960f6c0dd83dd0e6e23fc49689af12ea26cc4a282310aee0f02481c24d04960f6c0dd892d12be25a449d8791046228521e0d74507824642480c2490b72171c48086611cb9240612483b7125a093412583dd0e6e0f6c0dd8e311c964cfc4bd8959130624f41c5857704625d144ab918f00620d0c2f0909b1fc523fe126824904960f741ed878129d5152eb8a93a68783194405382ee87730a246bc4361814e2842188c98d0492092c67f8311131a2d7c5a384ca862326341e083110e3624244da84b712250c461e0898d06220934124824b0e364a7c18487850f060894113923307c6241411f890106c2245447f890d070a417c2b78579121648dc4874361920a240c1f6891486232634188929f0f0a48cc4d7898d0622093494f878304960924184822507c626f44c983151d290c461e0823d131a2d7c124824b0f3a0c442a583b9226a244494f83090f0a19b406a923306c226c21dcc311049a092c74a83b91ced152e4da854b07da28622a5c0db047a0924125929f06121e143368783044a089c91989b70a960e3449a454b8f3a3ef482f88430ad621bc24b8495088211cc2a085671416283c37a81810a950c464c683c106220934124824b253e0c243c1957f138926d65af8a0086231e7411e8b5f062244cc89a8911138224b44fe856f1405244642088c5108621bc3ea86731fd6501434d80670882184c237431196be092c1f28311138224444bc95f705d2029c32891c492230b5c16c91c487832d1c4c68b5f13fe284c339824d0492092c38d929f0612244448487850f060354112923307c626d44e189cf06c30934124824b0f3608ec74a8e771c7e0efc1e0836106c64142352c7910d49387e06d96a292132d1c4c68b5f1c3e24244884e1f968e26345af84bb097227fa70dc6732c35242625a89089c2f1a54895939a9c230fb44bc4dd7846e0e842e24dcd81b627c26e4c3a30c321712188c24d04960f6c1ee82250f060c426b1d28d0769153e2e585b90a9d3536af985830ef64482469c23b11a534361f6967c98fb0e84b524b5f81e61a141884b47931a1c6c94f877f168e448450bd711142e286a5a3c98d0e365744b888a1bae4e5caa50bc24b25fa5b0a50ac24b05d20b9c32880a71ac528463289562941b3dfc1a18f1e941315dc1ac4a07849a092c2068990940b5c4417449fb846a01b40cb49f5ae623a1a496c1c7125927c63cb96a293db090c2c382048ed71bf41d647698ed61db43b449e982a6055c5a249e5864a0f8a4f0c00f229603040dc49db8d0a564a4e5cd2b1a1a12d469749c78c0a0a6486d49ad87be0f6c4d3c64b27c1268e33985c4910b54a444292949343145c8784987a06610d24b9c5f90bae0a2c30e496d994212ec52c496b8976292a4b2c6f90c21255e3c893990831254e1fe8b76929f27dc4f58949138e250e2be906092733f4c763493786864ada2bac5750afe15ec6a641d383a643a2497cc7f07e23322496c24d04961d3c1f1490d9202241447f891512064aa44864925924a0ff41fd8b80924b32942018b46924306546c0491f943a105a2e2c79b2741005e00786d30daa4a6a007c00f002d014611b969b126100762ef8436801f0b2cbe1800f0e160144165801d0b8a58cc1638f031d2e0b641e58ebe923b1e7489e48e585be48c2410c62f05491726b9e96388b6f1e7ca95432383564d42010c6fd06fd003e19189e10646172401085b7001e1b744b246c98d920e6c851473b8e761ce43fc47a7874658ba32ac235256116fe39f823f2c0516be3d380708a8708dcb0f443184724422215c241018a399a191c017064626b450d8939073e24b42e485b70db210ac21889cb0f2e150c11b83f912ae106c9ec8843028e226c293856b0b0e43ac50b442d847a3cfa191c96b0b9216dc36c8021001e272c492891d0646325c48f82372a16210c44d842d134e23947b9442da1d615bca7889a312da250a191c9cb123a1e4449289a10b6e172436c8323126e495c421889b0a86254c216896d142a28442b790ea8a870084215800f0862072c94481652ad110b64728952884305e449843238f220c8c210949911c2211420c44218b9216dc2e285bf085a10c437486eb125e150c49043238d8e1e44210842b0862495c11b9357107e20eca7d87730dca1b9c37587df104a20c432a96272cee15ac293814712620d5410a817305a216bc1e48821064524763c885c90b6e) (ReplayFast.packedGroup 6 0x114a7b4c2f105d60adc2094f55807a0592593c56f164d3d1607f91f29e7f409c01b93609e5b036c3398659208d2a0e01a8f4494f329e42bc8a829a6b12e469a4ecb846e2bfa736d73919da2ba41cf8c7e9c2f29cc2b78a6a9bbb2f342b78bc49a43349c6908d2d0ae63452693cddd0af215b46934ddd9a3615bc6894dc582f210c2548ca1716ee15bc5b74a178ae215f46934a0b922e32624f9c23f2c7527ae003933893c70e7cafe43d1846e0f041e8817704c2184ca7f890087470e8c30c8e1693b34e3c54883ed152514c637a853093a3002481449af807647824cbd4a5243d24ae28993bc8dff1bfc0c2853c924f179c393932c924708348bb4917aaee324a1b0c361132d241e3e092cc91ff40e43fd87fd1fe61ea491a83572581152e39e857712ad0bd60d582f486c3241c47f89f311fe0d841268249122e152ca8183ae8a97152c142836113b2098c126801f0492092c0068927124637747964923924e0d8448b838304c60f94033892313a2541c50549238f26007c00a801b001a24ac13183e52a1e278a48bcf3f07360e7c491454b91fe0d841da854b073e3cfa2a5c01504920034040854b122d24d674a83431ded24ce6d983431b8923fe18880d906c2276400a8249001a24cc03380810c5e0a7c1c189eb11fe24d4491879b2d4523fe4f58249002a00344ec836112660204317829f070623fc033831101b2098c1f28235020e1f443e987df1082105c8dd89ae93d727641b089271cda27ac50b96889cdb007c00681651d962522493c01f002a006c00689269267092479689331cda245c748c62f054139b6131824d003e0924125800d1bbb1234782806b06860d4c2f08e6d1c6a37740b2816b03f613cc6d980ff059e3a5412d8b0f0ff63a3c3d2887d08aa3a42499c06d12653cb61268f2a926709249d38613050a0c4449a89230cea08ec7968397075a17144b884b30976087cb3889329e7f0934b4743619e7e0d827a6c23d02093d1e28b84709c6715dc7194f3f8966172c2dc89eb0db2098c66895d12e4e105279cc79f252d27ae4f78907097627aa796c2490b913cae9158d7493b327bc1b08907097227624bec84311365a521b0c9ef003625f4483801f002a00341b0892a9e531ba41cf949886c30c4406c867504c60f941b04ecb849a05446fc4361ad020d849524e8982a237a24fac12b25d525f612596c313ea25f2742c5e70dbd018627181610a410176030805c9d0718a431185ce9cef1e34363839b0ec6462c9cd4e69838e1d3c94984ed07bd399605791689cc706e41024e61814619341624e5d86623c6272cc0f10045393610c819e9c97031c05f866a9c6706ac88a888d254138c625d823d22211bfe29d921f0dfe0cba717d3190889136609684d89c4f0254ac24e258a1e4352708c5810b46087c91b4dd982ae0e640bc94e5082d36c6a038107020a013c013808900e24e9405b4d59808a04e4289816a8c431abc28890d28c3f181412485e70e464074891864b0b9d16a631085a90c3d181e30396869a1b401c9c44b5f873657e4956400f801e5e925a3c00f2f452896007921a8567003c1594a19801e5cca50ac00f2de9284e00796f09423003cb664a0f801e5a42504c00f2dd1281e00796e08903003c2404a05801e5b6a0e2c00f0389202600788089407003c84141b9801e06e2500c00f2d6127fe007917c93fb003caf149e5801e46f24ebc00f1f8d274e00794088237003c08d49cf801e5072370c00f0dc12736007928e938b003c94d49c3801e41624e0c00f218126f600791e49373003c8b848ef801e23ba4dbc00f218516ae00785aa936b003c7f7466b801e19aa4d9c00f1fc9008e00780228b9f003c2e7476988064a848c587689363003c03d9683023d26a60bc94d2931b1adc2ab84f09317003c80e864b2de9262673e828b1c5d2616124965a926f00d43508936930719d4793497ba152114a4bcc2372ca925d6125825492e309341249786923708cc48d49158b6a24524b7c7911a1925a62018a08826313d409848c38cea230a430c5db10c1257e25c974292ab100cba2490b847e5bf2484c797121505560aa8908920b025c4824947a87a098a4a2c1bf13c9084e09f8212927f08fc51244e78476587a0e0c1c109cd24f63ce966891cb025c472493b801e0bcc18890ee92371e3c8ef49158b7a5602489c5772a2524461c4949e921f08cc9ff490dac5a5b7a485c3a52b45078611b81e09213191c8174905ab66551a3f0c3a50fc1240e149954292030e94a594755852659121f8c3e707e10f061c692a6877f4464a5d433d8b9616e439386d8859b0b346d842f7a26a41fc17f426384c60b2c12597312c450bd62bb922e84c7093412582f70782262c13182f508060f6c0dd893c84c7098c17b83c113161d5419e85cb0b7225c436c83bf1d8d0cf61c18249075625d44b8891b02ee0ff41df9257046e0cf4763883f06821c9c3ef955305411d5617b83c113161e441318311049a09249358613123608dc480899b12ea26141c686752c3e3a7cb1e8e371d1620ec3aa8363114124061e089710b9609342dc9558877f09347e942f784c625ec17b83bf137a281c4a3801f001a264c49181652b7d23fe126824912010efe1268249077e26bc47f89018756266a47fc99313ae172c2dc89d30db21b1c76343bf867a0c544c9433d849a))))) (q (q (q (ReplayFast.packedGroup 6 0xff41fd8b34883b4ea420e44ff8a0e13fc7ac44198f2e1062327c7810c9d2e1660b913f180d2a765c38a9d071a2e12abbd0d904f955a6a0f81632aa5557e39e8956932f265ca814dd9846e37624bccab7182605e455b8979180d39c67388ebb1c723adc0488eb8aab336741498f7caaa7088c05289b4aa8700ccb978320aa632d9c5a184011699278613189e1040d54ae05d80c1027d37766ee8bc6a5430f840df90f907b904fe4da8023045204fc1c04967930a259a7abd2b51c863bc473d8ee701223b726c9cd9305263d5a3b5c76b0e5549fe197943a9cb7345487b8ce28427084c9504be98af62f025eece5b24fd2abe5f48aaf177a2f5c5ee9515874a5a7aa4fc185293d45fe2c695790b113aa60b896fb176645fc552490182f22402098cea11d4a3ab474581311d5148969128bb2850f38f41438ea4aa2736e41678e72900f17e44039234aa1f3ffc09e8524aa1716ec22940e181c20bdaa6ec5d7005653728bec28d22f9537614994dc897f12fc84e5325a6b64ad477f40918c76024424793252795542602682892b35541e74f82d91d614fe61ea93f8a8eb325c5cb8ba128ea2a7aa7fcda51f6e1d547ce54f99d860a4c6bc54eb9b023c04a74c7551db526364c685248e1318043844a9b93b22a6a1fac2cb2e5a33241fa8ceea4970b647814b6787f210142038b66859b492c16b82cca9cb5db46db82db1d89063637d818ca9a718ecb8c547182c24c764e6944aa34f51c47514d958bba3652382c705234d40a6088931c913b1c041be40c9807640a406444818a5212042c640c9913a0322a62c2bb079653063808380a977192425854b38a6a1e1aa53d4690539527e26f853ca93326d41d6474d8e9a1d24741516780ea459a98ec10b1ffe26ca545d5151516056455d52c787c61d249634df78bce448c36c4df5813212c2107cdf71bea4c7410754698c0a5b02713c0411c4d511e181829c940b1e143bf872e8c9f193c502543d8e920f8aa04c781281150e6500872aa83b17ac3344a038176280a161c64b058550263278700a7ff26d41d753f9845204ec87c53e58e9e529a064c03b019226ba9ecc5eb2616198a9e9d57501a14aa600892a88fdb05443f653c9a1e60a0a161c3d305854f0e2d896c0a74b0c944e653a19f8a09ea9cdc24104094e663c083cf07014e4e86c9301a6020cba9c7d02108a54d5e1109356a6c304540868228a6af54742dd96c0a6a31c043c3534f86160c3402d8280a69b1dec1f15347954a2c840a88b98a67f485c26553299b3e40fa140d0d905011bfe10686fea64f140c70753199c1e141c7c95315828a008a94ec781253a4c1631f87490b9d46c68d887030b9d4bf62be8b449bf33a746fc42c78b860b1a97ac5071ba54bae11c939294ff0f4c2084a7994f215b42b78a7ea5c708e451052dda2ca0f8c963c74d0b9d4b0653a84b514f54a269448da4998304f4869470599820e5465947018e0a1c042e74683838a159a33fc2f306221a0c33f8a1528cd4aee32487869e9f3d3c7c752b78e3e1c943c352b18c86173a8f6d1ed25754aa600c818c833b055c0ce4a5ba102296a953d12321654a9607984caa5433e84114529ba4ba366a94cc09b01e919a6bd48668a52f025c4d682c0a51f1834bdf5289832a38a2935d0cd08d949760ca8e08a4af08a44da96c0a4670a040dc922b936a08a20f0c79d03c1486e1128221040d486614b90e492db25b46515211a232132a903d08908d947ce09b90f886530ca42e751e58962132a8efc0430199473689185cea38b0a845e451bd852a455a8ddc26124f9462e1b592e8a2fb01342fc9328930f261c9e55171aaea03328b4c1370045452e3ac875f1d8d44f60d5873d240d44d602994f8a25717bc28892c6a18f431c97d511d864a0afc0115117ac4a3bd288ac1c50ac9444e0528022a223281c2b04fa18276063212ccdcb1f4e3e8401781d101120d2496e82589d3b0d4c74e510b9cf60b447845109828a0f841965105a4e63ac2881d10b09ad3b66335853c885310942148ed89ff328547fc51018eb23c1287cd1ad065d43c6503856687b30f6416450ef9bd20d0474b50ed9f86450c84747c7805e1f1c9ba4f1786820d2478b50eb838606fc01150e98bca4b4a86fc5a10b3e087c94c4cc1871a0e9466050c39c324972860c183028942d6a1c83dca0bb524c82e9692a15f090492a50a382ae0e643ce83fb2981426e1e58fc2a10b1df42d14fdb844a42147ed867d095d3d160a186bb26c538b60168f449c470d149fc488f8a0e223c857801c9c2b14fc0c2816a9c2700f480a4e0f9c26385471185011c1d385627a84f71c29384e7098e2ca107529497483ab20551f6e11883990fb541fe78782931b11416624384850c9215924e1c1151385413618195a8a09708a40dc9014a08f14549a3502f88ba150272dc28f1cb54026b5c94689ff328043974fef83c640524c5c647131507365798e610c9a028c125804320d244b4a2e90112efe4a4c0e38241201249320afc129039a057a2a4c3a50a913f9602b829922a93f4e3fe87a9264d2e9e0d58ba69fa316d43184fc7805641327bdc5df1ef53ef628c94829f6b35740ff8f809f470b6c6c54d5d852e35727c1c72707693e06003921090d300f49e6443985aa10e23eec7dd10d13dee1a290f88da300ac14786d09ee70b440ea4f718c06) (ReplayFast.packedGroup 6 0x3aac30c96f293131bf4bd44987992a295c25d8c92926f5cf47648de71b160d241a096491d4e421c74a46198e4a300a129cdf9126d094633382cb0c3211a42f290e51dde3b3476d8ee52cd23904b70825304a2261a30cc45f1dde3c04b7086191312596a559cab31cc15f262dd97a122ad5f1e47a8730a3231dd48c857c58f3e1caabe1d7a90cc15f06bca9724912322443c357bfab26121c242874b256d599e8698cb8953b2adcb338b8887230e4454e57bb975e2ecc1f68bcc97ff220cad083a12c7d2ad622f96de95674934808439195662ffc1c88ab4af6f1e1cbb997b09a1329b468484b91a5124de9d78936af6b4d6c93795beacc31a44b3056e9add22dca4b5cc1912d6305abd2d1172e795c969bc96e725f1350e60d8ab7180e417460b4c299b7a3c0c7808edb1dde596c6a14c258f0a1e0c35e89d2981740cc43e4ab9981630a455c8901184949d693796689fa349d4b924faf8b7a3f425ebc4f51f5d2ea65c78bb317922a94ab88ba897632ec45db83ed17ad590e010838b8716590a5c3c36101022e1c2e757a38f3e11a438e97a91d05182e3cf805908be1174a4d87330c164b4c79c577da016132abb6cd1514d212ec68b57579e0a3b342808efeaea33814b614b7bacb62dea5b1cb5917020fb45b14d35897634d2ba7cc4d1a2e338c65e957115f15cb6a8996569f1b5cb47684b839caa3e325bdd4351ddd28e65bd8a39096e2e0aba2c9d3095d5d0e4e0830eae7b39547645739a6423ad2b70cbc9148212ec5e34619a48650d4b7086191a1612dc694573396e62da425a8b70ae632dcc6758d2929e234c2b97d11929495cb61458e3aae5734645e086191a2d5c9672a8ed081233a9c71b8ea31cde0244752571980ae4abc07388f2ae2f3954750570fa7462da2b7fcd3319da100c5ba56fd91ea5bee32182e6adeb170cba850dd80164372b78c5290a4a160427856e99a6233ac7198d22adc329bc30c8a70adb7529430783be85af36f416b8ebead9b201475f56c399c6345468889a915f13fee64781791599235646a8ffb25b15ac663f8c8f192626a45664c038e3e5ea450a47e9983a305c5f98b310fd2300a167c2cf1ca959be10f8202a23b092c88e49c3821a270a7e3c2931f8d1b461a586d09ccb0ffc73240178e36005a191c231064555b63c5956c801f1c6c0075571846e59ba404c26310112d9eab88bf2965f2d9c597419d873e06729abc30126ad223e01b888ea53f18fcba9415f805e057a7b9c5dd1ee501862c28060944b4a7c51242b38b660aca21cc033087124562e18914938b1c6c4e249b78e3626da1e7c6b9079d3f3e1198fcea26312e489841c18e8e070238dc71b06c15a962aa850b0b66122400c85b509dd5a8e03e807700fe0d8401144fb845e13ea3f8c22d0fe1197e25c865eaadb0e54ab6569f8c825d32b37c6752ead095e1ff825690270b54409532f85b64cbaa89c63d2cdd279612689e48237098c08d4daf9bbe3a84a5e8eb293134034a5242cfaa264c846d782cf131150d6a1a8bc6ad372ecc552839917315a467008eaa950717e4541568783ee07ac4d756839db639e47778ee5012239023fac3530fe9598e6768cef0d8a338a553d663154d534e6da8ea11d463a9c7378ea5010e534a925d24b1d7d21866de8ecd1e063bbc76d88611dc959de6f782db1b554ce601d9339010159a672a8ecc865306fc1944e8f9bc60d0474756559d9a26fc6c556459d9a37a4a5e8f04abcf3b541a98de2901b3c0c7668e79101a36f249bced51d1e24dc6f1504f8d62579a1c5d04f07151fb611687ecac7b58f45778c83073a2ee2754c0672cb63aa2b1ed63d07320e5c554563d95a20e845d0554986fa55244da489da7ca104a1bcc89d04920de2993c5690ace142c2c84f8b85d658bc16444f989f24c9c7c556398a4610fab17c2eb07960bc2553cbd5176e0e94553562d99ea10245b156278b2216342ac8524ac4b3b6c78094c91b0156c6ad893ccac2b54347824e258ad2389487849ffaa9227fab06c5690a1643c2b05c39f19e5580e1cd8399161557f6215841296b72f1ca3d8bb28653098c19483e0925f24bc5ad55f799da1b1c677438b95d20e2c56d53db8032070c9ed4b5797320ff45e6492f96ae24ba8e5c23707fa3d928c6cd2d16e2556c68a4f658f22463278ed1cb03bd366ea0a8e0906823c72678cf771b361d547b24cd99a8e33641f68cf0996f2e845f2840916510ca615b832907bd0fc61f88cb6a8ef57dc6ce4fb389a251da7cdc66b0a7d368e7d98f9b2992368a98cc23915d13e4e6c182891c853e267c993191f12383aa8fc5932a3d57e6290813d27ed26364c6852896cb13445b255f79efa209c7b3551fa56a15e42bd8b76a3635ec41754e9d874a547a606c117021e08a25fed1b10f0d2cb65fe8b2d17e12cd60a38e9c965f2cd45978c0c92370fdc48d54fb87fa53ea08fc11f168e4f4a71cd5cf0655243e55b8c1717e630744878b3087730ee471c55e78d5e05121e7c3cf0659578e7e2827eabb3379c77b835317e5574605d80c1004556fe9d78eccab6740441f055a9879e504aad1cc17180e3074a788b30937f26fc75555859f9a560674f83491bc142be20a90af082155fe0c48a02aaf72cd4abcc4151d3d250e4a18c1c95670e841c58ab2a75308c420f4b2d88062cb27acc3a112392e1e02b8964966b)) (q (ReplayFast.packedGroup 6 0x3a847518e3718165102578d6052e2d2bae0128aeb08be419492682cb1fca5952575c0250c825f1ca7b448593a201240128e5b090a059a510d605073a0e5c5108af109722baa72dc9d126fe0092242d011090a0bac74396d1153a2fccabd8c069a13190447a97830a5130a636f8b7faaba448a322c645257528d65bf8a3509762df25cdc35312d9224651d8ba309762e823fac5b3090d059e8408d08809301241da83ad0706019c5d9896117922a943cd8237083e20fc3ef81672aaa01d403d96172c7e03a48118b4717864d1c2104167954a08dc5e4879b083e20fc3ef8b992dc22904668879f0b3e4d1c590856b032e0fec10a84fa80930ed40b383ad004a0124aaa89712c2e01ec03a845f08ca18a439386fd0706019c3fa80e92dbe49345a3867d13a63f941c093cd122a396a3fad61700f601d423286230c521c9c39486fd112200640718b471eaa1fd2024c167076a0eb401289d121ba0d8422f921f08ca188c31487270e521bf43858891249a3f945cd935b009259c4668859f0456087c110856b070212bc189867d13a65d341938c8d15f22dac6698151240a346a5cdc03d27fa3d540118fdb00a6525484a84af03e619f4ac14049acd65a7c0244891ab262242167d7051851059e1da81671e2e1e7c2cf82cf091700fcba442cf876a059c1d68f170f3e167c01297ab21ba5d6c81089d106c23344a69846900b2122c252844b256e448c324855b2da628543a890c706d640b4ad483d71f1a3f8459782ce82cf059c1d683b51fa255544b88b9b2001431e7808de91e063a5c348950106822b4a5cdc025007e5c142f78459087e1b4c5cd89d32dbd40061da81671fa2116401294672dbe5c145cdc02520220bac5cd4fd1807e020402b965a9cb75dfc5a38e5b2c9a338c57c8d17191a2dac3cd93d49cb715ac2c58e5b0aaa32e24edc639218d24beaec86bc8feb4d6cbc2852915f22dac95a8c8d0abf05446f54167875a0ed40b3955512e201eca1f846900b21bf41c18025125e596c3079087294a039c5a3855f2bb205a481083bf0c9a2854bce455f92e21c2c3fa9087294a157c05196131d0e4464b2f455f80464dec4ed81450abe4ada3facb3506d61fd464a96611fa124beaaa807b08d21bf401286410cce5dfc16590c926ee57649e690210702433447a94a5094a44648b190012cd224bc49c53778596190447a964482cf11a402c802500ce274486e8081007a059a245c46909164d7c2ad86068feb1fd41434efb8d223c0a59ad35b2f6a2cd4b3b825282cf11a4bd7898706c211a41da83ad0dfa1c2c1c1979513b65d8c307908706e23a3c9bb94b900925efc95b847d0abe2854bb681671df552e64ed864126fe23d4b54974d091d4ddebb28555256e14fc292966a92372e9448d8b1ca103420453784b71a1543ee5df8bc9097229026f8c349069637c264dcc8b192a12d46494a5ba972326c52d4b9f848243ea4d4cb9f17422a7c4d48b9692e725cc2eb9376af0f0d246f3566baeda261c65c84ed1bf1595eb7988f4a22f3b2477b94bd1bcd123e33085b521a632e4bb696c285034c5c8ab40b380ae59acb628280804b0094059848f08b256e423293faa0034564644c2af08252e6eaaa8861222e3a1ca728bff215e1044882805301c6039c1e583ad26fa5e1a430d65f1ddd1a4e7778ee51c823c0476d93cb200225ca247c48f016617b422c863b8cc2190cb41448f816617b401297c90cc111e658e8b9b17461a4c5d0440b97fe024216bc40b07fe3222059c02501ee3bbc7668dbd1dca00cc04482d708be3b6c4309441091e179442984790f9618ec0598e7905964e0216bcecd1b7a00cc78085d5086a214c3e580b301620b2c0e5841505ad5926be49656abb304e47aa542d9cda3aaa4dfc9bf2dc144d625584a9249a088411395c694eb58bc1984025804a119401f913529ee1e7c2cf97492ce6519c53a8730a26b009401f808100ae119489a8b7a8feb0a2c3fa8e4893f71f7c4fd531385963a1ca72942d03e24952024c0492bb20bac178964926265e92b24d35b2eda149484d8252abb325acaec53139bce0d4c77b50338c96191c95b502dac5e4eaa024d35b1d0e539488b9677130e5db459a909b0a490096024802508be2182012c04908d2016404080251dde49bc7818ecd1e023b9484e902d0cb9182e9379644809343741b080490c1611a42f286670596534c8199671043e4c4cbd187270b861ac41bc89c72ca94c4eb3882210956087cb468cd10bca4d6c3289313191a29a468b8b6b1a0a338c1fd88d2a6274c4cb7850339f5e42cc81954d3a1ba4f1c92c8f548c17012402c845f010200f433382cb29a617aca7b879f0c161c7cbe154d39e2e40ce1da8e011b5d3c5ea33879f0e6259cc53ad6c5075924de78b8de892270e5c1ce8aec888b12ec53a432182a2244a143cded06a63c3a024ceef2dc2261c024839d04a3288c58084bb15fd0126b708251126e11a431186670596534cb24803d278e020427980492f963a8c1438ea11b6a38dc24785fd088a40cc19057cb8bca1ca41d689890cc15926b2480912e7a36bab24c5e50e161c9c394935b2eda1494129820d131254baa69c4690c46015c87196491b5e534cb9ec64311e95926385872726ce300e9ad8252926f094433382cb06c2016422f8081007a24dcb708f012cb65914148860f11ea) (q (ReplayFast.packedGroup 6 0x1bf43954117837a045a190cb9512362e82140cba115522f845f28b2917be1e341168320839f40cc50a41178b0a4e6a087c27912c90286b0482ea80f70e5c0e7402580f6006400480a102d613cc7aa81cb13a2009407b84630106045a050c0a1101a043c050807b13a20094264845d08ce118c00c84b300ce487c14096912cae182a140d35b2c321cc46a28d411a922c2c64b8bd50f3205e44899106821f043c050807b13a200942648467003212cc0338281038656ec1c596052d610a0608780a100f6009422e84630032549c197838b1f1a4e0c578410f8142009403d89d108ce118c07180190386043c36a86d30dfa0a0447a8667262e4b4c0078bb52a35070eb0c8731121e325a050c07b13a200940508019001205ac7aa84f301ee118c04181cb022f36f4aa18ecc821f1f9414040a18706009403d89d10992117408b84630966019c1da83ad243e1bf4087880912ea02840e1836d0909070e00c8c0d0702070c9d540a1822e00641b88c0d177602842c584eb270925d61d6921f003212245dd836d075a487c1c1848492b35ea447a4809875a009403d838313a2045c00880e3003600240dc880904520f941b8802508ce3aa2087c02500f60eb4008846326b6117490f838313a2132408b80e300360024259806712b2043c29496c2821f0eb41c19627021d25661d683830372043e114836d1bf25ac2059cfff02d501ee059802508ce01d403d803d022e043c7ff8023130a25d4b93895893532e5c48e8ba084272e4c4d4407b80f6118c012407b80f620341d6807b816653dc03d8213004a045c08794d108ce182a109c21329ee1c9c03d8280953b50bc2e1975880f7084c03d965684274d6c03d94f7004a02cc259806708ce1174264873107060eb490f96c2839f2b341d08c7e824b4adc24d97be80f702cca7b802500f601d4233810f022e2a7455a92752c6e1b4c2798a1b00460494bc98dbd1bd20a048778213039e3afa55ad4f7004a02cc087811700f601d42338a9d0daa12cc32888f52e223c4c31f97a12f92008c95b94d123062ea254ec525027a008c12689851bf2256a4ddcde9126f0d4c782490f9be2377c1a98eb2897f156427844898b1a4fda23ec64509110f4e6ef8eb3068a3a2a140cdbd1d9a3c0c6f4927506920d047d183d31d5502ce012828129ee02cc9e390dd1eaa4a34265803d0102014c02a84f321c611742318467262611f4a4d8731230612fc4b286d50da62eac1758b8888fb00f4040805300aa43747aa93c721c60d841d686fd292a11f436a86d313a62e1ca5d92b688fb5a342f8946712ca12c40f3851f0d7613c423e952e887310e4737480d87163aaa305c60b0e6102ce059802508ce0a04a7b873108c64374305c60b205a24dc93a47719d0e0f2ca72460b9d5649bc54e44bf804a132c246845d08c6402c25f838b255e302a25fc025050253dc22e84672936132c25882272016118c39890dd00425c1c8ab93ab205a16ec1db82c510190f4eb2d836b1d2d02ce14094f7075a009422e921f08c6119c86e806701660e0c25983d305d61dc4808902d0986121687796b087a70eb437e84b30c165efc39284c30936191495b84892eca414c579841104aa082c48740b3804a1174a7b870b08c6119c242802508c60a0422e83ad243e0e0ca7b84670966019c25f82eb05e21dc43929033137602cc35683d308261d442c1928a937f34143cd8e1e93770094233846308ba0a04a7b83ad00ce12fc17582f109660e0c90f87710e4a132c80597b1016702ccb2d4979945e0c823b8c2f105d61c2c59a8f1726b6426c29296c2897f0eb490f838324de49d46f4834f12f112166de84359d9a00cc7808ecd1db6178c8f6843485030a04b9b848526fd123e5878eb4890b0094261848517662f245208aa517322f1c1cc890a890b009423394f705021904be3802508ce118c26182810c8243740338383075a577447a848521c6596a242c6411a12123a140c651004a12cc140848509862ecc5e48a41154a2e645df823b0732386a242c02509661944140845d0996402c5d98bc9154a2e645c7893f0cea0e64b0d4281804a119c140965b004a119ca7b8f170f3e23d42dd898921b50a0601284670502596a167d3170c310a06012845d0996402c14040498db63c12012ceef090a11642328049004a26ec25f82cf2dbe526c70044bfac2e3802167cbff13750096242803f08b21194012808100ae0b3a252c6b10dbd12160248485094a2ae44df8ab501d255543b8943f28220904ae5848d01ee009425f845f249a5b7c7f296510716302a25fca1b091a11a485f844b097e0e2c0109707294a44643269379142a16442768564897f3a846da8eb11d5e00cc34884be95730124b484ab5804a121425280492d2226fc2f592d2937f1cc45028ab49377012475544a5890a26ecb0b80f7009200945ff84a49377121407b8049004a3804252cea11b6a00cca2088530f96404473789bb25f512160248485091a129422f924d1fca302c70089bf2ce2087cb2149bf80921214252845f249a3f944df44a595d6121486e8049004a019c2348059094a1124040803d1cb62ae485f879f2d8a43e47e84af1a20a2bc27e8d26f1f1b0e2c5784ab99c023abc81891051d6236bc6ef8af10d220d3c8168ab89cb75b844c38eab072f0e741cb8ae895d712140248aea9817) (ReplayFast.packedGroup 6 0x119c77790dd00aa0084add845f00a659c48f0839109563f6c972439194b62884a1a4213824a43fc075c0250076084c088808101d607bc9724213804a006c0e6803b10b603ac7ff80c9156a008a0e6c0bd13a1047e0e2856881d704942328bb50035032603a89b8803704940128465007603ac10980c90496092400d811f039a1c8c393871d13fe5074755963307210736126935b1bf2267208fc26303f65b72064c025023e084c09280eb0c4618a4012846708be119401d80672ce2216c06487270e3a244c03a85cb07de0064ae7813d29a226543938d9f037207348328ab325ba1044b118f8c839b12ac0e643ef824a117c012846700ea2844255803b0046025c07587272ce21a4c092845f004a119c03a8a11095600ec01180972ba203acb38964910c21054b1140c9804a032403a85cb10b6049423380eb0426117c232803b0816367c9e980d11422025c240967126b60fba240cfe5202e28144d8440baba2573c09e8cb912c10fbe2c88f568193009442d812508ce03acb38821308ca00ec4e88081247203244ba805524aa4d6c1f78ebb1d8e2e6c6f04213804a047c09280eb0c4618a4233845f2ce2120439386d30426092c12485c704c60d844a384110f061d3c77796df141e102a109c025024a119c23280eb09021c7439186290cd2188c50a8645267201d42e5845f0da6216cba2898b0e4e59c401d821301a25e5c7f2869388163bba109c2132ba22d1cb1195cf1f191206092802508ca00ec240801b04c6034498f947e89030094489810b00ea03ac349812508ce117c232803b2a1e008c50895d1012e543cb38903f0902263420a8667269239c4b119620890318a42404693824a119401284670076092402b8fe510b60204a87802313620254a408a0481d70094075811f82224ce2075c1250d263ebc9648025267201d409284672e36216c349971508be119401d811f0b964d6c07593e112b60ec44878c8c81d703ac4fe89619bf232324adcb4701a20264b41485b844a042c4d7411f824a009423397150076015c4e38fe50102039c08f90172d211a4e012891302161a4c09284672e2a3ebcb8d845f12b6179cba1974527c241d442d495b824a00942338913021601d4349971508be119401d950f0046284404b885b876a38040484693824a0094233971508ca00ec02b90e51fca02042f380e72a1e008c4d8809529025a42109ca032ba2080403095f882831bf409f4125a9ee0494b0b8075004a044c0a0870b04261164349949b2dbe460cb1f8ef31c7e3a9c2e58de72f0e2a0a349c025024a01d42e5821308b253dc09280250216044403a8113028200ec1d686fd0d2602f442d813e8d271a4c42dc24d130a43bc4ad4693875a1c2c5a3912d0d25084e0928075004a084c2e5c10b02222baa109c21329ee05043858de91c823c0475583491505084e01281250216044403a814129ee0eb437e82131c2654ac0fd8262842753dc1d686fd024a585c012810b022201d40a0803b10b6031405e813f049a540c4b085cb0b721b7c109496184c6007c244892d0825216ea7b8125004a042c0888075028200ec1d686fd0706585c42d841504c604fc04b86672c46568a42dc6fd2a5626144b04621940e1592109c5cb12ce330465c4125804a00ec0408ab529ee0494a4d80250076020402c805313a2050406596872516084c23184af16f5084e01289d10076032ca7b81252d0e4a2c040805500a624340a0805900425a3486e806708d212cc39891832b76084ca0a9580824b2744012803b019625d41d6814129ee1bf4012803b010201541c080592d1a274486e862108c6032cb43812509da014c4868bbb275606ec734885b27092eee310846312262ed61659644824b148429493f721da3f0c3a781248c4300943108bab93a200ec4ba80ca8c430eb4012803b010253dc02a81410dfa0e04012803b0102014c02a89d101965a1c48694f7004a00ec489808100b211a402a968d21ba05043858621256647a42da82e906620f547348bb48c4353dc01289d10076032c040805908d20154b46805321ba05043858bab275618840dd9293176b216c3494bab8a46519cb3990ed1f8612bc7ed95b2921b07d40f482288283009401d8057010204440858249028226e4a7b8113121a534495797191fd249341719011004a044c9fd490d875a015c012803b010209240a089b929ee0444085813d2b9e3ffc05e80c502260dc4860920d037e4dec55c890d1756015c8ab9049262e56aa5d5cbab061a0b8c9fd4bab88d219fca3385ef25652ae6bcf94a4839b0e2cb8f9750828353dc012803b00ae0204089814108d22ae4398949b25aa17bc5d59719039a4e040128113021612bc9fd4baba9ee015c55c949b004a00ec040811302160504257846904922d1c333912d27f52ae6012803b00ae0204089810b02222ae41d6414182160444089805700763fa4a52814106e2060ca4d89b08283529412495750452008c0df81412f312e4e7778efb1e012e1eae79226966b1e14a044b298b6243f2579c3312aba504a25bca871aa212dc69e4af19bc23b1c1a28e8c95d73ffc70981fb04c6574255cc24906e2047a55ad2e512eb00ec0f181ef23c1246e12192e492274ce401248098b660b22305c67f2ee5162e398969089f33e24707850509f113ae3cf973a890b0ed41d6879f072f)))) (q (q (ReplayFast.packedGroup 6 0x386e6c58ece9b533c1c1498d829b2f3d740b589b5026e0e0266ec471099611b424c84a1089a554c8258cdd048d35c67af846c971b399c9084b41a16e42ca30cc61921652b9e57383511b520a247354ae786a20a4c1458d7095cb0d5c4088e711b2d134657283e707fa2b9a1f8ce1b168213441f8410f8c320eb4307810e8b2f165c8308b8c99bb058c0b081b919b93de607684b09eef1aec28f48a58cea2292716c5df1c593966649891d18fd33d667a878681db03b472c4f5faf52127c3c34e57961e3e126cbc25b161e1fec7af8e572b7a365a199d5cf06653dae91a900726d528ce25a8a329beb5434506455d8aba37d27aec009259533d686c86868d6f1adcbd64557ad9e155ca598cf49eaf132c9b9844d08921284a6d4f558476586a79ac0a50cd53cc698b92d3198930d687d8c349e43155c1834cdd889a128424c9112986b2c845d996471791296652c8c81186a328c11d8cdc9e2f2b3c640905d19413beeb7a84cb20464352760d2211fce1ae49294ea9936a0e0238cc7190a8539c62f185e10bae3e5a716c0871c591a4e34992b519e539a66838d23097229aa72dc01326cd33d6b5c90d499e7556466fcb0f1eb9336e590857f17992f5e5eb8fac990759fc67a83e719b52f5e5eb850119e52f5e5eb8f9092a332442b68c929227254448983fd07ce337a5fec77d17f92b265648ad707da2b2a4a8c9511905353e9c895db1a9d38a6649857b1689353e1ee83db0d6e532a66ec6752c352e8e25d8d4e974315cc5d08a811a72234c6a541bd837a158a5d0c3ed0ae633725cecd151a2e338c4858a68941b362c7c8481598da328461a8b9d1946205452c433b86762832448c89117462e8451d8b8b0cea5ef270dcc99168a0fdc63a4df3865a5574b5e4b79aa265d4a4acc71f12b10cee1a8833b1e690cfe19f8938946f28e451b84b916f12ff63c0878517f933ce27b8f86988f519c87c8dfa83ef30c4623839f157907ae0fb81eb2f4d33165038568996b301c48e8c1687130e246f9839b070a33121c4cdf3196a0e246794e13aa3e5ecc6964e0da66e3efa6f9cc9719020e3c63643399c1a0d3419c8df29c1b383419b8f2096173ac47508fa31b692bb65858aed07362b3a707c32f002603d4ae74df5893a08a26d6c5f91f8d367e20092509aa333bc661838d160910763c8841c9a933b1c76287591d81351e0498df49a1b4bd46d64cfb81465f0243ecd0d10f92d5e5ab8bb29627089caa94ad195a233ec5898aee99f70e7c1cc8cfa97d33e84a6c4ad1992e320c1d28ad096270e6c58943f587ea516a5d6c16103c6017401143f3972e2eb41f98bbc964f15f45934bd3880e0fe46774bb78a4a14dc63c4b2396462edc5e98be920c1351606380bf13fd15c65e38bb316422f142b890609a8350f416f83de9a7b127407a4a9ba7ca16324ecc1610dc10fae4ec8a9b15ea0fac5734d3b90ce24820e4c0130391303e60c8b9b181d2a7e4908a9e9a132c0466cca2309722bda66bcb6b015e29a2666c5e9087d2f6e29296f12a0a40225ecd0d92bc52e9eae7832e964b2f6c5928ba717b1332e22d91e4974f1e645d349859f9a26141a58ec69973448c9204b7b96f611b2490ceab124237a265bcd7f051e3a9a56acad51d4d32a62f490e4863b04ac18e4c798a4a14a429a95cc981b1814baf41c9802207247e24bffa97e400a4fec9fd16012f967e295d097c33a0c5efc6470c9640725eacab908dd2eeea548cea975752942354b9b80da08d481b4b7b898a43325b1c3511e6d2d260fd9328968f1314b4c4ab595062ad45cc4aeb868e382255aceab15062a941cc8bb295670cd41a58f3295073aac1478d8094ef274c510c4c52151283e7e2915493fb196458249d1a2aa004ca8d49c79b8a32824d8c1e51f8926be8108fe90a7614f430694b08d2f196434b427bae1609eca52827d03125afa4cec67522492636073951c9317573c19849859f9a3a7a4bac32f041a5e424b3d4a31791258687c820d026e148a140ccb70501256e4e984a892a757fc677495198f20fb4657492587ce0ff466b491b924a58b464043ef8e4a448c1f746938d262d8c67a83f71995244e66683f319f9216e7bc885b1eed218671483411e61216e3488f6a82233fec0884751a31a2bfa349cb6308060fac66d46698972387a2e5ca61097233822e0d7a92ea512de25b85c1150a12e469d45c1896a12ec53b41cd99b2073453e44bf896a2542222cce31a360ff4646440b82b2055c54a4125824a31fc5a2840319310fbe3a892b687632d246548c831c6632ba1c8d54d04270db41e68228839b12d42224125824a33bc2048b60824b0fec4a9411194ae31fc5668c932d422e62075c7990f1a351a064c7a12f5101d6111966e804b07e40f68228803714a425f8524802b009403a801506c2172c03a812500360b2c2329715049a09242e080c920e2266c7c640c98e16093460140758036009403a80eb0222042c7ff80c881d701d45d5802480eb0494012803b00360734109811102160324ae7807501d60b2c23283910e4e53447c643918bce0b2c31890e50c0204fc1d88f8c8427009401d808100a6015c02a90dd024a03ac2f3801b08ce117c10987230e4e0084add83ef12360874777840b0b86448c1c8924d120a577c240c8f505d1102eba2839087df049407582130e4e009401d808100ae) (ReplayFast.packedGroup 6 0xc24112943ca05b0224134501b9bf2261a1e8cd1915f2338c1e88cbca013576428f500787e23afa800c0ed095d3fee07684ca97b714a4261859b0b3a16045ed4fe189e612227edcb0f1da113f677684fd1d913f46375817720353f365878ece838b07146624fc780fa5a8c53dc2b114f53ebe1b0857081eb03d408b80149f5b0d84af080bf14852eb65d68b4a9f230d4c6f44f8d81da28442554f8986c24cdc508407f80fe00527c3c29500293d7e52c8484975b2cdc5a18a8d2ae22cfa0e4c1c904fd13c628f8c3509e12c9e6a984b91a7d291672482891b11290e0f78bac9453287c5238a45147628a452194fd02a22c9c3c784092a2135c697c913481eb03d46b88b789eaf1d341ef4e298e4e1f926b8c0f505960a5c5d84c35aba614a2601c5e111e10c1e80b8307141d2ec6b18961c973b4e9c1b58df897075b840b3972f274d2b967148c8c94f724ec18449d993b229ea540c51f1f860cfa119c2330b3127665428573150124e65058b828aaf5ae42ab48f7986a2f2433a8b8e8d3b3b6c78088271b01182e6458c9514ae234c63f45a7899204722cbd1f1286d0ec60928ebe81eb0ec407a44f589e605a48f140f5822e03d21d9c79f28710ec6b88857081eb121407a41e78d3a169a087cef909ea3b3207ac1e7021e03d408b8597055e0b8417182cb0c8623d408e84c504961a4c279947907624e9c3058b6515ca0eca1d8c46d0c86198447a84f3070623dc879970d219a4a3c1f884cd09b657346798a9112720ec22cbc59703cf045c16581e68b2f043c15780f50856190c17082cb11ea16442cb4693a8b23e34a28459782d20fc48f1869281eb03d43c2877f0f0635c4238946f01e913a65d8848e81eb03d423841f385420eac97440f5821e03d496d846c82233b441498d7a81eb0b2c07a811103cf11b4a528f8682234cfc23680f5021e43cc84381e7055e190c17088f50996112427483f103e637ec08844e9927204420f3d33f021e11b407a8fe9210e0c041b8846d021e190c16583832dea23d42658449076a1c2cb3984e91806079c2c840f5821e0a84170838308da03d48c592e907561e84953859681eb043c150846d0c1e03d432182e104960e0c157826d075e2854b7a832d0b2f0cfc7af41f382c6276207ac10f0542190c165846d01ea0eac97482af0e1611b41c196f511ea132c9ee9673089207cc274d4e709d22e720f9c46d03e6300a07ac10f054211b487982e305c219441c187a10db6533c8c592e906e60dc42cb8d711eba05a498d80f503ce1d3c3a490e1173b2f5c5ce41f39eae07cc2c84f87a74e58727afcc9514ae3ade63f890b19252d06b7a93170bd65b4c78984b089f302fc063802289132c3c766414186d64c0a087c10f0912031406380bf05ca098c16584f9054211c423684cb094211341da83ad028215c40f7964489f3043c2449317018a031c05f82e504c619442b8838308e211b487984cb094206e4011911924ae462ca1181ef0a52165a244c10f05ca122413182cb08e215c47388b4107e24e442c6852909f12d069d386199d6a37847638507091d1226244810e8ae35bd498b86192cad122698b82e504c611c423690f31ce23adc99b84cb2232112475f94a505060fc41d59391168212242b84eb7898a045408689b9219a04f4bc895c29ce340fcaf08133026a4d826facec31af23adc81c804f25d9353e1b983ae99bb12ac25480f12c692c967e283712a4113e648d83f11a9e13e254bc26d054126c66d48e1a92b30a0c1d5827e8ae34d6c48d8ebe859f4c2c140d4c1075d043e165810f0ae20b3c14096450e3e4d2c39286ad1ae10a0608785712cae519c186822105010b3e173810f059e15c420681f103ca25644d894791c32504454b8aad85420eac974846c952f0eb4a5693170edd26c61c193171362296615083ab2d8126c698b89b11559256617382cf03e20a022cbd35b1bf225b452c4571876a0a1416586db1be903d607a839188e2128423642cf821e05a4b2b82ce86170a841da42cf8b224c92140cb8d08e104fe98b8282821f043c08bc28505965872087c10f05ce0a041da830b008e5c441d686fd07221034a56813f28f2045c1c0908f059e149209fc3ad295a1bf4238846d1ce214a429281ed03f21614a3596f500ba13c42508019027d0e461738281021e0ed41d686fd06160b2c209839128f24e646b887252c890e4608783b5048e11c42368391079b1284265439185ce1bf41c8877b12b259ca087c281008e0b9c1d683b5021e0dc41e6857100b63d7a2b8c0251ce214a21e6c67f04f239ac1869793240d043e1da83ad06d60b9cb88810e85030b9cb888383076a0eb437e8f87274e0a04a3c8381026e3e2408e84b31f0211b4262931708a647e42b84281876a0c2c1d697110502058c66e4281875a1bf40a382470502089c1c093cd08e256442364281875a1bf420983cd15320f941c182290722062c3bd96730e9e4a7435f847108da112c14084b3088224f459285971b8a2a5a1e6c223079a0e02185c67f06153e360b08f8982c64c72087c413021e3e227c3cf8702c2058c7358f89a94a11b27c3d3951f02104c0878f5fa62e09fa087c67f061a043c1128b229ce31c944ac4d719ae211c2591d67307c52ab69d396572dc22ab40ff975717812ab62c89757164526c613f89b1155939ae33f893b0619)) (q (ReplayFast.packedGroup 6 0x253287ec78b2bad43ce12492329c4b281c71250e3844e55a286fc2412a5538be2128e2e8c9f1e1432750dd940e58324f0c24113c1436e12594c4a1ab15dc89e4fef843a3fba796c4b91e5939de1fe8e76942717ac509502f8732472a51ac7832b5119be33786710fed23de28281d3146a23da69ad26b054929f653e8d352581400681782a708b6150279ad585279a3c6262dd5851fce3c625acc44d200128e63398c5a946f088c1138f3487d30fa45ac4a33947228dc25d8a39146628da3aac7551b3931c604392cd18e20aaa864c1b90411431e9cf8227249d42de0b18161004538b67508db51cde35dc7598e2d1d4d3ec607684ac9eff0d844e78cca9ed70a5c14a84709ebf57545304ef39de63922182c3052a3925464a88c8c9e73383c3334ab195622fe482e8bf0927709b4a63430d927627041864b839706325a66dcc9918fe0fb463a47018e020d2cbc7405988d211c402c8fb098fb336c95a49a99c0226a25b1cbdd21ca1722380cb632f1d184638085cf13a6189c13a844b0c210f8698283e093ab31f48fd96af24121e043c286430c5a4d4219cc33913a93c1e3be95f49c1f003ca164e0b88da11c426184529beb0fc474f45578a1e155a63ed1fb04da0ac414e837f00fa26d2623c27506fd2eb6313827505452e0e0fb83a5157527eea328c8491175674696444f889e14ea40fc775111518ee69884b91a1d172e2e58cea8ac355cc5b043f394e628c42bb8a6a840f1e6c20f8c7d107e08644fd41f99c160d4c7bf41c988961a04254400f840e0b8431d80f50bda0fcc3cf81c92dae168c945846308c259b410e822108264c5cb7a9673090a2624bb3800f27260a820e4c63b07e61e7c10380f5262e207c0e481f90b0e45440f68461258a3d7a0e4c63b01ea5c141f985ed1e2623fc40f879f2cda262431f820705c20f940e48413212e15841d6860b08de0a54b414561adea59b431f93db0ca21674707856091ff130c79c481f81ea5c1410382e105ca0724179964a8c1718bc22c81f287e703d431d820705c20fcc30597050bda059c818900d08b2115c0f98b828c1703d431d820705c23bbc1f9d7050bda118c265846108aa3c4c98b848d223212c4112822101e2296413f83ad06ae3daa103c63b040e1e7c1f980f5039217b432896d70b464a2c25984612cda08741108f13262e1214b39864313120f8418696bd07e2182c02192e5266e3b8c84d460b83a62bc45d6430795ca296c7b6420781ea17b433086430c7e3c4cb8283f30c7607241b082e723d2010c291820711fe08348768fc302865b1490f84511e0d081e0219049060e08941108207266d0fce31d81c901ea17b432883f32e0a3c4c33096f50c7e190c40f879f13120eb417391e900864964317933701963ce462393db0c1523fe6fd8edc903f0fcc0e488fe87e703d42b5863b039217b416584632e0a3c4c33093172dea18fc3218b8123d2010c230850b07e61e7cb6292a12d7a207a1f9c45509660b2c1c184cb20920c1c2469119044a088411383291bea051452c891327ba41849d383f2970303d42f696fb0cc123de5c08eba85673bbcb709671044212b447b40ef8cc24c5cb7a82b301de003a282cde91e0a141477f509b88c611841504b819bce3bdc77890810a0a2e0266ed00d294a337284ac0ed13a612b2843d4a10409420677b875d1de127d6212804f13e918ee31d83b49fab4fb49e5463b81ea17b433086430c76118422b9705052e5a0a31dc63b07693de6b708eee9e0f3f540114d378dd205e469b853291ff5b3476e463b91fe03d42f682a108c61164b82863a9de70d4c6ea460b87e2182a76ec9871ddd2f565c6850b21bd2e3629d853d0efa530a53ccf051bd24d4c74b48ff852a0a140e483af06ae0dac6c08f051bd23a5c477c02926a5032606486608ac337e430543319b0603fc6df424788aa487a0e4c331076a0eb437e81c90e5217020e4c0f514f20cc40e483b52e0a519c00a81611ac6144c02285ed0596198498b86431cd6091c9d396e111fe0c1e1b084551ef2132a123cbd5294a23bc8f241c981ea0cc402293b11dba072423087290e425b5c12383ad02ca4f34099813507024a7c18341c99dba0cc400a80f514f2144c02293b12ce65c142b08485075a05949e682470dfa04cc1c0804502ca04d49e697050bda198498b95e117aa190cbb48b8d03913b7619883b49b773b747834a79a77a03d247fcef31afe3bdc71f85f90bc223fa2a6d16508250cc607a80450bda10fc279908108ae24ac230829b276229e417282e12e0a5d4cb7a8dbb081a058492c8331206215326ddd3cd1b7529e62f6845708c25d4c3219086903f0cfc40f46e184de1b824ecca7913b1420684082e101ea24ac02285ed27620d84b8293172dea444484a82a108c61164ad886611b763bbca109030a12b4fa42a34ef986863a6276ecd83104e3b722a3cf051d2e3bfc77c8ee50686151c648508181ea17b433086432102118c22c90879dde0b9c818979b2bc1420607a85ed0cc2190c022843f0b560a827b5cd811e0239047b58edaa09311548f24fa582ce3bba771c6e1050536ee0b28413026a5d9a2d5c2e72bc205842d5454d9afe3b5c7788e951dc636ec776802b009e153240fce791d7e3b9474b881f1df113de7d38fab09ee3e9281bc29b002940c61b096f525a6256c0b349b7936e) (q (ReplayFast.packedGroup 6 0x54c231ecfd71bf116ae14b926a8aeb08f4971457188023d920fcc1f9191915b678283431d2d0fae8e38ecc860f41642b14259980230846118bf7078e301212ad63104aa5872077c6c7183901f60078666802f001c0098b58801f005c0778307001e49242b683eb0c5e5c1439882a700fa2684b6b85ed050a0b94165886720620964755456d860e03bc5a0800f86c215c40074509850a5872219ca1d15250fae3f28e0e860f045c07742b3adea4b4c4ad41cd8596122208fc869125d03c654d841281df00540e68017023e03c415982e101de59c43cf96d7060e087c01085c90bca4b4c17282cb1e26170447f871d0e024ec4777892119b22aaa183c5e52ea63c4c4c48c0c823f005c17281cd01de047c07882b30bca5b84ba98f130c7e4074a0c8fab1e920d2c51d411f81e203bc2f281cd0b9232dc9698cdd02cd03be07885e5039a005c170865106c212cc15983070f3e5d4c7898989181a03bc08f4307856603c425985e5039a1944b7a92d31c0e3dfc1128221044e283c010811f8b922ea2078c01501e20acc00b811f081a07345ee82e505c219441b096f5262e1cc4b2b96d324b211bc238912b19ee10f40de8ab907d62c4c1c58ad481e30acc00b811f039a2f7417282e106c25bd498b87310bd6595c47a96d3251a18fc66a84cb01e209fc183914f08660e2c37e90e306fd10ce6ee8eac87d7291c51e8a1f147628fc368873f205d0c1e1f2856b2f0224845518a1f155645b4554411f802e0acc18381cd17ba0b9432883612dea4c5c39884710bd65b4c8958cf722225b5c08f4307856612cc0e6801717ba0f9432887310bd633545c78b211766457c5e442b3839a5a42148d0bb082508ae2be8a72839b03d42f68f130cc218fc1da92b7001d047e3a882b3145101de020816a802f18f428482910bd61afc32883610b56275470b862f199610ccb82912b1682369c153829f217e526c806807700fa047c77189a106525b5c00b934b23d21ac41738301060e051c7ff822b039a3dd44ec89511e2a29f45d084b6839b244c0e689d912a23c542b68c82839b0734489430784160fc45728575060d005e00b83eb0c5e005c3698e6b0a3a089411390bf221116ae706863d0a120a4470b862f053e387413a85eb2dea595c87f85aa9c3b18bc1538077027e0a7a706c2912cae142431e8ccb16820d84148912b2e0a17ac28b93170fca5b5c888862f054e11648188ef11d4e379c1a48a0a99970a44b2b863d050a28ce1658fe08aeb3c7c519857514f918f61489657002a0a442f583611996147470680410fca1b4c98b85cf0c7a18fc80e8fad08d9332e28482910bd63c4c33087e50c7e40746654e178fca0a42706d6fd0521369e3138271053d35068f482e6999700545ee8cca99ab5bd498b90ff06c203bc88c84eb0995332e00a892115492d062308463054d24f614f8467053903c6078844d168114267d78290839b24f47d3850903992f6e39f873d19a92a7e11a8ae89233183c236489183724c5227ece1d09fa395a40ac3f11ee91d464458a9116e1040611d913902011b4670b8a6c8663547c3a88ce885670cc477842919e722464311862f0bca0a4432896f52ea63c4c96990ff0c7e224400786d1251a4a443cf86fd269e30341594701802a1c02159c0150b920e2c1594701871638b2368c9191122179431196f521fe4b4c148881508ca115c81882910c5e003c38086d1196e2a7a368c4f30a2614647538ebb1dee35fc77690810da1205617382cb01ea2054279804117b6058499b4bdb86c242544c281672cb9224648c97530c7e179431196f521fe3c4c317829108c2119c07a8891251a4a443cf86fb0dfa4d3c5ed8c0d05ce3afc2e4916b16ca02548cf489188ce179431196f521fe4b4cba9862f0ca23dfc70382250442089c507919f004235042e488909233003c3984291801e0a4247bcc93191a15e464c4815ab0a261c88b4291852220543988ccb2dae24648f4820b11ed246616595851231332e23084671995246688b964d12d9205614887311232179431188152dae0b2cb7a93bd25a643fc1738e0d229e494c87093b917ae3c644b6965c902b1cc423086230bca184c48c8ba305225bd496990ff05ce383494592531c0e3dfc6d393b9130a089c5eb97071029332eac2935b09d3248456743eb86024a62148c3612dea4c5c14892910f3e2e8c3988a050dfa179487488ff01de43fc2748ccb22a200542c7892127220fac6848eba99971944259846126b65d3a274c7310bca5bd498b90ff05ce07f47064291a62e5bd41b093731c4a0a4439885e50c5e3a0c87f919f09d2561476e44e986c20054b7a89cf26e60b2c2308ccb1c0e088450785c926b613a2712d3730b124c5cb7a836105221cc42f289cf1e6238946d396a91f49369eb7a8f7f044e3bea148d0e90e610a3e14782911b4d3c7e78f83351e753c6e62d91ad1e31381e22d977c972b2e545d283ed172d28de51b853c99ef145cb2b4ae59eda381c78d834115c92e862b9856d174233da12cc2591c391b5e28b86d696272c4c0104ba38c5e1cc22b6c56d0af22e8a4f5d0c313d53cb63c68f2c9a834914ac24a17a5ca3e22445ca1711151d263a48d40946b1c6cba147038ef628d2227c703089d1ade31f86b6973f03145cf5123844a4d5a182c6470609444e1269168a1ff092c958494d872a) (ReplayFast.packedGroup 6 0x574253ccbb5013e0b941658457050a23be07b863d9db636040278d952089163e07b8d9289cb0b7c06283af08264e641f18945049a26e2263c4e50b1d038612280e9098e048204fc09f023a29e404f82a128c20384974846e81c3038404f8a7904820484a30940d23b60a84062866701820dac6068dfb11de33dc1ed8bee81c3027c53c946101c205560f9846e81c329e410082a1013e09048ed9461281a03141f2941104c2199c1d784111fae0dccb7787a102aa18f49f28a0b221603825d5c09723ad2ac69d98efe94f32eac5db8ab1013e0a841b58a791fad2eae55882a1013e2eac1508ab11fae027cbd59467176e0e0c8b1913707e20b8c42d96cd134a32147d98cac97d316c42da9300976f1054558809f05423f5c209946722c62eae8c5846e95632ac45d5809f05ae0a8447783af14f35eacb39946708e2199c896804321520344bbd809714f12ac65d58dfb04c6027c1428079017a0a848ed940d15622a5c13989b921822edc4d292651dfd2ede6fd91db2dde449c3bd83df07e22edc8f183ea976f142c1ea91e90b664bfa558cdfb075e5eacb3989a507be0fc47ba84710b22142c558846e9757105404f91db05be104cbb493e507c641a43bd8783224e42a407887511bf22cb664d8fa696472c8c20948ef86ae0a147468d791bc223bc7634ab1828a2ea24d3c783264d13d62f680f485874c8472f962b1b41055616181550f0d0f56285843e813f027c33384f5013e0a8407a966d2dea190c173810d022a031422a83d5201e0fc4558454d81ee368a27ac09f0cce132404f82e501ea0b84150945928f217b4207813f075603261b980c8827f03d42f682e1027e004c70c86612dea104c9b19766881f2a5ca43913687ab0dac5d34331849203d42f682e1075e3f5c13a81f9a58e104a0dfcd330cb234ba04fc4c9013d042616f854c813f103c1c184f5013e0f541d5967328ce045408682a1049212cc262810900c611548668a0305ae2edc8f18591066207e2084c2a1049203dc2368043134e2cb41379137037206fc08483df1bf615ac70b8b6729fd2cb653c8bab03764b9a53cc2612c464d24981945b1bf603824d3c2d715610f5604f84f5081e0a8425983af14f22a5c1b996232a8e269c3d08786813f13d42078115021a0a8406280c3017a027c1d583d500c6183c5d4813d2f22131422943d585d20a840df82cb1bf6269407b8ab107e25b9c6e741bf87aa38e437f8fc517d1027e27a82e9081e04541508249075e57bc54b827306e64d844dc81bf2b8e1e8404f48e58f06239489b44f5881e045408682a10492131427a8b2d00c6183c2298a0308292cb627a83e5081e045408682a1049212cc1c1846d008652149b08fc52bde0ebcb399467165a44dca13977b1b4e008c100813d0a4603dc6fc94ff11ee2d9c7714b2dabde29642dd85bd27c2515ca1d44f5898a103c08a810d0542092406180bd09ea018c3078453175219ac09e976f2b8513d677882a11fae03dc6fc94ea881f132420784b305420bc4a72945928a251e426282d7165a09bc1388ab108aa114c63c84f518212ac607b8ab0965b29e416b80f703e62ac6b668cf094f30a847eb8dfb0ee32ac464b460d8b1a395a207c2a10c1a3f5c53c877101ce512c20783cb28ce44da3b8c2a10c1a3f5c0a081f30ee23bb253ccb2d2c5e104a306d47914f2183407390ae8c1b32241d58a7928b20a845f5824514b21834be24beb9bf251e4259838317d63a1c89190ae97d72fc448e8bf881c32fc45f58bfb17f203845fa4c8994f20a8426484b30c7a325c9378ab094f329e45968c8903e63bc638582cb0d393bb6385869c991332241754ee3990a417c6564dcf8b1a368a53cc3af06ae35541428a78965b0baca3c945905420904a25939b08562e7c0718cb72b8e373c2dd96c114b20dcc59687869dbb0394074950b2efd262e4c583809caf1d4477f475d8eba452c7884e2d9e121d6c7854e258ea23dd270ec5d90ba23c3a3b7c4c50edd2c8e59183ae9c2f57b46564e0f8c8a5dfa706d4730c39381e64988f71bbb44cc63f4dcf973e456a6d3c3cb1c71364e6c0856d1c82410c7814cf7aa3a5e2cb9f4cdd8d22373a66ac5ef0e4a40cc8e64ccbaa064a142294cb781c646c25f3c6232b4a425a5f1c4612dca4f0c1504b5b99f22f9c3cc8be295df38045ad43d9809e2bba04fc09f0f0e192c1ec4c8386d64c349b14c21a94e0a9a606c2632c46273494b832525852eae9f092970b862e9a2f1c5e321212ea6124806300451d567b387551ef9038633a80e087c3098c1f0428f851e364a597cfbb165e3e5c2ec8f94965f17442e98f9887ab0f5471c42d7965e0b5a1dcceb50772471a4d2cc9925fa324a4c9c99328f62692596c59b0f410b5e16b8b2c9743341c6708e331a1d1ebe07a82ea8bbf177c3d74b59a526104a589d06118fd2bbe2f0904494534c5cb828a2895cb58bc9998f8a957326e4a3c4aab93720462531c689299915d649f8575046a298a554c227028a03b2551c2b705d12a6e0fd95e0948f0ae415b90b7082528fe7f28baa92a7414c1b796e6924b24944a94575927e15d45774a3d8f1e166251dca6121ee29b2514d1110ea1287e9f1934a93ab178c2eb8ed09343006426f8f9a8dff487c37f4989a6423b32497c36f1bf123fe317847090d309b490b47019ab60d4c6c442d785ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e1cb2d961c82db40dcb0e8ecd050a58c4171816d1caa3c141a8856d1f6a3afa0b6cf051d9a5d5c9d783510ada3afc6ae836b1e8a04dcac780071f8a147c0f8816c85c7181483842e19ca25872159c58109b638442d1878129e90956018825a841300ac8204155868a513209ace99052635d2068c2251551032629486b70a4902d64b38b88813f04d408e809f016a032409a80d1027f031433340d18082498c06882e301ea18bc237953f226e182a09ac0b5013e032409f813504c605545c0866682ab043408a8e7103c63ffc5f282a0826b02d40648135027f18ac390872908c25ea407a8664826b027c06481350cce02d41d582e128b251e4150840f027d032605a862f019104d60fd8e70819302d409a80c928c2055209ac0c908e2032408e80b50192027c0b497ab0a3259cc6ac804502ca04d42b28751279a498c1d580d104120f7c40a420985be2c8a064c0b501920acc104824106e5082612a82b3019202d404f8d592ce6585c104851921ea4dc47ae84c50fe9082612094590411095606480b504aa090415983739cce2ab212ac0c9013e09041598e6704aa02d4022967306e610fc8ea816b0b6650eca8e924686e759cc4a3804528e10b36037906b26c90ace0648241013e01040868fef017607ec7ff8263004609667e282a084ab03240629459013e0904ab19479059a10ac05a83ab17c62ab2064c09f016a0324b0b82551ce205a4b3982d704b21314159850f28f20a84bb785aa8567027c05a80c92c2e095473881692ce60b5c12c84c50a3e13cc14294e50542337c2d584db0ea109661318f8102d203dc6ac80450a3211549e691150ea20cec3aa4255882a032604f8e7105e202d404f8e712a7e0324236841322c607ca064c169098a51649318d59008a14649e69059060e151a05ac0c9016a0a5c08e846104b2179407a938104a90966064811d096609642d3926f1a85096605a80c90596047414280f708b618f205ac0c9023a02d43339615075e096413180b50192027ca2c94e50d260a8454b92631fae47ac15943318c960b12159c4c9016a12cc3f44259819251e4a2c809f0542092412c8e190566512a12cc415016b032404f80b501ea4ef45c0947928b2027c1508249059a0cc205ac0c905e2032404f80b502d23d74983959f0856103426487a105420bac65b904d04b102d604f80c928b251e4ab180b5059b3864acf82b381c642da05ac0c905d60a84264809f0f420acc287858d075e104c0ad8373016a414a159c4c9013e03241759563056617c404f8f8105420324a2c83af148e09d42e790670c190ace6ac8b590c1909663c383732b11032604f82b301920b3412c86670bca098c02080c501ea4f34970892b08ae3c4cb7796df14520cec596425981920b34a0691db052e027c159826300820ee499489eb048202ec0fe94612226574485b9411252e26b409c90592c4618b421f84e517ae0962272cb3507010ee606482cd052e027c159862d0c4e0104062903f0272098c7c093cd05d233ec0e2940d23b60ebc1c085a50efa1e041f891272b6e3892064c4e50cce1394166809f018a13d407a82e305423e0449583b908de3c4c307913701920a0a272c2cd0566098c04f804109ca4ca47138241017607f4a069461024227aca0889cd222642dc09c8cf7135a0c1cb11945b10b62fec60f8c27268630aa272c2cd0566027c02080c5207e3e049e6813908de476c15082e90c1e0ebc54b9021120a5c944bd43b981c254cc1d742cd8566098c04f8041021a04547388fef045202ec9ff42b3813e07ec73881fb265240fc09981351f020acc14b84e4856707ec81e8169207e04d499482df056604e4238851916b215b455842b3a24e1decaca40d385ae3afa04fc09f0c5e034c04f82b3023a12cc1dc85e50c324e0416684c91a8518661dc82b301a62e021dcc2b3023a12cc06994e505e20ee4b6687708773169c159c0d3013e0a5c31683b90c320acc4c9826320ca4f8c53b8eef2d9a326a159c263018a030c07a846108ae476ca0695b513721184131975325a60acc31f93272b6e1d44b1c8fa7028624ba30cc8ed0772034c04f8297050a03dc4c988ef128a1864b1189e11936568477995e707f23b14a848d7893c303a490b8baa8c330a14b2f948f04820b5c30c48ef88ae492c4774993813e0a1423083ea928b3bd475d82d9222d23b6476809e925f37ec64d43b9813e23b4333809f01a6091426488ed0242476c8b395390c5a0a141dc80c113c2161c21f83af2a1a303450643b981a6027c12284c9281a23b414b93d300860b5c8f18de11d8e0d4c1dc48ed852e03dc165858e8b4b0ba41318aa313ca1d242e7458f9e0a36046018e4087d74d6c6f48f0506a60faa161d35b2b7d034e161809f01a6047423080470c5e51e414b8667075e42bc20893990b1e251c9d242c3813e18bc069811d0992118407a82eb0bc618b4a3c8297050a0ebc2d282c311da58bc2c748ed875e1e84a3c84130482512cae380e3125e5eda161c0f70585169686d95fc81a7027c31783af14f20a5c20894b5082a06ec12080c10176523c2d28993281a459c0699399128e008c5da894511da37e45058b2c93270ebc1f28383096604349b08213136a37e44c945a5882a0904a5a8411099250342d2916727321df44a38bb507012ede05d89b512192ed62088415064a) (ReplayFast.packedGroup 6 0x20cc6ba82a11aca2e445e785f90c3646ac24888a9115e22b440d87f710ea22dc35386a30982196c3c788ba8eaf17742eb8f0c80df0b2cb19810b021a1d5c41a806f009a20cc723406f821a58cc3ab883500de3bd241ac0e70596038c160810b021a03dc16c88351d760f2c4198e951c7e58ac6c98341126a3b246f381fb16a920d634880e301ce039416587bf238a20ce4c685bb01ce0884112860b17de2964985475781c6039c08580e5059658cc3df898d0b760b04074810d04423c3416c8ec307961d5c027804d1dbe3914229860b21064c2c5f747bf850a4df49d347579d3203dc12e959b1e5e0d0c76881fb02d21474787406f805658cc07b829300de09743dd87bf116e22c4781829300560b2c4c685c30b6618cc07380e50216038c07b869122fa16a432d870b05961b1c36c8bef26fa39223a9d69708e11a863e988992d2919ee0448637240118d68ec89308be7109c04493b688675acc5178432828b14440a245d5809a00b42ea85f91c19108e3028bfe869b50ac39942f98f364ea20cac1950699055607684aa81bb1ac445c404b935e5b6a01bc193031e414200ec5d90d4200a400e90272c521d5c3a988491096223c7bd822d103a05540d48e230d4204ac2838037084603741e486390fee012c47085f3292d012e025808b0f4503763758177025600dc2118835106e20cc41488d90436229c57094d701ba17cc344863505f219ea27fc4ff1ec12386ba388e129ad177e1189340810301fc040401d8bbe0072166c04f0599364e026828d211912d625a9492902f538440b4233913608ca6c6c32b2b1e37cc09d941085ff19d417f4a9dad4a142c21f800900162a726a5c7250f413526357850d0dbd3516bc8936c9a73166c2c8460b8c164432697c045264523b611b88ec9343002c4d04cfb87560052167d32d059d296652c82a692f310244bc49d193a2400a5b1c28516c533de01d8f8c94870104521400d801a365a0f9c1f3054d32e62f78cb894070904501430d8e360c32678c2632191337e1318f56869b0d3479f4cdb8cce13240074925924a336a65bc5812d0932261788c798b160b9a615c6f90e65309e3c586eb0ef10b16ac582c4983f0bc416b4b2b813e0eb22c5d73d0c86199c330975309ea01fc5f7858a95632ac45de8ba507f62caa606c4f50cc10cbe31282a684eb3f2c2e78275065d28d60738a3493a7274c8544ac381ce271253ed26322251f6e11b83fb2ca61f6a504c6d50c521cc20afc129267a057a4ecc9d90f361e4469849d999d61e34677466389e6599a2b9c00f0cc512de53e84b70af215cc4ec8d390972352a3fed06714111ef6149804f0056082412d9045104e2b0c11a87fb0f264c4443f45ad8bae1a442d6932e8cab0a1400a426b851a17e4026802b278a1fec7f9826b0ffa1ea440187bd0bae4efc037861b141a1e4c32a4ac9809e4bbc95f44d189a22b22601c04101991d766a4875d1c59043e0878efe8e871c9c1d7431b8e860c6c8fb4bfd9d520e0406194788c17039c3054bdb868236ca281cde90a063bfa4abcbdb12ad2fe66ee8c928653103419448b98a2e5d7204dc09b11712fd6253846897e3026c1828331212d23c67a18b0f1b1a23c47274bef813e0a9a5f5c07f17cb027c1da4be3910656841d289ca976b01fc3b548b38c7222cc99d497380620a2e145897297572eaca8c8b1c97570544ab5436daaea025c1b68ec0972f470486b4b838d3e4f9a5c0c79b071e1bac95184e696b3254477f4b2d97fa14ea591c8770c0a1722576c5eb2cea550495b93d89587175c1498fd320711f262eb8293009e08223e2c7c920690fde043880f0f8a22dc7f180b707ee0752558cab10812100c5cb4ab1963a0ff458f4aad818a047224cc46d093211c20fbcb8303ee0e6c1cc8ac295531bf46a28fdd004107ae06281ea95472bb455196032c152a8e64b83a519011a4e131869294f301fcacf4575820a3d342ba4a779ebe33a249fc93f083d291e7ec959e9453003c1784a0d809a0a2410449eb86c2002c00993551cc52796843820a93c30ebc4eb83b488733ac46da84391d4126b614f80149327098cabf8fdc8b4f02242d3498b80624b7c12a48b9a4620c143c34877850a00545ee44d9a59a22e40ea4475825a00a42fb87a510ee19bc3fb936b09b211d406e8494915722acb4940fb842e03ec0ee497b89e6434c5eb476b813e1dac1da4967a9324d822dac5b50b62396c9b14947854e2ad24a2c20b03a62cc23aac20d252648a20f3c1e70ea910be2178e34925f49544c548db9d5a377c6da8ea11d16236c759441b9086106a0c6d6c5031924ae18a8bf6920b08648c048ef82ee0e1cb7b48ed8742107a3fac2370dd20e949a247e980da00546c0477197461992334c79b0cd11d9e37e85b68eab130c22496a7238612ba38cc3a50e311ade0b48de883cf130c224877f03cd199600a8ab48c7b01cc00a4619a2f6183600a811c8c170054090401f83fa39c2006c00d003e05aa163c32b065a006416345ab8a1e4ae203dc07b2d350ab631c82ac8b4f00cc9e091a28b4b16947658ce88b4b08fc98c454799d22bfc1cc8c928213042420a451985d65de415a84128a032c3c7a044e59d423ab47598501161d103e1c6839918d50ee63c8876686e70a6c7554345961e3b52171c07f22b90b860b18205008614820b6c16d05c2)) (q (ReplayFast.packedGroup 6 0x54acf81690b224ad40848deb16125bac5be4109a56a2be40848ce3074243da084c01d1781005e00e8bc11822048468a8ce30622304468b812102121e6c13788431136005c0ca81b91f9e317a0dcc4c5249a1134107419599c6345c00b8c1104de210c44d81211c0a466468d401799c6304409080171c0a06e200bcd1700fe3044671831101d2131400b945f1675005e262826f024204243cd8195002e083a137c79b11da4294586420fa49a11048068b4701ce01fc41f8843110e226c2ca92b51a4e344412090932ba211fc8b780c1241a26d465e41b98372100489f41b99eb22c320cac1090cda1a147028195295627ca0cac401161a0e84a55961a825b1e3c646412180fe1324122811d0cce01be0378120821308fc11b8b08803b338c1888c4d021200740ca807f025a06e4107868528c60a5c13780e7050a321c240863304e21054181d623091d09c6501944a841f0a1489b858b299e4adc2408a7f1d8a52ac24741b9825a0654136827100fe039c2f781b9128a27042e78cd505763f04a2583e907a106e6096819504da09c40dc913719aa0eba0dcc6b10d5a0654136868528c6120450f943b216a3a34b118c05125630020cac12d00fe439c150412d9d560e0c181826d061100760848c4d19c60ce430c831119c63134084807f03724d742408339115e027c0dc891f04da254400e8e05013e2d1c88c900d242613b489683cb1c123a7c7638eb51d7a35e40968194803b120419c88af013e06e448f826d12a2381488c900d0b1644b41078e8b1d66377c6bb83d31d4204ac00e4951841e3a9a48fc09f061122be19c807f21310c0e1818add070a2b3a1e0caf907130e646464339890212cc03f9539013e0ce4107826d10422a8a19cd47b1a29083e5d18388837312040738241041e01fca9c948f2896027ca3080bb01824614259826d04de280cae881b929b6573c09e8339060e0f0475683d312a10f065d18aa286730904ae895cf018206e450194db0ad6080419c8ca1159e0c0c82f420f915e09bc13682610482039c92a8481050a03dc5c8807f2896518450186671f4213148668bef08c218bc2f1820f078122be03f862b813e0a72240c48107f21004652448198460ff45fb43e996660ffc1f44109989a247c084430387320e34636410980fe31345f088af01ce0c445f18297060604246448413140a4582084c30301ce18ac4e2829704de26e40b481092b0a3232181c0e70c5627142e1826f06062fc44dc810909012fc6a2c829119112f8e5f088af189a0c445f78be328b2322420982af21764d2c1754be397de0a9c137827101ce030c4dc96971ed604543b7813d2f212f86457807f1d212f3e2058b6a915f3134457826d075e2a8c75548af86223134bb980090f0a22bc1d7807f152e2ff404f862d247d22be626830981ce5dcc457830887832b3c64b83c118d91d4e3a9809e972f0e647554b91816600f40208118970f08e40bc86e90f26538c8e89107112e224c02788d910d605e4374823923a246fc3c99267276a3714883869f0c2e00a423a949c96a717748a3825a95db0dac1e74ae1956e306c6078a4a95b728c45b484b916e529ee25d913e94f348dc26d964e8c3f09143d043038606187a517c24b17c12896aae96b8936737946f68d5b0eae1ef24d7d11d233d263611b9754928b270489b464395d201b45d945738c86162c2b94935a0520052498c239045a2dc248fc0e714f120d6b008ce68013002441a48fb881a238615782e89163102caa748af80fe511a456c23115d11c6e03f8b2a8563039c38d91fb04da2e1c15897731366511a453cacd070a2b6a447c40f2e6921d600782e88e671ccc3158ff8909710f40234835803229ea370c6e1144920ce36281690db627a471547c7839605a4205950d2bd1102e0e587c715f2102c56647c782a2054c64641d782a20feca9d968b28f6085403384b311f6075a263c9a1098e14fa3dfc1ab19cd1e3e0bc879d2a751a9e00583252a911a8ea7289448cd350ac86c82a48c6703d4576461bab3230c22d6cc7f192a322c3348a568aa3179c47a8f130a0f18fc80e87e489834ba481090cc87b716b48d2933087730b4499d433195ae100c5464305860a0cc4634840318e50cc620483fb19750c165a78b3f07fa2d4a16cc1cb0732054478e891e83bb15dc39e81ab0462210c41e87eb1072233c0ed81dd0aa615441dc90cb025a19643e340318062177426c41b5873e06d2160ccd71821097615783db044a2e5a085d7792be20bc200ec507003a0654758406f80de0b2cb19898d01ce042c07480e306620b6412e829d17e2027c2e1910e84bb039c074810b059658cc4c680e3066201bc16c828501ca043407b9123052e0b048158f71060a35fc77a8ed71d4e3a542ee804f066a0972182c06f059658cc4c682272246039c074810b060a038c19882d9052e0b04b8380e520563dc41be877d050a03dc2608d771d623a8c2ee804f04ba566cb02968f19723a82260c0e701d2042c1659633131a038c198806f05b20a5c113912305820df43be970701d244a45f142c181ce03a408582cb2c662634071833100de0b6414b82c10796541c3178e6c85b316cc2dd863117ce2ad2037c75701c6039c08580e5059658cc3df898d0c66398416082a9021a03a407b806f1b0e36146bf8d7d05b21a442138d790796) (q (ReplayFast.packedGroup 6 0x17b4b82966d215216ec2e3866700fe04748b38043017a114c1ea8f9a81c30384894807c81c317943cf93170cce01f42b996f519b6187cb9084b5158601fc070811d23b650348b381eb05ca0f8480344b580fa336cb774477a19a14d426044758086033c065800f2ef111369268d70879306a410d88370791108631b887310ca22dc25e84770ade196a1b2c0092f290d8e14983da862f0ce47814255af622f9a0dac0ff0bba0954822880300061f12074c179099d02de12091b304c65744105816319e100a60148b6d01d22d8405b8b7116e6152454a40b796c22a540748797036a00a45b682372a2a05e43fa841f16d618d435f883f028e221c94084cd0a4615ac2c08b6f16ee2dcc39e80b6836b03a454a839f168900a60748029146206d45b88b61152a0e944858b72836b2d840148a1d01d21e5c54a83a5083e2104462884310de28c40f38b6901b614ac4a58b7315b60d943398699229a4e8ca0281b90c6e185430b8441257e022490f885910ae2d4443287f90e822e02014c0e90e162dcc54a831709660d8c3bf976b2e665bbc5bb8b610ad600a41d28543016e2cc441f8773036a2364a9e8b6a86c70c5c0748b730f262a548948b7112625ccc5b09693107e2d1448895dd16a10c5e54a80e9062e2dc482e8b60862f0c5c54a8b7301d21c2c0f38b6916ee19cc5b0940700522cc218bca9516e603a446588452b5a2d82074ca95096a28c41b1838316e60c5c2c98b7516c2150c48e883f09665ccc443807f01d22c841d5862f16a211bc220844908e903a625a8a3106c601fc5ba80e90e4e3942074c3170b260d8c1c18b61123a5ccc25a8a3101d22db4aee871a81d312d451883170b260d8c1c18b61123a5ccc0748b730a8620fc44387df096643dc2b5894902f210840a3844d0a4614a4266843b0a5e1104ba286bb1bf22d12226cb6116e611345b544b586c60e0c18b8b7312162d8223ad16f16d911360bc83a113d201421b1cb6116ea2a545b9831706c612cc25d8a31089a2c841d08eaa889b01fc3178ba31a7611c21b1cb61152a0c5c1b1891c862f2dd45b88a9516e62d843cd8237062e0e84476883f0fbe585c518806d06ca079c8a98b6c86cb28c45b9879b16d22b6c70f431796ea2dc4b0b831686c70e645a2431796422dcc5ba8b7116c21e6c54a894b146211d41c183ab0a862d4441f8843108205dc414886f118a0c5c90a836706ca2db42fd86ef03ce2da456d93a32262501434c8e1f0c6e21742e8844c862f2c845ba8b7108ea2d141d58b51062e2a545b98b610706150c421886f107e221c3ef81771462252c5bb812509b6195c32984b5131a0d8c0348571280a14cc5b481e716d915c62fe91ff274638ba26dca9516c208dc4698b6903ce5a245b6856b1bb2463c5b5858116dd12d654a8b610a8620fc414817712964a0c1b48b6d0de6079c8ff970e88eb2dd45908b730c5e2a545b0879f12965dd42758b6d16a20e342a1883f110e20a490a8b7700fa3d44298916f1ea617dc35486570ca647fa05bc7930e1608dc05b83a500522cc432c8570836b2dcc0f38b6916c22a543398659046e1004469963b146212ccb77856b0b02463c5b740b7846e0e94b0f884311362dc425a94930b2a2a442a48b690966547c5b6844909b65b8a014cb75005220cc5b54029846e2dd41d2961f108621bc41f88d9110e1f7c3c6894b09e62d1c3098617016e2db48a987f502f24a549408067036a1b0431a844108de00a481284b308ea1f6205bc2cb046e587c421886f0faa252429581e716d223045188adb280a036c89881051c3e022403592bf0f8602da460c07f2252091426488c0968f08dc1d2961f1082231441f88d90f1a2524a948b6d03ce2da433993a31fee28c4259807f22520914460d6ef22ce0474a06877d098f131c4dc4407a80e101c460926c8daf5bd436b48f38b1644da23ec137270d0626479965a803b51e40c4801c80ab513c23e4053a5ca01540294b3badf21abca774b3388da17bc0844b0d8f2e06e2281c5031d992c26b118d4295bb3aa41d646a385e21a8a56aca791bf129fe28c84150d4529e6209962f082925164a2926e88fb1e1c503847c94db404417494ae921b00ac6af40c7818e011a368c7c125ad08ae3688fed146208ac536405380a624324a2c2cb128a4064b194a1fa4de5872280d1050a01241625d879500da0e9c482925e86173f5c185437782a257ea192c019064a0b221b7c36f06ee0a72501c39917e527ce1d5829c93830bcc18889c0853f0a7c15380572b11254674381fb2c45251692581fb24dd205e15382a1256e353a12cd65f102d027612c94df2bde08a404e8d3c925725ac6a1491f860243ca457cdf906d6243a427c3ad1d55205e5f98ab7182e301c1cc891c84af399410b825685670acc3be88168a7714ec783853c902f1dec53c466d8c32003a319d13717de09f2276c4c5001d120640b90ce889b11343fc447f862e1ce490e444d8cea215c3d492bd0c3a41dc8bc43e987165c1c70043d1824644fc5dd433996ce3252184d10506122b547588d771616177422b9045009e3a8a184c46116150c1e195884f065909c62b1849d060d09be4928f3c841f139cab29404837308ec63b41958b0e1b6a0c2c22f21a90486a76940482133f04236401d830a26e200bcc4d003a005400b84c92131005e00b80e7003a) (ReplayFast.packedGroup 6 0x21949b482bd01ee4dd416a8659232a253465f42bd907620c4421836108aa10ec21e853d165a28dc76c817105520afc15e92f1232a310a173c403074a177c42088c5108621bc3ea8797045a0ac42958d2303ce341c33982e709661324b0d869b14d61854b3c8feb2262501405492bd10c611ea173c2b103ce341c69183a50bbe210c43787d5045a0b9c5358e691fd650149d180670882184c5ea846c85cf0ac44f38d2308060e942ef883d119e072cb77856b05ce49b44608c1485cf0ac43638c90857701fc238403789e614ac4ec82b105661b0435f83a50bbe20f4467884310721fac0d5960f03b645244aa873d245a13340a3814920422e3429284d710f621949b483a5075e115c22c8f491ea2364424884930e1a00da159c1cb19da34ccb7f919d108620f43f58839119e349417a857703b6583c4b4873d02921a7c47c9102856316041594009990a24ec653826d15a608dc0bc82bb16960ac452e82e717f6485c00491fb193a0aa415780db18f62d740d483c904361db420d42e785762d2c569893b194e32141368357050a0ffc1738c9713f61ba43fa89010fc2174c4038e5285cf1bf4a9691fc85630aec5a58c8504da25fc8fd82b10f0a2fec1bd83ff16223afa15dc26d05e60c4415d80e712fe1e149cf941b21be01fca3c42bb927609b452e82e717f60aec1c942e780120b9a15dcc8512760b2c19083c3192e16dc65682bb1946367c65842bb8b6e32b4317939f02763214179831114121cc4a968cb10da64eac86389770576184464e43c395a6329c64288ab13f632b407083391ea50c865698ca7190a1df437e832087272b4c6538c8506f6266c3be8321992e22ac0e1905519590b9e6428ad3046e09b48fd8cb105520abc63d83ed214220ec41883c50626489c7e3829c801329744348c9d01b6321411d91fb055e31ec49d8ca7055209b4004832119620fb44fd82e7192e06cc37e899b195647f47e187832f2a4dba190ca5d10d2327406d8c85047647ec1578c7b1276329c154826d16962d740d482e795a627ec0bc8c970436266c41b83c2856305bc158428f8f2e1e446a940d3882a034a13ec02b059907b61b590c083d755d4af792a88387328c6428ad32a2a329a052d515191d019669884bb1a590086333801f814a019400793172e225bd403f82cb003e07ac17281c328f20084120842b1c3210349cd944b2772038cb8390b718420e2c13e93bd0b922342010c00f00fe07ac0e180a500ca4c5cb8896f50b16007c20981ed0bca118422d89cf0e9a4b4c87892c70dfe407401084f102d107b60f58413001e01fc17294790386029403293172e225bd42c584ed0596007c070949b0e6242fc15388f32696284c1f1875103da5dbc2a6845508a63e0429041eda11e5c2c10641eb814a019400793172e225bd42c5807f0596007c07082e703da1cc415385eb11ea4d2cb6984f303d61d444d296d5272243c482383f11f86088c1f48dfc83d70a3c55881ea83db007c00796f500ca0294b88858b08c25d4c4e7863f203a07b2173c00f00fe031452341ed85ce031473880218a5200820f5caa519e63cec6ce886724b90296b7a90b3001e01fc03282cb014a17942308b632c3902965ee8bef2c322f2a032c0f501c201943d087e508c22ed40074065801e13d4606863f01ea115423092d32e2201fc165801f01c2019417281c328f2159c2a687511c32512c9cd80e3216e4ef2032c0f5001e01fc27a8f13181a18fc95b809f0e1623cc22a846125a60e0c98b97110b160b2c00f84b301c22cac032836b12b20f74003843f014a07ac7c08dfb134907ae0628692814b51dc19d8b1312250196007858b00fe0b2c07095571a8202dc21e86830ea235b4558947680bf060c55c402180fe593448784e8803f199c03e806500fe017c07080210b22143c9d8858d262e13cc28d9711014a17948748cc5003e5162052c2cb098a01fc07b873108da0a9cb868d6711e23e049c7839280bf0194333802100fa13142c580e1014a017c2c68591272213cc28b85510a1a01fc23682cb01ee0a9cb868d6711e22d9494d8aa4819350ac303846c80bf0294070807d00fe0194259805f08c21cc4ac28b4117ba26a202fc0e1004216342c880c900fa162c052939104c601fc3338065059615ac25996272f0a56dc63c93611372017c31583f103d90296333802101c20b94b9396f5262e0294b6997052f09029607080210b1a1644064807d00fe199c172884b2e4e070c1f280650596162c2b584b32b6e4c9c2b489cd0a1a029401181eb07c608340f6836f283507b64878daf124258f48998aca83d7008420940c98c7e1d3c47a966d01910196333802100fa162c03f80e10ca213d407a846108aa4ec42c88517087a142c2c69711262e4b4c789809f038a45dc66280e5044601940e1863306d637ec728832083870b94a2c40218cce01f4120807f018a5bd498b81c3023251e40728021117251142a8976f0edd008603e807f018a51e4a2c81c303d610ac120873117461184507802103da0e2c1658dae83871f9403e80c5038607b60ff8c88838707ac16581c3168259120e1d721038507ae03e84c500fe199c07a81eb0dae2f920f5cc0d0c7e01fc2159607018a4adc04f8c89262e01fc21582cb048203dc0f695e30b1d038603e80e100fe44a426482450efa1dfc23784712dde)))) (q (q (ReplayFast.packedGroup 6 0x1ddc339867515ee2afc26181e7249a334457d8441160638043d3926704224bcc46f4539863e2ba45828b010cb22adc29d85490a7219cc33a868915ee2afc261915919a214f22a4c31f160a2c0432c8ab70a762ba412884b30d22334429e80c50c1914f65818c09144514ee128807a8a732c0418f84f315d2094455285390a7a288c11d8dc9160614ec566453dac2e1b6a29ccae904a214e411d8a230992585c1da8f4a8a732ba41288aa516022c143c68dc92c3e171458188450c261e7c39596010dc62bf439e88ba863f2ba41288b01160a1e3435f86c516061e7cb0b8cd1144612cc261823b15ee19cc18f84e70b8a586c41d84ef8c2614e4531431f87060c7a128cae916022c143c6853d156e19642008549144608ec35288d3107e20f457b88d9119e130c0f38cd124b22bec5818af90dd254f436284ef0ec609443ba963a8a9314f455b8667048601fc264806f80de047229ec53d144601fc2648aac8a7b0a1411d81cb16022c143c68acd07fa59f442188410faa21bc462853d24b212cc2618af70ce6501489880db1b6114f65828acd047614ec58186c71cda2c043c683fd2cfa20f44678af90db61b2492d8eb315f62bf41d78583243e5b4422a97568a772c141fe879f251a4a2cb008af90ad62bf436583588a731b8c3954537960a14d61fe8acc8a0b00a40b4850484a303dc55b869104a214d401480cf015e03846e1453581ee336412881e715f62ba411d84b319a22c0c58286e916be2b32297c673280e2c12287cd47099512aea16843f8cca2d0421f448b9c264ad221fc3731dde1cc421f807f09165b5c12884ab1d5514162058e02895713b427589870a8e0e647af443f86e61cc4433892106e60a9c43b8aa486e718bc33241178042045a105c1d3041600a2172cc1b182630446039515156d045e2f683730cce01f4306858b00fe03141728fc123b6045a1b9c6670bda003c03c858b00fe10fc33691db018a0b9408bc0e12e224c5c33097050052467c86e888b0b1a2052080c10100fe285a080c01506e63c0403f80150202045c067410180fe3b942828015050a019c05380cf2be20b2c049845908c612ac77786910cba29bc68588b501b6172c3d481010f2e16a2282c45900fe3b9475580cf001e0b2c2eb8015050a0a5423a8a9b08c637bc77a8e471dc23f540d044f585e64552278c34915d513be1d28713160a1b1457c44edae6a223c45344899ca21222217c6470c96425a064c42f0686291201ed0ad0191007e020801f059600f4022804102da2a0c50f44e98da628ba26fcab32d1d136e31782a6863f380418f838a89af322451444c1898a130423644cf87ca307a25ed5b906c2055225ac3f51d7d124ea33867d0d022852248c23b06b1120e458802888f705e4028444f944a13ba20dd5050279106627996970a090fce09887f68643109c19043598f225bb41ac43e3a4b210fa1f0cd8d01ce38e21eec78b11d61d921eac3411ab50f264578ef287874044326855c872745ac0b096a281a3256c25586af0d620342190c0270ba219ea17cc4f32c9a43845eb42e7984a3ec216bd40f1c110b1616b9578857b199c18b41e597ca3aaa00fc01f0cd9053e2fc828d2656461c32e41318dca1ce4360878b11425122063c1e503e208a201bc14f018e5a14b38851b08ba00da063c14f057a11740638515006d031e17c9021018e146c0a440c7a0420ebc0a782c505ce40840638ac71fbe04c2173c2b103ce0b9a188cae91602288cb3c8af685f3053c15e845d028e00da15ec5a10a36496415e42e7a616120a162c51708aa16820a7c14f0a76146c2c382bc829f0b9c1628361243e549ca4f81e70a2a143429c85a10b465a14259877b221e0524aa88067029e00a4a0f97b91c9600eca2e927e85cf14f42a0850d21090b16264807f17aa11aa063c2e70b4100de0f3803704864964946858720aa153c25984c926161df43bd89a105f244ac357910f08da110429b84510622251c16284f9018e398a162c3b51cda2764162892f2a06035490d89e507ca029c1c981b9064229c21c9cceb14c233bc6708c07153e3cb2190c4190372210c5378a6710de500a162c28506d609b416290b5287624946cd973886230ebc8008ab485f3161c92c82e78a7611542904037806e0af62869021057a0e0c1c58e6d0c5e5dda15ec50d089e40842b5812500521afc15882b3057a0b9c0a88e0902921054b0b86d50da65dbc6a283610b9e088cbb442e798fe3264aaf8c90857b049401484131c12054463f8957193100de4ec812500521afc15881e7006e585cb6b96850df612cc10f85410a7e110422d84cd2eee0e0c15996e917420af442182f919de339c4bc8c7e857b19cc01487eb10de125ca02821707e648bc52b4037824a00a435f82b103ce038473682b3006e38240a484152a46487c81086d9221e1144266912b09be16e4b748ba111820af44258a7f00450ace5748b050a962bf201bc9d90a5613cc0a882b318fe00dc64c42bf95d22c147198afc857b029c06782cb13621584b3c83f2829f39b42d6815115d22c0c5118dcd15ed052656395ea806f0e942ef883d119e20ec418884310721fac41f88d910521e5c385822d0a5613cc20182e70fda06ac2bb960f12d2076c8a48955245a00dc26686bf0d82051c0a4814f08e6029c810852509ae220443d88230f96) (ReplayFast.packedGroup 6 0x7f40f180eb0a3e0154540833f041a43b4847944f12a5015639487212516118413186290c460154878893881d70ed439381fb0082475419f805903fa4a2c23084b30706051c95c8bd7194603ac64f89c7159d02de03980412f1101ce1da8073017e025c0fd81fd0e4e5cb44a8840880e702fc05d81ef2aea025c04c8093002a01640fd826303fa0ed494584cb1eba13cc03e8493063e351c8248991089652241fa93a712a2123a02cceef057e129c15f830f00e607bc00a81fb03fa46ccbcd8263008211bc05b805880e70c3c0fd81ef03fa0afc8d9979b04c6078c03982e7067626f2173c04103de078c0fe81fb2f360afc18780732366098c2378471016f290c697851308760c7c04c82e702cd01ce05b807300ba11ba187c2bf03f607f40f7836d061e40dc777804103f607bc0fe82bf23665e6c131833b216e290c0b380ed0c5e278219dc0bf012e25ac3338950861f3bbc02081fb03de07f415f91b32f36098c0f183ad061e129c19d8a43012e25acb968950894f07ec0fe81ef06db459c05b433b808207bc0f181fb04c607f415f91b3075a0554777979b02cd05560aa80ed013248aa187c0bf018a26d411480ed02cd0afe0f78041061e0db415f8721008207bc19d91d503f6098caba84a7260e0eb40068959123e182c4c8807d095e12d2253c72123aa181456e42bf86760db402091d503f6098c0f782bf0df20c3caba84a70c1e2b72253c01508dd0c3e11380b2857f0db419d979b03f607f40f181ef00820c3c37d82bf094e4ae4bb744a7a912596c7bc42bf84c60afc792430f894e07bc0f1833b002a0db4385804123aa07ec18795e3067e39046c08dad1e010c3e253836d28ce07bc0f1833b002a0c3c844846e861f08a4a44830e894f07bc19d801506da0104ba087270e3e4ae40599307075a3854006895906025b6c599433b86da07f40f78041257202cc0b5979106765d04393886708d24d7c25381bd27090cee7ae81fb04c60cec49a809e867701040fd91d52f363bbc19d833f12d90cee777836d00824ae40fd81ef01664754bcd81fd03c62f5c25b862f2ce63fb419d80f303e611ba25bc29b08b23afcb3983df1fda0fd419d844d10e90db602092b900824754bcd81fb03fa0ed425b86db067e325c1b6898709ed12de7ae81fb04c624d436d809e867712dc19d8a5a89b3577426544d3a4ce2a8447444af85d207ec175426faa1a09ba256c4cb1f49121664283ed18f51096a368eaa88170fec1fc8b3088131d7460e42078742081a17ac40905e90fde2598618877317741dc428d851a17521a6c6f906990afe10f82be851f1e6c14740538c7a014a01cc039121908b611688ac8747006435342758f3623b2124c24904e90db64b68f1682bf02140af4355973a2f7219bc1cb12f10cce2128ac8863f07bc1b6418d831a1e1a16ac2d509b10b4e16983f686231a3c5314207846e081a171d3f9066508be1cc87da81f708bc07d42bf844e264a159c2d513b5073e12581ce842338ac799833707a5077644488a483b302bc537865914e506fe0df8c1a8373130c92c417fa32258ea0aec897112a1f7c83c819b042a076206fcf81003e29f206bc0d715fe037c9308ae9160a00a42018ad881bf05fc06b815d0482037c57480d715fe14dc89f417f960a14d4574415d94462c045748a7b15fd037e06b8aff09660b8c06f40d781ae01ec06b838302ba18bc27584ec82bb39b406b414d8d7e1e3427740d7960a08440148ae9233a20ec83e88430fd620fc412840302ba585cb5980e10e162b340a6841508260b2c06b8af90a0a05a4205857f247642ac36581df06aa38ac57e8217014e0c4c39393e51bda0284154897305f62afa06bc211029a104c5668b0500522ba48ce884310de1f54201815d2c2e5acc511870b16021e3406b8af71a120c4470f80db11a64e8ca029131015a195c309844121a211cc9058285087e121435f851722860aca0a6cacd160a08440148ae9233a2104462840302ba585c580848301ae2bdc68481b90a5e2ada06bcb05042200a4574919d108620e43f5840302ba585cb598a23091a079cb448afb0ad605340ee858115fa25540d5855302fe02b406b85f282ff4674421883912aa06ac2a98323015a05fc2f941dd8ad608440148b0515d2100c0ae96172d661da48c786cb15fa160457c41b9960a08440148ae908060574b0b8311014e28a20aec2110052057427987c682bb2c0c1088029160a0c7c574919d107e210c443883903ba06e457b81e715f605742cf85a10ef61dfc10e8221095a12bc239844122922bf42b284cd0a590576108802915f20c7c0ee81b915ee079c57d8a23160a2ba48ce884310721fac20188ad0ad6160457e82bf056625540d58553231e076c26986c7015a4da43ee815c83bb08440148b0515f22ba4201919d160203dcb7781dd0b022bf20dcc48d115a2ba45828b011252288c68481b8863f08440148b05160224a425984c90986288cb598af715d206e606d86730f1a467470f93a32c8e37240dc88431076185c30a8653015a21bc24b930f0f6e1ee43fb873b0dca2282108cb0104a22a94574821115f2496494684c909862c0c7008a232cf62bda108c53b042214e45748b01063e585c6688a2309663d5218fc2110a722ba41288aa5160a2c0458185350745084618f8ae904a22a945808b050f1a)) (q (ReplayFast.packedGroup 6 0x345c60880b319c6046c12882371a365c7420080bf2c75046e671811b123a345208dc3c119c5038625c8fea81ab5b2401440b3823603845e0801501ae0354b0b8ce314d20e8409684b319a202ca096ceef098626fc68b40d581ae005408d8bc11a2a338c1d0879d20b62104462812d088a075c00b80211a2e19d46c3971d018a567c1fb80d520da0bdc130965883af345406b976d1eb104b62c8848b1b05046e67180e11782035c0368a692c2e345468b801700ce09d442088c5025a596446184b31c0a50348ed9023023504b65e080d700da29a468b8275107641f400b82f301c2585c68a806704c252943468d05098a50348ed968d023753cc688812d0051042e3e3802881c334645e08d170f26042c25980e11a2a5db47028015281a476c06b94f3074e00a467181d719190386b9580e11782346406b83a71a2e1e4c67181f3107e2364a948d110236079c682411b973644a4534410bae56345c68c80d70e32338a070cbc11a2e5cac070810b1a2a346406b89050472450408d8a6882170384b958d171782338c06b8dd7017f19cc05f8d0481c35cac68b877f0efa1e2468c8bc1096603846718aa703e6005406b883f1082236446295291a22345c5e089dd03ce34143398b9b0d2a29a4b8e96ef0c1a0914a069167018a131a070c4b32eda3814b6f80d7088211241d388851a2102fe2618eee81672f3c059400f8042003a04bc3832311024603f846508ce117c0f781eb03fa005414d80e10c5e18b431380bf019e57c450b8091012e025499b810b06c208441148ac7298e0dec81e932d0cc65bc455142298c9e2cd43844091812e0242108c413158e0c9c3a440bfa4b24544a10877d0ef608041088099012e02fc04896230171084610086db00765a8ca2989ff06522b1c13741fd8076015c14c808083e709d406b41ef802a0384232829b0c5e0a147368b0a81c303840f5c46700fe17340b3845f249a3f94246846501ae0054142862f0536490c605839f131102d605a8f0283c7090411281e2836f090406281b7002a5164acf820502c627320f1c0e301ca42dc10241bd8dee1af2008c007002209dc4ff4189804201f20b0c7470e963a0c85f40798bba35ba010c021022e0aec03c8e2900f201fc04f8b78823719d400b40798cce00842f2807f0b1603dc165917302c223cc08d877d0c0206248398df7050a01e431584d723b6198496980c5233e288479a83f108ee06f48948c9a837b3d8c7b783d91b3106260b0811b0f021df4479802100fe45cc13185e50b1618bc070871d14021bdc37e86410716316c80192a11442326c6b58b951e6d05862f28f12823715442f2811b25a62884479802100fe45cc2c586510cc25bd42e0863f01c21e840b080c50c310586317861300fe1634adb939113a239740b0411b91e65d4c32097a91442141c010807f22e6046c2f286130ca203843d0862f037a06248aa92f7147d046e062811a837b18bc309807f031209ec8aa842321da3e042914189930a05864d28c9b1ad611e2099c0c71f01044e33a963a82132ca470540f3872a3f42076c3d306960842075c41b089d03365458c4c816705a46b0409d85622f0a03bd19d111a4522039d0cf23de0bf202cc28503110156b218e0080470a5c31694c0801b07bc0f1805900aa008c0068295052e01cc03b95ef04da55d42618b2480ef07f4039928b075d01ce02a800d052e07bc0f18fc5052a008c02c81fb04c6010403990b7016601dc1d792a503e60a0c2d8810880ef07bc0f1800d1f8a07ec1318073008242dc95c911300aa0a5c14a802300b207f41d5809d0db60cfc0de8b5880e70154006829703de078c7e2829500460164aba81eb2bde025c26591190892565c287400d80e602fc011805903f6098c0f78041001a01dc52183cd016501de0068073017e008c02a805903f6098c0f181ef00ee132c90b862f019a124c1c9896514b103360fe807700aa0034039802300b218bc2659217017e078c0f7804101664ae4251849d04e225949c2805900aa18bc0f181ef08c6296203bc05500b2010406680eb199a01da075c0cd03f607f402091d525721b6c19f8bd7191903360068073017e008c02a805903f6098c0fe81ef008246cc85b8393075e3fec4eb40b7999e1212006c05500b2426c006407788c60a82006c059098607f403980f503de168c3bd802303f6010453695f303fa07bc2d1877d251601cc05f802300aa07ec1318041075e00347548a4307261bfc150908f124e147a039c02303f607f40f7804100e6168c3bd945d269212d2039c07300b2015422e829b019a024c02c8041004652bc0fd826303de132c03b80b6819b01cca2a8058816f016433384b303f602dc04b8b08816f008c601407380b2008c02a82a10cce11844a2816c8047015402c81fb04c6078c0f7804101764d84089809f026626d40118fc50e860a8202ac05903f6098c0f1804100e6259c02a83b480ef12c424980b280ab01640f781e3002a01540fe928b00ee132c03981fb04c6010423688672ce602dca4c8228816f010406681e3002a00840fd826301da03cc0b08137095e04241ef880880ef01cc02c81fb04c6078c0f78041148601748ea807701664ae409984a12f22114cb86928507590156039805903f6098c02083b50e42015422d899480ab0ed43948727016e0164230807303f6) (q (ReplayFast.packedGroup 6 0x3ac2000c59700010a6626484b305310a061408e07227e4bac6774113822628e4b1d427da8f20bac51a94c1064a29d2127c4611e0201fc6c0845501ee53a403f846100421154160824f04fa1c2c5f58eab0e220e7c7cf89fd0f9109f63858be50849093e22a802108c201fc07b827d1f6e36947ce94ff0bae209c015824f059909f6230845500fe03dc2ee8e511b023c0413e8eda858317bc22a802108c201fc07b82c11f8249bcb1242c180423c0c07b807f08c2115428884f309560e0c26484b31ca217747808d811db610a401594dd29920b349ef865913fa2e1c69642bf81ae054401442bb817a1462112c2412b3e0314112820485371bec59d4299970a0a0616583d080c735dc8d38ea080af015c031846e84f71fec31c970084e310bc66f82c884df021c8ba943284cf007c889426380fe18ac011829c83a756140e9875d1699095e5b18308849703647184245803e4ae2117c427205908a615793e4842301b45c441f9801a40fa0e6c90f207a137a0dac1b516862a341c68b3e836b06d45498385151d06d61cc8387169d065610d881905fd05163cc86750d3645148a0410f8c4a1c74391802304962f7c39940cb961e378a03ac10f0031008e03a80f52496179c39392190046032c3188603032a119c5d840cb8a12008e07a846508c23e0c1428f031b023bbc0da8dbd019601d4011846125aa5bbc23a40cb80ea1c9c07a85e72496486406590371761032e065807501ea492c0118b5517e6249c6cd40cb80ea098c01180f509ae5de47c1829b052e073402188670196249c2308457281a476cada92d1028a26e20e6c1cd1f060a1403a84d70046249c7388d9b131107367c1829705360a1403a82cb04c61c9c2f381cd124e3f84a0691d3050107367c1828514663e0c14282cb00ea008c39385e7247e1b740b486af1b36261c27e4195a06e11aa03ac075004610520c1d0ef1311026e00f901480eb1c9c1d785e7265a0ed414b807505be189c011809b0702088c19e81f881371c9c3be87851bed01d63938023075e40dc1da8297059601d4433816c80eb179c07a8727265a558c36c86db0a321aac4258ea880471c9c2f38023032a3e0c142829b0db24cb436d86ad0d5613cc28b8075040207343d080f52876026ca25926f125501d601187271f061b6c28b851b09e6179c36c86ad26164cb419e8297050a03d41d782cf0446061c0c1807507be13e4a0083f50605008e2f3872704221b64357930b0db60cf499683af076a008c111821f044e060c17082290a42507c22b846107c62edc0aa8fa484531c9c36d83b501ea14740068285143d084639385e704c60ed414b82cf1fba0034bdc41fd8ce61e4c34d413984e652da099c97b17ae04e4b26405b80b604ca0f9c8e520c507be81d825e83d71d3485f41c18eda1dd434d411b8286148a085c2931bd903d6333811701e902fe711813481671bc42fe8532803311140858ce303ae08ec08d8383082e210c43780191a32543436d83af189a075c67180b3050a09b443480d71c9234143fa885d280a345a00cc0bf0216313468b81d719c6003c68d801923ea23ec0508d05014e59e200cc11b01660eac65e80d70706338c0eb823b082e20ec418883f1052042c6268c8d017e0b2c669831524460f14ae08d1311aa098400c83651d25042e0eb8ce302360e0c05f810b038210340f58991055248f468b41eb8216111405f800f0382103476280b303d618bc76185d102360eac65e870b19c6075c11d8c8d0706346c9568843107e20a406c82850626035c1068177242a57041b38ebd0436099c377812f10f107aea8686db1d8d070667181d70476323408d83831a364ab441d8831107e20a44128445017e0b2c059828519a61cfc0f583131f86415c94380d71a2606b400c8d192a1a1b6cb84841d0fea3bf42ee84d5034100666698c8d02360e0c05983ab197a0cac196958d003204ec2e181c11a22408c24341eb99c6075c11d8c8d02360e0c68d92ad107620c441f8829088a02fc00780b3050a277c0f5870b0c5e0eac06b8cbd02ee0c541b38e9b078a3a642fa86ef0c7217448ff41eb9a361cfc67181d70476323408d8383255a20ec83e844501b202fc16580b313be3464a8686db078e10747998cbd0632035c3fa8d112a06098414b82ff1e4e0bec70e86771165042e085811b0706338c0eb823b191a00a41fd84171086036405f800f059602cc14289df0e1618bc1d580d7179e05a465e8def1bda05dc10d822f0352069c0d2806b00d21e8c3d588a9101e16a4156923c83af29a400bc11b016601fc04f86db016602fc007811b00fe005c17981d72c2e122c2c88bcf2ee1075e04f959f018a5bcc096c0e32b4d046e06b8ce307123aaa05fcc8d1a2e046c53480bf0966304425c976d1a0a079c688812d00520b042028ce303d6075c68c41ebadae035c2b582d883af00a448480d6825b046c05f976d09663344b8e86670db65434788411b9822345c06b811b1a3204b401481d7014e338c6e083a5288620fc42187df0fd651f464641d787ee02fa096c02100fe02fc2598c11048201ba08dc07f017e12cc059862f2c2e381408d909301821d4c03f812d0165046e6088dc1023504b621f88fe8237105424140bf823602fc0148d17182204b4b0b82c119c6585c53483ff0f36095cb3c856b2d123412096c10b017f) (ReplayFast.packedGroup 6 0x383c0058063012e0fa4060ceb31d4a3a847588db50bb2169a04bc03d00fe017ca3c8821012e3aaa031c07f00be51e401e800b06fa00b400e842b04825164010824f01ee4e8497496c128d20a143968b2f158e018a005c07f005a0074acf8e0f007a038c02f945928f23864a79842b0482005c0109563049e13241338203173e0f847e18af306fe002c810812d038e030431681c522fd030602f801d00fe516401e947929e60302096c02d00fe10ac120824f141e130201ec07f005a007402f842b048200f45f28255025a01fc01e876a825b01fc01e8be5013e1c6c016801d2b3e038c02f945928f23864a79842b002e093c264877b0e5211b4a528ccb04ce2e7c7e194ad0a4a3b749b8403d80fe00b400e959f01c6017ca2c94791c3253cc21580170042558c26480230232352c01e41198b66569a01ec02d00fe10ac1278c29216e1614286846d173e14fc01e84528227506c12440f188260fc470440ed967a186a051cb7f0da61e8200ec4b30992005c00e856b024a00a406b8e8917f101d61c18d3500a9007600b805f005a008426480df003a131480880f105d90076016801f002e05a427985ab00be0b2c010824f099203dc092815b1d6a3b146db90b91d71005e02f802d0596008412784c901ee005c00e8075003e05a40b284f32e961d447738ecf1e1242e46df40758052049406b84c90966044c8a18186803b0084016956300fe516412782412b3e08140f1824500e9005e08c8021005a017c03f80172b3e10ac09640178232007412781d724c614a4b268016803b007408c805f005a0084264807f0bce322417580a10576104cbd8937901460a9c1508d4b036e414a051c05f005a008400e82eb191229e403f82bb01425ec42f3956301460ed41d692b717fa126ca3140a3804200b46448a7900fe51e412784c910ee0fa47568c7d09e6140200ec11900be03b42de816f01464de400e86df0266074c0f2838b0415084e2098df4841713cc03f8021049e2c8c28041e580fe017ca3c824f06fe181448c41d38b7a1b649bc80a3004200b402f956300fe1c941d6827d0c1209e482982c8826716f436c86df023201fc0168ac3021e0b243a782a70542182495b401d82de4de405180ed0b7a046403f802d09920074561809f059217fc829832f0f41007607685bd004200b402f956300fe0b2c12781d30c0a183c00e81330911074e010807f01da05bc05181d3165616f408c802d00be558c13e41d380fe00b4165824f03a60e2c59184e483a7046403f805f28f200b4010837906fe037c13c82c90796074a0b7c02d00be05ba0ebc4c5090d071e04f8c4681db0464010802d00be558c03f94590b9e03b4357862126f20a4417640ed82320084016805f2ac6173c03f9459049e03b4833937905da104c963952f01be149a076c07f00be00b41658021049e05a46448a7901da2f94385964d04a506de24d8cf481db017c03f9479049e03b41be964d049e32045678c6d071a236a08cc05f005a093c08c813f0c9a1eba09fc5c30b6616ec010802d2ac601fca2c824f099243c40db9769124a071cacf81e32de604fa0e3c4131c49044e016807f022506de010807f005a170cb1793b90227089408941878ea2157c5fc411980be00b408c82b702df00841754119805a008402f811905d504fe17c80188233170c2d9802d02322b0c2648647057246843c387a100fe136a08cc021005a017cab1807f099212cc08c801f1ed23224175842b036e10341f282b90c9a4684b7991d509be2fe48a78d208233017c016802100fe08947b441138826082a02fc02d02320b7c0628413021a045404d824f099201fc089858d0b2203c40e3892d26c2017c48a8ba6822700b408c82df018a104c26484b302de1d4409f8383030e253c0894187805a0b2c12783ad050a386a089c02d018a046420982df02de043408a809b017a030c12789b504264d8475490eb04ee09cc4cb95f9022505be016807f038e24b49f2936100be1d5209fc02d018a043408a809b00fe02ea08cc02d018a0ec2089c24f01ee140c0eb40e78dfa203200ec541005a01fc00e40c1849e34d205dc92101ad017e0c3805e816301fc0f2402d899200b405880bb0a8e0e0c26484b301ae13b42d2807b1cda2eec67586fd283626740b78c44817700b406b8399193200b4264854701621004259913e8163035c0168a03180d00b617f84c9096600b45e98cb4805b0084127807f01ee02ec7588ea11aee0b1474f802d0bb6072c120813f08220b8408c8db5076e214c07382b30f9639bc0588e6101123a9205dc2ff0042132425982cd053210440dd811306064d8465a80bb049a27bc4fb865910c102ee05d80c1021a093c03f8bb70cd62cac1d6802316f60a82089c4c90b4a008403f84b328f2286ca2594f301ce044c12c80e701ae132425980f7058215ac0f1828103ad044e6748d290246044a160c4c90b4a12cc82f8bbb19d60b0488f429980420a6476242cd81ae0bfc01084c9096610540148ec502a2048c704932929ca0b32181c00d26510bfe26484b31cb105be010807f01ce47ec0b792891386046217ece7707fa207a16cc24f00fe007c16c42f78046027a173c9e901ad0b86b9188e31aad0b66061804684ab1314127807f02321ebc64480e304a90b3e00f8046859b250c60342c18cea311209fc13f0532))))) (q (q (q (ReplayFast.packedGroup 6 0x426540bd8002298204fc001149501fe0008a8480df0004532402d800229ca010c0010959005e000901b1ddd002e1b080018272000403f811d00160904062806e8017046403f8017017a027c17b814502b604e406b807f023202f404f86bf001600846958ce90fea06dc68e40218016046403f80bd05ee027c00b80010daa04fc433851108de112c09980211c41002e09c800b2b42046405e80172e66035c0538383005a0eac4e58c9b19f24f5a016c00100fe503408c80bd05ee005c060809f005a43349748471008617bc433851109ba00844e0977a805b01fc01680bc82670464000813282b7035c0ad80bd02ba06dc672815b023202f401481b702ba0e0ca788d1e82bb05740b78029030e07140ba8cec838b046403f80bd05ee027c00b80f5000223fc36a812510ce144442d80210829061e08c813907065cc20bac78f192d04ce50a871f0e4a1b54369813282bb00a43ca823902b601fc08c80bd013e1afc00b80a7070605d447484d3112e22540ae88d9119e054438b8715030e06de08c807f05ee0004b4e41878ee61e5403f8119017a027c35f800b194e1a443b08d1e82eb056c03f8119017a027c35f82f7070600042be846f089211040ba8d1e82b704e400588832e66005c05395a11936056c0f041758f2a34da0b7c11900fe02f417b809f002e05169f5813e81a70b440f78f72817b04641da814500fe58c4069811901ea05bc00b817505d2000403f91db075a02f41b5827102320eb41b580d302de0974803417581a605bc08c83ad028a01fcb2d836b02ea09741f894f882eb0514b2d94a5018105be0a2811900fe00040ba816f0046596ca52846e82df034c00b82df000201fc8ed8119075a0514209816f2cb6061c1b5934c82df104c0ba8119075a000403f80d3002e50344b882df23b605140db836b0c0a529496385e902dd06de03f9630830f2ed408c417582320eb4000807f01a6005c16f91db03e633fc1b5959482df01fc000846a80df046407a800b00fe0004037415b8272002cb99857d24f5051609c81190706489209fc07f000211c209cc0012dde585c08c807f00022fac0118f470db504ce32289d280df50348ed806f2822597a096cc9b11060e64ad0411980fe3aac03d84db1cd904561738018821b49c42b340f781ea133c4b281cf05d6105475f40e78a060062072ca450e020d4c83d40e38afe4fd203ac147031e01d2061c1bb13d9030603f800108dd02c632983f2802f01fc00b40a38ffe22dc40188510d2242741dc8e7281371a449c64097992e0e3c633407d8a164b4203cc5ef265901d605380f9040a068c10d406381b222ec828881b06b6433a02fc07f00f9015e2f0807880ab2b9417582b52669011e0b981750f6100f60d4821a806713fc704402d84c60a82010c00100fe476ca0680bd01860bdc23782a11752015c307904f03da2b0c141401d80664f3a00dc6c524b5005e000811c80173bbc000c00b0002005c39086fd0c5e203200bc00100161e1403f877d1bee2f94a16400180161e143c0807f0002205c5f74001801601fc000801b002e039c000807f0016006c00b887715622f2426486bf15321b8c2598e0117962d6c7fa935911be2c7c1198bb88003000400587850f021df40168021049e132403f84b304820314acf842b28f25164ab18c8905d6038c0728bd907ca103497c82c92cb604fc0ff804711225af437e8aee8037002c03f80550992008412785f1005a01fc25983b516c600745589475003658bc26f401b805a0b640e68f348003006c01e9691003600f4000810d022a04f4016807f2ac20a7409c8aaa807b006c00586b30f0a1e0403f8be5076a443c40b401b80161df403f801b0e3e1c843b5401b80161e1401680010186043408a813d007a1b8437d86b31982031404d824f00fe1bec37e87810efa0a7c610871d003500f600586b30002045408686fb198213cc3be86fd041a1c2c01680c501361e04165824f00fe03dc1d6838b007a55dc71b8ea11aee0a34757871d04a500f6000802d018a002c3c2916304250006016802100fe000421580a0803b0fc4209807f17ca380474f400180be0004700801c8003000403f805f17ca00f400587810efa093c152866900c61c1c2628d3480c7093c9e4405f807a000403f800b00ab1bf45958730807b002c01e86fd0e422034317803d8042184c01684c90966007456881f7162e0bac1548144803b02c4000c00b0d66000438e910e800301fc005801700020a9c1c586fd1c01005e3c287810e3e205c1da400180fe002c35980170a2a143401682cb049e03dc7018ea11b6a35dc7578ead03a2000200bc7850f021b6c742871f0dfa205c406400b805a008403f805f002e0074acf842b01c6002c08c8d49004200b402f801d00fe10acacf80e30016046401e945928f253cc12081cb002e558c12784c900c613cc05186d900ea13a43178439141e015203ac07f00be51e4a2c802d003a10ac29f94f3007a093c26080751d55018e26485892e825bcc50381d70ad1002e01e807f005a007402f945908560904264800b0f42018c5d1824f00fe5294507846c80c7132400587a1007a01fc016801d2b3e09040e5801700be51e41658021049e0dfc410838b01820f0cbb082ed0b0a1554a418dff0871002e01e807f005a0074acf81cb00be51e41658021049e) (ReplayFast.packedGroup 6 0x148c1f18eef002e059c0a181550419000e0008201001a010c20c81f50006014c23184591dde16840b3825d00560b2421d80350236005a01ac0d126161b642709068805700040fa82010006118c2d08eef001a010c20c82c90006118c00081f51f0e33ec10085a11dde003422c805302ce09741488259081a07a421d82d90952259414c90690b86192419692b71bf1000e0008201001a07a40fa800305423f1401582cb05be0b1402593eb0a2207b41d7870b251600d434e404b800207d40f4800300560a847e28201058a103416f82cb00960ebc385928b00b2446401040598002080400692e9028236ec6fc88f71416138c291404b8002003400181f503d200ac1508fc504020b14130804308322a5caf781ed07923bfc1018c8d09c606e4505402b800208040068043083203d4b948003000207d4021824f2bde00ac94683ae8057000c00081f50086093caf7821304820a84015803588aa4ba4777911902cd00ae00081f5049e11bc17382b52b5d000e07a8003005600d405a8003005600d41228eef08aa0b2c77683b4806b00040f48201001a07d46d4965b1f8a00d416283ad2cb607b428884e306aa282a01ad65b00860904109824f01260dc402c402b9ac60002001c00104020034021841900310006015828504a60004001802307d5000e0158001052e07840f1846108ae5a0a000c0f500063c0c0e981d103c2033c129802b03c60004041804b00fa0a8404a8285059603d46f480350eae068201ac0010106078c14280cf059607843ff88b7011635cc73a8e7d006a1974046408b819e0b2c00080830ff63ff49d682ac806b00d48778e9713ea3b6a03ec3830201012e14282cb01ea0bcc025807d0116356c6ed8ded04f640e2046c4551ddd022e3ab803504b61fec7fe94311cf101f673f8def1dd21d5c01a93ee800700ac06781d101ea01f40258f0305e6029c0f080cf0596094c01582851b162754ae28e731af6378c768825b0c721fec7fe82ab0006023404589030412064c0c780a30fe501f601581d103a60e0c03e80bf012b4e2c0a0407d812a01f4015828504a6033c16580cb1b163a3a065c0290d7e07841f280a7192a04cc3c68185113a324204ac02b04a60e0c04a80bf82020a8204ac2611bf20f941c18c33192a04cc4c18c7e80fb033c4ea825300560a1416581e101ea01f46c595c51ce63a3c069407d9b163b4a025c2951f8d00ae00a80bf012a11b403e80cf017e094c04a802b002a07840e881d301964a3cb6d860f294a3fa4a4483eb009611c4286978d0ab20b8469c859d1e41032e16580f50eae0fac76686bf0196356c6ea826b1bd9032e58784f3175636045068e40812b02fc03e8015019e07840f18095019603d41658d8108aa3bbc7208ee51e06053c78040cba94a446422a824d1ddd025605f801508de000404a809303c600ac0658263134e1632065c0010056010cba480bf03a2074c2ce859b2aea0ed4a339673031902fe03e81d1017e078c021845708c23bbc25e824c817f033c16582531bd2008c78294bd1d9901f6015801504a6033c0f081d103a6032c0728001022202fc6ad907b00fa042a088d07f148a01f603e8110817f024c16588c70ff6207405f807d2c6204462f4804322aa3574a13830d0f0606f465440bfacb601641ab836b017d03960e980cf0596094c00a80cb1b020a4c07282c28197008c728402b802a094c06782cb03c207440e980f50706032c08881e30002024c01586bf00464fac288965b0eae016402593f306ae26cc09a80350682097c3fd881d275a0c72015c0f51b2a00a40158d831b0e356c380803505ed00ae07a8d95052600ac14480e505fe37bc17b8dea85ff365418182f71cf636a47c98ee705fe3c2a181cf111cfe59047748e4705ff13d49f842f784be1fec42a82f70eb215dc74092d91dd50bde12f87ff116e404c0ea8e748223140c17b811100460be6294801885ef140c7289631275e008c45796b481cb03941438d5d1bf1032e12980cf05960bdc281934701950bde12980cf0596078407a81e30002010c04a84191dfe00a45e082f70a22158c5e2857717990bde7818de91cf23c1431c80350eb22d4a005c00b0c410006000970285db000453b41eb801607aa0b0c00b02c10b9e000850e81d70004075415580160552170c00109b1076600081d881a3002c06842d98016124a166c0012a090b26000976c8457000411542c5801613e2160c00112550aee0008ae08573000468442b7800210ca15ac00128dd0ace00085ac854b002c875429f800228ea14cc00b0ff90a4600089ea851b00042ba4281800224fa13ec00b216d09e6000896a84ef002c88a427380023d7a138c0010b95098e000904884bb002c67b42598002261a12ac00b0765094e00095e0849f00048b8424d800243ea124c001066d059e0008166848b0004b7042418002477a119c00b28710896005904a84270004a2e420b80165492101c0012f4d07ce0058a1883df002c50a41e5801628420f1c0012db1078600096ba83af00049aa41d380024b920e8c001266d033e00080ce839f000452a41c78002297a0e2c001148106de0008a4c830f002c2e74175800228aa0b7c001149105760008a4e82b7000452941458002294209fc001144d04e60008a5c8267000452b411d800228b208cc001151103160008a868183)) (q (ReplayFast.packedGroup 6 0x31fc09287f101ad021e00281e7017a01340028251046a2764677824320aa072c0398ceb19662724670827101b60384339810500d601a404496010b46339c2b5873d010e18bcb5586bf053631fc2208407280a4e7443881af2e8d021e05e8235003233bc65989c919da2b1cb3186eb2ada049c1ee91b705ba4e72039c7d511921f4c3e6804d1966001405e8ceb00e6094467789d9046a05dc043873d0182338413880db0ce61ed434d9407184e06cc3098c0719da332404997768183079c0024087800a01cc67587cd10d602f46738d4d08e644c4043407380e602ce07b801880e71f34046802901ae00141588ce70f9e41e40398cee811b00141588ce719d632cc9468ced19de2764375873d114219cc043c1e719c101ce17a8c7e809b0e2c4274005821601cc6228ce919d61e6405e8273047a166444c889f0fa60134676862f010e085c08380672a6a02f406b8ce904e633ac3cc823d0b3222643e9810b113e01346768087042e041c034828d010a009c0028ce5112e20a4443828500e62724659916f0a62110409787b110164e249418383087e0402026c0d7000a33940bc8ce9017a09cc6758799047a166444c87d3112621ac44b8829110e1f7c085828500e61c2c94a808d19661c1493e92692852371402680b310fa01ac09591c9045e44c2046c10b00e63114674827310d20232002cce9017a09cc6758799047a166444b87df000a006408580d700e6311467482731dde03044348cb311de31fa002c0d700e631146748273000a33b477780c105c2485c8dd8cb2800b33a405e827319d61e6411e859911321f4c44f810b00e6311431780872f2619fc10b828d020e029c0338111000a301a088c6e1087a0b3a055c1ad035e3324673874f284900163858bbb19de02f406b828519d633a4139823d031228f425f9125112e226444f87770ce220a43e988c5010e1a5c10b90c5051a02ac0028383087e3e3a002c215017a01ac034828500e631146748ceb0f3209cc11e89c9086204a4002826910be0da49b58cb323a254dc672410b99d202f406b8ceb04e6026411e94e300fa225c10c87df00f6067a043c08719ca035c08582850e1602f4674823d19d60bb4a71889310d61e6467080c101b619cc3d6940508865d1c8a090c519663e141d5843e821701cc622848d10d20a140438ce5017a33a411e8ceb05da538c44b8887105a01cc659916f10fa04262769282820318bc8da40878fc6035c0398c4519d233ac3cc82ed017a08f404386fb0432036c67081012a6e32cc81184490c5e552c111821f201613b4755948d0336019c0a38c7f08da054454e8029040a0004bdc410181ae33a4675879905da0264883838b0316408a043c7d7017a5d1c8e78cb32a6e2eca039c2ed19d602f467489c901ae011e33a80d9047a538c03e842d133a5adc0408893113e01a4035907d214e433c31c8087008e5b2c0398906808f5d1c3da9235008e202a039c0d900e500be0a9818f02a200bc3da40738352069403940e782f616ba038c639010e009c03885af0f6e1eec7fe87f705a60c6c156401f81ce007c3cf9467072e59ccb42821d01ee31fc080810912c20f7c1f88af08213246c16b410181ce007c63f87310002062456a40e78f3e007c39586f928ce0e5cb559685043a5b5c0c481691f02094c8f98101087609540738f690829039eb3983df01cd04067c081692012382a073c3f101ce15847ba401fadae03dc0c4846119c614a461a81650202007c20a41018eba33ba07bc02918fe056427986b681cb1034b73408b875609b44d6808a81a7034c1cc81cb081608c420a810906ee498c08086bf01ee0392080c1cb082a0e643cf810902021cbc50286fd1e3503deb42821d2ace5b5c27985150a3a15943c18161004603dca7c848e81ef008c7c3845d01ed039660a8c1d01ca0d62084c1510396102c2b58581182a06ac0ed86cf20f206dc41e84e7183104060e5841501ea1022073c4611ab20114b39827681cb15dc60e40d3839605a420a837681a32c9c08c40cb87561d9a006c00d1f7d02fe006825281471bbc23f402f805e057a032c0650059027e2b5822a80630b44018409b854a26ba04cc6430179024e07a88fa811b0304777408b84da27ca041c35d06be0652040c4bb0d423d3203ec4bb133e5a5202ec01f02d5016639f877880a70cac1968013203d012e15789b68087003406f4035826e07e2015c0d90fdd005e06b8211013d000e2df81ce8003005c001800103d2080400681f5006a1484294802b008611b4238805d009603041c884492bf204f48a182c50821012e01b928b0211010e0008003002e00d4015800d040214a429081e903ea010c0109055006e4a2c00a83af0efa1dec87695c9021a089cafc404380a600ec02182850101010e0008003002e00d401581f5001a0804290804308ba012c1d7921f21da060a025c001001a08040018017006a14a416c92b719f60f3c0c14043891a2754ae2850301ea3bbc23485a10392403412c8449237a43b4b2d8e8f1e5e218421b809b0d22213471e84211c8500ae000800d040214a429081f500961264015813d00862fd2025c0992f7e4c2c83a404380c25d8409e403580060004100800d01cd00ae02981e4802f000400680030402008cb2682f8800700040f48201001a07d4021800300464b442f4846108ae) (q (ReplayFast.packedGroup 6 0x34cc00580d7005a34c411b83a5010a343c31d820f13461104ac3408581ae130c0f392591a3e545400c4075a51a334425984c300ea0214033800b01ae00b46988d0f00da2f3431780cb08da3544220820e810b0624781870b0016035c00c802d095634c4687823700da0e0c10789a30bee174430e8c99115201cc43f407599a2130c259800b005a27646988d0f2d5a387c309838309d63542039c157073211ea02ccbc90f1a0714014967d2d021244897814d1075014e05f8052807b03d4b1b965b04b61fec7f98b0f05423f6c6bd8e3b007a0a2a029c86702da03d4937404d87b636aa025c04b05e2539460e404b9e061d6c7824037831201340298f0317760fe401b81bf251a033c20a8db703b200a201bc05303123c0c5dd83f90e160e6c01b8e9f121e2d240254037809a014c0c48f0317760fe402c803700023afa01bc0371d7d01660298189017e3c0c16d8e8729ca2c54499405383123c0c603804d00a606fc9468b3101a6035a029c95d183901360268053070609e465a405383123c0c0918bbb07f244fc56c910100c901364c28771121e2d240c48f03037e01341cf80d6809b06247818eb324e603ba025d6190122095c3168ab4803b5c8c42688b710a61f2c4248ffd0bb2239c00e8fe3259a075407e920480930dac029403da72e48d201bc4150186104200fcbd70031002e06b8005817a00143f48bb2800b02f4002801f0052094411a800b006e33b4677878b19ca00f400c898118fd00f601b8ce5017a33ac67780051392496425984c319c219cc0478c7e803f002c6768cef0f1600dc6728c7f2bee08b406b8e6d2915002e00280bd0f3e0624317800b0b6216ec119974120aa00a4092801f180e10540678bbb015e371a00fc0050f3e18bc00585b10b7608cc024974120aa00a405e80d7046a33bc63f86bf07061be42de803719ca032c65986f50302272467589d90492339c2c08cb72dae5a2410e8221096633844e280db0ce63114051801f0e6e1cfc3c3810d199240449ed9592803f19cc45288fd200a46dc43781a70ba2194c3d9400b806e339400280cb19661bd43cf803d188a33ac06b800b251a580467789d90032339c074873d03b9002e05e8005007a012c06b8c4501b2032c0148cb3000a31fc07b801913b20494005856b0099002e00280f7003233bc0148c7f02a200dc00f96850d7e07bc36a821d0492339c3aa800b2ed24c24078404d8fe216043df404b8c5e33ac0258c4519c219e460380bd01b200dc6728005019632cc37a879f19d609c4026403d806e339400280cb19661bd4317879f017a33ac01e8c070096338413880db0ce6013667789d91776483c8db80290e7a20d2025cc07000a062405e84c319a200a406780af1b9633746e8403d800a33ac01b8ce5019632cc37a8181017a012c22083bf055e332401e882b009a3384339940510da33bc4ec8058809b00140658cb3006e339490b8261021100f666480050f3e02f43f5886f280a3384b3284c30ad63bbc6688029056e0fc407d803c80970b2c00280cb196618bc03984ab070631fc03a80f7003210ec025882b009a3384261924c809700dc6729283242a5634130831300963322026c0bd01b6001401b8ce50c5e0b2c03980d700ea00a411a8ceb019632cc0c0886f043644c4239804c80eb1c2c66884630d3901ce0028ceb006e33940658cb30dea0604317879f017a11a423684b30986019c67080d701b608d408387d10f9a221c43587b5226211cc0268029251a580400c80e919cd013600280cb035206ac6648ce7124608a2024c625185500de02680052042133401b802901ae012400c82b118fe339c67782f50fce583a024c0f7006f01340c58005017a035c11a80370f3e4a3490f8cd12ede580422084b32bb65c1c1d580992bba338488d8cea806f00dcb318048806f0134002921f24b241543bf877b0b0e090c0c58189006e091c228845b0a52058c13e82252a2e17c4105404d800a272405e8cb3009a01cc62280d900ea072c1288cef046a05dc0f38ce104e233ac4ec8679010e33b456386eb0902099404982b1011a339c3e688bf0e7a04140839407292e021401380ab2739024e0bb8679017a33b43758481046a33bc06c80192cc655b4a9e80f3029604c446f88d711ba1f5443788a1118a04148d781c106421a62043c073188a00140f38ce10cf201d41218ceb04e233bc026879f251a1bec94585b70c5e58042b596ab01d631fc35f829b16fe30a4b798d45080e110493c8c0722f20fbc20688711322206c8ee4075816600a467381ab0ac202f40398c4501b2024a039ccb3000a021c3cf8ced19de1e24026807319d60bcc29580bd03ce338413880db0182339c15880192cc601d4014956f01ad01d66598ced0dd6001405e824304a2160c56382352ada03cc7fa810500ea237a060c6730dd60a1400280bd0e7a309c45188bb10da20a407394050052217493b8250810f0014026807319d60a1465989c9017a021c0608ce703ce338413880db226219cc438886b117e039c014825119de08d4ba3940701c204140d881af004e01a49ce40e7817a036c4e4822d0356038408287ef2e8e009c054817d01cd030600280c12c0200a2060c005056200640e580f6810f021c0608ce70167001415880b2818303040438029017a338406d85450356158401480939966) (ReplayFast.packedGroup 6 0x322c06581e709da42c46474061992a020c00185812d12011c645402b8e1a2282013c003004e130c6688c970372079c04281c2804f000c0168c8b00c2325c3c8802b039604cc11d80db192a020c33988d32cf259f46e48659108620ec42087d510de2314070914d280a07f4013804f1b624b5c2fb87c10f4a111c37483110fe901860018cd10966322c64a80478e16000c023838309da1d9c03d402b9916000c0168189062e10041f289250006090c015870b0f3e334425980610706011c64a40618376479c0f596112bca494c1a686872d8a43e416682e2808f04cc3c884e72746387c4cc80d700da0042015c7910266036c0e5823b192e325404186731cda139c9d18e1f161a586c421899901ae185c30a806b10de02c4368914c8023036c339879b0476210c41d88410faa21bc46280e1092e1a6403485f70cae194c8ff861d0e7222a445087a50dda111a004c3a101ad000e0998c7f1926002400196c91931000e649823d0012020c0c4806300063c0c008804700c200ac700875f0e16019456b406398fe324c004879912fa0494b3e40038006011e75b80088023004461940038006011c546400380c20f94001406198fe324c53d8008800700446198c93047a0024041802b124a15ac1c18003002231fc15e81bb23ce326406b8e6d081e245c21f8a090dfa2aa407280610225000e0018018808f00440048083192625040238b36802306240048c7f057a018c78180110106324c4858a7b07060f943af808705d231cc157838d09a1018e63f80091926020c03d891c8023062415e8c93001231fc8b683e5213e227c422801111c231fc0048b9504ea1342008c0110012020c6498c7f20c20e0c043401198d6324c004909f113e21140418c7f22da41841c68ad712de0f9415e818905d20abc63a400380762fcc03e80630012020c6498c7f047e5b1c44f88450022000c0ae81f709cd000e040818911f6004464b8c7f1926022c00181c68117022c0088c9700fa324c004808318fe08fcb63889f108a139c1c1838f010e31cc2df80968117324c0088c7f00fa00240418e0120c10046099808100fa324c004808318fe08fcb63889f108a018c8b684e7002230e41f68c2f157609d41c68b8b185a06241f286fd07060e8ca0d82c505e1004603e8c930012020c63f823f2d8e227c42284e7070645b41f280810e160624008808705d20abc2688065071a0fb4633401180fa324c004808318fe08fcb63889f108a139c8b683e5010206240088b9507421342008c3832c220abc1c587810746004416282ee810301f46498009010631fc11f96c7113e2114031808b023a2cdc8b684e707060cc40da8275010e2c7203ec4f311ed018e64980630af2022c004808318fe071c06c823f0cea464c03e91a9133a020444980270ba241f416a90a680c700240458083192631fc11f9061226604cc015d6c7112641f444d889f0cea447c6c787991fe2092c8cb90a7219e009c40983bb077a00ac452806303221c3c1d4882f2469022e0e58c930af60024041812517f1002612c8c7f15a6324c3ce8139047a00ec60c808b192e023465385991eb2225c4498899113e2f24443907d0fa6247442281790f3a04e411e838315be002461b88472cfa00ac03383e5034618bc65880b723ce023c00c8ba3175a07ba047c139001230dc06c82a304c2433c17d8777055203a49c88caa811b022c64b8c930f3a52444498f5920fa2f24046838315be531c0c5800904c230dc34690231939023648e8c9281174174649408784da24f4777407189ce210c43791310c6e009c9d1820f0bee013c2e880db107620c41378c7111aa01c40b983230cbd021677780838266096463f8083192e326404280290972322c0f38c8f233a20fc46c86e91076062478186910d1643f2041c085097212ccb6b856b01ae32646458029024a079c8ce8c8f107e210c0bc87df0fd603ec1918c910b02045404181de810b12cc66884b90966325c92c80d7191600640f380a4810703fc0cc407fa68e4a3463740758ce62efa037c2bb1711018e33a80d90106018a01dc2cb0cce492c01d806f00ea073478182cb067100ee037803b00fe00044a3407f80760b2c0378b49004602ea01dc06f059600ec109963280eb0004037d38324dd01960328d031d3a0196016806519fa0e646574065870601bc032807518fe0e745de862f1a0212ec77796951126226483e87d300fe019c231845d086a040a03fc62f1a0254d44109203189101d60328cbb070e31fc032c3a107320e34639806f00ca32c44d58ba50c5e022c0238c3880df01bc03a807e80cb00b4032407f972e071a03ac02d00fe03143cc806f07060a04421889b04720194a71402d80ea002c69980d7005a021403a828f046e0e9420f883f0fbe454c68f402d810a01d40f3802d16322bd409f8b1b160e0ae43cd895f1c3e11041c7921f15c500b60f3808500ea0014147802d0232354c0688d3f12be387c220838d243e331a016c1e7010a00b403a828f046e0e9420f883f0fbe18ec72689f0810b01d40e58087022e3c0c699800b01ae00b44fc8d31010a08dc1d2806d2b5a01ac0348d0f0c7620fc421883b0ce6036c10789a31dde221c414886f20fa125458686170c2a18dc04482d52356014468f885d048e49dc6614051874a05e43fa928121160142043c06700ea)))) (q (q (ReplayFast.packedGroup 6 0xa1c49b804d1ddd0056255800e802334347d18f4e801f00ec32a961c80173aac1a48de28013596c002c0d71792002c11b802700120714002800f16ae44ec42088c50e162f2466889630966130c0458bbe801f009c0168005979a2f2400580d7046e0024558913b107e1f7c00280270f3e00a400784b3049a4034926868508e61124b6b807717862f142c0855b022a5b141c590b0801f002c06b8237038a2ac40148963179244ec421883b0f36003c008906f015202b400a806901f200bc27d81a50f461fec99840158016035c11b8009038a2f2489d88430faa009c3cd8107042e01fc27d40118016035c00481c5156200a4013879f0e1615acb6b8bc9098601d4008400f8016035c11b8009038a2ac45e4802711a605fc5df856b2d1100165588bcd005200240138189000a07145e4800b01ae005433a879f0e16003c008856b0b022f144aa8059014e505a008cbc912c608dc89d859f2cca12cc0088bbe801f2f240e280050016035c11b913b107641f485380b50552210c3f580190056038a004c1c50012009c007858700c2160c5e480d700162f2cad6883d119e00645e28b570035003e5e4802701ae002c5e5800900c656b441d907d10861f5489094210ef612cc261800f05e658445e6800b179256b442088c5108621bc3ea883b074a08dc4188bc900161e6c01d8963177e5eec5d780db0ce644c4070807d0d3259e495580890c6e185c03886e50e8a1eca007c063001e002c00290a723360aa4015c0a705d500265e680d70016009c5e58029179256b442088c5108621bc3ea883f110e08dc3cd84032afa258c00c8009049a2efc3399131280a038403e86992cf200ac04486370bee013c0358617178a014404e40098312009c261800880c32f2c06b800b179256b4421886f004e2abc0f3971302422f42015c83d119e20ec39e802b12d1009e00180d700160e640058bc9038a242c5e34009979200ec5c9807b2c39001600280610052009c62b814500ca019c030802701ae3a7462a8543108621bc41f88d9000600ec0048c591e5201b40398c4d24b212cc17e8657189659e44c5913080e7009c06b8e9d18aa150c41f88d90fbe08dc001803b033a54f44f194fb2072263c3bb86e70c2e02c43fd406d83ce313a033c00307fa3162032c02700da314a030c02700da314c0138c5701ae000c1fd80271d3a31542a1884310de1f5411b890900ca056c63181e718ba12e4b3c865f280a3fac9d180a9015a0182032c0d7000624243f6957d189a313c1588c5080230044897402798b201940338027000631540a2823b07fa44ec42187eb18a64a3406b802905ea3142032c067004e01949468c5280cb31540a2823b01da44ec033802700ca314a013c02700cf05140338002804f035c62a8c4d000601cc0ab8399004e00245c7862f03121e6c7558635075605c40bb8c41187e30f41fe955b0f3e1becb55968d0a7e216c7048b3922425bcc24f855680cf315453d890b07fa0e645624027828a021c62683e518aa1e6cb3e883d119e31640138085081a310c001873f0d9642f42b5928b010631640438c4d004e021400186cb081a310c0048b8f18aa1e6c1f2967d107e20943ef823b15820e640ab90b1281631840408c3e804f021c0468009171e18bc6268c59004e023cb79823b18aa1e7c06583e51876000c1c284130f3659f441e88cf24b6314441f87df031200ec06681691c061c7c06b817700e6065c8298c4f00ce53544d9408f82d20334715408d98a6020e1f28c5514f600ec0b78087189a020c20681750006428c06b4087810e020c0a2808d081a0212046cc5501aa3162045c01100f9021e1f28c550f3631640a28c532cfa4a34014806518a215dc3cd967d10861fac01481db057e000a032c009171e032c61d898f028a31643858c550b02035cb6b9689071a12cc0328c4a810b00ec5f640839886020c624808507ce000a042c0831892319453d815a8107051462a8c43000a12ec1f6913e81030eacaa2406d828a315c62a806d000b001455e406d8976417406b4009850a3154004800b028a08ec5c780d7074209d4036883f10861f7c3ea80e11896079c8a98c4e801331540058145171e314c004890a80fb19cc7fb407b80fa18bc736807b1d5501f603d9691087e01ee011846108ca3c141c180030ada3e441a88137008a35648ea8ebf03f20594381941924b2027c14f406f9d5637c4001404381ea4ee4021962e80af015c12d406580224e8a031c03b058200ec031925900760b940f3806e80c7130c037406182e60cca023c6c70d861b32019c8050065009e365800398fe011c64a879b0266035c013800309ce59f413a8e9d071a2ac40658304808f009c01488431932018406b80471d3a325c42088c510de20fc443883b026632540418027047626643e3806319160acc06d88d32cf250140fe806700d601a432b8653015211042fb8613005e0144237846d191e091c21e949f02ca0522031c003008e035c64a8c991d3a325c41f88d9107606243cd80830986079c64787f50dd254a41888fa880c3009c0924047804e049464c80270052000c3cf870b107a233c42188390fd620fc3ef883b192a1e6c09980831332011c0308c910e7a15dc248922d03b6583c47c814d0d3e2e0c897866f1199011e64a81330006020c06b80270476045410380471732) (ReplayFast.packedGroup 5 0x1c01640158006002c00480150046007e75f83511e090056001800d00160024015813700a6320c00f8014805700ec00680030016002400780392d9a00f49e8801327e5007e0078ae7000900560078d690009003600580f50012003c142801f09e6001c1508023002a04dc0068f03009636dc7d18eb4802b003c15080230029001e27980031e8a0dac5f484a5006604dc8ea80070129007e005801f00a604dc07a8009005607e4025402b80760a1458780091eb5007e01d828500060024587801f069e378a00fc03b091d002e00480030022000c0058009001e0a9c01089850d62443c9dd8e8503e606ec087919e80170024001800b002300ac4c2400b8012003c1538189053a1814142800300161ac42f39301030e0dbca0d80212776026c0208169007613cc2808347091d002e00489850005002600480111fbe083400581ff0a3e007a00ccfe70b7a488414191b900b50046007801100320dac016d631000900663328011801e002400581fb102207fc0e582850076000c0c4801100a6178c12d8801117a00647818b152eae3f345878345008e39cc0188db88033014c09b80431eee0172008c009001607c4007836f03120a74a0d83750022003c153800903fe07ec0e5803b0312006458a837301725d5c21c401184ce562c257400b8012037c20a40098022002c011802d007e4cb42da8008807f00b4008800b00461ac4007802f2b760f3c4ba8013190e4ada017c36b001100b6008800b0046003c1508aed0616008c00782a127e6004c7a286b1256e3514643400b8022002c015c00f000a17245ee801d8bce0dcc872400b80221ac400782a71d0a13cc142803b00062c3c00540198d62003c1538373221d0046008800100dd0046007803900de03d400c803b00220a1401d800301ea0c4c0078f03126e3c143808dab003a41ec6ed83cb009100460088b0e8033579c001400f801e000c00c802b00a63aac1a38ebe8057003c014c003004f3afc1a78de8804313c47554019801e000c00c81891d7e0d1c02580bf1d5500660078015ad9a000a007c03b0006003c03d805f002a006423184591dde00840298eab066a3f2460c8fbd16aa10342579421089a04b2010c00f002a00640018ab31d560004007801508c63bbc32a801900be01ec0018f0312660f6c00dcef91e1d006601f805f0006475409b851d08c6116439a8eef006e58bc53a82eb089a1ae435a816724b2047a00ac0150002003c00a80190036118c02f807b000619547818f2f1dde0f6c5ed8daa803717bc03d8079094a33ec392871f01ba0f3c3c382d908c65b5c0104019802a003c000846300be01ec00186551e06)) (q (ReplayFast.packedGroup 4 0x3aac19a800880030004029800d0005000600180010027001c6fc80231e5d0046003801a801b001c2b640018002000c003800d00a60cfa006c029000300040068053002203d40018285000e3c0c4998fa31e450046000800d00a6003c00180090686362400681470bae00ec1c1800300120d0c3de8053002203d47dc40119ba63e7c1b184551f550036001800721dd002674b8007800e12ac004800700f600bc1d640098012001c03d800f054e0a84001800d006a5b349f981d727e6004c1b592cf01ea0ba447083d72b2e0a0c95b8b28801b0024003807b001e0a9c07a800d0bde219c25285170d450036003807b001e0a9c07a800905e2000cb668045006e4752004c00700f6003c15382a1001a0044000800880232bb41b5807b0d6217bc03c93f30dbe1c9495b80130cfe5622006c00700f6003c15382a106d6011409b847d23aa0064735830a8013001c03d800f054e000c150836b01ea0a1401d8d5500ae1fec7fe8011082200241db800c8023001c03d800f054e0a847a2836b01ea0154175962f06020cac09d8413004a148c183400d9e0624dc6ed8fe31b5500261e582c6800f001c006805300060024013400d8006002400f40078006002400880090006001c007829d04da26147ef80208017003c4a340078012003c005800d002a) (q (ReplayFast.packedGroup 2 0x240008007001e172400e84de8017002c004c001000e003c009803b001a000c0048053002e3caa006c013000e003c001800900a60cfc795800d0526004480b8605017e000400a805b04fd00561758301018e0282009c00100090036003800f019100264dd8023000e003c009813505260f52000c0030002) (ReplayFast.packedGroup 0 0x3120004002800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33460 : (runProg 6 (evenMask 217) (s33460,get4 s33460 0) p33460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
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
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33460 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z717,(R Z4638 u120 120),Z717,Z717⟩,⟨Z1515,Z5345,Z1515,Z1515⟩,⟨(R u113 Z2622 113),Z7112,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3706,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z967,Z4894,Z967,Z967⟩,⟨Z1917,(R (R Z5535 u90 90) u96 96),Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R (R Z7410 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3998,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1167,(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),Z1167,Z1167⟩,⟨Z2153,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4292,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1393 u95 95),(R Z5177 u126 126),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2375,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R (R Z4740 u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,Z5401,Z1659,Z1659⟩,⟨(R Z2673 u36 36),Z7159,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4924 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2010,(R Z5568 u90 90),Z2010,Z2010⟩,⟨(R u49 Z2921 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4072 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1260 u17 17),(R (R Z5064 u38 38) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2184 u108 108),(R (R Z5807 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3106,Z7587,Z3106,Z3106⟩⟩,⟨⟨(R Z591 u44 44),(R Z4400 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1411,(R Z5231 u90 90),Z1411,Z1411⟩,⟨(R (R Z2502 u108 108) u111 111),(R (R Z6843 u44 44) u108 108),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z7798 u44 44) u108 108),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),(R (R Z4775 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,(R Z5442 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z284,Z3827,Z284,Z284⟩,⟨Z1070,(R Z4962 u76 76),Z1070,Z1070⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5623 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2966,(R (R Z7518 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),(R Z4135 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1296 18),(R Z5103 u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5841,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3136 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1465,(R (R Z5278 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z917,(R (R (R Z4850 u38 38) u96 96) u102 102),Z917,Z917⟩,⟨(R u100 Z1856 100),Z5495,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z7360,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1111,(R Z4989 u76 76),Z1111,Z1111⟩,⟨Z2115,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2115,Z2115⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7537 u24 24) u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z492,(R (R Z4218 u38 38) u102 102),Z492,Z492⟩,⟨Z1355,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1355,Z1355⟩,⟨(R Z2342 u111 111),(R (R Z6743 u44 44) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3198,Z7696,Z3198,Z3198⟩⟩,⟨⟨Z697,(R (R Z4596 u38 38) u102 102),Z697,Z697⟩,⟨(R Z1497 u95 95),(R Z5307 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7084 u24 24) u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z721,(R Z4672 u126 126),Z721,Z721⟩,⟨Z1519,(R Z5366 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z973 18),(R Z4903 u126 126),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1922 u102 102),(R (R (R Z5541 u90 90) u96 96) u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R (R Z7482 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z379 u24 24),Z4018,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5038 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2162 u44 44),(R (R Z5792 u38 38) u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3068,(R (R Z7562 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4308,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1398,(R (R Z5199 u38 38) u102 102),Z1398,Z1398⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z6805 u24 24) u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3264,Z7755,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4751,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5415 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),(R (R Z7165 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z249,Z3793,Z249,Z249⟩,⟨Z1023,(R Z4933 u76 76),Z1023,Z1023⟩,⟨(R Z2024 u111 111),(R Z5577 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u49 Z2932 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1280,Z5069,Z1280,Z1280⟩,⟨(R Z2188 u108 108),(R (R (R Z5811 u38 38) u102 102) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3115,(R (R Z7607 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4418 u90 90) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1418,(R (R Z5238 u38 38) u102 102),Z1418,Z1418⟩,⟨(R u49 Z2509 49),Z6882,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R (R Z7825 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4784,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1796 100),(R (R Z5463 u96 96) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z294,Z3831,Z294,Z294⟩,⟨Z1075,(R (R Z4967 u76 76) u90 90),Z1075,Z1075⟩,⟨(R u100 Z2074 100),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2981,(R (R Z7524 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z460,(R (R Z4154 u38 38) u102 102),Z460,Z460⟩,⟨(R u18 Z1302 18),(R Z5111 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2301,(R Z5850 u120 120),Z2301,Z2301⟩,⟨(R u127 Z3163 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,(R (R (R Z4519 u38 38) u96 96) u102 102),Z669,Z669⟩,⟨(R Z1471 u31 31),(R (R (R Z5282 u38 38) u102 102) u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2537 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3378⟩⟩,⟨⟨⟨Z146,Z3670,Z146,Z146⟩,⟨(R Z940 u17 17),(R (R Z4869 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5510 u90 90) u96 96),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R (R Z2804 u102 102) u126 126),Z7393,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2130,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2130,Z2130⟩,⟨(R u63 Z3024 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4234,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1366 u31 31),(R (R Z5157 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2347 u111 111),Z6768,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3202,(R (R Z7707 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z705,(R (R Z4604 u38 38) u102 102),Z705,Z705⟩,⟨Z1502,(R Z5312 u126 126),Z1502,Z1502⟩,⟨(R u113 Z2570 113),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z5383 u38 38) u102 102),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2645,(R (R Z7132 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z985 18),(R Z4909 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1980,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1980,Z1980⟩,⟨Z2871,(R (R Z7492 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z390,Z4034,Z390,Z390⟩,⟨(R Z1181 u95 95),(R (R Z5050 u76 76) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2170,(R (R Z5796 u38 38) u102 102),Z2170,Z2170⟩,⟨Z3086,(R (R Z7566 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z573,(R (R Z4336 u38 38) u102 102),Z573,Z573⟩,⟨Z1402,(R Z5219 u120 120),Z1402,Z1402⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z6824 u44 44) u108 108),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3268 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3589,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z761 15),(R (R Z4759 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5420 u90 90) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u120 120),Z7296,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z269 u38 38),Z3800,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1052,(R (R Z4938 u76 76) u90 90),Z1052,Z1052⟩,⟨(R Z2029 u111 111),(R (R (R Z5585 u90 90) u120 120) u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2947 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R (R Z5079 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R (R Z5815 u38 38) u102 102) u120 120) u126 126),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3121 u108 108),(R (R Z7625 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4438,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5251,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z878 18),(R (R Z4804 u38 38) u102 102),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u100 Z1800 100),(R (R Z5476 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2753,Z7336,Z2753,Z2753⟩⟩,⟨⟨(R Z298 u102 102),Z3848,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u18 Z1083 18),(R (R Z4975 u76 76) u90 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2095,(R (R Z5662 u96 96) u126 126),Z2095,Z2095⟩,⟨Z2990,(R (R Z7528 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z471,Z4176,Z471,Z471⟩,⟨(R u18 Z1306 18),(R (R Z5118 u38 38) u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2318 u47 47),(R (R Z5870 u120 120) u126 126),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3175 u126 126),(R (R Z7679 u44 44) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z689,(R (R Z4542 u96 96) u120 120),Z689,Z689⟩,⟨Z1481,(R Z5291 u126 126),Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3394⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3688,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z950,(R (R Z4874 u38 38) u102 102),Z950,Z950⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5519 u90 90),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u63 Z2811 63),(R (R Z7400 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5009 u76 76) u96 96) u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2135,(R Z5734 u96 96),Z2135,Z2135⟩,⟨(R u63 Z3035 63),(R (R Z7548 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,(R Z4258 u90 90),Z512,Z512⟩,⟨Z1375,(R (R Z5161 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2352,Z6778,Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R Z7718 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z709,(R (R (R Z4612 u38 38) u102 102) u120 120),Z709,Z709⟩,⟨Z1506,(R (R Z5329 u90 90) u96 96),Z1506,Z1506⟩,⟨(R Z2593 u82 82),(R (R Z7094 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),(R (R Z4726 u120 120) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R (R Z5387 u38 38) u102 102) u120 120),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨Z2665,Z7144,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1006,(R Z4917 u76 76),Z1006,Z1006⟩,⟨Z2004,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2004,Z2004⟩,⟨(R Z2883 u24 24),(R (R Z7498 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4056 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1242,(R (R (R Z5055 u76 76) u120 120) u126 126),Z1242,Z1242⟩,⟨Z2180,(R (R Z5800 u38 38) u102 102),Z2180,Z2180⟩,⟨(R Z3096 u44 44),Z7577,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4387 u38 38) u90 90) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1406,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1406,Z1406⟩,⟨(R (R Z2479 u44 44) u47 47),Z6832,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,⟨(R u63 Z3272 63),Z7768,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3613,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z765 15),(R Z4765 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1737 u38 38),(R (R Z5430 u90 90) u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3817,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1059,(R (R Z4949 u76 76) u120 120),Z1059,Z1059⟩,⟨Z2040,(R Z5606 u96 96),Z2040,Z2040⟩,⟨(R u113 Z2956 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4120 u76 76) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1292,Z5089,Z1292,Z1292⟩,⟨Z2231,Z5828,Z2231,Z2231⟩,⟨(R u63 Z3125 63),(R (R Z7638 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4466 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,(R Z5264 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R (R Z7848 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z4819 u90 90),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u100 Z1848 100),(R (R (R Z5480 u38 38) u102 102) u126 126),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2768,(R (R Z7348 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1094 18),(R (R Z4980 u76 76) u96 96),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2108,Z5689,Z2108,Z2108⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7533 u24 24) u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z478,Z4190,Z478,Z478⟩,⟨Z1343,Z5131,Z1343,Z1343⟩,⟨Z2328,Z6721,Z2328,Z2328⟩,⟨Z3194,Z7691,Z3194,Z3194⟩⟩,⟨⟨Z693,(R (R Z4590 u38 38) u102 102),Z693,Z693⟩,⟨Z1493,Z5298,Z1493,Z1493⟩,⟨(R u49 Z2546 49),Z7066,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3412⟩⟩,⟨⟨⟨Z179,Z3699,Z179,Z179⟩,⟨Z961,Z4884,Z961,Z961⟩,⟨(R Z1894 u38 38),(R Z5528 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨Z1148,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1148,Z1148⟩,⟨Z2143,(R (R Z5747 u96 96) u120 120),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4266,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1388 u95 95),Z5168,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2360,(R (R Z6795 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7725 u44 44) u108 108),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z713,(R (R (R Z4619 u38 38) u102 102) u126 126),Z713,Z713⟩,⟨Z1511,(R Z5336 u90 90),Z1511,Z1511⟩,⟨(R u49 Z2598 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z718,(R Z4646 u126 126),Z718,Z718⟩,⟨Z1516,(R (R Z5354 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2623 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨Z969,(R Z4897 u126 126),Z969,Z969⟩,⟨(R Z1918 u102 102),(R (R Z5538 u90 90) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),(R (R Z7429 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4002,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1168,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1168,Z1168⟩,⟨Z2154,(R (R Z5752 u96 96) u126 126),Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4294,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,(R Z5187 u120 120),Z1394,Z1394⟩,⟨Z2378,(R (R Z6802 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2681 100),Z7162,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1020 u82 82),(R (R Z4926 u76 76) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2013,(R (R Z5569 u90 90) u120 120),Z2013,Z2013⟩,⟨(R u49 Z2927 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4078 u76 76) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1261 u17 17),Z5066,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2185 u108 108),(R (R (R Z5808 u38 38) u102 102) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3108,(R (R Z7592 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z618,(R Z4404 u90 90),Z618,Z618⟩,⟨Z1412,(R (R Z5232 u90 90) u120 120),Z1412,Z1412⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z6874 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3317,(R (R Z7811 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z788 79),Z4779,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1782,(R (R Z5445 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2733 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z285,Z3828,Z285,Z285⟩,⟨Z1071,(R Z4964 u76 76),Z1071,Z1071⟩,⟨(R u100 Z2061 100),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2972,(R (R Z7519 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z452 65),(R Z4136 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u18 Z1297 18),(R (R Z5104 u90 90) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2241 u111 111),(R Z5847 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3137 63),Z7649,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4498,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1468 u31 31),(R (R Z5279 u38 38) u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2534 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,(R Z4855 u96 96),Z922,Z922⟩,⟨(R u100 Z1857 100),(R Z5498 u126 126),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2801 u120 120) u126 126),Z7375,(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1112,(R (R Z4990 u76 76) u126 126),Z1112,Z1112⟩,⟨Z2116,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2116,Z2116⟩,⟨Z3018,(R (R Z7539 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z503,(R (R Z4219 u38 38) u102 102),Z503,Z503⟩,⟨Z1356,(R Z5141 u96 96),Z1356,Z1356⟩,⟨(R Z2343 u111 111),Z6747,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3199,Z7698,Z3199,Z3199⟩⟩,⟨⟨Z702,(R (R Z4598 u38 38) u102 102),Z702,Z702⟩,⟨(R Z1499 u95 95),Z5308,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7085 u24 24) u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z722,(R Z4682 u120 120),Z722,Z722⟩,⟨Z1520,(R (R Z5370 u96 96) u120 120),Z1520,Z1520⟩,⟨(R u113 Z2634 113),Z7124,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z974 18),(R Z4906 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1923,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1923,Z1923⟩,⟨Z2862,(R (R Z7489 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z380,Z4022,Z380,Z380⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5040 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2167,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2167,Z2167⟩,⟨Z3071,(R (R Z7563 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R Z4310 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1399,(R Z5208 u90 90),Z1399,Z1399⟩,⟨(R Z2396 u102 102),Z6817,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),Z7758,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3578,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z758,Z4753,Z758,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5416 u120 120) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2688,(R (R Z7166 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z250,Z3794,Z250,Z250⟩,⟨(R Z1046 u17 17),(R (R Z4934 u76 76) u120 120),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2025 u111 111),(R (R Z5578 u90 90) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2940 113),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R Z5072 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R (R Z5812 u38 38) u102 102),Z2189,Z2189⟩,⟨(R Z3118 u108 108),(R (R Z7618 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4419 u90 90) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1429,Z5245,Z1429,Z1429⟩,⟨(R u49 Z2511 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R (R Z7826 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4790 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1797 100),(R (R Z5473 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),Z7321,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3832,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1076,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1076,Z1076⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5656 u96 96),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2984,(R (R Z7525 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z463,(R (R Z4155 u38 38) u102 102),Z463,Z463⟩,⟨(R u18 Z1303 18),(R (R Z5112 u90 90) u120 120),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2303,(R Z5863 u120 120),Z2303,Z2303⟩,⟨(R u127 Z3164 127),Z7672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R (R (R Z4520 u38 38) u96 96) u102 102),Z671,Z671⟩,⟨Z1478,(R (R Z5283 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3380⟩⟩,⟨⟨⟨Z152,Z3680,Z152,Z152⟩,⟨(R Z941 u17 17),(R (R Z4871 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R (R Z5512 u38 38) u90 90) u102 102),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z7396,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5004 u76 76) u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2131,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4240,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1369,(R (R Z5158 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2348,Z6772,Z2348,Z2348⟩,⟨Z3203,(R (R Z7713 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z706,(R (R Z4606 u38 38) u102 102),Z706,Z706⟩,⟨Z1503,(R Z5313 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2572 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R Z4710 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R Z5384 u38 38) u102 102),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨Z2647,Z7133,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z986 18),(R (R Z4910 u76 76) u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1981,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1981,Z1981⟩,⟨Z2880,(R (R Z7493 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z392,(R Z4038 u120 120),Z392,Z392⟩,⟨Z1235,(R Z5052 u76 76),Z1235,Z1235⟩,⟨Z2171,(R (R Z5797 u38 38) u102 102),Z2171,Z2171⟩,⟨(R Z3092 u44 44),Z7567,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z576,(R (R Z4378 u90 90) u96 96),Z576,Z576⟩,⟨Z1403,(R Z5222 u90 90),Z1403,Z1403⟩,⟨Z2454,Z6825,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z7765,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),Z4760,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1712,Z1712⟩,⟨Z2700,Z7305,Z2700,Z2700⟩⟩,⟨⟨(R Z270 u38 38),Z3810,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1053,(R Z4939 u76 76),Z1053,Z1053⟩,⟨Z2030,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2030,Z2030⟩,⟨(R u113 Z2952 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4106 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z5081,Z1287,Z1287⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R Z5816 u38 38) u102 102) u126 126),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3122 u108 108),(R (R Z7626 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4450,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z5259 u38 38) u96 96) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2526 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R (R Z7843 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z879 18),(R Z4812 u126 126),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1817,(R (R Z5477 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2755,(R (R Z7338 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z299 u102 102),Z3849,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1085,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1085,Z1085⟩,⟨Z2096,(R (R Z5673 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2994,(R (R Z7529 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z472,Z4184,Z472,Z472⟩,⟨(R u18 Z1308 18),(R Z5126 u126 126),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2319 u47 47),(R (R Z5872 u120 120) u126 126),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3182,(R (R Z7680 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z690,(R Z4546 u96 96),Z690,Z690⟩,⟨Z1482,Z5294,Z1482,Z1482⟩,⟨(R u49 Z2543 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3395⟩⟩,⟨⟨⟨Z173,Z3691,Z173,Z173⟩,⟨Z951,(R (R (R Z4875 u38 38) u102 102) u126 126),Z951,Z951⟩,⟨Z1871,(R (R Z5520 u90 90) u126 126),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R Z7401 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1129,(R (R Z5010 u76 76) u96 96),Z1129,Z1129⟩,⟨Z2136,(R Z5736 u96 96),Z2136,Z2136⟩,⟨(R u63 Z3036 63),(R (R Z7549 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4260 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1376,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1376,Z1376⟩,⟨Z2354,(R (R Z6779 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u63 Z3237 63),Z7722,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,(R (R Z4614 u38 38) u102 102),Z710,Z710⟩,⟨Z1507,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1507,Z1507⟩,⟨(R u49 Z2595 49),Z7096,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4732 u126 126),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1629 u31 31),(R (R Z5388 u38 38) u102 102),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R Z2670 u36 36),(R (R Z7147 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1016,(R (R Z4920 u76 76) u126 126),Z1016,Z1016⟩,⟨Z2006,(R Z5562 u90 90),Z2006,Z2006⟩,⟨(R Z2884 u24 24),(R (R Z7499 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z401,(R Z4058 u76 76),Z401,Z401⟩,⟨Z1254,(R (R Z5056 u76 76) u126 126),Z1254,Z1254⟩,⟨Z2181,(R (R (R Z5801 u38 38) u102 102) u126 126),Z2181,Z2181⟩,⟨(R Z3097 u44 44),Z7581,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4388 u38 38) u90 90) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1407,(R Z5227 u90 90),Z1407,Z1407⟩,⟨Z2494,(R (R Z6834 u44 44) u108 108),Z2494,Z2494⟩,⟨(R u63 Z3273 63),(R (R Z7787 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),(R Z4770 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1752 100),(R (R Z5434 u38 38) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2719 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3820,Z275,Z275⟩,⟨Z1064,(R (R Z4952 u76 76) u90 90),Z1064,Z1064⟩,⟨Z2050,(R (R Z5607 u96 96) u126 126),Z2050,Z2050⟩,⟨(R u113 Z2958 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z1293 18),Z5095,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5834 u126 126),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3126 63),Z7639,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4468 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1455,(R Z5266 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2530 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,Z7852,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4822 u90 90),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u100 Z1850 100),Z5484,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2774 u38 38),Z7350,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1095 18),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2110,(R Z5692 u126 126),Z2110,Z2110⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z481,(R Z4198 u90 90),Z481,Z481⟩,⟨Z1349,Z5134,Z1349,Z1349⟩,⟨Z2329,(R (R Z6734 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3195,(R (R Z7692 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z694,(R (R Z4592 u38 38) u102 102),Z694,Z694⟩,⟨(R Z1494 u95 95),(R Z5300 u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2547 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3701,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z964,Z4885,Z964,Z964⟩,⟨(R Z1896 u38 38),(R (R Z5529 u90 90) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2829,(R (R Z7407 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R (R Z5023 u38 38) u76 76) u102 102),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2144,(R Z5748 u96 96),Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4270 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1389 u95 95),(R Z5169 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2361,(R (R Z6796 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,(R (R (R Z4620 u38 38) u102 102) u126 126),Z714,Z714⟩,⟨Z1512,(R (R Z5337 u90 90) u120 120),Z1512,Z1512⟩,⟨(R u49 Z2609 49),Z7106,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3496,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z719,Z4656,Z719,Z719⟩,⟨Z1517,Z5356,Z1517,Z1517⟩,⟨(R u113 Z2624 113),Z7117,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3716,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z970,(R Z4900 u126 126),Z970,Z970⟩,⟨(R Z1919 u102 102),(R (R (R Z5539 u90 90) u96 96) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7448 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4006 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1171,(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),Z1171,Z1171⟩,⟨Z2155,(R (R Z5789 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4302 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1395,Z5195,Z1395,Z1395⟩,⟨Z2381,(R (R Z6803 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u127 Z3257 127),(R (R Z7749 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u79 Z748 79),(R Z4747 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5405 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2682,(R (R Z7163 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z244,Z3771,Z244,Z244⟩,⟨(R Z1021 u88 88),(R (R (R Z4928 u38 38) u76 76) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,(R (R Z5571 u90 90) u126 126),Z2015,Z2015⟩,⟨(R u49 Z2929 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,(R (R Z4080 u76 76) u96 96),Z406,Z406⟩,⟨Z1273,Z5067,Z1273,Z1273⟩,⟨(R Z2186 u108 108),(R (R Z5809 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3110,Z7596,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z619 15),(R Z4406 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1413,(R (R Z5234 u90 90) u126 126),Z1413,Z1413⟩,⟨(R Z2504 u111 111),(R (R Z6876 u44 44) u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3318,(R (R Z7818 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z793 79),Z4780,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5455 u38 38) u96 96) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z287,Z3829,Z287,Z287⟩,⟨Z1072,(R (R Z4965 u76 76) u126 126),Z1072,Z1072⟩,⟨(R u100 Z2063 100),Z5636,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2977,(R (R Z7520 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,⟨Z1298,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1298,Z1298⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7651,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4502 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1469 u31 31),(R (R Z5280 u38 38) u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2535 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3375⟩⟩,⟨⟨⟨Z139,Z3665,Z139,Z139⟩,⟨Z934,(R (R Z4858 u96 96) u126 126),Z934,Z934⟩,⟨(R u100 Z1860 100),(R (R Z5507 u120 120) u126 126),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7391 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1122,(R (R Z4991 u76 76) u96 96),Z1122,Z1122⟩,⟨Z2122,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2122,Z2122⟩,⟨(R u63 Z3019 63),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4224,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1362 u31 31),(R Z5144 u96 96),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2344 u111 111),(R (R Z6765 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3200,(R (R Z7700 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z703,(R (R Z4600 u38 38) u102 102),Z703,Z703⟩,⟨Z1500,(R Z5309 u126 126),Z1500,Z1500⟩,⟨(R u113 Z2568 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z723,(R Z4692 u126 126),Z723,Z723⟩,⟨Z1534,(R (R Z5372 u96 96) u126 126),Z1534,Z1534⟩,⟨(R u113 Z2635 113),Z7127,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z980,(R (R Z4907 u76 76) u90 90),Z980,Z980⟩,⟨Z1977,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1977,Z1977⟩,⟨Z2865,(R (R Z7490 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z383,Z4026,Z383,Z383⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5041 u76 76) u126 126),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2168,(R (R Z5794 u38 38) u102 102),Z2168,Z2168⟩,⟨Z3073,(R (R Z7564 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4334 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1400,(R Z5211 u96 96),Z1400,Z1400⟩,⟨(R (R Z2398 u102 102) u126 126),Z6819,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3266 63),(R (R Z7759 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4754 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5418 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2689 100),Z7169,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z258,Z3795,Z258,Z258⟩,⟨(R Z1048 u17 17),(R Z4935 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2027 u111 111),(R (R Z5581 u90 90) u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2943 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R Z5074 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R (R Z5813 u38 38) u102 102) u126 126),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3119,(R (R Z7623 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4420 u90 90) u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5247 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2514 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R (R Z7833 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4798 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1798 100),(R (R Z5474 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z7330,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3842,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u18 Z1081 18),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2083,(R Z5659 u96 96),Z2083,Z2083⟩,⟨Z2986,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z465,(R (R Z4156 u38 38) u102 102),Z465,Z465⟩,⟨Z1304,(R (R Z5114 u90 90) u126 126),Z1304,Z1304⟩,⟨Z2304,(R Z5865 u126 126),Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z676,(R Z4534 u96 96),Z676,Z676⟩,⟨Z1479,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1479,Z1479⟩,⟨(R u113 Z2539 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3392⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z948,(R (R Z4872 u38 38) u102 102),Z948,Z948⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5514 u90 90),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2806,(R (R Z7398 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1126 u88 88),(R (R Z5005 u76 76) u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2133,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2133,Z2133⟩,⟨(R u63 Z3030 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4244 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1370,(R (R Z5159 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2349,Z6775,Z2349,Z2349⟩,⟨(R u63 Z3232 63),Z7714,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z707,(R (R Z4608 u38 38) u102 102),Z707,Z707⟩,⟨Z1504,(R (R Z5318 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4716,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z5385 u38 38) u102 102),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨Z2652,Z7136,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1004,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1004,Z1004⟩,⟨(R Z2001 u47 47),(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2881 u24 24),(R (R Z7494 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z394,(R Z4046 u126 126),Z394,Z394⟩,⟨Z1236,(R (R Z5053 u76 76) u126 126),Z1236,Z1236⟩,⟨Z2172,(R (R Z5798 u38 38) u102 102),Z2172,Z2172⟩,⟨(R Z3094 u44 44),Z7571,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z579,(R (R Z4380 u90 90) u96 96),Z579,Z579⟩,⟨Z1404,(R Z5223 u90 90),Z1404,Z1404⟩,⟨(R (R Z2477 u44 44) u47 47),Z6826,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R u63 Z3270 63),Z7766,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3593,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z763 15),Z4761,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5424 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3811,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1057,(R (R Z4941 u76 76) u96 96),Z1057,Z1057⟩,⟨Z2038,(R Z5601 u96 96),Z2038,Z2038⟩,⟨(R u113 Z2953 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4110 u76 76) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1290 18),(R Z5087 u126 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2229,Z5819,Z2229,Z2229⟩,⟨(R Z3123 u108 108),Z7629,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z643,Z4454,Z643,Z643⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5260 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R (R Z7845 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z881 18),(R Z4814 u90 90),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u100 Z1845 100),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2762,Z7340,Z2762,Z2762⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1086,(R (R Z4977 u76 76) u90 90),Z1086,Z1086⟩,⟨Z2105,(R (R Z5675 u38 38) u102 102),Z2105,Z2105⟩,⟨Z3005,(R (R Z7530 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z473,(R Z4186 u126 126),Z473,Z473⟩,⟨Z1311,(R Z5127 u96 96),Z1311,Z1311⟩,⟨Z2326,Z6713,Z2326,Z2326⟩,⟨Z3186,(R (R Z7681 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z691,(R Z4548 u96 96),Z691,Z691⟩,⟨Z1490,Z5296,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3694,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z952,Z4876,Z952,Z952⟩,⟨Z1885,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R (R Z7403 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3883,Z349,Z349⟩,⟨Z1141,(R (R (R Z5011 u76 76) u96 96) u126 126),Z1141,Z1141⟩,⟨Z2141,(R (R Z5737 u96 96) u126 126),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4262,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1381,(R (R Z5163 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2355,(R (R Z6793 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,(R (R Z4616 u38 38) u102 102),Z711,Z711⟩,⟨Z1509,(R Z5332 u90 90),Z1509,Z1509⟩,⟨(R u49 Z2596 49),Z7097,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z742 79),(R Z4733 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R (R Z5389 u38 38) u102 102) u126 126),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R Z2671 u36 36),(R (R Z7153 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4921 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2007,(R (R Z5563 u90 90) u120 120),Z2007,Z2007⟩,⟨(R Z2885 u24 24),(R (R Z7500 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4060 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1256 u17 17),(R Z5059 u90 90),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2182,(R (R Z5803 u38 38) u102 102),Z2182,Z2182⟩,⟨Z3099,(R (R Z7583 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z589 u44 44),(R Z4394 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1408,(R Z5228 u90 90),Z1408,Z1408⟩,⟨Z2495,Z6835,Z2495,Z2495⟩,⟨(R u63 Z3274 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4772,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1753 100),Z5437,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2727 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1065,(R (R Z4955 u76 76) u96 96),Z1065,Z1065⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5618 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2961,(R (R Z7516 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1294,(R Z5101 u126 126),Z1294,Z1294⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z5836 u120 120) u126 126),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3127 63),Z7642,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4470 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1456,(R (R Z5267 u96 96) u126 126),Z1456,Z1456⟩,⟨(R u113 Z2531 113),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z4823 u90 90) u120 120),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u100 Z1851 100),(R Z5487 u126 126),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2776 u38 38),Z7351,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3862,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1096,(R Z4984 u76 76),Z1096,Z1096⟩,⟨Z2112,Z5698,Z2112,Z2112⟩,⟨(R Z3015 u90 90),(R (R Z7535 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z483,(R Z4200 u90 90),Z483,Z483⟩,⟨Z1350,(R Z5135 u120 120),Z1350,Z1350⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3196,Z7693,Z3196,Z3196⟩⟩,⟨⟨Z695,(R (R Z4594 u38 38) u102 102),Z695,Z695⟩,⟨(R Z1495 u95 95),(R Z5302 u126 126),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7082 u24 24) u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3703,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z965,(R Z4886 u120 120),Z965,Z965⟩,⟨Z1911,(R (R Z5531 u90 90) u126 126),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z364,Z3984,Z364,Z364⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2145,(R (R Z5749 u96 96) u126 126),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4278 u38 38) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1390 u95 95),Z5174,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2364,(R (R Z6798 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7727,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4630,Z715,Z715⟩,⟨Z1513,(R (R Z5339 u90 90) u126 126),Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z7107,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z720,Z4660,Z720,Z720⟩,⟨Z1518,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2632 113),Z7121,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z972 18),(R (R Z4902 u120 120) u126 126),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1920 u102 102),(R (R Z5540 u90 90) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2855 u120 120),(R (R Z7481 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4014 u38 38) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1174,(R (R Z5035 u76 76) u126 126),Z1174,Z1174⟩,⟨Z2156,(R (R Z5791 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4306,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1397,(R Z5197 u96 96),Z1397,Z1397⟩,⟨Z2387,(R (R Z6804 u24 24) u88 88),Z2387,Z2387⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7754 u44 44) u108 108),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z751 79),(R (R Z4750 u76 76) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5409 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),(R (R Z7164 u44 44) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2016,(R (R Z5574 u90 90) u120 120),Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1274,Z5068,Z1274,Z1274⟩,⟨Z2187,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2187,Z2187⟩,⟨Z3112,Z7604,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z620 15),(R Z4408 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1414,(R Z5236 u96 96),Z1414,Z1414⟩,⟨(R (R Z2505 u108 108) u111 111),Z6878,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3319,(R (R Z7823 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4783 u126 126),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1789 u36 36),(R Z5462 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1074,(R (R Z4966 u76 76) u90 90),Z1074,Z1074⟩,⟨Z2065,(R Z5652 u126 126),Z2065,Z2065⟩,⟨Z2978,(R (R Z7521 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z459,(R Z4146 u96 96),Z459,Z459⟩,⟨(R u18 Z1299 18),(R Z5108 u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2300,(R Z5849 u126 126),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1470 u31 31),(R (R Z5281 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2536 113),Z6990,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨Z935,(R (R Z4868 u38 38) u102 102),Z935,Z935⟩,⟨(R u100 Z1863 100),(R Z5509 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),Z7392,(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5001 u76 76) u126 126),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2128,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2128,Z2128⟩,⟨(R u63 Z3023 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4226,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1364 u31 31),(R (R Z5147 u96 96) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2345 u111 111),Z6767,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3201,Z7701,Z3201,Z3201⟩⟩,⟨⟨Z704,(R (R Z4602 u38 38) u102 102),Z704,Z704⟩,⟨Z1501,(R Z5310 u120 120),Z1501,Z1501⟩,⟨(R u113 Z2569 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z726 15),(R Z4698 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5382 u38 38) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z7131,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3739,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z984 18),(R Z4908 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1978,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1978,Z1978⟩,⟨Z2870,(R (R Z7491 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨Z386,Z4030,Z386,Z386⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5047 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2169,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2169,Z2169⟩,⟨Z3080,(R (R Z7565 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z567,(R (R Z4335 u38 38) u102 102),Z567,Z567⟩,⟨Z1401,(R (R Z5213 u38 38) u102 102),Z1401,Z1401⟩,⟨(R (R Z2399 u102 102) u126 126),Z6822,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3267 63),(R (R Z7761 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R Z4757 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2693 100),(R (R Z7293 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z261,Z3799,Z261,Z261⟩,⟨Z1051,(R (R Z4936 u76 76) u126 126),Z1051,Z1051⟩,⟨(R Z2028 u111 111),(R (R Z5583 u90 90) u126 126),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2946 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1285 u90 90),(R Z5077 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R (R Z5814 u38 38) u102 102) u120 120),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z3120 u108 108),(R (R Z7624 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4426 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5249 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6918 u24 24) u88 88),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3324,(R (R Z7836 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z875 18),(R Z4799 u90 90),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u100 Z1799 100),(R (R Z5475 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,Z7333,Z2750,Z2750⟩⟩,⟨⟨(R Z297 u102 102),Z3847,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u18 Z1082 18),(R (R Z4972 u76 76) u90 90),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2084,(R (R Z5660 u96 96) u120 120),Z2084,Z2084⟩,⟨Z2989,(R (R Z7527 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z470,Z4164,Z470,Z470⟩,⟨(R u18 Z1305 18),(R Z5116 u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2312,(R (R Z5867 u120 120) u126 126),Z2312,Z2312⟩,⟨(R u127 Z3166 127),Z7677,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4538 u96 96),Z688,Z688⟩,⟨Z1480,(R Z5289 u120 120),Z1480,Z1480⟩,⟨(R u113 Z2540 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3393⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3686,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z949,(R (R (R Z4873 u38 38) u102 102) u120 120),Z949,Z949⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5518 u90 90) u120 120),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u63 Z2808 63),(R (R Z7399 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1127 u82 82),(R (R Z5008 u76 76) u96 96),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2134,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z2134,Z2134⟩,⟨(R u63 Z3031 63),(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4250 u126 126),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1371,(R (R Z5160 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2351,Z6776,Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z7717,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,(R (R (R Z4610 u38 38) u102 102) u120 120),Z708,Z708⟩,⟨Z1505,(R Z5328 u90 90),Z1505,Z1505⟩,⟨(R u113 Z2575 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R Z4720 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z5386 u38 38) u102 102),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨Z2658,(R (R Z7140 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1005,(R Z4916 u76 76),Z1005,Z1005⟩,⟨(R Z2002 u47 47),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2882 u24 24),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z397,(R Z4054 u76 76),Z397,Z397⟩,⟨Z1239,(R (R Z5054 u76 76) u120 120),Z1239,Z1239⟩,⟨Z2179,(R (R (R Z5799 u38 38) u102 102) u120 120),Z2179,Z2179⟩,⟨(R Z3095 u44 44),(R (R Z7573 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z586,(R (R (R Z4386 u38 38) u90 90) u102 102),Z586,Z586⟩,⟨Z1405,(R (R Z5224 u90 90) u96 96),Z1405,Z1405⟩,⟨(R Z2478 u47 47),Z6829,(R Z2478 u47 47),(R Z2478 u47 47)⟩,⟨(R u63 Z3271 63),Z7767,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),Z4764,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1736 u36 36),(R (R Z5428 u90 90) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3813,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1058,(R (R (R Z4943 u38 38) u76 76) u102 102),Z1058,Z1058⟩,⟨Z2039,(R (R Z5605 u96 96) u120 120),Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1291,(R Z5088 u90 90),Z1291,Z1291⟩,⟨Z2230,(R Z5820 u120 120),Z2230,Z2230⟩,⟨Z3124,Z7636,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4458 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1447,(R Z5261 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R (R Z7846 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z882 18),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u100 Z1847 100),(R (R Z5479 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2764,Z7343,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u18 Z1093 18),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2107,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2107,Z2107⟩,⟨(R Z3012 u126 126),(R (R Z7532 u24 24) u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z475,(R Z4188 u126 126),Z475,Z475⟩,⟨Z1341,(R (R Z5129 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2327,Z6719,Z2327,Z2327⟩,⟨Z3188,Z7682,Z3188,Z3188⟩⟩,⟨⟨Z692,(R (R Z4550 u96 96) u126 126),Z692,Z692⟩,⟨Z1491,(R Z5297 u126 126),Z1491,Z1491⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7063 u44 44) u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3697,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z960,(R Z4882 u126 126),Z960,Z960⟩,⟨(R Z1892 u38 38),(R Z5525 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),(R (R Z7404 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨Z1142,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1142,Z1142⟩,⟨Z2142,(R Z5743 u96 96),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4264,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1382,Z1382⟩,⟨Z2358,(R (R Z6794 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R (R Z7724 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,(R (R (R Z4618 u38 38) u102 102) u126 126),Z712,Z712⟩,⟨Z1510,(R Z5333 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z7098,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3557,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R Z4734 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5400 u120 120),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R Z2672 u36 36),(R (R Z7158 u44 44) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4923 u76 76) u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2009,(R Z5566 u90 90),Z2009,Z2009⟩,⟨(R u49 Z2920 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4068 u76 76) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1259 u17 17),(R Z5062 u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2183 u108 108),(R (R (R Z5806 u38 38) u102 102) u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3101,Z7584,Z3101,Z3101⟩⟩,⟨⟨(R Z590 u44 44),(R Z4396 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1410,(R Z5229 u90 90),Z1410,Z1410⟩,⟨(R (R Z2501 u108 108) u111 111),Z6836,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨(R u127 Z3296 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),(R Z4773 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1763 u102 102),Z5439,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨Z1069,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1069,Z1069⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5622 u38 38) u102 102) u120 120),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2965,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4134 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1295,(R Z5102 u90 90),Z1295,Z1295⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5837 u126 126),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3128 63),Z7646,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4480 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1464,(R (R Z5277 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4825 u90 90) u126 126),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u100 Z1854 100),(R Z5493 u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2778 u38 38),(R (R Z7357 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1110,(R (R Z4988 u76 76) u120 120),Z1110,Z1110⟩,⟨Z2113,(R Z5704 u126 126),Z2113,Z2113⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z7536 u24 24) u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z484,(R Z4210 u96 96),Z484,Z484⟩,⟨Z1351,(R Z5137 u126 126),Z1351,Z1351⟩,⟨Z2338,Z6738,Z2338,Z2338⟩,⟨Z3197,Z7694,Z3197,Z3197⟩⟩,⟨⟨Z696,(R (R Z4595 u38 38) u102 102),Z696,Z696⟩,⟨(R Z1496 u95 95),Z5303,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2549 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3704,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z966,(R Z4888 u126 126),Z966,Z966⟩,⟨Z1912,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R (R Z7409 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,(R Z3994 u90 90),Z366,Z366⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z5025 u38 38) u76 76) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2146,(R (R Z5750 u96 96) u120 120),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4280 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1392 u95 95),(R Z5175 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2367,(R (R Z6799 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3250 127),Z7729,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4634,Z716,Z716⟩,⟨Z1514,(R Z5341 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2621 113),Z7108,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33460 ok33460)
