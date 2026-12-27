import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30807 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 9298240000213807661152) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327403610181) (lf 115455969452114) (lf 64327403610181) (lf 64327403610181)) (node (lf 974963) (lf 7231952430489609371686) (lf 974963) (lf 974963))) (node (node (lf 1269899) (lf 8855401004873196158992) (lf 1269899) (lf 1269899)) (node (lf 1089973376620322962) (lf 122609505796108) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855819) (lf 74774038839304) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 111057922768944) (lf 2105595) (lf 2105595))) (node (node (lf 5704425491) (lf 113260972589096) (lf 5704425491) (lf 5704425491)) (node (lf 11806208975238511067168) (lf 107756703440944) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852597349) (lf 127550328537100) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 7969930289725995352120) (lf 3440925) (lf 3440925))) (node (node (lf 188431) (lf 138553095848026) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 1004418178778546244) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 1044916484390125588) (lf 7449960527) (lf 7449960527)) (node (lf 3457359) (lf 972891874896052304) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 860288693024784392) (lf 128105521160329) (lf 128105521160329)) (node (lf 134704470204565) (lf 127556167467100) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852597337) (lf 7969930279830390702118) (lf 7852597337) (lf 7852597337))) (node (node (lf 9731956871) (lf 105563585773596) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 134148203995148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 9002893888271801679880) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 1098997064119550000) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 123156980039726) (lf 5838921751) (lf 5838921751)) (node (lf 15369543813) (lf 6376095792) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 972885277557686284) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 1044936275868319800) (lf 3211559) (lf 3211559))) (node (node (lf 1564815) (lf 7896134310629814681664) (lf 1564815) (lf 1564815)) (node (lf 12396716473473078771728) (lf 1004417079401119814) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 7748515297854340235284) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424599) (lf 1098993765584830546) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 7084333429808762830864) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 74773166784520) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 666607512983797768) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599027) (lf 936846584397054000) (lf 16980599027) (lf 16980599027))) (node (node (lf 26940249612301) (lf 138548935098396) (lf 26940249612301) (lf 26940249612301)) (node (lf 12416630952) (lf 945837291984273428) (lf 12416630952) (lf 12416630952)) (node (lf 1827031) (lf 74774039199752) (lf 1827031) (lf 1827031)) (node (lf 1157563658807279808) (lf 9002902918560800620594) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 5973155849) (lf 1490998) (lf 5973155849) (lf 5973155849)) (node (lf 1663051) (lf 1044957721042681906) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1044949469739221004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 1044942872669552708) (lf 3506487) (lf 3506487))) (node (node (lf 15100813469) (lf 119861129461846) (lf 15100813469) (lf 15100813469)) (node (lf 63228026183699) (lf 972888576562495562) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 909808495837659156) (lf 1990771) (lf 1990771)) (lf 3440993))) (node (node (node (lf 9740061023700435124228) (lf 105562780467216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446953) (lf 14965669900) (lf 62126769446953) (lf 62126769446953)) (node (lf 729173) (lf 747672308155727880) (lf 729173) (lf 729173)) (node (lf 68727329366109) (lf 909834881834975280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422773267) (lf 100066832859176) (lf 3422773267) (lf 3422773267)) (node (lf 2072763) (lf 1004400584578973734) (lf 2072763) (lf 2072763)) (node (lf 9445746397715736690848) (lf 91262686642188) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326221) (lf 8560172056890246201400) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 1687630) (lf 14698373275) (lf 14698373275)) (node (lf 13960298692) (lf 1004421476508172344) (lf 13960298692) (lf 13960298692)) (node (lf 1958123) (lf 6789149498030877360148) (lf 1958123) (lf 1958123)) (node (lf 3260741) (lf 8560226109981379395658) (lf 3260741) (lf 3260741))) (node (node (lf 127005338443943) (lf 8855401038958056620110) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970819895442) (lf 972891875097378896) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9224480056519836713138) (lf 9002983966861419020308) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3195245)))) (node (node (node (node (lf 1161938600137375748) (lf 3449251) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288670217) (lf 122610042732607) (lf 3288670217) (lf 3288670217)) (node (lf 51132995510293) (lf 118760074346584) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 828753597075750950) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206973497100812292) (lf 9298239956233342550032) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65424767508519) (lf 118753161895948) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967331868874) (lf 7231952413996934955016) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105535) (lf 114355383959600) (lf 2105535) (lf 2105535))) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526433) (lf 108858027065392) (lf 12953526433) (lf 12953526433)) (node (lf 7315693637) (lf 1098976173398310924) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 9002947957855609290808) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 113261912113206) (lf 1319067) (lf 1319067)) (node (lf 8191291231262545068174) (lf 107758515617860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 7969795161945964691476) (lf 16175194319) (lf 16175194319)) (node (lf 3211601) (lf 1044949469739319376) (lf 3211601) (lf 3211601)))) (node (node (node (lf 172037) (lf 7084252365015470014480) (lf 172037) (lf 172037)) (node (lf 1044936279962468488) (lf 891817738707189768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9002984002601856041108) (lf 7248535644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 9002947947960004640806) (lf 7047159865) (lf 7047159865))) (node (node (lf 13892706443) (lf 117658213859356) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 122605479002132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406669852) (lf 9002920909869565952008) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056881) (lf 127550597431344) (lf 1056881) (lf 1056881))) (node (node (lf 14429642887) (lf 7896071250339426730030) (lf 14429642887) (lf 14429642887)) (node (lf 1468229559387799623) (lf 7248535600) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15638257831) (lf 972886377069330444) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 891820485607211076) (lf 3359023) (lf 3359023))) (node (node (lf 270365) (lf 9298239982621621616704) (lf 270365) (lf 270365)) (node (lf 16174948559) (lf 122608834805830) (lf 16174948559) (lf 16174948559)) (node (lf 111225344864161882050265136) (lf 882786898073387028) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3391835) (lf 1044953868054364248) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 9297942718657935556624) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 1044957718224109576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 936823494652559368) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 1098976173398310960) (lf 16846315739) (lf 16846315739))) (node (node (lf 82209907429036952849072136) (lf 8265096193911231774748) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11585104751532957909018) (lf 1004421474092253204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313249) (lf 1098953083654602760) (lf 70925010313249) (lf 70925010313249)) (node (lf 3252619) (lf 8560226096787239862322) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028833030733832) (lf 138550679928886) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1486246156383641610) (lf 1098983324385181746) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1080992019110461608) (lf 115455969345548) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522875) (lf 7969903275824812474438) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453062800) (lf 131956025983066) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12470512453668838203410) (lf 1044946177043005514) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8255332403) (lf 936830092528189460) (lf 8255332403) (lf 8255332403)) (lf 3539297))) (node (node (node (lf 79174032212100) (lf 9298023783451228373008) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124826914795094032) (lf 105015708942348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123159866687700) (lf 7969741112153366380552) (lf 123159866687700) (lf 123159866687700)) (node (lf 14020102025499227553884) (lf 107758314094640) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (node (lf 2072733) (lf 909818390569893926) (lf 2072733) (lf 2072733)) (node (lf 942183) (lf 972868784883023884) (lf 942183) (lf 942183)) (node (lf 3391763) (lf 7674737348549831868472) (lf 3391763) (lf 3391763))) (node (node (lf 51129237069845) (lf 1835104) (lf 51129237069845) (lf 51129237069845)) (node (lf 1704132) (lf 101162318291000) (lf 1704132) (lf 1704132)) (node (lf 68727060930667) (lf 7969741118750436147220) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 972888576361168970) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 9298239990318203011150) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972369477) (lf 1044949469739343952) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566565) (lf 9003056024455457079316) (lf 8389566565) (lf 8389566565)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 74773166129160) (lf 7046766601) (lf 7046766601)) (node (lf 134704738771155) (lf 1044957723592818776) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 7969876236634862157862) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 7822176177757792567324) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 6376095756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 828737104401334280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 972892974139195440) (lf 2056383) (lf 2056383))) (node (node (lf 116558232961156) (lf 9298113868637915480104) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 114354578513968) (lf 1613893) (lf 1613893)) (node (lf 827461) (lf 936849882931986444) (lf 827461) (lf 827461)) (node (lf 3522847) (lf 9002956965054864048184) (lf 3522847) (lf 3522847))) (node (node (lf 1826977) (lf 131953878499386) (lf 1826977) (lf 1826977)) (node (lf 1712209) (lf 107759388057668) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7453313349478921994260) (lf 16040911055) (lf 16040911055)) (node (lf 3342673) (lf 9003056057440805912656) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 8264843985735028801552) (lf 13221568645) (lf 13221568645)) (node (lf 1433739) (lf 1004413776705437704) (lf 1433739) (lf 1433739)) (node (lf 48934106587207) (lf 127556167499880) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872483031964266987576) (lf 972868785151868966) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 7600842263877932630150) (lf 138548935098396) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 882786897200971796) (lf 3825655849) (lf 3825655849)) (node (lf 12839492374438441811996) (lf 936823496532164616) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8657969217) (lf 7674674294856513683506) (lf 8657969217) (lf 8657969217))) (node (node (lf 5972877333) (lf 116559910174766) (lf 5972877333) (lf 5972877333)) (node (lf 12027736550504854511622) (lf 882810542271004722) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16577781927) (lf 945866977925742604) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 945863680062013508) (lf 3211569) (lf 3211569))) (node (node (lf 270353) (lf 123159127523406) (lf 270353) (lf 270353)) (node (lf 132505178595473) (lf 108858899685446) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 7748524305053594992660) (lf 132507192074449) (lf 132507192074449)) (node (lf 3195229) (lf 134148204101724) (lf 3195229) (lf 3195229)))) (node (node (node (lf 11208417415) (lf 1179664) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1098953083654496264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 1098953083653816328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 936849882931986480) (lf 16846119099) (lf 16846119099))) (node (node (lf 936836693155233928) (lf 9298140883638609985564) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16845856947) (lf 1044957719029415956) (lf 16845856947) (lf 16845856947)) (node (lf 106390194929471084095471648) (lf 891794094777597964) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 9002983983354093436978) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957988797898440714) (lf 119859250413626) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15772278987) (lf 1004410481391730744) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 118754504278028) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 7969939304621831503942) (lf 3440961) (lf 3440961))) (node (node (lf 160535408869380) (lf 138554572243056) (lf 160535408869380) (lf 160535408869380)) (node (lf 133605361361107) (lf 111057922941002) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 7969939277134040809492) (lf 16846332147) (lf 16846332147)) (lf 3260771))) (node (node (node (lf 92368641532036) (lf 119856431841296) (lf 92368641532036) (lf 92368641532036)) (node (lf 1378164161762451474) (lf 108864469516300) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 15034163412) (lf 828737101985349640) (lf 15034163412) (lf 15034163412)) (node (lf 1056887) (lf 936857579513495600) (lf 1056887) (lf 1056887))) (node (node (lf 12013723795) (lf 131952670539816) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 122606687322150) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 101158828245004) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 891813888537444408) (lf 3293461) (lf 3293461))) (node (node (lf 10477894764999764770828) (lf 123159127523406) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 61028197556295) (lf 891820491177246788) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600868458) (lf 828743699055116308) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342663) (lf 1044946171204436042) (lf 3342663) (lf 3342663))) (node (node (lf 1035923583082487942) (lf 9298140914424935563348) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327672045651) (lf 1098992666073096272) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 891803990382477350) (lf 139104664576213) (lf 139104664576213)) (lf 3457393)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 1004393985495842824) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470319253) (lf 122610042896472) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913337) (lf 7969903258232626429990) (lf 7986913337) (lf 7986913337))) (node (node (lf 5301723147) (lf 95667980976156) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 127558314950668) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 7748515291257270468616) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 1098993765584617520) (lf 1958111) (lf 1958111))) (node (node (lf 450583) (lf 100067235512366) (lf 450583) (lf 450583)) (node (lf 1459221260487139332) (lf 118760074313776) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 134155989721284) (lf 1044936275599491084) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260709) (lf 9002983986652628320312) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 117660629778496) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 909835989198389318) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 828743701471100948) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 9002984000946279481426) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 7084306408210998558736) (lf 2617319431) (lf 2617319431)) (node (lf 1925259) (lf 972882532000006152) (lf 1925259) (lf 1925259)) (node (lf 103367511432038939215151126) (lf 1099005860212703327) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615723) (lf 1098969576328888358) (lf 8389615723) (lf 8389615723))) (node (node (lf 26939175854089) (lf 117658213859356) (lf 26939175854089) (lf 26939175854089)) (node (lf 532537) (lf 909808493555867668) (lf 532537) (lf 532537)) (node (lf 778327) (lf 9002956938666584981512) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 882803389674061874) (lf 17249050817) (lf 17249050817))) (node (node (lf 3825377289) (lf 9298167915131978907694) (lf 3825377289) (lf 3825377289)) (node (lf 117661570228358) (lf 936853737799548978) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584161895) (lf 1098989367538040844) (lf 7584161895) (lf 7584161895)) (node (lf 3277107) (lf 972885277826285636) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 119860995244116) (lf 6509830161) (lf 6509830161)) (node (lf 132506252353681) (lf 945866978798223434) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957392) (lf 9002902902068126203924) (lf 132507124957392) (lf 132507124957392)) (lf 3342685))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (node (lf 35737416622097) (lf 122606686879756) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510288983) (lf 7969660047360073564168) (lf 6510288983) (lf 6510288983)) (node (lf 68727732084829) (lf 1044936275599491120) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 114359947894920) (lf 95668786282536) (lf 114359947894920) (lf 114359947894920)) (node (lf 16845856923) (lf 122605479493652) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564909264) (lf 972858889278226444) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195149) (lf 7305793459875714990136) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 1572928) (lf 12550627475) (lf 12550627475)) (node (lf 129207314800843) (lf 936853738202202168) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 134148203970572) (lf 7449960523) (lf 7449960523)) (node (lf 3547567) (lf 972886378411655238) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794660253702) (lf 8855392031758801862734) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 133605361344659) (lf 945870276460675135) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 9002956945263654748180) (lf 16577880243) (lf 16577880243)) (lf 3211625))) (node (node (node (lf 5033271307) (lf 7896134284241535614992) (lf 5033271307) (lf 5033271307)) (node (lf 102266796662930) (lf 111057050353676) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133398278171) (lf 945830694041813000) (lf 51133398278171) (lf 51133398278171)) (node (lf 974959) (lf 108858899480624) (lf 974959) (lf 974959))) (node (node (lf 14161436819) (lf 102265856147496) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 1099000915765919782) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 114354578391052) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 909828285973217336) (lf 3490073) (lf 3490073))) (node (node (lf 87971467575444) (lf 131955623329876) (lf 87971467575444) (lf 87971467575444)) (node (lf 114912858300615) (lf 909834883244310596) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211051) (lf 936830091722620948) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 945870277131780176) (lf 3260747) (lf 3260747))) (node (node (lf 3288670247) (lf 9298167937122211463254) (lf 3288670247) (lf 3288670247)) (node (lf 64327135158293) (lf 115455097012306) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754132) (lf 1044926379994775590) (lf 138554908754132) (lf 138554908754132)) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 122605479125012) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972254741) (lf 122609640243282) (lf 48933972254741) (lf 48933972254741)) (node (lf 974935) (lf 7453313359374526644262) (lf 974935) (lf 974935))) (node (node (lf 13624369291) (lf 8265123208911926280208) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 115454224359436) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1098953083654111240) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 1098989367538040880) (lf 2105591) (lf 2105591))) (node (node (lf 5704491029) (lf 116559507521576) (lf 5704491029) (lf 5704491029)) (node (lf 11806492703664705568800) (lf 107764957872176) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 7248150540) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 936849883737489464) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 131956428636256) (lf 778263) (lf 778263)) (node (lf 113813078204559) (lf 972885278027612228) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 81371108605972) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 8560262142076933308496) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 882810539452432392) (lf 101166412513416) (lf 101166412513416)) (node (lf 1098997070630109380) (lf 127550328922204) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852597305) (lf 936839988132839462) (lf 7852597305) (lf 7852597305))) (node (node (lf 11745239183) (lf 1277980) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 134155384815628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 7969903241739952013320) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056893) (lf 127550328897584) (lf 1056893) (lf 1056893))) (node (node (lf 12282159251) (lf 131953073193006) (lf 12282159251) (lf 12282159251)) (node (lf 125358554259588) (lf 14966030384) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040927463) (lf 1044942872669356044) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 9003056044246666379320) (lf 3227943) (lf 3227943))) (node (node (lf 1826959) (lf 8855365002464456196160) (lf 1826959) (lf 1826959)) (node (lf 12396716473473078771728) (lf 945864779774967878) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695729) (lf 7969876226739257507860) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473751) (lf 1044953867785830488) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 122604674056200) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415303) (lf 74770012012552) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599019) (lf 972875381952888880) (lf 16980599019) (lf 16980599019))) (node (node (lf 44533509398541) (lf 7896134290838605381660) (lf 44533509398541) (lf 44533509398541)) (node (lf 12886417576) (lf 1004418175557320724) (lf 12886417576) (lf 12886417576)) (node (lf 1827023) (lf 1098953083654471688) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 9002920932959310135346) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450144256008) (lf 116560447045686) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 58829979639883) (lf 105015306715186) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388457) (lf 114356457701388) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 1098986069003305028) (lf 3359035) (lf 3359035))) (node (node (lf 12953329809) (lf 123159664394326) (lf 12953329809) (lf 12953329809)) (node (lf 12470512453668972429395) (lf 1004421477716131914) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8255348851) (lf 9002920916466635718676) (lf 8255348851) (lf 8255348851)) (lf 3473761))) (node (node (node (lf 92918464454791) (lf 7896071233846752313360) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695639569) (lf 105015306240012) (lf 62125695639569) (lf 62125695639569)) (node (lf 794713) (lf 6789149491433807593480) (lf 794713) (lf 794713)) (node (lf 114852675792889672658419804) (lf 936856480001851440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570256915) (lf 102265856147496) (lf 5570256915) (lf 5570256915)) (node (lf 1581213) (lf 860288695038050342) (lf 1581213) (lf 1581213)) (node (lf 876645) (lf 828753594659684364) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 882806689282687032) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 1736788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13960298692) (lf 101161445851192) (lf 13960298692) (lf 13960298692)) (node (lf 16846250187) (lf 7453232284685629177876) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 7969939306820854759498) (lf 3293509) (lf 3293509))) (node (node (lf 100616656707719) (lf 9298122896727891165262) (lf 100616656707719) (lf 100616656707719)) (node (lf 1089990970954113170) (lf 1004421478118785104) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2007157) (lf 1044916484390486036) (lf 2007157) (lf 2007157)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 7046832169) (lf 14966030399) (lf 7046832169) (lf 7046832169)) (node (lf 64327672045589) (lf 118753631895640) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094371930122) (lf 92369446043676) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 30239992635415) (lf 118760074313740) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 7453313342881852227592) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056439) (lf 1044949469739221040) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 131952670539816) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559289) (lf 122608834625584) (lf 17248559289) (lf 17248559289)) (node (lf 893029) (lf 882806686598234124) (lf 893029) (lf 893029)) (node (lf 3440927) (lf 7969939296925250109496) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 117659958689846) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297806) (lf 122608700588100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 9002812830075578630164) (lf 16175194287) (lf 16175194287)) (node (lf 3244369) (lf 114356457799760) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468488) (lf 891787499385962504) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1098995421161226388) (lf 14966161500) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528069060857757784) (lf 7969939287029645459494) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 11745222791) (lf 119857237147676) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1004400583371014164) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983196) (lf 7969930263337716285448) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056865) (lf 1099005860212703280) (lf 1056865) (lf 1056865))) (node (node (lf 14429905047) (lf 8855301942174068244526) (lf 14429905047) (lf 14429905047)) (node (lf 1468220762757849094) (lf 14966161456) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040911047) (lf 108857825738764) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 9002920942854914785348) (lf 3457327) (lf 3457327))) (node (node (lf 2214830097) (lf 116562057658446) (lf 2214830097) (lf 2214830097)) (node (lf 14027448465) (lf 1044943972181205062) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 9002893894868871446548) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490139) (lf 9003056061838852423768) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 105012488142856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571270) (lf 972852292208394248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 882806686598234160) (lf 16846315707) (lf 16846315707))) (node (node (lf 114908697059465) (lf 9298113862040845713436) (lf 114908697059465) (lf 114908697059465)) (node (lf 1414197357364863002) (lf 81370236551188) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 106390194929471084095537232) (lf 81367081844748) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3285391) (lf 936846586276347954) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 1523770) (lf 3959660571) (lf 3959660571)) (node (lf 1486246157188947978) (lf 1098976173398679602) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 128108541542568) (lf 1098993765584617484) (lf 128108541542568) (lf 128108541542568)) (node (lf 3350935) (lf 909835982554611782) (lf 3350935) (lf 3350935))) (node (node (lf 19596115972) (lf 138553095848026) (lf 19596115972) (lf 19596115972)) (node (lf 120410953392339) (lf 1044946171204460618) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 8560226080294565445652) (lf 7718199347) (lf 7718199347)) (lf 3162467))) (node (node (node (lf 756683911430455428) (lf 113259361976336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124835161333628944) (lf 107764957872140) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 123159866687700) (lf 8560036922513145774088) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980599029) (lf 1044942872669356080) (lf 16980599029) (lf 16980599029))) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (node (lf 138551351525532) (lf 1004418176765280294) (lf 138551351525532) (lf 138551351525532)) (node (lf 942187) (lf 91265639432204) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 7748524324844804292664) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069837) (lf 1966192) (lf 51129237069837) (lf 51129237069837)) (node (lf 1695823) (lf 1098983324787834936) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 747678908178284564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227975) (lf 8560262138778398425162) (lf 3227975) (lf 3227975))) (node (node (lf 127005338427527) (lf 8043744303011894837332) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327403610195) (lf 1044957723055947856) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389566549) (lf 1098959680724369428) (lf 8389566549) (lf 8389566549)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 860268901815189512) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311307530389) (lf 118754504278079) (lf 119311307530389) (lf 119311307530389)) (node (lf 1112522164304265398) (lf 882796792604295206) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1140973579) (lf 8043537106642709839900) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 14966030348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 8560117987306438590472) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023663) (lf 115454895603760) (lf 2023663) (lf 2023663))) (node (node (lf 954848892909928580) (lf 8265105207707556298792) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 178127595274309) (lf 114362027737136) (lf 178127595274309) (lf 178127595274309)) (node (lf 16443580645) (lf 945857082320945164) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 972878680756518968) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 8265069188806141919290) (lf 1269911) (lf 1269911)) (node (lf 62128917192783) (lf 122608700719172) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 7674674278363839266836) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 1098992666073202768) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 9297861653864642740240) (lf 13221666949) (lf 13221666949)) (node (lf 1925295) (lf 936823495659749384) (lf 1925295) (lf 1925295)) (node (lf 65426781003847) (lf 127550597431391) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528069060052320312) (lf 8560262118987189125158) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (node (lf 466999) (lf 1004410478975811604) (lf 466999) (lf 466999)) (node (lf 1826911) (lf 9002947931467330224136) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 7969822200036403380274) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214764553) (lf 123156980039726) (lf 2214764553) (lf 2214764553)) (node (lf 127008023109831) (lf 891817741525762098) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 972888576092618764) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 8560235113882099269700) (lf 3244337) (lf 3244337))) (node (node (lf 532513) (lf 131955220676686) (lf 532513) (lf 532513)) (node (lf 16175079633) (lf 122608834936902) (lf 16175079633) (lf 16175079633)) (node (lf 141303419314385) (lf 7969885233938512265236) (lf 141303419314385) (lf 141303419314385)) (node (lf 3244381) (lf 1099005860212736104) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355901063) (lf 113259361976336) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 81370235961356) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 666607514862911496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 945857082320945200) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114358941237384) (lf 8855446047466539712540) (lf 114358941237384) (lf 114358941237384)) (node (lf 2056379) (lf 81371108728852) (lf 2056379) (lf 2056379)) (node (lf 106390194929471083827036192) (lf 909808493555515404) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293449) (lf 1098976173398655026) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 123157785346106) (lf 10537361555) (lf 10537361555)) (node (lf 13893197963) (lf 891817741928415288) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 1098997064119549964) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 945864779573641286) (lf 3473729) (lf 3473729))) (node (node (lf 19596607492) (lf 7896161339924160348238) (lf 19596607492) (lf 19596607492)) (node (lf 120410819158163) (lf 1098989367538040895) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 945837291782946836) (lf 16443662547) (lf 16443662547)) (lf 3309923))) (node (node (node (lf 1138699) (lf 123154966773776) (lf 1138699) (lf 1138699)) (node (lf 1378164162030886930) (lf 108858027065356) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1794139) (lf 882780298319101960) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 972886377069330480) (lf 1056879) (lf 1056879))) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 1044957720237375526) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 107756703318028) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 9002902921859335503928) (lf 3326229) (lf 3326229))) (node (node (lf 10478164982626875818004) (lf 117661971955796) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 43435743043599) (lf 891820484734795844) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441399517284) (lf 882786895388868628) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 1098989367538188362) (lf 3162443) (lf 3162443))) (node (node (lf 1035927981128999046) (lf 9298167936022699835476) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132995624981) (lf 1099000918584492112) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 936839987327270950) (lf 139104664461525) (lf 139104664461525)) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 105012487651336) (lf 101716168335497) (lf 101716168335497)) (node (lf 134704738771141) (lf 1098997069152944216) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986815033) (lf 909818390368567334) (lf 7986815033) (lf 7986815033))) (node (node (lf 5301723143) (lf 95667980976156) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 12818677772) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 7969876220142187741192) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 118753430536240) (lf 1958079) (lf 1958079))) (node (node (lf 712727) (lf 102266258800686) (lf 712727) (lf 712727)) (node (lf 1459221260487139332) (lf 118753631862832) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1892455) (lf 101162317971468) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 1044936275599786040) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 119859653066816) (lf 1237135) (lf 1237135)) (node (lf 1513271053890756686) (lf 909835982755938374) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 8560117993903508357140) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293523) (lf 1044950569250947154) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764803079) (lf 92368640737296) (lf 4764803079) (lf 4764803079)) (node (lf 15772016779) (lf 972852292678778888) (lf 15772016779) (lf 15772016779)) (node (lf 103367511432038939215052822) (lf 1099005867393450088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 1098969576329019430) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 119857237147676) (lf 18143082815497) (lf 18143082815497)) (node (lf 466985) (lf 909808494965243924) (lf 466985) (lf 466985)) (node (lf 778319) (lf 972852292477452296) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 8560172053591711318066) (lf 17248952545) (lf 17248952545))) (node (node (lf 5972860937) (lf 9298239972726016966702) (lf 5972860937) (lf 5972860937)) (node (lf 126457663250566) (lf 1004421476105519154) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584161893) (lf 945870276460675084) (lf 7584161893) (lf 7584161893)) (node (lf 3359031) (lf 8560262135479863541828) (lf 3359031) (lf 3359031))) (node (node (lf 6510092321) (lf 123159530176596) (lf 6510092321) (lf 6510092321)) (node (lf 1080987069898670224) (lf 1004418179181199434) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140753663541456) (lf 7748542319452104507412) (lf 140753663541456) (lf 140753663541456)) (lf 3318163))) (node (node (node (lf 1140924423) (lf 131951059927056) (lf 1140924423) (lf 1140924423)) (node (lf 62126769446959) (lf 4228251660) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288983) (lf 666607517815701512) (lf 6510288983) (lf 6510288983)) (node (lf 68727732019293) (lf 101162317971504) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1204243) (lf 7084333443002902364200) (lf 1204243) (lf 1204243)) (node (lf 1581243) (lf 1098983322371915796) (lf 1581243) (lf 1581243)) (node (lf 1013431976446263456) (lf 81370034634764) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 7748515317645549535288) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 116561118134336) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173398212746) (lf 945860937456959544) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8255266891) (lf 127550597431308) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 1098987168514932806) (lf 3178821) (lf 3178821))) (node (node (lf 10847144912192706764806) (lf 9298113889528636407886) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1089990970954121427) (lf 945870277333106768) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846315731) (lf 972858889547218964) (lf 16846315731) (lf 16846315731)) (lf 3309929))) (node (node (node (lf 5033385995) (lf 8043735258429244735504) (lf 5033385995) (lf 5033385995)) (node (lf 133053390700723) (lf 122609103093772) (lf 133053390700723) (lf 133053390700723)) (node (lf 67626206978123) (lf 972852292208689160) (lf 67626206978123) (lf 67626206978123)) (node (lf 974943) (lf 1098987168514752560) (lf 974943) (lf 974943))) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 105015306240048) (lf 1564855) (lf 1564855)) (node (lf 133056612319460) (lf 115454224236556) (lf 133056612319460) (lf 133056612319460)) (node (lf 3522841) (lf 909828287046959160) (lf 3522841) (lf 3522841))) (node (node (lf 270351) (lf 138552693194836) (lf 270351) (lf 270351)) (node (lf 131405666967755) (lf 1004413780731969604) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211047) (lf 945837291111579668) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 8560235120479169036368) (lf 3293515) (lf 3293515))) (node (node (lf 3825541159) (lf 8855446081551400173658) (lf 3825541159) (lf 3825541159)) (node (lf 51133264076869) (lf 122609640112210) (lf 51133264076869) (lf 51133264076869)) (node (lf 134706416615636) (lf 91266713255974) (lf 134706416615636) (lf 134706416615636)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 12818571312) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327403610133) (lf 1098993765584724050) (lf 64327403610133) (lf 64327403610133)) (node (lf 974903) (lf 7674674288259443916838) (lf 974903) (lf 974903))) (node (node (lf 1663115) (lf 9298140877041540218896) (lf 1663115) (lf 1663115)) (node (lf 31339772796967) (lf 115455096930316) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 6789203534629336137736) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 945870276460675120) (lf 2105583) (lf 2105583))) (node (node (lf 10182981046450943836164) (lf 117659019165736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705503264) (lf 107758515421232) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 860261) (lf 134148203610124) (lf 860261) (lf 860261)) (node (lf 3522845) (lf 8560226100085774745656) (lf 3522845) (lf 3522845))) (node (node (lf 778255) (lf 102266795671606) (lf 778255) (lf 778255)) (node (lf 131405532684431) (lf 1004421477313478724) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 1098959680723877908) (lf 16175194347) (lf 16175194347)) (node (lf 3539279) (lf 972891875969794128) (lf 3539279) (lf 3539279)))) (node (node (node (lf 106501) (lf 3539327) (lf 106501) (lf 106501)) (node (lf 127555698237606) (lf 882780300131205128) (lf 127555698237606) (lf 127555698237606)) (node (lf 972894631594852500) (lf 127558314950748) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852466233) (lf 8560226090190170095654) (lf 7852466233) (lf 7852466233))) (node (node (lf 13892722831) (lf 113260167282716) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 747678908379611156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 909801897694150664) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 7248511024) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 138550143057966) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 127556167467056) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 107759387836428) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 1098979471933669432) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627507527822) (lf 8855401031261475225664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271053890756624) (lf 1004421477447696454) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129722499121) (lf 882786896999645204) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490135) (lf 118754504310872) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597689991) (lf 7895990169053459496976) (lf 9597689991) (lf 9597689991)) (node (lf 11142112670088899641358) (lf 1044940126038065160) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119311441649815) (lf 828737101985054728) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 1044932977064558640) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398537) (lf 8855364982673246896156) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 972882532805312532) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1044909887589253128) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7748569357542543196210) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028833030750228) (lf 117659958689846) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1486246157188972619) (lf 122607492759602) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 131957033582820) (lf 1098992666072973324) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391803) (lf 1044942872938086468) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 138552827412566) (lf 15100813457) (lf 15100813457)) (node (lf 12470404365078758055954) (lf 111057050501194) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7852679251) (lf 7748569341049868779540) (lf 7852679251) (lf 7852679251)) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 8265006115321614434320) (lf 92918464454789) (lf 92918464454789)) (node (lf 62126769446929) (lf 97862910623756) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709622509781) (lf 7231871349203642138632) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020102025499227619436) (lf 945863679390810160) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5570453523) (lf 105564391079976) (lf 5570453523) (lf 5570453523)) (node (lf 2072769) (lf 882796792805621798) (lf 2072769) (lf 2072769)) (node (lf 942181) (lf 936839987327189004) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 9002893914660080746552) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 1753174) (lf 1286173) (lf 1286173)) (node (lf 1704138) (lf 122607895281720) (lf 1704138) (lf 1704138)) (node (lf 2056427) (lf 7674593213570546450452) (lf 2056427) (lf 2056427)) (node (lf 3342661) (lf 945866978596896842) (lf 3342661) (lf 3342661))) (node (node (lf 127005875314855) (lf 8265123242996786741326) (lf 127005875314855) (lf 127005875314855)) (node (lf 1744981) (lf 114355585384528) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 81371108966420) (lf 7852679253) (lf 7852679253)) (lf 3260781)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 3825541129) (lf 127558314950719) (lf 3825541129) (lf 3825541129)) (node (lf 64327135043605) (lf 122610042765400) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 828753598149492774) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094170578948) (lf 7084306414808068325404) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424633258023) (lf 118753631862796) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967331868826) (lf 7674674271766769500168) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056431) (lf 114356457701424) (lf 2056431) (lf 2056431))) (node (node (lf 954848892909928580) (lf 138549740404776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248559265) (lf 111063492804656) (lf 17248559265) (lf 17248559265)) (node (lf 7852564549) (lf 891813885987192844) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 945857082992246840) (lf 3473695) (lf 3473695))) (node (node (lf 1319055) (lf 123157516910646) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125265038) (lf 1044942872669577284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 7231952420594004721684) (lf 16040943823) (lf 16040943823)) (node (lf 3260753) (lf 1098992666073071696) (lf 3260753) (lf 3260753)))) (node (node (node (lf 565253) (lf 7822122127965194256400) (lf 565253) (lf 565253)) (node (lf 127555698237576) (lf 1004411577682149384) (lf 127555698237576) (lf 127555698237576)) (node (lf 1098997070629994644) (lf 134148203995228) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13872528069060857757752) (lf 945847187387596838) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 13892706439) (lf 123155772080156) (lf 13892706439) (lf 13892706439)) (node (lf 4362543159) (lf 860288693830090772) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441861148) (lf 936823495458422792) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056833) (lf 134148204101680) (lf 1056833) (lf 1056833))) (node (node (lf 963870385950048390) (lf 9298023799943902789678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1468229558850871302) (lf 134148203995184) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040911015) (lf 108858899480588) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 936856481880997956) (lf 3506479) (lf 3506479))) (node (node (lf 4362346525) (lf 117661569302606) (lf 4362346525) (lf 4362346525)) (node (lf 132506252353743) (lf 1044957722384859206) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991730552880) (lf 7453376399873705295892) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539291) (lf 1098997064119713880) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 74774039224328) (lf 11745419407) (lf 11745419407)) (node (lf 8191327264458147414166) (lf 74772964802568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 891813885987192880) (lf 16846250203) (lf 16846250203))) (node (node (lf 114909770817673) (lf 8265123215508996046876) (lf 114909770817673) (lf 114909770817673)) (node (lf 1532083) (lf 122605479362580) (lf 1532083) (lf 1532083)) (node (lf 106389051217826615441096736) (lf 828743699054886924) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293443) (lf 9002947954557074407474) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 113262180548666) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519692063694858) (lf 1099000916571226162) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131957033582760) (lf 118753430536204) (lf 131957033582760) (lf 131957033582760)) (node (lf 3375425) (lf 9002920943954426413126) (lf 3375425) (lf 3375425))) (node (node (lf 19596607528) (lf 131956428636256) (lf 19596607528) (lf 19596607528)) (node (lf 133605092925651) (lf 1044957722653294666) (lf 133605092925651) (lf 133605092925651)) (node (lf 111830139851395719213236274) (lf 936830093601931284) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3195235))) (node (node (node (lf 92368171745412) (lf 116557896908816) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466419) (lf 107758515421196) (lf 1466419) (lf 1466419)) (node (lf 14564376788) (lf 747672312182259720) (lf 14564376788) (lf 14564376788)) (node (lf 17249050869) (lf 107759387836464) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013707411) (lf 119858042454056) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1004421475300212774) (lf 1564735) (lf 1564735)) (node (lf 1594336947366314084) (lf 1098969576328445964) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3227925) (lf 7969885253729721565240) (lf 3227925) (lf 3227925))) (node (node (lf 51129505521677) (lf 2064508) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535523139655) (lf 1098979471933562936) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314408036) (lf 747678909252026388) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260743) (lf 972888577434910794) (lf 3260743) (lf 3260743))) (node (node (lf 819750800968704134) (lf 8265105231896812109908) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933972369429) (lf 114362027966544) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564565) (lf 828753594659766310) (lf 7852564565) (lf 7852564565)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 666607518017028104) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470319301) (lf 118760074477656) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913385) (lf 882796793678037030) (lf 7986913385) (lf 7986913385))) (node (node (lf 3154255887) (lf 8264898035527627112476) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 127556167467020) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 828737105475076104) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023647) (lf 1044950569250865200) (lf 2023647) (lf 2023647))) (node (node (lf 116558702747780) (lf 8855446054063609479208) (lf 116558702747780) (lf 116558702747780)) (node (lf 178126521409540) (lf 115455096930352) (lf 178126521409540) (lf 178126521409540)) (node (lf 15638241477) (lf 972878680487821324) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 8560262128882793775160) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 113262583201856) (lf 1269903) (lf 1269903)) (node (lf 53331750412305) (lf 1098986069003329604) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 7748461254658811691028) (lf 16040714415) (lf 16040714415)) (node (lf 3195219) (lf 972892974407680082) (lf 3195219) (lf 3195219)))) (node (node (node (lf 107762072748165) (lf 6420223621556246741008) (lf 107762072748165) (lf 107762072748165)) (node (lf 1532043) (lf 945860934235734024) (lf 1532043) (lf 1532043)) (node (lf 47834326425623) (lf 127558314983528) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528067960540692536) (lf 972868786225610790) (lf 13872528067960540692536) (lf 13872528067960540692536))) (node (node (lf 9346855575561) (lf 8265006121918684200988) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543145) (lf 891794096455729172) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 945830694713180168) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 8560118010396182773810) (lf 17249050865) (lf 17249050865))) (node (node (lf 3825475605) (lf 131953073193006) (lf 3825475605) (lf 3825475605)) (node (lf 118211393151111) (lf 1004411580500721714) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 111056849027084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 945863681135755332) (lf 3162419) (lf 3162419))) (node (node (lf 794657) (lf 138552290541646) (lf 794657) (lf 794657)) (node (lf 15101206673) (lf 1098987168514957382) (lf 15101206673) (lf 15101206673)) (node (lf 1153054011731804368) (lf 891794096254402580) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277149))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (node (lf 26941189333009) (lf 122605478772748) (lf 26941189333009) (lf 26941189333009)) (node (lf 1777753) (lf 6789068426640514777096) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 972878680487821360) (lf 2072701) (lf 2072701))) (node (node (lf 114359947894926) (lf 9298167905236374257692) (lf 114359947894926) (lf 114359947894926)) (node (lf 12550824091) (lf 105013293449236) (lf 12550824091) (lf 12550824091)) (node (lf 141302345441489) (lf 936830091722391564) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 9003056040948131495986) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 131953878499386) (lf 10537361547) (lf 10537361547)) (node (lf 15772377291) (lf 909828284765167672) (lf 15772377291) (lf 15772377291)) (node (lf 8255283307) (lf 127550328897548) (lf 8255283307) (lf 8255283307)) (node (lf 3506497) (lf 9002956972751445442630) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 8043735292514105196622) (lf 1368103) (lf 1368103)) (node (lf 133605361377491) (lf 1098989367538212938) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 8560235087493820203028) (lf 16443662515) (lf 16443662515)) (lf 3342691))) (node (node (node (lf 1006739467) (lf 131951059927056) (lf 1006739467) (lf 1006739467)) (node (lf 133603213631667) (lf 122608834625548) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 891787497708060680) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 108857825738800) (lf 1056863) (lf 1056863))) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 122606687453222) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 108856349163532) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 7748542339243313807416) (lf 3375385) (lf 3375385))) (node (node (lf 10537361557) (lf 119860995244116) (lf 10537361557) (lf 10537361557)) (node (lf 100949364644900102929465358) (lf 1004411581708681284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441600868452) (lf 891794094777827348) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195211) (lf 1098989367538319434) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981531652230) (lf 8265123247394833252438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327135158341) (lf 972892974609006674) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 972868784883105830) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3506545)))) (node (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 74773166424072) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311307415701) (lf 1098997064119607384) (lf 119311307415701) (lf 119311307415701)) (node (lf 8658002025) (lf 9002920926362240368678) (lf 8658002025) (lf 8658002025))) (node (node (lf 5301985295) (lf 100066027552796) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 7248535564) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 882780299929878536) (lf 68725718605853) (lf 68725718605853)) (node (lf 1827007) (lf 1044953867785797680) (lf 1827007) (lf 1827007))) (node (node (lf 3691175955) (lf 105564793733166) (lf 3691175955) (lf 3691175955)) (node (lf 15369674949) (lf 122610042732592) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 1098979471933243404) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 101162318266424) (lf 3326245) (lf 3326245))) (node (node (lf 1564823) (lf 123158187999296) (lf 1564823) (lf 1564823)) (node (lf 1513262256791076880) (lf 936857586962661446) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129856913489) (lf 828743702544842772) (lf 62129856913489) (lf 62129856913489)) (node (lf 3342675) (lf 115455969427538) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617368583) (lf 7822176171160722800656) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124042) (lf 1004421473286946824) (lf 128655344124042) (lf 128655344124042)) (node (lf 119311441748167) (lf 134148204101727) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 828760191729549360) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175837705) (lf 123155772080156) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288719529) (lf 1004413777510744084) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 8560262102494514708488) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 882803390747803698) (lf 17248952513) (lf 17248952513))) (node (node (lf 5973155861) (lf 102266795671606) (lf 5973155861) (lf 5973155861)) (node (lf 126458200121478) (lf 122607492628530) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584161833) (lf 972891874627551244) (lf 7584161833) (lf 7584161833)) (node (lf 3408183) (lf 972885278900027460) (lf 3408183) (lf 3408183))) (node (node (lf 10805813393) (lf 131955623329876) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 972888576092618815) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 7969903248337021779988) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3375457))) (node (node (node (lf 1140924421) (lf 138548129792016) (lf 1140924421) (lf 1140924421)) (node (lf 62125695688721) (lf 12818186252) (lf 62125695688721) (lf 62125695688721)) (node (lf 729175) (lf 666607518889443336) (lf 729175) (lf 729175)) (node (lf 70926889558109) (lf 1098979471933243440) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3422724115) (lf 95668786282536) (lf 3422724115) (lf 3422724115)) (node (lf 16980123835) (lf 1098959680724262932) (lf 16980123835) (lf 16980123835)) (node (lf 1153045214564909216) (lf 81371108376588) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260685) (lf 7969876246530466807864) (lf 3260685) (lf 3260685))) (node (node (lf 12550627467) (lf 123158187999296) (lf 12550627467) (lf 12550627467)) (node (lf 14027415749) (lf 1004418177973239864) (lf 14027415749) (lf 14027415749)) (node (lf 13355992209000642732106) (lf 134148204101644) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3195205) (lf 1098987168515063878) (lf 3195205) (lf 3195205))) (node (node (lf 100617059377319) (lf 8043744299713359953998) (lf 100617059377319) (lf 100617059377319)) (node (lf 981902380739747986) (lf 972891874627551295) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16846315699) (lf 8560262109091584475156) (lf 16846315699) (lf 16846315699)) (lf 3457387))) (node (node (node (lf 1171595) (lf 9298113855443775946768) (lf 1171595) (lf 1171595)) (node (lf 133053122240658) (lf 114362027737100) (lf 133053122240658) (lf 133053122240658)) (node (lf 104576584825608357357961242) (lf 74772965097480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909375) (lf 972888576092618800) (lf 909375) (lf 909375))) (node (node (lf 1220629) (lf 8265006128515753967656) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 122607492284464) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 118753161773068) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 9002920936257845018680) (lf 3326235) (lf 3326235))) (node (node (lf 778273) (lf 123159932829786) (lf 778273) (lf 778273)) (node (lf 114912858300559) (lf 936856481008582724) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 972858889278455828) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 945870278205522000) (lf 3342667) (lf 3342667))) (node (node (lf 2751782921) (lf 9298167939321234718810) (lf 2751782921) (lf 2751782921)) (node (lf 64327672078421) (lf 1044950569250971730) (lf 64327672078421) (lf 64327672078421)) (node (lf 138554908639444) (lf 1098969576328527910) (lf 138554908639444) (lf 138554908639444)) (lf 3277173))))) (node (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 107764958093380) (lf 3825606697) (lf 3825606697)) (node (lf 64327672045637) (lf 1099000918718709842) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 7969822193439333613606) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887580933094851559428) (lf 9298167898639304491024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772698647) (lf 122609640030220) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407790235) (lf 9002812823478508863496) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 972891874627551280) (lf 2105567) (lf 2105567))) (node (node (lf 117108525670547) (lf 119858042454056) (lf 117108525670547) (lf 117108525670547)) (node (lf 96718788228421268019740704) (lf 108864469516336) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852630117) (lf 882803388063301644) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 936849884811231288) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 105565330604086) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092566125297862) (lf 107764958068804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 7231925398996240449556) (lf 16175194343) (lf 16175194343)) (node (lf 3178833) (lf 9002983999846767853648) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 85771570872336) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 1004410478170505224) (lf 127554691580040) (lf 127554691580040)) (node (lf 1098997070630109332) (lf 12818677852) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8657903673) (lf 936839989206581286) (lf 8657903673) (lf 8657903673))) (node (node (lf 11745222795) (lf 116558702215196) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1004393986301149204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861204) (lf 909801898767892488) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067521) (lf 134148203970608) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159239) (lf 105564793733166) (lf 12282159239) (lf 12282159239)) (node (lf 47834057990151) (lf 12818677808) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 945864778902454284) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 7969885260326791331908) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9298167925027583557696) (lf 1318945) (lf 1318945)) (node (lf 15101206735) (lf 108858027245638) (lf 15101206735) (lf 15101206735)) (node (lf 62129454063665) (lf 8560172037099036901396) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539287) (lf 1098997064119582808) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134560903) (lf 8855220860888101011472) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002190) (lf 1044909887320743944) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 135804116164807) (lf 882780298318807048) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 97863783039024) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907429036952849072140) (lf 8043735265026314502172) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949019) (lf 972858889748545556) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555800657) (lf 9003056017858387312648) (lf 53332555800657) (lf 53332555800657)) (node (lf 3219847) (lf 936846585202606130) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028833030750216) (lf 131953610063926) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1486237360290619402) (lf 1098976173398417458) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1080992019110461608) (lf 115454895603724) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 1098986069003436100) (lf 3506491) (lf 3506491))) (node (node (lf 15101075617) (lf 123159932829786) (lf 15101075617) (lf 15101075617)) (node (lf 12470512451469814947858) (lf 122609103241290) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7852679219) (lf 7969930269934786052116) (lf 7852679219) (lf 7852679219)) (lf 3514795))) (node (node (node (lf 756683911430455428) (lf 8855301925681393827856) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11215908654132681310224) (lf 122607492284428) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123159866687700) (lf 7674593206973476683784) (lf 123159866687700) (lf 123159866687700)) (node (lf 14020102025499227619420) (lf 972885277557686320) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 82814444134824463330082835) (lf 1376296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980123805) (lf 1004410480183771174) (lf 16980123805) (lf 16980123805)) (node (lf 876647) (lf 945847186716147724) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 7453376419664914595896) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 1785946) (lf 15944730714125) (lf 15944730714125)) (node (lf 1654980) (lf 1044957721445335096) (lf 1654980) (lf 1654980)) (node (lf 1925323) (lf 7748380189865518874644) (lf 1925323) (lf 1925323)) (node (lf 3162439) (lf 9002956974950468698186) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 8855419053356566134862) (lf 100617059360903) (lf 100617059360903)) (node (lf 51133264076883) (lf 122609505894480) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329415253) (lf 1098959680724238356) (lf 68727329415253) (lf 68727329415253)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 105012487356424) (lf 7046897705) (lf 7046897705)) (node (lf 119311307530437) (lf 1044953867785855064) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 9002839861568947552294) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094371930116) (lf 92369446043676) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93696104730989123407855654) (lf 122610042732556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331803290) (lf 7969822176946659196936) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056415) (lf 1098992666072973360) (lf 2056415) (lf 2056415))) (node (node (lf 116558702747794) (lf 8265096200508301541416) (lf 116558702747794) (lf 116558702747794)) (node (lf 1153027620231119008) (lf 111057050353712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 958565) (lf 909828284765110284) (lf 958565) (lf 958565)) (node (lf 3490079) (lf 945857084065988664) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 123157785346106) (lf 1564833) (lf 1564833)) (node (lf 8781650092016033906830) (lf 1044957722250641476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 7305739396888977145876) (lf 16040943791) (lf 16040943791)) (node (lf 3293521) (lf 1044949470007853136) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000343173) (lf 8043483056850111528976) (lf 10000343173) (lf 10000343173)) (node (lf 1532079) (lf 909801897895477256) (lf 1532079) (lf 1532079)) (node (lf 1761367) (lf 134155384815708) (lf 1761367) (lf 1761367)) (node (lf 13872528069060857626680) (lf 945847188461338662) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 13892968591) (lf 131951865233436) (lf 13892968591) (lf 13892968591)) (node (lf 4362543159) (lf 882810540257738772) (lf 4362543159) (lf 4362543159)) (node (lf 12839492372788973043740) (lf 8560226073697495678984) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8657969249) (lf 7231952437086679138354) (lf 8657969249) (lf 8657969249))) (node (node (lf 1543675913) (lf 113261375242286) (lf 1543675913) (lf 1543675913)) (node (lf 1468229559387742214) (lf 134155384815664) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781959) (lf 1098987168514752524) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 7969939303522319876164) (lf 3522863) (lf 3522863))) (node (node (lf 6509830173) (lf 119860592590926) (lf 6509830173) (lf 6509830173)) (node (lf 123709085573265) (lf 108864469827654) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279994892218925104) (lf 7674737328758622568468) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178845) (lf 127550597431388) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 1098983321566609416) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 74774038544392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 909828284765110320) (lf 16846250171) (lf 16846250171))) (node (node (lf 87970662170760) (lf 8855419025868775440412) (lf 87970662170760) (lf 87970662170760)) (node (lf 12550824091) (lf 1044916484390510612) (lf 12550824091) (lf 12550824091)) (node (lf 106390194929471084095537184) (lf 882786895388639244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 9002956961756329164850) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 117660227125306) (lf 6107389979) (lf 6107389979)) (node (lf 14698537163) (lf 882806688410271800) (lf 14698537163) (lf 14698537163)) (node (lf 131957033566376) (lf 1044953867785797644) (lf 131957033566376) (lf 131957033566376)) (node (lf 3408193) (lf 9002947965552190685254) (lf 3408193) (lf 3408193))) (node (node (lf 160535408869380) (lf 138553498501216) (lf 160535408869380) (lf 160535408869380)) (node (lf 118211795902611) (lf 111063493083210) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 9002947938064399990804) (lf 16577896691) (lf 16577896691)) (lf 3228003))) (node (node (node (lf 92368641532038) (lf 117657408552976) (lf 92368641532038) (lf 92368641532038)) (node (lf 1378164162030911539) (lf 122608700391436) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 15034163414) (lf 801715503818473480) (lf 15034163414) (lf 15034163414)) (node (lf 140754468946164) (lf 1098986069003108400) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 91265841201190) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 97859890708492) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 891813887463702584) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 116562057658446) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535523106831) (lf 1099000916973879352) (lf 44535523106831) (lf 44535523106831)) (node (lf 1639371844329750628) (lf 9002758786880050085908) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293511) (lf 9002983996548232970314) (lf 3293511) (lf 3293511))) (node (node (lf 1035927981531660455) (lf 8265123246295321624660) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132995625029) (lf 114356457824336) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 882796790993518630) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3441009)))) (node (node (node (node (lf 80273610948740) (lf 3539325) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727649128457) (lf 1004384089891045384) (lf 57727649128457) (lf 57727649128457)) (node (lf 117112149942421) (lf 118754504335448) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913369) (lf 9002893904764476096550) (lf 7986913369) (lf 7986913369))) (node (node (lf 5301739535) (lf 9297915703657241051164) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 127550328922124) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 9002839845076273135624) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 115455969345584) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 9298167911833444024360) (lf 1237015) (lf 1237015)) (node (lf 178127595151364) (lf 122609640030256) (lf 178127595151364) (lf 178127595151364)) (node (lf 16443547845) (lf 101161244229644) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 972878681830260792) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 116561118134336) (lf 1564827) (lf 1564827)) (node (lf 62127843434513) (lf 1099000917779185732) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 7969822183543728963604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227987) (lf 972892975481421906) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (node (lf 1925307) (lf 1004418174752014344) (lf 1925307) (lf 1925307)) (node (lf 103367511432038939215151174) (lf 1099005865245966440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615731) (lf 9002983976757023670310) (lf 8389615731) (lf 8389615731))) (node (node (lf 26939175854093) (lf 113260167282716) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543145) (lf 1004411578487455764) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 945830695786921992) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 9002839868166017318962) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972959253) (lf 8855401021365870575662) (lf 5972959253) (lf 5972959253)) (node (lf 126458200178887) (lf 909832140035276850) (lf 126458200178887) (lf 126458200178887)) (node (lf 1908841) (lf 111057922768908) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 9002956971651933814852) (lf 3195187) (lf 3195187))) (node (node (lf 4362346513) (lf 117661971955796) (lf 4362346513) (lf 4362346513)) (node (lf 16174948497) (lf 1099000917913403462) (lf 16174948497) (lf 16174948497)) (node (lf 140753663541480) (lf 891794097328144404) (lf 140753663541480) (lf 140753663541480)) (lf 3293533))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 91265840758796) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401685) (lf 7748299118475156291592) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084845) (lf 101161244229680) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 936836693155233928) (lf 9298239962830412316700) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16845856947) (lf 81371108990996) (lf 16845856947) (lf 16845856947)) (node (lf 123709622460577) (lf 945837291111350284) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 1098976173398786098) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 138550948364346) (lf 14698127515) (lf 14698127515)) (node (lf 14698504331) (lf 936849882932043832) (lf 14698504331) (lf 14698504331)) (node (lf 7315742795) (lf 7248510988) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 972886377337913414) (lf 3522881) (lf 3522881))) (node (node (lf 10847144912193109426215) (lf 8265096221399022469198) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 133605092909203) (lf 1099000918181838922) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 945837292856688660) (lf 16577880275) (lf 16577880275)) (lf 3178857))) (node (node (node (lf 1812045835) (lf 138548129792016) (lf 1812045835) (lf 1812045835)) (node (lf 133602945163411) (lf 111063492804620) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978131) (lf 936823494652854280) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007711) (lf 1044943972181000240) (lf 1007711) (lf 1007711))) (node (node (lf 14161240211) (lf 8264961092519480180776) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 1098969576328912934) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 111055640854540) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 7969903268128231079992) (lf 3424537) (lf 3424537))) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (node (lf 100949364644900102929432590) (lf 909834889686761540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 909808493555744788) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 7969939310119389642832) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 8855419057754612645974) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 1004421478253002834) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 91265639514150) (lf 138554908754148) (lf 138554908754148)) (lf 3539313)))) (node (node (node (node (lf 73733) (lf 3441023) (lf 73733) (lf 73733)) (node (lf 128104447402121) (lf 860285394489851912) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704738771093) (lf 1099000919121363032) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658001977) (lf 7748569350945473429542) (lf 8658001977) (lf 8658001977))) (node (node (lf 9731956875) (lf 102265050841116) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 14966161420) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 882780301003620360) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 118754504278064) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659603) (lf 1425454) (lf 5838659603) (lf 5838659603)) (node (lf 14295801989) (lf 12818546736) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 945863679390810124) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 1098979471933538360) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 131954281152576) (lf 1826967) (lf 1826967)) (node (lf 1513271052884099088) (lf 936857580520210502) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084186217) (lf 9002839851673342902292) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359063) (lf 1098993765584699474) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764852231) (lf 8855193839290336739344) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 105012488011784) (lf 1433647) (lf 1433647)) (node (lf 135804250415315) (lf 134155384815724) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255135803) (lf 882803388063301680) (lf 8255135803) (lf 8255135803))) (node (node (lf 44531361882121) (lf 131951865233436) (lf 44531361882121) (lf 44531361882121)) (node (lf 12886417590) (lf 936830092729516052) (lf 12886417590) (lf 12886417590)) (node (lf 1827035) (lf 972852293551194120) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 9002893911361545863218) (lf 17248821441) (lf 17248821441))) (node (node (lf 5973155873) (lf 105565330604086) (lf 5973155873) (lf 5973155873)) (node (lf 1035945575865442438) (lf 1044940128856637490) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13282160193960349040680) (lf 114355383959564) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 9002983993249698086980) (lf 3424567) (lf 3424567))) (node (node (lf 12953329821) (lf 138552693194836) (lf 12953329821) (lf 12953329821)) (node (lf 50033618231379) (lf 972888583004946506) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663492304) (lf 909808494763917332) (lf 140753663492304) (lf 140753663492304)) (lf 3408225))) (node (node (node (lf 2751602697) (lf 7084369458605781860368) (lf 2751602697) (lf 2751602697)) (node (lf 35737416572945) (lf 6375735308) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288981) (lf 9002677715489687502856) (lf 6510288981) (lf 6510288981)) (node (lf 70926889492573) (lf 891820483057057840) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5570207763) (lf 8855220874082240544808) (lf 5570207763) (lf 5570207763)) (node (lf 1532061) (lf 1099000914557960212) (lf 1532061) (lf 1532061)) (node (lf 1153045214564843680) (lf 1098959680723648524) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293453) (lf 882806688208945208) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 131954281152576) (lf 14698111115) (lf 14698111115)) (node (lf 13960298692) (lf 972882535221231672) (lf 13960298692) (lf 13960298692)) (node (lf 16040943819) (lf 747678905225494548) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 7969930299621600002122) (lf 3227973) (lf 3227973))) (node (node (lf 96218610196615) (lf 8265105228598277226574) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089988771796639890) (lf 972891881539829840) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16309182643) (lf 972858890620960788) (lf 16309182643) (lf 16309182643)) (lf 3178861))) (node (node (node (lf 13624270987) (lf 8265105194513416765456) (lf 13624270987) (lf 13624270987)) (node (lf 133053390676114) (lf 114355585286156) (lf 133053390676114) (lf 133053390676114)) (node (lf 104576584825608357357895706) (lf 1044909887320358920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 111056849027120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946329107) (lf 8855301938875533361192) (lf 1946329107) (lf 1946329107)) (node (lf 1581121) (lf 105015708942384) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 6174408716) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 7748569360841078079544) (lf 3375389) (lf 3375389))) (node (node (lf 221207) (lf 131956025983066) (lf 221207) (lf 221207)) (node (lf 131405666967751) (lf 945863680263340100) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 81370034864148) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 9002956978249003581520) (lf 3359055) (lf 3359055))) (node (node (lf 7046766631) (lf 9298239996915272777818) (lf 7046766631) (lf 7046766631)) (node (lf 51133264076821) (lf 1044957723190165586) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 9002812839971183280166) (lf 2023543) (lf 2023543)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p30807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bda866c0ef02251c263848186a19700ac18c50c989ee17da3d2c7c70f491cfe404873ea18f162c2db50c58de21ffa861c0550a660cfa797c0ab014e005a6d1c4b50d66133a47ac8f507d610142008da091eb23d41fc83f51b4523d66e8840d1e5d0ac615882b5055a23d2158c987056223ea860c2fd01463fda85fc1ad029605ca85ec3f91e6142ee0d787c902e61c163ac870489a712d426950b980620c8a85bc5290a9542d62c3858509f542ce3e088079012201a858c5290a8d42be6d58f3f07da3cda856cde71e860fdc7cf50ab8d061a2c33750a98bbe03e41ef50a78ace13ea852c0ef07c1428e84d909ea143130425e846aa13f01240f9509d897e13041ed509b8a6214b434f509981de0f7a82ec6b520b91b4e3dd86d2a12f0a9c093806ca12b149c19d50938a5207ba124c095049142460de80d484a30bf4128458f8b26163c27d430f8d7e0c3a847c35b06f60da2846d08d18e202fc678508d81860314622493f85660ae449f508b804e0c6a661c5f90ba6109218dc50906351d8e3dd87628de31eec3784cb982de404c82787650de71d2c3794cb5996a102c1f98cb8996b32d41fc8cc28ca713d427b8652a11313c427986529f8b14cc7e2508788be133a842c6bf076a137a841c57f05ea097404a8246a103028c06a507f8d4e0c0a39ac4b50d5e0e6426844e18d7e138206cc80f0e69034e06c818d01a5210612b82611081138625e81c709c141f6287850b1e8d41ee0fe8deea0f303e41f1429185e60a4283bc6cf0eb9417e177905ea0eb008418b5073852a3f1213bc0171f9209dc15250718e9a1ca640d8728a0df07f46af506d8c86190427d506b9be607f463b50698abe165a833c2f7061d0e2e26180af0715419632483d10919418e25a81bb20be1344830c7550f8b1f1c3e2505f83760c1a327c2f90c9e41762c2869e89bb12f426e505b897e0be4328869ea0b3071c18750578bbe03e413e50558146414e0e180cea0a3173c2fd502789da409c2b9504f881a037408250398a0a0742816c52100860cba815c08109ea08f40ac8016a03f07f480ac1cf0fc70184368c7150d9f204436846c98b1616ea362c4fd0d8a3c5428a8edd005a074c38d86cf0ec61b1478a85151dba00b42898f1909fa4052362c6c5191e084400f902b1dee13f478b8557039e1c5c36487e3205a407c2b6502d9e2e40b481c8f18a09b191c34f504b8d6a19ba815c6c5191e40b478c84fd20563b7478b821106ba3c4c78086610b42073c2b890478fb21c5a815d0470ec61b3c38d902aa093191433746f58f3e206c37a504789fa0c5a822c6610ae5410e00d80bf0111410636487e30add40ee3b3875a9d67082c0e746c789de0cea362c6c7205a14dc28c86c51d6540a627690278fbe203c3e54eb38d8e021477b46cb8b4615ba363d02d1e321b1c8148edd0062005c75990270d953ace2e285c71e1603e475946cba076365c014902d1e3213f40e887190d961ff478b8f13207f198420585eea07b02cc034503ba05a3c6436390291dba00c400b80ed1d66171c27e8f17204e07340778f0b20760fc4789503b8e321b2c3fe85ef2073198478950378b4240d62ab856ea05300b48168f1909fa40d40178d972052404a81ac02d0d8e40b478c84fd002e40d4814c7630d9e1c6c8145035a0260c6c6cb83f501de3c2a363c0491c0e13f40ff8f170d8e0732819c3170ae640c63af87d990061f8a363c0491c0e07fc27e87150d8e1f640258eed0a3a407c29f502d89fa145c76e802d205a40be38d86cf0ec60c5a816c5171dba00b4815c4fd2053073c813c20b1ca9409636587fd0bdd405680a831aa047184409582a48ee71dcc407875aa043323c05e8e54a03b00940e946c59e2e155c28b8f1909fa13cc0398015203a365c8108f130cc23fc43ef86c50ee60d2c239847507c23c2a810cf170aae145c78c84fd082e3c4c785866108ea3fc47ec834aa03b407468a501f8b46395280ec0290a2e3c64039900d0e2e1b2478986db203705bc04650198022003403450178ee6203c3895015880e3c4a809c50d0056103418d50118bba194413f500f87f2037c082500d8a1e074a805c6110256113a804c1050e321bbe3f586eea00f1dcc40786d6a00b05bc0475003828e18cc800c6f90f8e202a7ffc41f00e13ff61d48ffb8b1216ea7fcc18d0316094434982a69fef162c12841158e76206c402410f8c8a1232038c115001e043a037c071001601ba7fac4bd09c13fce294821d053615d602881f28ae315d427185708b7f3f9408545b98b721a142df4ff18aae15ca7f7c4e70a7d3f9607580e903491c7e7f2871e871716541c54fed89860e2a3b7c7bb0edd3fae33f85ad1032206c3f64fe9901e1dca3b3c6c50ecd3f9e3b38fe5901e1f5a3ccc6cb0f313f8e36387d88e731b2c39c47698d8e1da27f0c3a708e13f7e2ab83489fbb1ddc40187968e431c8440887369fb715cc7ecc773101e1f7a7ebc8110e411dee367877a9fab1aa43174fd3883a0c8a7e8c80f0e3d3f3e077841302253f363e186e58fe61b927e5c1250252005a7e4c1270246005a7e3c09504b203227e2c05503e50c1617783049f8703b413e45fd80c6019400b45f98bfa13cc2fc4fc18b4e16947904fbf81da175413e4fbd852a0afa7ddc0ed002d3ee6026805103493ede00f8029004a31027dac1bb0605) (ReplayFast.packedGroup 6 0x446c0a98016a2e31654057838ca1cf04848b850cf82ee3f92827c2cb0e0f1d143a74701a0e2091a37fc1bb21cd153e3e690ce8a9b1534277854e83cf02ac0f382508dc71c1c0634131837212d406486e30dca1b343e1813109a505c61e5844e828712d422d811b209e134a05cc14b05e206ac05c8171016e02f437486f7028502e638086ff0dee1b3405c8142a31346240ad8278a31b00e40ed51758b2a45d28c4d057231209ea3a5c74b02e5404613f90110bbe12328c5c68b0c16184484c848ca31317742465187805e01a28c2c1230541460e1ba87810f85054e0a9810702f146060768278a2ff04ac228505d899e4174333517d87c610aa8bdc5f7085545e612881df03ce0b028bbcf2f04a145d60578250a2e7060406451718c0e0a428b7c02f00d245b6009810aa2d30d3c8b447858dfa1e128b5c1210c0e407a8b4c6810d0a459e2479165832a3fb28b0c2bd20ce1a0c34291608e971c0c3a3447f859611fc3a58746a2c70654247515b8d0a1a04057834f04a20e3c24481e103be456a8b0c1dd04a2066c153515f8796402a8aec53300aa0cf28adc3cb0679456604491578dc21d928aacfe30eb9454e02c81d50a6e08aa8a8c02f0a2645328a7c02f208a005a879c64521e545362108322a1c306ec870514b81da04428a4c4f109f217ea8a3c6bf038e137a8a2c7030ea9450e8888318a1f71adc87d51418d761b2289fc79f0f7a134a0aac15302aa17f289ec15302aa005a383c6e50e0d433e3f685aa8293134c8678148a2771b843f451398c121a7a2ecc5d90d3d44de7f18714a26b1a1412851338eaa44c63e284d28e171dec385512f804e0232896c04b00d144ae2b2823c8d4f1b0c38981d2860b1a9c182512983564424893c4a30d4a1342892c14b0c7a0b2a891c5170645448635d90faa23f1fac3a7511d89a6433c0a3511b821205e288ccfe30fc1445e35b9096a22b1444889c02d06260744888c71d0ec9443e03280d2a21b0c0c8438146a2173f2415351098c7a052c3de87430595441e1cc826521c1441635d9096902f0c1487480c68e0b1c1440b5103838a029406b5101829e18fc16550ff8146424287ec52903e143ee0e084dea1f30f2c24450f78afa0dd287ac14d093a18ec23f50f3869e123a878c50b21df4074876d0470ae519ce39482468b5f0584328848e8b5316bc33985a8a1d706b43588304a1d31b9c3aa50e78d660c12872c5f30cdd438e0b78d80a1c31acc18290dfa0c2134286ec5130a95436e3f885aca15f191424747f78eae1fda84bc1c5076a137a843c6f90ea942163e287f4a0ff1454293854aa0f70ed47fa50638f321d8282ec7eb0f7d3f3639a8fcd01910c3e17b830ea0b3003c1ef504f8d9a1ef2822c045008e069281fc0090e15407e0c387d0a00b16241c64ff98b1216d27e3c6a51f6b128c2674eb381f2177c13f427785f609da65cc2fb212d210600f901e904b23d48574823841241ea410c6ab210d207e0119004903b141c81f481b8a0e411240cc2ef20c52056321905c84930bd4124481384c62102408c4bd2109203e177907e901300ac65c48038d7a16ea3fec18f1ff11fe635d90588fe700a480647c78056413a3ddc5051d650c1e1778306848f0bd412347ab836e3f1a268c4b509a10a4e1798292848b0bd4122428f85e60a3a125c2f504951d661778fb486070bbc181430185de0c0223fc4b708fd0dd625d83748dfb1d6437e47578eb21d5a3a4c7590e911cbe3ac872e8df71d6437d41878f8e061a381c7c70e051e0e3e387828e971f1c3d546e78f8e1b9a37cc7c70df105463a581508e3b1d2c38e46e18e961b8236ac74b0da900263dd80088f6f1eec3db478f8f761e3a36fc7bb0dbd1e6e3dd879a8abb1fcc2ae47f18fe61fc23c0c7f30f011cae3f9872a8f4320243d045cd902a1732073c81501cd1fae40a88128f5320543d44745902a1d123e6c81b0f991b3640d86cc8f3f206c3cf477f90361dfa3a1c81b0e851cee40d873a8fbb1fac3fe47b58fd61ed23d9c8030f651e2e401878a8eef200c3bb473390061cca36dc8030db51e2640887888e632044398470f901e1c3a361c80f0d851e4e40787928cff208433f47d5904a19fa3e9c81d0cfd1f46411867e8f9f207c33f47cd903219fa2e6c7f90b9915763ee855c89db1f4427647cb8f9e13b2388c7cd09d91c3e3e584ec8e1b1f54276470b8fa613b20c3c70f030d1c1e38681868dfb1c440c346e98e16061a366c707030d054637e815081cf1ba407340098d9a0022361c6c30011436628381d285930bc416442cb85e20b2a23ec4b708f910de25c8436887312e421c443b897210ea1bbc4bb06ed133e25a84ce899712d426544cd896a13326d1c1bb1b45043e25f810e861f071c18750738a6641ca39ac1b90e69417e359905ea103070c84050798bbe41e280ec50b2039435e0e084dc8d8f012c3635065897e41927fbc2fd1fed435628a8fd2871f130c1c74489897e12221c4c4c307110e1e2618386871b130c1c642a385f60a8a153c2fb054d0aa617d82a888a71304229445189821142227c4c1089d0a8617d82a0854b0bec152444b8982112a226c4c10899124625f8490891b12fc246448b897e122a247c4bf091d136e25e84da89b312f426c44df897a137a805c4c12015408e17d9022a1a7144c2fb50d1828a433e3e086f79012)) (q (ReplayFast.packedGroup 6 0x155c90642ed95362b8c90a8baf016a1e8c0a08505164e082c0e7871b0e2a1b7c7f182ed17da0d745e78c2700f2022404680b3017a05bc5258a3915a90bb628e8a1a816b1e8c0a0850515c648541768a2300b208440e787130e361d9c369876320ea281c5b88a6b142614745bb832f00c206c408d86c3016a038407286fd0f4e46ba511c7a3028214140e987a30282141438d8763062e1c6c36f8ae314d6288c5bb8049011202340598b8702de461c5574a1b8b4e14fa507d1c514351e8e5718141004a141450791c503ee07343d18a5c941f007c0128a0e8f4700940a087170fb2293c54d4141828230c4534850b15c61e8c8e281f7039a1c5c3ec85730caa0bec17e804903ea146c389870f09ee13bc9188b3f0b8e17dc61b4a778e3a074a3d1c1410f4630c2522d1fd039d1e8e0a08a95148a007c2858a6924522f2403c87a30e261c6c38b8fe90dbe1f641a5808d0ae6127461047a38282142c00f87a3039d29a62ab92291791293e8fc8557245229da514cae3242a28a405e9229011201e45cc4a3f8a3a14fa51cc049230d28d627f851d0b4214fc88c856e94431b5c7f483489427288c01d8b708da309741328926833b09742b74141833a2b8c17d82fd0a5207d40059093043a087c51a85110a1e1b445578a13155a2b6c581814115891b4657182fb05fa424c51a86d10a16087c09c8a4a8da30bec17e9093043a07dc10f8a2114d21b448dd4a3585f62b8c17e9093043e067451c81f7146a074251cc029003e284a51aca35033a2b8c17d82fd0a5207d40059093043a087c38d8763147e28845098a4f00520c5c5118b03027a28e25a9c5d307bd2c0e289841b064529a617d82fd2126007c0fb821d242a2d4a51ac2fb15c60bf484981f7146a007c0e88a35147f1c6c36982fb15c60bf4849801f03ee087490a923f16a528d60ce8ae305f60bf429481f50016424c0fb821f142600a40e887130e361c643c986f10ec61f748098a230a2a29a419183e5081e28d451f85c501be403c2f7849d0791067617d8ae305fa424c0fb821f16d6143c0ce8b0314462f7e016902e96b7155c91d4b03803e06745b5850f15c60bec17e852903ea00dc84981f703a21c6c369876300c241d458180bd14d52d663308ff0833b2dac2878ae305f60bf429481f5006e002c84981f7043a4354534801f033a074438d86d300c22d640a08b19018a2f7a5accaff018a2d62534c2fb15c60bf4849821f147208743128a20833b007c34b82fb15c60bf4849821d16d614a40fa800b21aa06740c7821f242a114428a81a106ba0c8c06784171812050457f8a6916b602f44374c09981230545df92438cc2484260dc5bb0a892dae17d8ae305fa424c10f821d0a5207d4005924321aa004c5b59245149e050460d52458026002c9224b6b96d649162108110a487490c57182fb05fa14a40fa80130016424c0fb821f14462c0c00f81cb0e361b7c511810b02ca29ac05e8b770115490e28882fb15c60bf4849802d03ee40ba920c71d03a148fe17d82f7127d2dde03c922916ed48f6010831920ee018291ac02d03ee14448174b5396a62bfc534803b246948ee2cc856e964b1cfc37447a384122c923c0c7810f4548e608d919d246f40040a251d9a3b2256291ac0bd00c148ce27c85f6a4630be417d82fd245f09ec13c84f7002607d2916cfe30a7d48ae27a81f4a4530be417e92278ace021411e52258b4614fa911c01f207148868e7881ca43f44dc29f5131a2621d0290ec1f509ee0a0290dc46313e948663cc876c96b72d4c2188b5a90ff1174231887ea42f1e6c38d521585f60bf4909c53300aa07d2908c50b03a6483e8238ff0a41b01e48c8808ca41701e490143298a3a0ca2904c43d240f012c19e520580f20232901c71b0dbe0232900c5d30be947fe01990d48adb1f642b651fda3e202228fdc95f04b2248a8fcc4ff0d9547de2ea827aa3eb44ec04651f3802a04428f8c6db0e2d47be019914ca3db1454191502fa05e07428f5c5d323d3144c2fd51e7805e474a8f2c2fb05ee0afa8f1c16f114d478628e803b065d477e21e9098a3bb149c19e51db8b9603941e351d9923e096c4b551d7805e475620c91d381de04428e8c517083642e28a6c51722992b8e17d82f7057e24fc57151cf8fba1c628e6c421239700cc19151c98a2e42e28e3c5152171471617d82fd009207b2802c3b1200946be22e91aea3870bc431e87cc8e771cec3a648178d6206dc1328816a38347048e189b1072e21ca8e1c399072621aa8e0c87513660e544e645dd89ee0cec1eb84528bb317742ec51bf8c7a19a28dec231002d46ee01481caa37317c42f9858e83c3094411981e109f546de3418450a3071a0c34985b68ca306e404b918309a505860b0865109194176352905ca36b027c0508016a3671adc26f50e9a1d20c1a164c14b0c7a0b228d8c60f055146be08d8603087146b638e870ca3573aa41048cc49223128c48851a98a220c628d3d1a70422082472c51a798e2082c64951a5893a126c4f948bf872622fa8cdc2b323353ece1598119052718141494f21a34a3c843128fb2a34b18843148f24a34711744e151a18256114a88ec1b52239467e0da8146a33b180c317519b8232464a8ccc0f701e606928cbc03100d94656006801100d9464e35581b508c644728c8c49d0695463e35e8ffca237) (ReplayFast.packedGroup 6 0x30c2365c28100ce30bc3d68bfb248e1b2a3d6c2810f5a28a41de92449453019c617841d0d951eb6617806721421b2e3108c0c85030a0403386cb0f5a0d9a506c3ef07ce42845c2487f88d22fda3e3c4bd13751eb628b91ca8d972f3c5668abd15862b6427f855702823fa43ef86ca85031bcc5668abd05022b623a4c47514950a0603c83e500ce13fc2ab874915861054559802706321d6c3b2875f1fd21b8414047498aae019c0a08fe90fbe155c27f86cb8d962aa2379c42106cd1bb62ea80ed04fd026e14a8fbe80cf019c5c785111532009c04d83e514511b6e2ea8b068b9318ac40387ce862b1d8418a40678136019c20a8bff083630442108ad10276292490e8bad08623094260819103322a640bc816f1171026e033809b171e145c90a806701362e3c28b90a1182204ec85c8a488137019c5e78bff01360fbc612409b897a130423489b7235226ea04cc4750cc2272a033c099171e1bcc608845d187602645c7809b153217243798c110d0e486c0338bcd0d1e12f4260835d184a2fac61a866f098e19844fc4067984a01e490e8bad0062130425f847517fe41e48aa8b4115a20374011816f027a04145b386eb0dda1b0c36d80370086021c57980b30436019a379ca99097a13040c88199097e11a4207841d184a2ffc568817902de436c5e686e988ea22ea2e4c099171e17245e686f30dd24282379c5c9179a02645c78c1106ba292454c81a3097a13040c88beb01a202fc43f46e99492309454c81a30322066420e8ad102f205bc1ae8beb01a202fc41545c99532292404c8b8f0322066425f8c250b924284207841d17fe2b440bc847502de22ea2e4cc11243604ec23a8ad122aa2ffa04dcc3b097a13041f2809b15a2101481f409b87ca30ec25e84c122aa2ffc1f5903e813330ec04c83e501350266016809888fb42cc3194099987602642e2850d06321d843ee85ef184a198461a4099813230ec28683190ec21f743ad80d90eca130425f8bff20f22d0423e8ad1248e3024608447d8b8e1bcc28687c701ba17bc0a685c904e6127423e87ad0e92449204ccc3b0a1a0c643b087dd0eca1bcc3ad80d9141a130425f920d17fe41e45a085c7184a486c9238ad10f8e03740d4816904e2026425185ee813312f426084b3097e130c4fa89e5024246bc04c87a10dd1491e2098bc8a437304425e84c1097e117490d520d9876143418c875b0f2617141e1924721424832923c3bd062249165d78422813710341fa809b15a148ee2ab8475068942761ee909d001e48c62798322a44b10545e7521d8982130c5ce5025a04a1d8290ad1cb15a1483625e84bf13de46a622c8c10a2ab105c5e45143881e42e288fc4f907c5446632a85f6919712f425f88cb13e2125c4f950db897e130c86ac0850ace0d6a45fc5d504fd10d62da88be86e310d4219837306e2407a04dcbc917fd026604c809b0d853f7e1328fde8ccb447c33250c5898212fc83c5093898212fc2618337067213d4008835aa09b00cc20e8110a08343142f7503f88d23042380cfdb09a1160e25e84c3098221bc4e183951359027604e85830e0140be06f85c5207d3f7e358857d036e0e5c3a9c753060d3f6e84285ac8ea7436c3a94c4785060b0261bc04900d930c607783e2984f2ebc610ca8f181312f42608bed88c6468a5e4c4c1097e2f225e7c5d321392f2607783dc975f12f4260846e94eb29d48618a58973b012c19c4b998a06082c8894b879196231e24a88c696ef0ecc89045c98b9218f41394821896a127c2f58821216618ba45fc8bf116d2dc620a90b896d71ad48264b438a060eec2cc8313167f455429f4b39842e489259bc04303b12cce27583c88ddf041437786dc9663402480e4b27859a0a5413c4b1f89fe293c589d137039d2c3605f808e81c701e4044407781c601dc3614b07859a09fa57dc0791fbd2b8e28e803b06592b5628f918c958b0a5413e4aaf878e10bc2364aad8c2246821a4c0790aae3f6c1a44a9b804a007c623472383b209a43998722952b07e40e74a7d805a46a2538c6ad0606287c3174a6b8a1e171c0e8827101b21c4a534c5d30bf5292e0728a4a94c7144401681d294bb14440168a289497172c1e44a3580e608f2514d14303a5288e356862f060e287e3ab880c941f11d41e446d38a4e4822176cfd103b10a063ec8a22816b2b8c91880b4828301e423a834a816b283c05a81410a0a0bb4140902f16610a0617680b515f6283c14081410a0a0d740e78b43166e1c5c2d1855720810bb605a802514c50a060a0850515c648541408059003e073c389871b0e2a1d9c36986df1fc60bb450f8b07145229c250fc51d007614fc030839706590bb600f8ae3242a2e7401d8061162602f453e428185da02d457182f905f60bf427a84f903ea004c0248281143d0bb617680b515c60be417d82fd1686292c11e8049002a4872176ca0f245202d4571921505da48c45994a13839a1e8e823856e85db02d40a08ae305da28d42ab9231166d0bb657180b524622ce205ac7a302821414571921505da283c0e780b50e2e2c1c3ec91f90aae48a45cc4a0f82822b8c0fb820b0422283a05ac1410a3a0bb43d18505039e1c4c38d87170e2a3fa436f87d91fc6293c91282ed016a1e8c0a0850514ba2c4c1ae8b0d14262c7a527c51d0b4214fa511c34b011a12747f84a139fe2))) (q (q (ReplayFast.packedGroup 6 0x940e7524980520742507c3f3141d432e28190ca96d70be45b5523d804e0c62527c4ff149d477e2848ff0a06f13fc81b51a5892e4692883c1b9220d132628884c8a343087c8d04bff8d7a419a093c12717fd2d763088b5c95ab081456a4b718a2e2dc254dc02d1535449e20991de860b06b41825005835e449a408c1c310211fe617b87f88eb31acc3ac4b33874e2cca579c0a52009286e50d8af2a44706240ca80d4a437140c83a5215840e469a906c50d063147367f28112a35300bc088514d805e45328bfc61122fd468628990b6a27f148c292869ea1431b0c38981ca9043117c41042918c0a0a4284ec9c710e20e544d7507182ae123282fcf571ea211d47a4503f8382136a804c03100d130ee349868d0bc242d261ac053067130c60c9818b02f1177600981250bb9309e2af835a984b08840374c218a560cea608c04f03492ffe0f182a697af2f5c5f5cbeb017e031467e4beb9896030c63d4bd79d0e2f3665580bd1a790c0612c830120e209225d6c1bd014206925d0c0dd14a92e3e28f81d8970f06640cb8b6f8bb209fa5b3c4c3014a06925b2c1b302892d768d0812b082211425a1c7b30f2d2286450810312b516362c684fa96670d3c585d16909be06240c6848f15a31a347f648198d662062559c097072e15f41bb4a99838e1afc26e4a8f8d0a1a343374a818756029453dc1c301a9289e3e4875720bd27b686d8bd68e1712f425f89c71176128c4e546e98d5606d489f91ae886b06440cc8537175e289c912870b151e2fdc05d80fd02f214dc05d8c0d02de12fc21a835d0dd22f0a21ac537086a2f8a385ca270a2e473429b86fb144e1c2c50d89ed009200c409e8a9916c927b609d8a428e171c2c513853715a20f9c21884bd098206440cc8b0b117205e407e842101762acc4f68475098e29ec1ae8a80961710c425e84c1097e270424b89c295a3289c9128a1b0a6e2a1c05d8ad1009200c409e8a9916b92b4609d8a369567130425f843113d70f9c4f54a0f81be283a513cbaf0a6e289c555c0bb184129be21891da944f289c3d38baf181229ba554c04900d129be281802b06321d9438e8a6f16392a9e86d8bc294eb201c3174a6f865a2a3a513cbaf170a29bc53a813b144d29d65378baf098212fc53a8b810ba60f8c0078a1b00922e1409e8b511533086c0364a758e162ebc5c2843109822592537c537017629ba52cc5d50bed2956014900903a120165c388c88f3f1e7c4024a2d88ea2ccc0a044358d321a1c25e84c3086a22f250dca1b175e2bb250dc537143602ec52c4a1b95e203f425e84c10322066425f8a1b1382270c24b81791171286e25e845b12d1285e218847513811e9e1f290a10f4d280e57188d78ede1c6a3d3c3e50f4e2f3c46b8c2f080a303246bc40b07fe307a3d3c7a70fa30ffc1f98bf68f4f2fec1f68c0c8e1714dc3858baf0f4e1f4409d8aa88f4f487429b88d701661e9c585832d0e361b7c05d881f1751235e90e88d7174212f426183bb0d321a1c29b85b691af14dc50b921d161600a446b8a0294330a547e14a1781761e9a501c50504162c4c2ac49ff81ba09c246bc51d0a3e30245d78aa89187473c0e84841883642823e8c4c1098628b48618a188f77084491147a78982130c53a41d7847e075a3d2cc0917091c2e05d8c268dfb01248cb46fb81762952365c29504f51566282820b14351326016831686e70dcc46b447b87e217ba21bc01502250f0601c88408177436c05d437393fe125c500434381da042a196c0250f750a062e2870e823f147c01c820503b1047636183c10e1d02ee03384c10322066425984c305021b2c5668abd140605e456f80790a021c2c5598027080e0c643ad87651fa23fa43708a9908aa2b44196834b0ab2156c08f8ab7218648745538a17007202ec10286c303b6047430a86230c3a1bec0a2411f95be2b3455984070a02009c18c875b1fd201e40c8819902f21154196834b0ab615641a384c1097e0dcc1a189c1080e140401383190eb60c9c08f86c286872b7c5668ab3080e12fc1de842b1371047e08f84070a02009c18c87610f6a280c26084b3097e2b0c83c8aab01c2180c21c87a70f421bf43e7816d099212a2196cad1080e140401383190eb61d9c50184c1096612fc23a847b158641e455585c70c2a1874387855906861f443d288c3086e10e4020832c918712f426084c313be125c4614ad18982130c28f851d154e430c55b4a9995be2a64033470b95be019c3858a998c422b22385c50115322b0c2e28ad1156e14743854ad18982130c19b851b0e171c2c2ab8ad89533130425f840f213928a600783228d971b2c1408a2915a245540338a99168614043108bf70b8a019c5b78aa90a3e2d9a5b7c51d16cf1c2c2ab8c18968712f425f8c1f180e11d44e384c1097e11644e04b419682188c3108b609683307c3148b6e95a3019c5eb862117862a6620e90a08f0b1e141ba40bb804e05b405d80868df71bec3ea4a29975e28a2385c70b028128a6140806714522e5c3108b8494530a0436580670a06009c51483190eb61d943b3871d1532188c3108b6115a207fc81c4ad180ce2aa45768bc3149228f4571836d17c62b4410b8b1c95a300ec28e8503097a130c5a180b324792aa626084c315da430c5d24a999812307a524c02f043630da514c40707f6307a3d6c4c1097e) (ReplayFast.packedGroup 6 0x2482230c46308c226ea9b4c851179b2fac5e64947a52a251c12e891ea6cf0574997c91f265e25aa9b2c25d13a14cbe12e8850a1cf0ae44ac415d82ba4414997815d0d26439c1db85b92612088410f82a6a6c7155c509531d97da3c02873d32f02ba1a14873926f04421c1298bc02519b1439e49f932f02ba166405981f7263a09ac39887150e0a018c2c48c2103ee16c4110854326124c5c8738d151e2e4bbe01292eea63b1c1435680650b62150c9b1931d13154d8e03280590b62150c98e8bed22194a8e155926f127d0576951896b0d0a057493791d882bb0aac99780590d0a476497e896908c61a944a0415982ba05629a9c56126a54d860e280a5075e03529afc2bf26bb3f24154535b8d620c0a9acc2a504360aa29abc08126794d5623886c4a6a74cb42cb852d04494d462d28faea69f1ab4181534d852a089a49cc25b127132be65785a70b4632c2657ccaf0b4a33129a5cf170b463c529a4c03b202b007c80a532580a24c92944d2890b4e16947d4534792da25a424a8966a68b05bc953534387564cb29a0c93f0d894cfe230845d136d4cf62b0823ca67705340a589509feb07147fa5339a2fe2fb299bc51325fd4cd628a92fea66714ac19b5271831649c2995c4ef26554cbe85980d30ac20eac997498b823604644c54277824e09da873c46f0d26439c85a533185be08f245ac1a911694cbe2cb932d265d24c64de825b12614cbe2968226a65b1a6c34686990d0a44fc97f932b89e2165a4a2c60312894c9634d868d0d321a149925329809e0cea993c3b501a54c9684d81f4a647148c296822aa643109421685d30bed4c7e21180ef02154c762c3858901a6497c34990b50bba439c8da818b01a94c6e0de922302f14c5e2319316a613062c9844145857211840a253198766451a98bc5870b121a4c22a846123464bd44dd83cd21694c5675982a4a46f48dc319531387a20582988c10311d1439e87384528ce30acc338530f8f061d52633c20918cd045608a808ea61b0f542f04c69841231a2381c4f709f2165a0a2c1030366129440787510eaa1bdc3818144a617046430292de82a7034c06a922302a605e401791b4a613066c06a50e7a1ce1142859c3b701a519c60da92d92166118c3558670a60f0f34227530582ae4192981c33b15594a768598630828b4a740a253018a46151a97fc5230a894bf615e926e8b1b16442c652f788ca4bda303c8070c0e178c8ce52fb8dae023297cc1dd044d4bde1e692f5889e112c094833aa5e7177c27d5161857a45843fec1dd0ff919c6898919b22a6023a303c60702421a3434987a10e7e19c2978c20b1e294bbe28581cea1cf0f342384e339f96114231ac20b0c6919c621c90e7077a09b42f0463583f238ca318c6350ce218c2333c5eb0ccd4b3e22892cf08951c161db85b8899b06d408c84cc82e71c140b952ed857249ca972c46f25ca11c2975c20b03f231aa974c0df14a94b9e2078452a5cb0f2c55652e38a864342554c225155208b2970c5f3151d4b7e91b862ea5bb18148e152db96ba146296cc4630d56134a868c3b30b71133686884cca5af04ac15452d584163e42457c8af020625e285dd0bb09a11be60ee82248d4b0464354919b233e169c37c880b011d133e352849f099d4b4e0c4848c8deb06f45b341478dea051a968c4a31b454b3e09283e0a1bf082c86f52cd82320a42965c48f0912056c1ef50df841232ba3acc6b321be1d62964c6ab226110ee301843aa26306d489852c78d5e134a265c6af09954b1611381dd25870afc11651319f66118c89852c1825207d295fc02d06314af630282b30c6540068008146a4fb49f411352bb8cae1f3295cc471079611ba95bc52106611f8e00f87bb00761f8a95ac12b054d0b9e17385f8a56700b40e852b180622aa2176c2ed0e254abe0098068a55b0a0c15f456d8ada1c5a59bc521166d0b3e07a82cea55706b440747a98f521d3a2f3c5e70e1d4aa60e283b501a94a9e012808b254b47c40e752a38d0a425a950d01706954a7e1e58160a53b05fc0b9529b881a297292ed28f00aa497294cc52100864a040ec415982b217f294bc6ad22194a56159884a928f0acc4a34fc19f823c1c2d18f04a5270ed4237510d83664432948c04708a54a3e02a81f08e771ab40d9873aa51b118c4c148218c0a2082945c053088a0cf2167c2cf04fd4a267c185a31f094a1e3028119203d4a167f981a4a5071aac0da846309a54a06393876f205949fe0dd9132a4fb077415f527b88ca0cda93cc45d20591cee7d9873b060549de1da8470a0f7071483d5273836649ca93ad0d109a549ce2319132a4e3066c0674da39b4641843ac51338d6644cc3ac526f8386419a936c6231f5911f623e84d2a4d7077415352698dbe038a047c6050c65022e0478001011541de0109076a4cf012c84a507780c241dc83a52658572257a931c24f0b2d49860c48195019d497e025833aa4bb1654610525b967e0c5a92cc37f1841495e1f285f8a4ab147c29f5253820a4946003808ca49f06f40674a138a16284a598c025166148e622e923883c3163c0f04149836a05220a1c1b5028545e60559178a11f157c84750338a1240ca180c1b7060149360128b1ea38b009c18b48218d462082586c01b16192ce627f8b388ca30e5432850a3a38a428a5c3c0f5170d1ba622c86e8a497)) (q (ReplayFast.packedGroup 6 0x14c19e4835906a237c41f825911fd4ea67508ea707f639ba6fcd3a9041e37e29f0c33726664f7e297869ea7bb44fc2a253dba792153246dc36506b613c41918368906b236c132825b1069236e46d825d10714f668ae82510b2a4cca9ebc3a722e13cbe00b8f2f00920942705c1f9040e382a9eac96b10a24f4e1cb8960a7a313bc19140c7a1d2031a070c1b701c13cce7a083f31e654f3e27b85faa79b144c2a284f723d14f2e7318e89081235e29e4c2230a5215129e3c4f70a894e1e9c38e691d4e10346bf53c5881239929e1c06b008a012c1c64817872e205a9d4d3a91cb14f0619e804f1fd94efe025806aa77b39a474983f71afd4eee34686810b6d4ee634686810b754ede2a0854320d94ed621a8066a767149c2a453b1843a15329d7c20925dd4eb62ab91f88e031abc0d78700a1c7438c68048d393f6280424e88d2a60f245c24e8894a38b14248e252638ac2498a414c1b110514b363049306a56b0acc96645dd8c121772948c61125694a3e299928e86e312ec1b8478589761e1292ec04b2521323664692c69bf307ec6fc452d8a5a49729d5c45308dd4ea60ff8deca74f14ac27d53a59cb6392c67884c92747444480e53a1913618943148eaaa73f003c009806ca73b148c28a8548a737012c610539994ba398a9cbc82511ea100c1f48dd8a3e33a740ff8df4926b47c49cb893504a6267a9cbc25704c2249a9cac52b0702497a9bcc04926f14e4e346869308a64e460c9848ca71f0c649c6c4a727171ecc3af538982de04140038086a70f4e1c6c284071ae54e1e20584091cdd4e1672a8e5918e237b410291308fc31e243f08570a617028c06742179caa3c5410b8c8ea5d74bac9855383857223ea2d5c5ab125d498e296926298db4e0c10681fb18d94e0e64a81fd1c194e068d5937f842232029bec52b06fe165a2d5c7f70b550fb61f683ff1f3d4dee20283fd07d6374a707c20d03fa383a975c20925d531861068c6094c7298c9bad1110991324e2878eac98d74dec649820f03f631aa649d37519254dee106821103fa382a7a2c5050a1614447a253798a5a07c29bac1ff18c54dc628785111cdd4d9e2e385eea6174d9c9858c7ea6cf08440fe8df8a6af083c63f530b842207fc63052f78fba4b9e2e285eea5c731ec0fe8df4a5bb2ab423752d994ba39aa8f8c8dd11f6096c48551c398f6084474e513392121164482513188c62422834c38120d126a62ef89a8a25347c40e5508580524842830c50920f9369621e8468916b06cc45a4c8d8d5e3f6a61dc47125ce11ba4a7c2b3261522d60da88b481c31ab40708306929b1a4c29592f5266524ee6e983f51b4924be3588306925b2694733492188a22fb2459cd010c463412147c605051d22a606e8a6a8b571ac42d548a5a10a16a244dce551d3a188c750488188c62672429c1bb0d66134c407d0610dfd1dfe1a783888e8711c41e7846e8cd303e4214417382e619a2386d10920091a6e22a93708ca3325c05e8d1c8c631a6c34c8561047a4d5c03e81a48c0f24ec132892c8aef17ac22f849f20b9023e9b3808f16ee15dc04785e985c625622bbc88104b224cc440825926ce1624497888108c644ca047c08f05ca050c4404377872a26520a1c14312b10bd61d9836881c3287c318408fa6ce038498c808e82bb406411340e181c2057441588b304b2226a070c0e112b1054668880bd19190386070814384b2247a070c08f26ce05740708143109e218c2c285870b12051442984bb0352203c3a684fb02a21a8c2c485870aee1a4c42a884d25ee470c301885682a306a44078751028a1a8c2c3858509f6201c3d085890d26215497b885708ba181c61d82751095050e04792e326cd03860ae885c811f25a449093670b1222044b6808f072a2582047d3670b12050c0da92d90f7a1dfc23186ab096a15dc44c88a505ea02543288377064a038444e82b3011d038634285770d260af483382db0316227c15291c31d66180c55688a8811f06d496c87c1100e1cfc3de84630d5612d444e92dd0c0a046489892cd011e0b143e6862f0d9a147c2e380e10c7618e42f4807b02a21c320a1c1b525b21ef43bf874308c61aac34293670d1a15dc349894d012e19441bb8341064a4dd415e906705b606240c59129054a0bd41368eb305922ab4248894f2676050a9bac6ab096a25043de85770c0a470c16d894a929b162488482db129946767598aac924305748ce937512414dde02181daa6eb05749b38589233a118c4ac8259226624be1ca892ea33b216443181b5109e1acc18187550f8a21dc7da8826a003046c800919c9f6b1a8c2318fb4a6e7062c26e495d84ba24ca490c92112b930ee22e91af233a0ef42f18c3aa6e338cc5f6536f845a0a6c113532b8e064cac2fd4829836606a4414493b925a096449d536d9e0a1884784536b9e023e1c3118f82a5bb227496e889ea2670ae48995129913244a448d5133837244ca95bc1bb09a521264248868a3f70acc4a0447d8d56180c22c847c935303e41f048638572213a368c6d110c524b64d4825d125926962888bde926f010c95b485f85720acc42f4929874e451a444c39912d522060ae88509093212412d888890c721849b58874908b220443188449103220412e8259134922064948265126d218e431825b11011b4636891faa6d7096c421492184b2) (q (ReplayFast.packedGroup 6 0x2a343af8b1b81862c6aa15ca91214a2902a11d1cb1429429625d84b5284526dea14810d096e12d460b942b153a30a44db841d081e2b5c600816f214a2db24dbca9d285650a460b87e1021a12ec25c84b52172293405f839d0f0e1d9c3c991e116da2ec4600843d136d1f6e3ed8b28a8571f841f2810d064630a4019840b15ad50a6310810c97471d9c3c9832916da2e8aa13c621181550961fe840b158d508e05f839ca8431e241cd5403804e48c43b9831697572a14a018a73142213dc5d543a386521dac3c58b05097612d42d380c307454efe3be871d24830cb45944bfd8d6e13625d5d209151915ae2ab86d51fb215aa4f3c6d513ce14fa523c5a1097612d41cd879113931c743dd4775897612d436a839b0f121dd23f0c7e1148e14545d583910b7216844e44bab8a2a0e4459485b90b4e272625d84b7096a26cc4e68b3313912c369208770948f1f840868515152e009461984bb096e12e425a831d06422ff40b28c230cc212b43d787b90ece1b8438e808d161a022c9778005148e02cc0fb832b277e2eaa5fec391152e30cc25d84b718460d9456e8bfd284222dc1a788baa84305bc8668acea83b0cb458247e194c604345c88b890cc22c1425d84b50b4a1f841cd541b91ae0ca23edc4bb096e12d42d3839b0f0e1e3c7f487db068a139c2ac5419897612d42d08add07362dfc3c3878d0ece1ed4194853f16e6102c1fe8ab1224e2e0a4f5c4bb096a27aaa0bc4b709722702a09c4b7097210f4a08834f1381504625d84b9135948c625d84b72461500e5428a5314e6449c54653f1896e26e296fc401183b101c605453f896e12d429f4c0587ea0c648318b6d896e12e42e283c28ebf12ec25a839d0ebe0c4a5a1c0c316092b7625b84b90b8a0fc456e8b4307852b7625b84b50cc20fc425349ff838a01a2274c4b709720fd42e284e9063514fe33084a689d3418c1e1410d89d22db40868c3913fe0854596410da7e22e5429f8a51006213a45b6810d15ba1454602813d183927fe0868add097612d461e85a109fe0e6c3c889e98e3a492229fc4e916da043409c8adc89d3043456e84e914a214fc3c886e1154202fc40f8c2c8dab12ec25b8557068914fe29f89e9187114fe0868add09d2294400e84bb096a14fc0fb821d165a2bdc0628039073a172e03086d50f2114fe2748a51097612d429f876b0f16172c1ce453fa7e22e5428a84b916c2152c57b8527205a2ed2274d3f1172a00c496f87870ece50442748c39044201b2274d2df0f0e1d9ca08878f0fb603649f88b950062043456e8329176a30f42d084ff09d214fc0fb806c89d313a428f8af704363f14839828313fe2d2a194c4bb09720ca296fc4bb096a0e7405989e9184a30e24d1c9a3154148c603c8346980b12dc25a832307ca103c5508c2d180a05bc4fb90a5968612a24fdc16f095127de25b84b901be0f124f3cfe90f5d04360868bd513ce1e1c25d84b5073a506455049eb8b420e6a4f4c4bb096a0e6c2d38b2c93cf12ec25b8fe9068e01e455049a3865a2cb219ac0ef002d0436a0984bb096a0cd41a7810d1361236e3b391e0918b12ec21bc4b51361043661e8c2d27e22e540198391086e47fc61c85a1086e11548a380fd0cf612ec0be81830cea043489089a305724b7a086d0cd021a03ac246810f0d021a342da88c513b212944f4443789b240fc26d8681219a4b4a19ad413185a4fc45ca8033096e12e41c889fb066a307426c903f09b61a0c866818b180a113c4f5433593f64fc45ca9413187a00cc25d84b7072247fc61c85a1066a279c5bb843711b50cd661e93f1172a47fc61c85a113f612dc25c8391066a505c4fb4335987a4fc45ca91ff187216845508033283a2944852833526c201a2852c4b70722500a4fdd413187a30b49f88b95096e12d41c889ef214a47fc61c85a10b7227ea852c033183a0f9c60292312149504e61e941b27e22e5420b941302c2107425b84b50722271c4e4941f8d761362a0ec4b7096a02fc4e389c9220a21c2a01d4031391504e9f88b95082e30141f28c3d097612d45509413283650641d0541b8b4a2cb2a0cc0c31659504e3c387932825505e35d8ff8a82b00ec1955413896e12e41e283c31496036c2e0827f1695504625d84b9006e012c1958bb4a7e32cb428884bb096a13249f8875d0f120e741318bdea81f1e2c38b53f1897612d49f845cb818a2cb2138c5cb04e150361f78a5ca817155c1a54a958a222a52a04c01b00c1501e2f585f91f55134635784d08eb306ec3ac54058762028c7fb91f180aa47c2a01c6bb0b12137c0c6838c9f733ee40fa540180be21428f8c533067518d631a91f0a7ff183422853fd89ea13c42a553fb876613829fcc5d904f54fde4b685eb12c54fd602f888e8e97052c3a59124a50b4a147fb40a78022029c0f98ff6a7e7176c2eb869e9fcf3f9c51f53f189921d7c1cd53efa12a149c99480551fed4fb629481f28ebf1e2c3af53eb8ba2173c34f4b61843a42da331c63b0932198a5afcb6116be0692874c1b721d13c2e7858f1907ea3b729f4c60308ba18ca9f3c1c50d7e419a803c0e3200e2bea9f2c1b700be097c874d0e901914f8e132892e8877046c22e843aa10f421c49747f18d5e4f8a315c6a907324f8c3e087c3100e1fc431586790b594f8e0dc839909a523fe1db836491bf06f40bc44498892) (ReplayFast.packedGroup 6 0x3442f18677097605f433a84b91342278c26c86bb057218b44f049b7891a1a0426c497182be27fa332c8c5021b1244086839122d118b63168665269d1f8628985448c5b03442f1867b02fa19d42d085a50c591ec60e284da8eff106c238410d8efe1e2c3d8877f021a12d41c8834f136e0f2c4dd47db869e459a3d8c77f13a50d6632684fb06b2123a3bfc3910efe1364232810d096e2ccc4dc477f9666505a086c391021a1dfc1f2846d09b11e262f1934f09b21d4422a8a748f0f17442e990708eff0f9406885f9021a03441c884b7096a12e44fa864507ca0d3c96585d3136d043608684908c5b0c1c1c2ca1f0c590d862fc80d0821b0e141a7810d032a43cc59981a1096603449f583e508c217d423885170a262e0c1b08c16870b1a4c086819b070a114c2288b332571043624883910f121244086877f087a0e044ea477f87221dfa3afc51709f5124625b89668747144c2fa41839fba48c2086c10d072213643c5410d87221e24086834f030504360688391021a174c2c6418381a2145c289818306c22de41d18b8c86c3124436a8361179512467f4875b0991060e068851317a21f6c619410d8d261e1c2278381092103461c8818312e21364068839103061d7c4b88a1d0d061ec4503810d097627ac4d540d18722060c3af8971143a1a0c3d88a0701a21f8408684bb0646002c01984db0316114484a8a0513551ec63d88170943b12ec25c89ad140f25c4599875e940b303c2028ace93ff056c00b49eb983a1004a164971897612d44b889b093cb0f5430492f492e31d7c0c187e1072225c44e983d50b1a2794199864d09f60d648b349e58b1a0e1c1c6835903364ffc27d49d3897212d44e149718ebe0d3c1c889b70ebd12460c9819b15a212423c4c34f1fd91e1e226844b03361a4c1c6475f896a1e2425c84b713821e1c0c183910ebe113c3d8c18b09b51e1e1c881830d061362181d14506051d7e3c581830fc20e443d8875f09b2136c3418685031612ec25b84b9138226bc1e684511fda0ccc3c3475f8f16060c08684b70722136435b875e8f63060c1c8818d09b51e1e1a884fa83071e1c25b84b5138e25c40c1839113a61e1c4f287b107ca36924f2c971030627561c889b693a70e1c1c4868d22c526de244848b0d1a45924b8c4bb096a1e1c4b847b18f0e12dc25a897d0f0e12ec25a89710722060c3d889b71fda0e1c0ca843d091526de0c187b10d1a43e43c384b513751ec625c84b513861e1e3c3941703060e4458594110f0f04343c383910fc203440c1846513a627543d889b71fda0e1c0c6833309be1aec2a249d5821a1f84068818308ca1e1c3d892ff0a4616642c5854b011e2c3c59485070ad6198459049d3a3661ec40c6899b13a61d747f649d3897612dc4d7464d8c92193427d478781a211542328391228e1e1a406c5891fd91e1e33d84bb02fa19d41c889ab132e0ae43198787101a01643ab8307018a440c4364183897212ec0c1834f135a060c25a84bb069e25c40c1834f097611944d5899b021a26de25d85eb1369266e35b904883071154a0b878b08ca26dc1c8914701a2043425b875f133643ec15c88bb020619ec0be81830cea48da4dbc46527e121e6052838c8f63308c203840b171a472c56747958a1a30123c8c71d25dd1e3697f85450a4e0e323c5c4b7096a271a3c4c4b7138d1e1e33d817d030619d480147758d260e04229475f937217ac4e5475d8b124bfa280c4bb096e12d44f2846513a90f76292860909f50e8e2d0877487372ce458240d187460e6c06885a1021a12ec25a850107ba0f942078bf916da50843ca43dd8736140406887e107b914060688a470fc2043428083e5081642e4a114501821a03442d086610a7e1ed43f2857087c700c4896439b81a20d845c4810d01a20d8456e8b7f07c60e8c2d084bb096a50641cd84f70f22482438e87bb14490f8e06883610b4212ec25a850107c62dca280c0d10b421f8425d84b50a0242e41cd87870ece0ca45238a2a8a030e8c06885a1021a12ec25a83e5081e2e8c3c3839a87c70ca41f1876a8747043406883a3284e2b743108bf487c71e2c1cd43a3821a18841d143dda172291c52043a3951a0e8c08680d106c22e0c2d087e1097612d41ee8a3b21720f94605853f0f621e2458d83a087bb043406890a50f1a1ed460594250a7d0e8e068836117061f841cec033082e0c8a1b0c9eb0f121d74264433f880e30a2068c9b707220d84a1489b7021a140425d84b501a20e74189875b0eba1d9c3c483290736169c58484bb096a043428083130eba1e241cd85a714be12ec25a850106261d743c4839b0b4e1d7c05f8a1d0a020c4c3ad879316da2c54502833e873b04344db942901a212ec25b84b9096a29b45c483a316e60e7451290a50f0e1e343c987b516da12a45bf816f087a2ac420993f1069e274a1ceca07067e2dfc5b6879d0e3a507219fc04b096e12cc25c84b5087a48245ce84f7069e0e0c4fa83e32332003c4ff40d1a07a2e241f88b7f08162ac40778a6d07ca12ec25c84b507222d0c1ce87870ece0ca45b9843d224e0f7427b834f241221e44ef81c501a2013c19f503d8a0212ec25a8407081a2a445658027062e1d6c3ae87670f120ca4a15839d174e00bc025903ca85326dc08694290c42307660e8b82a85b0ff45c45429936e043428094291706))))) (q (q (q (ReplayFast.packedGroup 6 0x9403c86a6a1d7142c2ab91ad03a541ce00f850b0f46073a827c52105d93f6e46d875a98d307e46344f9b8a424dda6fccde107ee3e62606cbe71bf12c6e22a939692270a740f948f788b644723cfcf9b07ee378a2edc589070d14ce45f8eb301ea043a296c5db07b50d8630182b9235e1e7c3174275875247c2086c275122630348f8810d075216ea086c10d04ea244c117806f280a0d8484886b50d7a0baa16bc707255509d6086804b11ee01bc8ae8fc5021a47c413a90731fb509d6086915d1f8a051c095902304ea113c1178eb284eb14b41b091f122ba3f14095810d05fa43ac5b380cd1fda070c811804b243a051c9b0806d006200bc9cf8533087a09d416b86c116dd0b5e17e82d70d821a7a13ad02308e22c6c13a904f214d43ae8f883ab244542ee8ba8c2104a1429634f848107c142062318968a0bb0eac8f8504f8be610aa7edca430756420258dc8bf0855244e086804b11ef45d46108251014601ba086c10d00dd095e12b884287c34fcc1f043b9a44e0d9a192c25d11b904360868a81021a012c036833b09ea0b6c58d410d821a3f6c1928935076216e2192c04b00da46547da84c5243a0cec61084f50a5e2c6c17c82e10d3e1c1436041478a5e1844903410d80963f6c9478059064a41748278147173a0cec16184ef09ee4a4447b893507721aec08648f7856223f489888f70d5a04648864147a6c223f489882b90366051c48982c3252e4a4408c88f6a0bb4a3c85d8909251e42ec82e804b273e3f6c90e8be704ae2a045ce8c21139a0bdc35e82db21494176947905d126642ee17b939f0096487435f830f26c20b6c5ce8c21214b0b045b78ba8a0bb2374827cfdb251e0b0c5f3503d87262402801c1af092e42ea7edc54d20fe499c1d883689f6b1594169823c9f47012c8cb4ee189d60f0a606c5892735257e23181190566467a12cc8e5106e096446c484f909e257c606885a909f3b84427826311c93b861308265106d382e6e380c319b1369634085e09987125c6d14c6189e248ca617c403222930ae2e983e0983b1c54273922c982b49b47d44c0f838a0352606c25f11e1301630882c0967f3b6c1f58ee4925724ac6ef84011bd524ae201840d1f59219e7f1925486270c4c28f8b3e908f156489b832c9027204c423825504a6219a423c84704be24aa5fdc5c704e52fd6281851f24b52f9e1058e0a978f162c047443b9d66408a0a3c45d0236051c21d4bbf814609423c0c0a50b120ec47f64439a07613221bac60308ba046c1cb857d012e0dd43c084389753184496b4ba386f247c25c5c4f709e615125adc02f186d2d0e0178049043e01b259ec37906752ca60ee8250964b046459292b4964746748114b1b801a08f258ccf8304423c023f1c2110fc52c567d185a31f492c3e66185f695172a2c58c8c15004a2c3c05a82f905fa07e4977871b0dbe489c9028bbe961f3054545850b05ee0be40b282eb161e19548774b0f85f20bf42ab9227177d2c2e203923c96131c4c80e4af1898244e2568c4f709e6152a566c70d07220352549c6bb076616ea53ac3e500e24e1a523c0a32551290e095861120460aa451dc1dd058528ae0ad83d3091528767f28110866b00bc19a4817812e205a505c2c3054d281e875814b209d22968f8917e8fdb1af493746738732229439a417b82f619cc3f64a0583f607f463849eb98c237b23f8c25d0afe1abc3f883991fb509c6072827093c314442828ee08a8f13d4278854693ab13d4278854493a745fc9479290936f42d42db499386f2499a47fc0bd01111e9e28587a325dd1d0697780250b0749a438d4549802a003408543278d7a1532164c431205906a626084c3134100fe01f8b8b140a297201fc9e1148600fc0fb803121b606a447f8b2300d607e40248af0835300fc4ea851503ee15242948b2303f22bc20b3c39106c900fe4f5803f0a1630aa020c36d086226b201fca9300f227845218a07171648745d48025039e1c6c38b86df0fb201043d38a1d007e30ba020c079243a2ea425e84c3159a02ec8ff9155181a2fec21880890166160c5f383bb16b630aa01fc9d3004a073c38c87dd0e361bc4389879300f2282c25e84b3098626dc00481050bde010c020803f0352059c3668709030e1ef43a287411f6a3ecc5358b3d059243145fd83c7059a0c9c4c94a1d8e3648745d48a1d136e002402193b515e2287e10f86fc943b2b348a880ba940f2a4c0128511039e1c6c3b18319140b12f41f28a05185e2f3c5fd83e908e23032502c401081a0fd46068acd248e2fea4ffd15920e927865498b2313c227ae86d8bc693c301e405e802501121b7c38d93af1855230e28788c325cd26de06f80dd136d2756033820b1645274e2e385c5136f2cf48628bfa8f131a6434385b68cf7037c1fc86658b8a0f222dec15b01f50bb617681ce8b271af42db4361a51e02bc8f8417d894606bc82e414585fa164c34f410da16a16f2068c4bb021a0e443329147132a03440a2836081a319941c880d10cf605f433a86b705721e220a2c1450cca043425d84b908ca26b24d0c527066d19de5fe851709b606244db862d8ba610542fa4145821a12ec25b89af07221994270810d09762ff433b89a1031226dc31683cb135626d40a2899493430e4426d86648cef0e4408684bb0cca40fc45b462d872219945fe84e1021a) (ReplayFast.packedGroup 6 0x2e949128bf704a22c740fc8905120e237421984770486172435589088f4b12f42608bed06222ebc1df83e515da2e1428892bf005a1d9438e81cf03f22c723c4d2ef202e050237dc0bb0f4a1bec25f8967244a0efc20d8029086a07fc25e84c10f122fb43e34789a43a424ca0b813b0f111f1e5d2941706ba306458f8be28f4b02ec21a8baf0f4a07fc1df83e522291bee05d83bf0a6e1bec210841f086a07fc3e347fb892a224a385c4bd097e37e43858497092a2302261c4bd0982130c1b68bc31776131c21889c2898712f425f84c3136226bc26394168f1328dc23a8a30817702ec26084c30ff61e244d08bb68f131fec3c486870d1e19bc05d83bf106220cc0d48ab7176610743308801174921fea058841800e1992419c4c1098626845ba48318ff602ec26084c3106219844d08bb29063143c1df83e5257e1d843ee83110ff602ec41792450982130c86289a1166920be28793668ff71e24417883110662ebc1df87ad0b821fec2908af515ce00b49ef47fb8a1e0efc1f28841257e2e4c2f787fb0e1e155c86d8b7a9083143c81248338f1220bc1df83e515f230fc5cb852120c24afc3ad8baf0f5a17044194831897a13042378789105e0efc1f287ad0b8220c4830866115f22e5c29092bf0eb620ce387855713d920be343868f0cde0efc25e84c1105e2b648aa841d180630642188833100120be1df86870d1e19bc25f882f083a103c56f866113962b0c23a90db157920be343868f0cde12f4260882f15be307c8aa8801180e10c4419c833092a270a419c4c1097e2702417c4bf0cc2200456491551396436ca0b48018982200422c89c4900312f44e747898f12142c2878c3e8f131e2440090c5169a037401483bf07ca074c38d86f1020a05bc551480181fa1f4a3c4c0fd077e12f42608801077a1e22400c029105e2bac57a90c515c2171c400881c905f03f41df84bd098220bc237842c905f20bc0fc8b2b0cc220cc40e84eb0b8e43c454390c514cd20ce014880194ee2002417c3bf0052074438c87170fba1f6441786611806103c418cc09183120be1df83e50bde13ac2e38573098212fc5a2907918051f4e1df84bd09821e2623784268177286c05d8830840307fc88940bb80ce14141df83e5098212fc1008a6103fe02ec0b78a5501ba037c3e98afc84031e240338505040220cc34786870cde20bc54f483380ce0efc1f280bb004a05bc196871b14aa1b7c928483180ce141425e84c3165e082c3c48aa3017605bc95380b301860eec5f9482f8cc2168c4e847d1906620bc24a88308f8f30244d28b84877f1f1c43f84bd09820efc1f983e70fa2119c28b91cb15911f4650683bf90fe2f3c1df87d1170210240388ac28fa321fc5e785170fa2472c56147d190fe2f3c42087d090ff1a1c347866f077e229c43f88ca914f12f425f8835114e124c24c88d4914f12fc25e883511a2127c466487f877e12f425f887f118e232243fc4bd097e128c24e89ee8f8f0efc25e84bf12ee25d424b88a688af19542fc43bf877e06440cc8178877f0ba45e487c712fa12644bd84bd09820efc43f84c1097a115c4fc497d92f612fc25e897c92f71f1c25f849f09260ba44c047c78f8e12fc4dc47c78f8e0ba44bd47c7892a1f1a1dfc4bd098212fc4fc89fd077e27ca3e9d079162d17362e687d2a82f2f0c23a8bf68f5b10b43d68422a8231ad42dd54058b1e45da58ccb1919554fc6947917ea7cb11744d653e3844a01ba9efc50d080e1984812831aa56f4adc092844ca743144c52c539b87961132549cbc715254e5e35d83b309b130460ab88de80a7014c6085389a29e05e29c3c1bd270b44f40bc537783aa426c29493b4a60702b400b52f7855e4d3a96bc495120d4b2e0258b649f9b0e640dc8fcc8b0702f400f8583275d47ae20c91eaa56f112c8bf860904f94ace59191f125214aae27d88150a894a5e23284dd031605c2943c03301de105c0885281a5023e6a93ac5d3082a0f7a936c52b27bd28d67e88b8f0d8608fc51a48f782361acc47b52698cc215c236ec81f0cc21b7437087dd0fd249562f7924789d6206a87cc2df0215065e0cb90f88d4b0acc35250fb8afe43ea502c1f91409279627b89e4952b00b454a4405879a1012594c58b16514036012900c961714345854abf81a22afa5bec0d116f928ce0688a3297d303445f44be581a22f9253fc0d114fd2fbe0688bee97b703445ed4bf181a22fc25cfc0d1173d2f860688be0a46f08ac9c2523385e64a1a916c02327111a9623186a4a3670aac9d042778c1609da202c4f726050fb620283ec8e770ab439d51ad814a3fb2874c09721d1467e25190e0a33b2ea42365169856e14f43a942b5856a4f928b3c1c102f13e8621084171f41421e21e915c9bf3273c58dc8bd093a271a47ac40907ee3c32412c8f5104a2c6c6fc4b65806201aa41ac49b094a12844fe4813902620d23a9c6b10ea5289e0d9908716c927ae3598a268c7328144f546378c7218dc38845778c7a06ec2bb5165955a119a8b1c2b922b306cc9f14a27944e4ada8a8c1b524e9451635c926ea27306f4985513781462ca288ec4c508dd44364d28e4a967f2cfc20083e91e21440e16d823ca1f71ac412d85aca1f3066434f50ef840e07ec6fa47378a224aca138c2850e6e09c27ebcfd11f351cde39b8fd71f351f9697b87e48d4f)) (q (ReplayFast.packedGroup 6 0x2cd426291c10722088493391c70a2a2ffc18681bf1682217c207846f16130f7492e485f8a2a13145518bed017635f21cbc391166a088493391c70a2a00c458483972382150442f8bff061a40640c48b41154613ec5f68d7d082e419474d8e91213a0d6c23a8e7c90bf471c9338b3504420e5c42f89958572267242fc0311caa35c472684171ca610c44e1844d025201a21cbc391166a088493391c70a2a00c427084db09b22af4034901903121a0c34086bb024e151427a8b51082e12341ad83971caa393472980411c9d0e5e42f82b9132a0e5c4cf4b519afa35c442f93e5072e4992584c391166a087c1109267238e145401891ff081e357c6b88b09228e01a480c8b510a8a1494093893e96a3451c6b885410d762d0427d8277127d2c268ff8d711aea0e440fb851523822c244ce8bff061a11bc0c58b4107ba114a584c2af1f363f446658b091b052cd659a806e969b39cc6fa852110fd2d162a6910508dd2d062c285ba967739540fc8e06966b465c8e38ad902a6499c0238ac5008a012453d92a911ce02ec2378bed058643bc6cb4b2fa0ca0d6a562d1c70a2a2b142a5840f0a4a114a595c8c3004a34f258ecff7273a094258dc7b100dd2c5e7bf84171b9d094e421886104a620ea57ed22702c24352377c0230dde022a57cc5d904f92bae2908aea95eb158c1ad4485890a065a1bbc37710c126d643b89b5072a273a576c64d091d1f9628386610fca49a216cc2d904792bae2ab85070b8a40a481a4ad995b201ba573ce9f19fa39f474d8ea115c300949214adf9c9e13b47294ad9876e1532375c0df02de008c34386eb02092b26142826e90ff3a7c7488e7d1d3613b4750468f80f21a3a3e5c66109da155c8788cfa89db141c2ab84750b8a1f2c27687770f3221fa1abc35709152ade4b58961072625a2056c0d5244603ec8da406b8a2a2b240188ab706ba0eac1c780ad00d52b262c49300958b4ffc54f4ac38412269247fc01b11fd2af626d84d9031646da091c12301f5203e4079282956f21e49e14aab921620ec484887920792a9e34186930a4a306a551c3dd1c65279619b89e521a92a7e28a854a950f286c104820b198d29de1668eb28ccf12943334a6786f2430a530c051009a069207cc0f90bbe2b1251ec02302de403a16ac2d5034928de2069114946300bc2df498d8566263249dc93b146237642038da094630fbc1f88daa927724ec6f34a2d9f9604246184a1d8102069250dceab0422320a506c24f267917461db83688b9f17d450685cf0ba216c42d9869e941b4f1c2fa40538a16073201fc03f00a5282601f926c93fb00fc9c449f9807e4aaa4f9c03f27f127b601f90a487c300fc1f049d1807e28720a2c03f0289271601f8b6e937300fc9ee4999807e4a124bec03f27e525ee01f93ea92eb00fc9f04907807e3ee246ec03f2399232e01f8bac919300fc89f48c7807e2daa2ecc03f0bb1229e01f90ce912700fc8cc4833807e453a418c03f2089205601f8814900300fc84d47d3807e428a327c03f0c9d16fe01f85be8f8f00fc7f2469f807e1a7a0d2c03f03491eb6155820d242a4d5a3d2c03f0a2616ec9ee4153837a054a333c6a30ccd0c0e0d68303217d172e7188e35203a00c438d87190e2e1f743ec85cb0646145c71b8e35248e20722e5c16f004a1bc41f2810501be38ac20a8e370dbe172c710922d018637d22e5c02506ba38d470c92431c610e7e1b6803b0b960e7a385c00700060222033c7b5094d00fe033803e8df70acc7cd469d8092087c87e46998b3242c234ad04720691a3e80e802523f9130638a8fe3147d12fe0a6900288b7116c4cc44bd85c60b0a23bc8e712b2097c42843bfa5de080e46b82c884031d9c164419f87d24452099c28304f502ee005916c80cf067c1df84bf084204cc9da806701760f941018b510a0a0802101c133097e4ed40cf83bf083e019c25e84c1040611da25fc4bd098211bc05d81331682019a0cfc19f0fa604cc05d84bf00ce0efc1f285050576188c5a0840f22262e5a0cfc4bf01761a540cf8133276a075415391fa897f12f4260846f017612fa23bcbed08ed1a1e7f487931459172600f820d1185130e58d8237894612544554133975e04ca0ccc431059248648ed41919fae1c4a099c0bb033e064434390670d2a04cc1538198834708dc17541998346067c25e84c1032206645f6893f16bd12fe0d1819f097a13040c8819917da2d7a23bc3bf08420efc1f29115170904ce099852908ee087c2a281f7097a13042cc8bed183228f48398557154d11de09990b6886b082483941338a2604ca219c02f021502ee5d7843301fa02ec5554133877e13cc21a40bb817608740998baf077e42dc56884358a2a1eb2219cbaf01760efc2198067098602ec1df831d16c110ce5d78477017607541df83e5097a130421a842717da10cc8628c1f147a2cec41791cf0f7511de5d780bb03aa0efc3478687097a12fc23b93b50cde4d1a23bc477098710b4259c51316c111de10d831f186d10ce32a8191033205e438541a9a23e0d6a099c1d50d3a1a3c3439377276a087486e40bb975e10cc60487a50df6019c0d480bb05560efc25e84c1097e2e145d28a3d0842489456490db0986505c09989c108fa271a219cc090f4a1bec03381a90176178c34c81a3097a130425984bf04422ebc5768b851412) (ReplayFast.packedGroup 6 0x148428592ef004a1c4c38c871705da3f443ee87d9048609040ed8287027e370c3309254827f1d9c55c8b03082a36f46dd843100ee0cc4073c13f0f09000e1f280e70a36337c6688cdb19ba2c0c20a850b19b2335c21880028a370f9428d850b170237946db8b03082a377c6eb84311681146e03c8025039e1c4c38d87171fa23fa436f87d907ba023428d8557206a502c2b9825d093a186228dc7931fd20f946f58de51b6e2c0c20a8ddf1bae10c423a8b4c81cf143c0e687130e361c6438b8fd11fd21e4c36f87dd0fb2146c012807924620f7404680b70182187c6f28db71ada2b4c0b580431f361a9c14382850e12039c23a85c525ce0f0c1a3865d0cb20dc230fc557206a206c12e86199b6a2cdc6b5451b99b62d6466e40ad824e2cd410f81f7238e0f9493380ad0836103c393851b0c3237646dd850f15be335a30cd267238e0f9459a81f7043e049c056841b081e1c9c28d87a48abb17140218521004a073417688c30c3e186438982430cb219fc2ae870e8fcb0db4271cadf09c628823d2c7a50fca379c6f28d6b1b7e169457547e587ca2e043f28deb1b820db423a81cd0e263fa43c98841068d1f962d287e51b860db481a8fd924751e966db87a51b59146e28a851b1b6236e46da8b751b6d1f2e3c986df010a1c2c1e4451b8f96146c29085451ad635bc6b38d6d0b321f923e5cb8116de374c66d80250f952dbe5b78dd91bae335c5c9c5a5170b4bbc5bdd04724d12dbe5c08b7b004a2dba5c0c50b0a1e37aa5bdccdf19ba2dd62d287e496df1f2c66f8cdd136b198446147cb839e1c6c36f87130f26030c044870b00e60f2438785c51bd616943d343c989d615441e4847306b51c9e8e380ad081e2cd410f81f724ce1f2c6d740ad966a087c0fb8727136a02b43e5cd65008614843e54b6b9682073c3898fe90f262d367708140968311d427184e502823f741e1400388ea2b9c38981cf0002000ca058fdd07892b9e7f487932816001c1e247cb9b9a142c1b28cd5004a0dde1768191847e2bf2056cb350442087c09380ad136a1c9c01887cb1bbe35a40fb887f23822f1c2dd8ae70d7a0ddc157819100a52b9e705887295bf030c01292a507b9010602084c7157a26c2510c0c300f228841ee49b58e4e02b40938b350062499c6d987cb843e08843e5887f861e136c26c818d0d0a1aec12886d08f97499c43f4727a4ce2dc43938db30c4a36e2393cb71024e2cd410f81f70e4e37846b4850f008614847058cd9262e073c17687130e3608fc7e886df1f360f741428dbd1b120b3491347a58b4a4d8a3a0c661241e0732393d1c716e20ef40568127166a1d0439380c30c4a337a393cb71044218946f384c710e62a4c391c30f136a1b42056cb3503ee471c93380b3015a33543918dc70e4e0ef45b887418c4a2c5a393d1c703ee02cc66a8723261211346e387b117d91c8e01283e50836103c6e78dc91b8a143c46192a7039e1274389871b0f261b7c3858664872f3f2c22640ada38e0e5c0188b030f62105459a92670a2a4c242268bed15164c241108723127e070c93780ad0d722962391c21f04420a9c341868b0d261e921cbc127166a07dc8e383970a1e0d940e687130e2e1f643c983e5010a43542fe847301b60f4c3328dd31bae169493443dd804a038a1cbcb35043e35bc9338db90a42010c059812703ee471c6f585a50e4608fc1b2808521aa489c2fe83d302c1049e59a821f0442499c8e38031024e0e5c0fb87cb0e822b7c20e83dd1bea37b43128dfc87bb105c20e81f70a2a1ec439383dd09ea15145a0868308962fb473986fb1ca90f763d88ae707ba3e6c73986251cf50f763d8828507ba390c076815302150f761ee8bec95cf395472b84c723460f761ee844a8e4f1c9c3b78b4d15ce395472682c91ca52d367508e7b05923a62573cfd10e26189428781d1004a33f256fc1f70e82357c6ba8d711b0a143c1598f9b1fa21c4c0e647419606108420a8d7d1abe35d46b88d7b08620acc9404397966a049c059821f03ee499c8e3835d076a0edc1cb84211996360c3a08d76872f0e5c6658d830d1e35da1cbc3e50a2a107420b8b4d0a8a2fb4292844a824f2cd411091c7072e1f2c56f83b3024d2b7e8e39267166a07dc11083970f960d7410f83bb0b322b9c20e842115bd2b9e6658d8316be35da56fcadf16d618945734adf87ca35c420b8ade96d73a0c6828ead16bf155c3d3487f80d22fb4023844c8f9739446bc841d16bd049e1cb8b35043e471c1f29267024e106c8ff840f1af2357c6ba8d7f1b0a0d742908d830f9635da093c03100d2011c8e3821f0442145409384dd031e21fc153868b137121fe26c835d061e21fa56fce4d1bda396c2908ade90ff0f9428a85450a3624fc6b88e5b0842105c56f4127806201a4110830f238e145434186b7024e151427b851b10fe39446bc8b5f9d0e1084570c6251d1d21fe1f2851506ba17dc570841710fe2d7c75686251cb52d7e49f8adf9cba2b7c72b4ae19afe332c6c18d7715c236125a8c557254126d601880692032004c99a8f2e90bf087c97f8069002645da1cbc397166a13148e083910442471c9338515006201a480c885f16a22d7c5a086830d6a1a6c4da8d7d1d3e108474d86611d412d7e2628aa317da395415c837696a3471c28a840f08de49743418b4107b9217e80c803100d2))) (q (q (ReplayFast.packedGroup 6 0x345a060c0ad0e2e1f6438d86df0de21c4c7e88ee71c063be47278b371a1e3bec916825d24d102b628792488083287c00191c70a2a01041ae80ad082a030408e8127a1aa429c0b09065244e15140ca8ff6823b43540188b03238e105493385250896150427b835d0a2a19dc08e8971021e17da08ec06323824c72060d1c7082a287c8cb8011008a2c7405bca9f09ea0d6c0b09226815b3c2478f8e5d1a3a3c94061807782de142c95340418006471c1f292670062010403b8b03082a02b47278ee71c06030477b8ef51a1e3bec01480430a4205bc21880df0a164bbc17692a70e2609743c987a709d60f1a056c029015a346c68a8d0d1a26345c285843108ea04fc0e740ad80f200a40568f0f1e3a037c0b7868725f502b603c80290a16155c97787130e363fa436f940b011a05bc7778e091e1a010c290811c80ef3bf478f80291a3a3c9403c92ef02de480a020d267238e00c403b8e4d1cba393c72b8b03082a39540208e5280ef034400191c707ca499c01880ad1dfa3b9c7018b551df22c0c20a8ef71dea10c403b80df05924a041b7876d0f320f145378479026e2c92056c003238e0f949338031015a2c0c20a80b71dd63bbc686802901be01e406180890d0e1b5a05bc36d09c6345468980411a2d02b677987e51a3901de1c880768007499c8e38031166a07dc110821f024e000c0568167016e076c20e84211e323c9468e81911e3d076e6b08d8f199a36746cf92ef160610543898d97040236520b3c35d02ce364428d8ccc82cf0f9420e8421082e3c647798f251a3a3c4477e8f1f08624bbc23a813f95ce1c4a05bcd9308423c22056c003024e2cd410f822103ee471c933853700b202dc0b3813f015a33340b58d9c815b143c1f2841d082e02b47878f171a363c7477885c508ea10c401283c3242e073a056c16b19c6343468980ad1a2d05ae2ab802525de1e9c389871b0e2e3f4436f87d901c6206c12e8eef166e382209fc3e501823b9c7018d910a1e010c290841d082e343c77d8ef71dea009497784310b8a0bb4389871b0e2e1e4c36f87d9027d059e0fb83e506ba34446c98ee91e0e4bbc20e84170e262c6477f8793086217141e1847321a90306781835d1df102de0018127166a087c11081f724ce471c06080b71b323bbc7048d171e3a107497782031e2503060608ccd17263672060c41d082e059c263816b0182344c0ed8f0e82d734345c98ef082cf34545c98f168183143c0608d1b1c1a009458682c88183131c2d281db24d2338c10087de816f366420b8f0c80ef131c4d887b110fd000e03b80b7000501061b68391008102de1a0816680033fa438e940b0002073a001c077238e000c210841d024e2cd410f81f707ca499c05b80c11eba3eb47d08fb1086211d41208d5c8183105c210855701823d547ad87891a5d030620b8421083a014c389816b004a03020b5c3e51ab2354c6a5843108ea2b9a060c50b0aae014c38b87d90ae61c6c36f87131fd23f4450980790d1e502c046825d093a2cdc71c40b780ee471c0018417083a049c59a821f044207dc1f292670a1e0304121802500f202dc0e8871b0dbe0224059816b0aae1e9c2cc8723077505ae03c80250a1e074438d86df011202340d5828702d60a043128f968503143c0e887130f263fa42e288c308ea1a8c32c83c3068e189460983708487143c0e687130f26090c1438d511a9211d41bb42438e2e1f64389850f0aae15cc3308ceb1a8e148414040c18182143c69687411a5503062878341004a01e40e887131fd2189482f940b1eb102de287802500f20744389871b1fd21b7c91883dd011a02dc06082430c4a3dda121c50f004a074438987931fa2171446186a30c4a38845ee8f81166e3e6c23a816b0cb2090c8b583c2848300945b54077a38e000c20b841d024e0f949338077077e09043128f571ea22dd47ac43bf80ee471c0018417083a2cd40fb83e5077e0d743128f851eee3e042aec66116550efe8e383e50c4a3da47b68f630cc2230c01283a58a1e34d469b8d310cc2014c8e792e6848301dc28791c70006105c20e8127166a087c0fb83e501a209041d286251ed23d8c5de8e190aba34ca1d2c50f039a1c4c7e8879321aa11cc0b09227047e2cdc71a8e2f06ef171421883c2850f18947d242418b4a014c50987130e2e15447e887d924d218947188f69166e021486a823f01cf058411e4077a38e000c20b8421083a049c59a821f03ee0f9493380e700ee3e9c71c8f9f1ab20efc7d840e79eaa3d341ae8d2f1e9e039c7ae4077a38e000c20b8421083a049c59a81f700ee3d9c7cc835d1a962c5c7d08191898e076a03bd1c70006108420e8127166a07dc1f280771ede0d746a98f871f5a039e06192ef0b4a1c4c38d87cb0f4d01de8e38003082e10840938b35043e07dc2188191074a142c1bb8e1d17a6010c2908d39004a4bbc1768713048609043b38fd100ee0cc47cd828701cd0dde1ae8d451c520094021852106ed0e967ba835d1f2506468e38003082e10840938b35043e07dc26381911c760b243b88d5d0e3a00940e541918862076c0c88e1d05921dc438e8052832333b40c8929883b7169406192ef281e0e9209fc3c7027e49a2056c52109d9000e0938b35043e07dc8e39267006202b41c8835d000504fe12e870a80070f940018dad1ac636fc6e08cd30086) (ReplayFast.packedGroup 6 0x4c2434e8041054d2f264d28edc9787033406581a48f131e2434f4a058ba603ea31cc639140a08241038c62977b29840f84bbb975a3952597cb2f09f52ede63492e288fb06d423e4bb388de11c42098aac85a30b444e24bafa1de2cea5d6c209191d06b60d68306974b25ec8f44b9788de184461d4801816a20022dac5b51ff2309a4e5d3f117512306340868d0b6908de6fc82371182244624b89ca911f243448484a3111d233e4b8848a8dd70fcc3754891922222422e6c5cd0349232e46588ce9727128424f88968f5b1eb48d34b7592f617d2562d09708dd04960928ac487b30f640874b6f8b164de2468c82318e5124e24988d096d7106c2fc4b59810625c41ad4b559f963f2459a4b4d800641fc03548a5914a2ea25a2cbed10fe47c45d44b4185f604ac16a9022966b1494309471f8e3e3e6a595d3ff03e92c9628184ff1cd92c762858c929637197c1524b1783363fcc1284b0d810a0d9a584cc0508dd2bc61ea8c2695d7197c154474192f61d0256fc611057d2b660df8bfe95a718445f64ac5879e1132319c6a90c652ae6289866b13712a9e289897b0bed2a7e2948906885325ec4be84289513093c11148cf813e446a1b9c373094612544674a83876a1ec2327c52727fd192e17c869f0c9e192a510c74301f5287e35a85b68b9b00442e643df92fa0f7a21dc43b20151ba63748858941f197c34f43a580220e92495c8fb24fe2422493c0331fa5247617e869f04a2197c29881f292270934154487f88aa4ce2186c5110619217e34f88010cbe07ca420c29d0d3d1f9682b92b68f97102449d47a592761034856464b8c9613ea1d2c00b07491e26578860d09f51e1615989488e930f9423883e110491d064be842a8e4f3c8460a47238c9a4c32384c89307bd1bee37d840908163b9237dcedf081a3c7a33bc4071b311996504833a8cbf183c30584fa8cbb25c424745638ac61a7a32dd2af1e5d196618f80168c5b24ac79e461f95e2429a30cc47108de10fc21545cd802a04b222dc45b1339172e811846e8b7b01f4058451b8672497c222902b034912be5b880fa820b41040824489814a4ca223cc74327550f4e0c6913487a314c448943bf83aa02d40d28fc9120d0e960098f2e86ef012c8f890ba86e3000c8ba821f00060434035436d8a3a0db21b7c3e523d10db6281925a861b102488942898572249a143c80103e90a0628b862c848721540818826840714142858d5a84033e2c2d18e88839741b433741a18c9a2bd20cec4f904f5063e7528e811a061bac74b413583221c6a099c971091903560c781a101a903fe0428364816f193424440418d061a4c2dd40098a8a200c49f400380820aac50f800301fa471c28a803100120d7486a8aa7010a442c09380ff0836103c0b080b7244e04cc8bb868d0bc2163a099c15b0b7a41940cd81e0824f0b348c440ff8012435450f800301fa471c28a803101fe105409381610a46489c1289177033616f207fc00906ba145455390d5238e01041558031010a287c8859229000603f421383d109060f4c24090a7002e2324418830d127d00260208a1f0006471c1f2926700620d9456c81f702662dc42078009027a080a004c00901fe05bc09a819180461bc436f925281ff3da43128f728013008c03c81cb0e361bc436f83dd24a602cc07f8191001105a636f81358e3646ea099d1c707ca00c409a841b026606741008d491a96059c6a34133a38e04d420d83e5006205a4100824302661c4c8dd413388ea037c7e887930cca1d245078ced1a5e34242e08f9b059a04ca121cd591aae34ac67585c500521484875416981be471c1f280310046072c389871b1fa21bc436f810502de05a403c83dd214202cc0c8c03700d105a67a586fb1c3504d68e380fd084e178c1f280310052072c38d86f10486037c09e8105026a172c0b78f5703223da209ac02903961c6c37880df026a041409e87130f263fa41008d4d1aa234a4544921108ea48ec0b4865f0cb60dc41e242438052072c38b87d90e263f440ce82011a92351c6938ce715062a14908850b0aae148459b8f9b0cbe196c2b7870f0afe0a1414485cc833b00a40e587170fb21c6c36f86f10e263f44929816f1eca38b47498f531f3a038c59b850b0aae0672120c1630349080e6a98d331a9a059c6a84201874a34e4581813d1a65076e90181ca832301e402190a082d7037437741678cc2421209bc25504be2472020c041044201bc0208221232e011456c80d503860b0a08ec80305850106933804103ee465c0238ac5023a2d14037411d808207dc56c91971636499c0238ac5143e2fb459d40b7a32e287c0228b1d00222b648e3840f016e0d92060caa708a501068e388e701820d7400180410a2a00c450f813721aa03f41f2847306aa4c146088157023a459c27d8541238104fe786816f1a2504de09f8137010a435400b897107a641940b0848d214e489c3468541177e217a09fc13f114504de86a85e301fa0f942398355023a04dc1e58b08827f395c0b78cf0826f04dc27d854507a22f1c21385bb0d7611ba09bc063002600442a0852323823cbc18786d0823b3c0c6888f07015a05bc330871b0f6e12ba060c041143e000c93391c707ca0304014811d1cae490c72d411d815a1c5c3ec871b0dbe00a408e8f1d1a3601e480d411d8a1e155c2b9816b0cc2)) (q (ReplayFast.packedGroup 6 0xc461b810d00d6318c3348d3688fb035403783b508f91e963d2893b08161f2a352c6b70bf111f6352847108fa03545fb854d0d4a211c1c8805908c20b0466c8d6a88fb03545fb854d0d4a01bc423810d072201648bf8bed08fa17e44b9914519b2318c475497385ca0b0a23ec6a5108e04348bf8bed17ee1534037898508fa451466c8a4511d22cec479447d908e03545fb854d0d4a04348bf839105562fb45228ddd1e763eac206897708fa25ca4c2c2c318c62e6478c8edd081a365a47bc95912d6098447347d392da252c38688a28d4b01bc06a83b5130a2f3c06a806f108e043423787d305ee23dc037914505b60b8c06a8bf7019a032c42380590d4923de811812b155a177c69847d3930a03542378bcf00de211c0868991075623dc1b38d6921aa4ae49c9864508562efc33687d291ef211c5fb893517ee1b0406a8847021a01bc5e7898508de264422a854d072223dc5f38c0891ef427c47b84ef09ee4ae48bd4991819a032c5a08b22930b035403783b517ee15345e78847130a2fb466c88e6930b211c086917f179e03545fb806f019a032c02c8d6d228a0b8c16d86a592da25a44518acd130a1a944c84d6d908e2fdc2a68bcf07ca318c8408b98979f03545e7806f25262f3c160806f108e0434232812b25ca0b0c06a939f232a032c120c2e3048134c61678bc2979f0b04423810d22fe03545fb854d00de34c41f28a45179d35ae477919b11c12e6678a8b991db9211e8ca88469a6725a44f589589a5b191457a836699db35cc1f78d7a908f211c06a806f24ee03545fb854d00de0ed452290811d39211e5fb854d19da00c461b88470582303452288e105663962423c0d519da4e7c7d18bf70a9a01bc4238a451d3a0ed443f4ced87ca2fdc2a692d9148b239c29e896a84830bdc18482db0481248e83882ea90b72efc5478a448dfb081c4d240d586d200c437e806f01aa488c6b546fd86d200c403780d52446216c037922301aa0da401889231a6634b41b48fa300d633b437e485b838a216a699cd3300de488c06a8369006235ae4918c629a670da40188fa300d633b46998c371819359617b8433037e35926b4c2e1244d33b603782c3273e33b401883689acf0b6c91345638e0625ea2afc55f0ac535960ba89fc91e320dc478839911dd1b7620586dc997332e401580271995358e27a910291ef427c3e9822f0ca523ae47588ef11ee2392589c505162535865fb854c9abf0b7c6094d5b845e0baa491c1c310b720c40364669a26221fc1608be6864b03b4334425784ae23c4192883684af095c12a82631245095e12b885a9ab30e241c39171031a066c3184d47831e360a667c02d199d34f60c6838e941f0bec5074487890e0d9a423c031236a3f244234d2d80de2fdc9cf810d26120da4018806d236a303c61d86931a5934de78a8f170b46242a699ce5b19e2394472c924d1c9934c61da8bec95570e445554d2fa32a4e7c79789349a5b0e9449a4ccf804a00a46674d2b9af2102c7474d2780964962676d1b514f533ae2b3836699cf1b0482d4ce38a0a4a9a66dd3a919b6399c2038e9a99b710041fe8e68913746cc44d8e590c42397266cc20725e133462c6838c998f163c1284cb999e6008c6b94c9394c6398a631c2bb2705079e0f391bc908f4aa45cb46fd9f461bf460691311e2a3bb428e8846987f30dc65c4c1f9ca633c47278e570dd635c260ac65f2215301e34982a897ef04740374bd3a5e226925e7ca5d1e750dce262837293cb13dc4f243618d5a0d821abc1af1f8d01ae035800282bf057c1ab4b6f87664502400c1d510012cee1f2940693ff00844ff499985fa26621b0c45d06c128166b88e4b25363972129cb3b179104de09b82528fdb1754502411da20a0472222c5b10b66065a1dbcfc905490ec61048cbc823b42cc1db87ed26120ec402082a5088a0aa45b7811c95e70b3411e47cb87e61f2c79b4a21840e31ea3f6c3b714421fb422283b12612034c02085b9054e2dbc34e9411148b08bc87f82ea944311141d882fb05320a5414b82c321821af40e182db182a28842d8869f170e2f0c5fb4a2187620a54860844505861af40e182db052e18c42db49cf84163c12423cf011e2a34544238e548e0b39cc74e87e318f5111622287048f030094522474388de11c45cb92da880b11bc20284708ba311bc3a18aac888b301c1d8870517a62f3a1ebc2e11d6610921d8d0b30ba21c142a1854107ae11bc1d8925f088a0edc98480c0888b11bc2388743079a17f411c84fa876311bc238821f2182150c2a0878115e60ec48539227010a1114221843d2772488c16685fd0bc2107c51043d78ba215041eb925f00060edc2e881f7139e1fb40209309124224fc5e443d780ca018c2a185410f022bcc1d890a7010a0cf402085fd07ae304260dd1151db9248622a8920911f0b8411e40f581ea06923acc88f12121d6447d45d18ba242ca60cc0e3227640d260ad3090c6216ea2e8c705169a1742609c09f04793026158892a8bbb09e42ee827a939f302416042d7939e22f44ce82d7182505660ac8c04982722f4892898e966b13e42b28b350d3d30467e5844e98131c14603c22121653016040823c8f4b42b43d290bd1275300e2628bec97ef414c5f9c09f1f69015e7e5843d00ad2f8e44983e097bb4edc34f4bd383ba43025e7c3b701a6) (q (ReplayFast.packedGroup 6 0x4bba19eca0906790b663478f6a832f35a41b340818102065c2b282d89ec70ce419b800b27a13d76288907c9dbf3b7c47a8d989eb713bc9e74d338d2e114a4e0d2630d3d120e8ec8d328353485c52540f793822422041c0f70106120c0d44f599e36366c0b78d189aab143c80a43b1a386082c1d84c659aaa3ebc3478f70833b0b340ce8af2938314f44e646dd8a0e1b72258c16f0961116622c88b9092e2702468c59b257521960d981b110c9208e468882303f231927aac51d21d50f3e00a83cf18211f968bf87e495f307748ba42f985f22be27a9d11518e53d460ba810a9e9f183c0a24b9387e63b6a4efc9a51b19273e25a84b90976277a48bc917040e273a48bce8b041e394244acb93112a245a7a0ccb31a8a02f47474c05900207d2402c6a3100917367868e9a80fb08f4602807d0b993c3665d80bd1a99335605e8cd49c5738ac7a08f0c9e7704448e98f3a966b09342de4a5581be0fcc52a43d9a072141490f42d18d020b420adc15b07b11d2634187488a37012c28d40578016015a55cc561166923363368ab889db0fc427645cf8a26173a402c45d20010b4634682d08e4f0aac3934493900a124c4664f4d8af215ec38741db804a076a084c109020e005a7a0c0c50186313279dc0e908a51a5e341869685474dac151936c9e6f1eb48588638854718943148f9085430a8c15085918d064dca181c49b06050e267f683890b220cf25b2c04916c93cbe7c686211f1134ae6958e8891533a846be88a91c853c46014802519a93c3663e80bf19fd3c2e7498d7f07f23a9a784cddb1f4e0fe47ca4ef591aa0afa0efc1df2379136e7478e8907e23a121e9c4d907a6136a778cf811f0e0fc47bb4eef844201b2775c22f0da1265e8ce82be926324c44cb4ee988264b72418c17702ea20c2773c00f255d0e36054838c9dc344547354e3ba22a398a17cc2f904f138e61d587cb24bd38de11382c2928b18144a24849880e4452303c607109138d69ec80ab015e0ce2719ca43057d38c6232917c9ab3489c6ac4e2f85ee0af44838226911338bc4b4485790a222244b446e98dd2215a5c9cb93112122b644e92c91159134e0d784d29c5f4b244a04e2d927a4b244a94e2b9d1234fc05e8cac8c5f1aac3174a879cde2a1c4d24e1d83664d3a70dd157243538660e2930a9c1b169c43a4e0ba77a0fcc9e2432f885e0cba704d27d058530360848c0c9c0744547334ded92d62564132885094070a5491745638ac617ea500ca030f7524e649c8a009bc30a7415f4ddd92da25644b492d11145376688a8e689ba7256c93f89769b8f26947374cf3a22a33ca6e2cc6115d60afa0cac195031a05e205ac1d50169237e93088de9b7f437c745821118ed36f69fb8ea09b773a8c1088c7c9b6f444491e4db59f7e415c21245978b2e1a7a054c0a9260536ce00d88c2921f2a6c28781d3239e20ba481c00d23e5165e40085968a5b191429648919122243a436c90300be21b23c4c6830f1123568058bec919b235424c88cc8f131a2c34987888d2f1a2c34986970f1135b66b6856e912b129444a4db1817a401a6d7c41f23d1287603e8a1c80a715c482380529b5b03b44e2487da042345243dc82d10f6127443e49ed861e439a41cc2bb107123be9db904a81ab10fc4f640b1802602c406a435791e6238c4778357111536562ab84349b1f326c05e8d209b13332c05f8d788df7088c61f46778df6363433b8d9e95e32bc485a4d75a2ea43526b6d031062d187e914861e9ad7159c04281a10f111fee25187fa84b317c42f984fa826f04dc12c4d65a22a392a482c45d120934de99f86c4967f2cfc78547a38a161e8c0e943db92fa0f6a698c515216d34be47788f311161c344714cbd86fa02c261fc63911cd30de1d4852e981b041c8de4bcfa2fe2f3a604c58b22ed2fde28a91ca96f7142c5bd81ce9777155c8394b99a78226822b6c56d039d2e5e08e854c8a5f47c4297438f8a4e0e3a1abd10906ad28865dd8a211776084c5cb4151a11a0544728452fa5220cdc61a852f054d085e10b820f173120e615c883897cf14548584bcf8aea1142497c1b3125d2e661068cbc972f083463d4883893a220a5a0c53122b9274e08e88508a63402c7e2844b089a14c42ba41ef93a607b494781ef02524ffa59dc2bb11cd2b3628a93b29517035413f43878b1a0e1a249c835093e124a491c1611245267e29e899e932329747a0498582de06424b9c43125011c1e383910085ab0a5c16a493b81ca009453548e1999e074a423c64d091920ce2d08ea485f70bec06a91848f9713bc8644703857619a615988e088fb09fc38189c481eb44546b940d581e203d2036c06d08fa46549cf8d6480db11f40178847021a0354036806b232e01bc8ca939f186e02ec066904d02ea20cc3448a8b20f619a2036cbf70a9a035403783b508fa00bc036939f022101b623e802f108e2fdc03687cb082611bc92e86931a5d1f2e23e802f00da011c1f28c630586211c0868bf7173234bc349892088fb0354037893b01aa11f403787cb006230dc423810d00d60e4402c830f24de30343418c3f1ad524ee1da847d232e011c0188c37108e043403582c10cd22e5c31a88e68f97035403783b508fa1f2c06a8847006230dc086806b07220b0c606845511d7318c49547cb88fa2fdc4238031186e043403582c3181a) (ReplayFast.packedGroup 6 0x48d40364627841240522acc41321310dd685b86fa83f700cc20e914a83b3007410888c280eb28fc571837523c1018603080251a11018603a8dff00c23b5428f81ff03b23b3472481f996261562030c0751bfe07e4643803903fa007c0fd80610d9e1c5476b92ef1a1107ee0fc8c8703b23b340628e4883f307e40ec807d005e07ec75f85150993000c3ae912d005e3b9c1c641fb80ea37fc26487650e3a2a5472441f980ea37fc0fc83e50c4e321c03e91c71d7e309475b81fb1349189e6c580751bfe07f40ec8ecd1a123b5c76980bf00ed05a60b483dc83f307e42858ed683f3392403a8dff03f2362c01481cf0e3634244c28ed28c37031480a41d983b2392212dc50b0d2a2a520ecc1d91dad092e0178fce83b301d46ff861b1d7e2a5438b87d90e361d8c36f87131fa207e488a802d04963b543138d091da636941fd84091d9e3b446c580850cfe15c47b2859909ce1cac25086d3011200140ec823f04b6359c0cb8939076a21a2369c0751bfe07e405e825d190e2cdc3698ec08e572a5438d86df005a14440fc808b225e097400282ec8cff2d24252808b017a321c017833510623f3a313c61b1d7e092c76a80751bfe2a5438b87d90a223b0c81a871b0dbe1c4c7f48fd103f23424801858315f60974643836b166e499c760461b80ea37fc0fc835d1a123b5c7618ed30aa74bbc285855700f238bc3898f651fd24642125c0751bfe07e41258ebf06ba3b5c6848ec30b462d7a125c0751bfe07e44d240759c92400476a80750b463b5a03aced71c92092c03a8ec30aae400476a820b0f4e342203ac0751c920d7476680c31a11092e72490011daa082c2828bdf1d7d01d68008ed51c923b5c8108c8703aa2d2c5a3806d04363adc68485a30416009419687a70e361c5c313861b0aa6155436f87330cfe02247d1872b00ea092a810d0011daa39243dd87151fc61c5c3ec8ed71672139c8fc50019c92342480b9001190d406e02a8634a007400c6845017843e01b2260c505042213043dd50078dbe410a801c3dd1d85400676b80bd0412007c28593af0e361b7c0448005202935b62848d6c80d74b2c0354fff843601b27fcc16f1c5d3fd67598ba89fcb3acc55685dc9fbb0ae44ad4fd798ce44327e9c58f267911ae161846a9f8f04747e34fcb88c24d527e3d0b71f7f01bc37d446b98c62fb423586c48adb142c2b64fb9999e0c627d7c3a721a93eb69c583189f4f34cc2364e45844a01b271ec52f155938be012920b2495319e0fb806d0f592fce35e90c696eb120c1614b678a261a7c9db8b7496ab45d49f743ad875a3fea511cc6720d5202672b8d7119e2392c71e88091cb9270635d90d6848b075412241058b8e037408241b38366117430182b91445245603680d28d731aac35489148a8f104c8e94287850e0bdc0179261038649c45b380cf20aa003408e910317e60b04185854713824bac473428785ee00bc93081c320aa002c08e82bd09060a1c3e587e11c5d0a1e82a82f7023a1ae43358287119a089a173cfff083e0b9a537ca6f20c629f23fbc25b21f61fdc37f49d58a1e14447724389a59a0e2211ac23505d501f603e8369023a000c28a80a50f1903ce08e8ab680fb04745c589d51c8a01b410f806300ca088406580cd0756499c7d68b59010a43549148bc3002e2d547e58fc901e61a6c2378fa702c201f27d6c3ab00060d9a7d3c11d17162efc663868524de4d02424ce4b1cae212472e4e45876a39127bfcac51fe939169b08cdb80060da244ad1151cdd224644a8890967b047441d46358a4e2cf2259c4b31c8a292431a892c89673bbc4968bb70966399c66d8a5c9c8b0ec44964da587de29f22f5c3cb252e137434592d2899f17ac94e84ce93e71a7c14c89f29abf0ccc2284c6f9c8a0844637498785e60bbc4c34c4387522d12609cc43042234024e0c29d138121067528e7f0d1e33fa383d1750b2a2102241c48301a5197e3418da48907120c383811d13aa2e2c1d583b5043a07dc6098d5f0a92197c708d103057d357e6af924e8cbf49c408e89d50166152403880bb15e642545a282a91dd2197c27e85151c21304e051905522722efc1178cc700e21a1434690e505d5232e9389261037a232c92744838906070c067809f24c241546b18e2e915310741b344838906034a3a4c69f053a0a1a383cfa7023a1c1c829905505b627546094707823a034c1d58fa7264e087415589d5057e0ebc38382e10e92115477a8eb316891d26993927101a60eac08e89d5075e1c1c1708283171649847db81f71efe35a4996823d215e00545838ba923620aa423785450d061a2c454851521ca1d244984f7fa64e49c40698391075604744ea83af0e0e2e2c0518bbf03c21a4c342868d266a0aa48728a7708e23dfa383c2eb059a2d146ee43afa49e44e46af41c58e0e4d6a06bc1c5014a0ebc06b4cc392d2228c4ac8cc312cd3e9e7d380d29067169c4194e11934a38441e08c9a8a5714ac8344fab9d1631dc3f18e7085b33ea416c8d4e9f4f120c15e81c3044e498482a80cf14c22fcc18582869173117445c4fa38b4609a2241c2271f7a0ed42414fa19f4a35343478f6889070afc97c82ab072204741d58b450905269e2d39350927324e44d3470988821c227cfc3671f2b412457a866e9eff20946e94f6787ce0ff47bf4c6783f2319a7b2c50b21da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217e17b885e93df0bdc35a8645119105c60b883cb272120d617b904b102a09621d1cad10745124e24991a5106a27c425189ee82b700548a485fb02b60d6a23ec41b224502c617b847d002a02c276bc40b1e15267e4cf88fa9dab13741dd415585ee028c92790ff00ca055415f8bc304623f22544c11d0b2a498c544807d04490bee05181dd05f608c45df85fd15112f765ee82ea9da7077c8bb4d6d8aae35b25d6cbad17913b4626b842c97bb0bdc35a8bdd0b6d3b3e8f78e010a8207dc2cc86550d6a0b847db8ecd04b215442b64ecd85ee14541918ba5001a162c99e4ec383ee01b49754ec1863a108a433c8670e293afe03e80d298330e4460c45db80660d0a25fc589097e176a352c6a509bd3ade0198368955f33e47448e8d0cc2143c2f1901d21e21c6427587dd1a5617ba1fcc5c507f2037c5574ea79d1614747384e938a1614147544e0da39613cc8934aff882e2fda17bc2f715fd38061108b4c9bff12243444affa47e479457f42fd82ca01c217bc2fd05ee050a6f5c11d1f7d37a621e8b52835b1ac40d64a1980fa01a22efc5df1431355e6fd8ea51d2e391c73c83e7033133066ab8cc09bcf2f1c2c94d759aea489a6e7cd03017e3a326e2c697182129a620a8a689aaf3a9405e8d569b8705bc6604db9817a03146a14b3d8b6616c4553483f967a20fa6d5cf41017e031468243ed86d20d9c1d490d4840b08141f6840b07e63e626cfd3f510550c4e281831287270e4c94144d38f8a134a6c2c147055135fe6388e4b1c9a39647ed921a9adf07dc6b78c53169a35fa6b7cd8503ee35bc6c090b720dd361628a8d7f9ade36026afcd5f1adf07dc108806d18a5357e6bf851700c2360c6af8d7706ba35e466585a11709357e6bf8d830aa6332a6a5c25b23a201846bf91431af6352c0128cca9a9742e41f288c30cc2360a277d14309de482231fc3eb25cd015e0088056829f18fc0a74b998a1240d21e7c00f079d2cd617f8142875b1aec1d648658c1a357a2f5c4650bd51a460da8864809b013459a42d18d220b4252cca591b892bc622a8ef4956f07dc79b40d581aa0f7a304c4f70c11274e2c48af0897f149c5cc4173934a342a0a6c4a30d5e053431d84bf0b4a05ca0a1c143023a47620a1c14310a10e564b48961156e0e544e9438f8a2a3924001835d071d337e9dd86b50cde17c44db425591ce247c12a885098bf1f4c4b44c578066105c8664c1d948a39625facbf500c20fcc6a54bf587e2102c66b4b8187e2315a5a8c87f057d2b6e9e4822c959304ac237494f82c2489c467475998c61d624a3c0a3198d1e462c691ac8d9f47c4722449b814607821a5d3e3045508161f68f0880d700e40108509243608143ad8bf520ee3f442cf81b1129e2b52030c0611b0a0824105879080c32b24030835d1b86379c6f58cdf09362e045a840619b9e0d2c0358c5f0a2a01842a6854503ee149c6dc803b1bd6337c05f94090d9e1c54977449b869601ac62f851500c207dc0fe90b11add0d2e66f8deb1bd2126c6f4834b1b9e168428292ef183a1e9a1a5c9471bd62b6c97787131fd237a4282834a95b72b6c12d8c5e96a301e49778b510aae38bc24e8f6495b7361466f8de915b637aa60cc0d31c192b6e2d184ff017a006c02c80611832370c1ae88db81a621d2030c8db18be361466f80bd003637ac2cc8209275e1c4c38d871701b21b7c3998269047e10d4385808909d61544039823d058a0b3413980608c4f00ec3134ac9934a36aa4a3c35d1b85236e46d806b1bd214146c2894719be36ac19687131fd22b246ff8dea959301ac2dc4947934a236e035849b1bd11306108803b003e073c80a84c103621c4c354923911b51e4662f806b1bd11bf67f787a68937082c6c2425b83ee01b2035c06d00d636ac1108d850dfa367a035c25b1b9e01f4001806b03ee087c11091751ade367c6f58b81039a1c5c3ec871301b2361428585a5206a15bc6e184eb0aa20d4c9138af3058a2b24030425b80fa096c6d5800300d60d7466f8deb06d607dc6e18afb0f221df212dc25b00fa35840fb821f044236146b78d9f152a1c4c7e8849b1b722cdc7cd823f0506251a24dcd611b0a087c6b78a950e361d8c36f87131fd21444016899324ce370c1b58cdf00f248f41a3808d0936379a12dc07d04b6087c037425b80fa16cc2d88d851bd639246d58e011b7235bc037859915b607dc11085410a86367c39b825b0e26370c7e88f9b050a01842ec90a69c930ea40014e019bd636142cc810d1326087c6e1825b1add37fe1ae8dc30697155c03c8e2f1eca0d2c24e8de687b3147c1ec4723857e088a304c6090e4536ce08484709b4b1a5c2374d8b9d2633fc7538db318f9342620f8071190f0ba42fc47098ba61c22469c37311a5220e2518882871f4bfc1c785449657484c595447fa45608f205ac07d016a2f0a0a7c14f08fd02d605a8e448d1310740384489990e107485c84ef08e206f401790970d061a2423689d109123cea643cee72099260e4c1811d10b1309699b85130ba642d25efcbdf0812100c74d4bdf9afa0fec6bf4b4b80f247d25a4ce3522e12786622820919e10f064f0911519120f0470040eb81d63d425a3c48304592c4e98f842c927307fc9264869804a47f4977478981da43e48c0475da622222a395c78908951b4e63385290c711a5610e8be68cff) (ReplayFast.packedGroup 6 0x2e544178bb50872205a417caa10eea2e540ff850b17e22694a0181fd04222f5457b901b1871205e25d84b92829204e10481ce8eeb2a840ff8bf106ba2f542c18b2c83ff29440ff807d18722cb42d1806d03ee02cc55080250a16073c38b873304d63e8c11f8b3483ff29440ff8c390eea2e544d281f71ac11dd65508bf106ba2d345ea8c2d03ee154a0ffcaa117e21dd45ca835d185a2f542a981f703fe2d9457b4775a6ea268a3a4c51d097612e40ff8043039e235c19846eb8cc20ff4417461b8076186a321d10d02e705cc32080bd134a3b8c76c86278a16189a320c9a519110a3e03e930b14c1045614786a30229176e8ac930f1565031e0db80c68b6b1aec2db4573978e16ea2b1c03f212914d629b8ec288a711844f543b78906088a190c5fd1c310c0e5448bbe860311c46be4205a7ee01820f5c11d00fa120c2a641e78d6a2e920aec56d02b9044e46686b50cd6232428a8a6905c2152c766825904660b940558af10286044a0aecd511f2e377c7d286eb1ed9044e7678e9e8157044c055815d17fa0ecc466415d822602ac20d93cd07662dbc6b483648283142c87681ce8157079c17081130156445c17286b714d208141d3835d23de0c0426e8189031606340a0897b0bf60c7c0ae82bf0586402c0f081e303d60bc619c8337002622fc8d841eb857e0b0c0f181f70caa19ac50789f30aa207ac17886d11d3d0bc63688d5683d73d940a1832083c707940f1906d0e910576534815d089a19ac554897b0bf60c0c1198cc704b207ac48e415d92f647bc53483e30a5e47c48fb893f045203ec60f9405102505061808113040a0d741d380ab03ce0b8488b82e505e246e42f88a690d6e47bc174865502820b0c7e9926302b90c8610183210ae6155c67b43218fd21c749248cca82832534349868d0282406499e414188960c0c0fb8fb70452165c2a890e7028222e468a8f651e2d05067ac850520721c4c38b8fe90fb215cc78e8f0f1a36050477d43039026318c72a8c6712090bc608980ab040a0e9c35b81e705e10c060898205074e079c05586b708360bc65238562840b044c0558a690d6e136426f841b20a2062c2fd897b08fa11b41b2800b08a61dd461041e782261adc1d984d908fa00341b284df031202ac2da8a69021d076674f8cfd1d36154c73e41ad9e16286c6bd83f100c10416082820526f60182089c2e105d2044c1f2899b05ca0c0a08bd2b10449044e08982e50d6e19bc17486472092445c49f898710522144451896712b2250499d84b7269e046439d875503aa061c04b809512c245d448f4113822e06b41d383b3222e14dc17290e7022506b635b80ab039614a4172866f0c8e19043218a8f2156137c0c5818d15d6282c4e281e1002a2bca08bc6b70cde0c8417282e90c8e02ac88b81cb0c862a3c85590490caa258c18f90e7022e176c75989c5084e00540098ee708ca06b429a833922ea2bca0d6ceb303d2280c0a18e531cb231c472e81d91ae1045e8738117002a0edc9ae81e50585045e41481e7028621444518967129625644b5891f267606b425b82f10afe02543a683010d9a075408b8aea8d9711b426e43db98ba370c62743a5996a01845c08c5a86430ecc4604303a1ce258c45189671296256435681030605044e428896112b23f7c4b54105840a3c2403083f11ba102ae055851705ca14548688a8f0642445c0a18b3d074a01a2055c6b70a2e19bc4b78365074e0b9432382e90a2a4344547904906420c7427984f1222e1954055823d002a2c1c1f0811320320412055c2e506420c7428a911707b609340558ec300d2281a32dc2e900e10f6e18e82e900e21adc279831d0a2e41248558a8f0cde25bc1b28bc307b60944172864705d208c41d3851521a20c8488b86550cb623e436581058a2e145427e8105102e357c6c04817943625e440b4a1b9e160fcc2058e9892f3478c6c541059f6e35bc6098a1b1b7631bc0b78ed7020923e6172831d0a2a08b43d688f88cb72a3c32d496f8d6e145c8248d6921aa2f0c9eb481790aa25e44ad881712dd2f0e28a90d1222e0f8c1729117258a0b0c6318c1d167b4b1442743db87b62f0c26b92ce948f145c35b866b20a21a7c1278b6f05ca47249e692eb140f089c47cc8e505c2291c5b7890b05d223e432a883b04ca01c4036875d1996360c6298f651b3e155450342f785ee2cf2384c2f70e111bd617b86f4968f0bdc5a34b7585ee2dd2418c2f71061287617b8a1c8e570bdc3954b6785ee2d9a241c2f7090527ce17b89f2867b0bdc19e42d585ee0b52383c2f70e0d1d2617b874891970bdc465456385ee158a5dec2f71779165e17b859681ab0bdc06a4d6b85ee36b21edc2f707b52e9617b8ba497c70bdc6b543df85ee0f7a545c2f71515157e17b855e97870bdc5f14ab985ee2ae2553c2f71785233617b88cc88530bdc214474185ee1d0254fc2f7154d298617b8a9e8ccb0bdc3324a3185ee298228dc2f70a35282617b8a308b9f0bdc2e7403f85ee00fa4fec2f7141127e617b89fc93e30bdc4fc43e185ee0f824e8c2f713a1271617b89c493730bdc4dc497d85ee25f24bdc2f712f525d617b8974920f0bdc48348dd85ee2372464c2f71191176617b85d8914f0bdc453489385ee224a40ac2f7102916fe17b85be8f8f0bdc3e3469f85ee1a7a0d2c2f70349214e132839910a5)) (q (ReplayFast.packedGroup 6 0xffc09a8a33041e1ebc103420f81061e4c4fb8b7117b504d609d8abe821b020c08691ef16f904360338083026a47bc25d824b041e0d9c08683791746208c480424b810647bc582420f80ce2e4425d84b506ce0de44d88a93076a26cc43585a3017a2e344c98a24826b020c09a91ef16e5081e04184b7096a12a425683e70caa07fe1408bda826b04d40ff820f0ee21c741038b90841f0cfc40b8ae5202e2892103c135041e28947778b4f0a16081c582420f826a4ebc58241ff826a07fc5c88b8d06521dc438e84ff004a1d249258ae5041e29245a741ff826a2e3419487670fae1474512839b172104d68f7808280cf020c0ff8a5300ce47bc5364067826a092c5398319150a0cac0338455062207fc5298a7f010612ec25b84b914fa1d6c7f4879314960f0c1e28a6509d6001c3768db5069a05848058a7906f2277209ac32b02690c6604181ff14a6106419584b7096a4754038801902ca144418c87610f6a2a4422b84aa86570cac033424b80ce092c195c3fb1521092e12587670eb629f2125c1ff14a60cfc40b832914ae28445a18a9680cf2a3454e8509010607fc529841f14fe019c2e78a97049628440368a5f03ee168c1958fe706510cae53f8a8d0496284452f8a9d010607fc529841f00ce173c54b85a3087229e454884bb14e62eac025837907de461c08e89d884972a3404181ff14a6107c53f80670b9e2a5c54e85e3243601ac3ad8a570ece3fa440b86d514e62e8c53c40678caa092c25b84b514fa1d840338a908497092c04185d30655092e0ff8a530106092c6d78a968497092c195ca8507de2a42125c655153a14240ff8a53096e12d48938a7315220ca43b687670f6a1d6c256907502ca092c50841ff953a07fc1f2832b14da00ac18d87650e3a142407e88e0865707fc1f28083082a2a144fb87970eee0cac53c86d515390cae1ae8a7e83ff29fc0418a9103fe2a5c2e78655153a0cac536835d14f2142c2b5859927990cae25b84b5081200ac284938e83ff2a440ff8a73065629b420480b4865729fc04184bb239228441ae8ae3153a29e43b587770da907fe0ff8a91010604d41f98409150a29b42e9843d20b211f20ffca8d15220ffc09ac33914fd02d641790ca8107020c54880830656294c54e8135016a07fc20589e706ba29e2195c08306562a1454e81ff15ba2a42195c32b026a020c54e80b503fe0d7454889e714f10cae09a8083153a02d40ff84b7096a0cac508835d152229e41fe86610daa2a343bc824b0f6a0594256432b810604d405a841717ee2a5c54e835d14f21b544e4877c826b020c53681ff01062a44203802d03fe14340418a9d15223eb429f40b594fe020e0ff808317de2f9405a8abf081605bc09a87f2816b0cc45f08661120a2df405a8bdb082e0cac7068b9e86630ff429f88f90f710cae05a8bdb0cc224145be841706562f843108bf717d10cae20b84bb23fe479c5f48a01146502d656e8be481070cac05a81ff0662020a19cc4bb096a26ec1d389aa8663009c28393a3063102d6195808303fe0cc419c835d016a03f420640b583fe0cc419c835d178a0d1c55d841717ee02d45e58621178110365e28abb0a7e1dd43f9434786620cac04181ff068e2ee45b687970f6614fc5e2434786ba0ce60ff808306720cc45bc832b010607fc25d84b9171219841a38faf13360d3c4f183cb13b50d1e3c5834f097612d44e783cb13ad0ce65bf8add17110cc619581ff010612ec57d87790f6a14fc5c484bb15f61de43da853f0f322db45fc84bb15f61df438e86e1004a1fcc9028acb02ca315a195c08303fe12ec195833925be0cc45c4433f897612e449b433986720cac1f281ff0106141c5c4840d004e13a45fc80ef129a009ca018317178a1d6c01f8767102e2e9a19cc32b010612ec198d01d0e263fa457d896e86570f940ff80830a0e12ec330840707e2102c19580b516fe0d741a48bb886570ff420386610a0e12ec5c1835d06922f0205ac08303fe198428384bb016a0cc419c835d06550ce625d835d239613cc893834917350cc65b9803f06cd02d63308507016a2ac43308025160a479c51293af11ae12ec25c803b04120cc42738140816b0d7425d80b506570d2455d40b580662fdc8e584f30ab2110425d802506922f2c3a48ae9016a280451740b5849601245248a39227a02d2041c1ff097612dc0418b9106560f94614840b15ae0d745fb8bd1186601e49df83468657020c5c8835d17a20ce428a8c3324820cac389433980f2020c5c881ff097612dc1a387790f321ed45b68c01073a2b5c48e8c2886573fa4918408383fe14340138083182e1004310877318662f4419c8bb106561e54600433983fe18846198401241a1d6c3b38817149a18947778b68865712ec25b852706f20cdc4d783cb1355020e0ff850d06562ec44608c01007e2f4419f8772807f10f41bc8339139e020c26b803e918307fc1fa8b6d0f321d845858c288657230461981ff097612dc25c84b518522c2c203875b0ec21d9c3da8817065612a4526803702de01f48c38ad69183009c0ff833f118125be1ae8bc4929b46a4520491d896e12d44fd4905896e12d4585840727191dce91887732479081e103924a91f31c7480648c1a41a20be81d83288eeb1c743dc440d880e103456541ff83fe30f221cc6d51fb22e620ffc1ff0eea) (ReplayFast.packedGroup 6 0x3a74743871f149d055e1a380650cda4bf4198827b20f6047446685d50df2023c1a6858d0be6145c7e590a92296055c7ee434d823a4d4a1a3c11d119a08b408e88cd26990cfe19885d5266616341bf83810a2e0d7a198c27b20160b84759427d98d60f0213dc5d504f6145c20d85fa84f70d9c336827b212e0ccc2ea8ac508e218445ae85f3037e157c9d3427b828e17541b3836904f613c42f9833104fa049c00a8fe106b50cc613d85f3028e0da41b385d5059e0cc487983a706f226a48b2433184f617cc0a3836705c2056e2ea827f0a66056a13dc5d5028e0d9c16785fb0822043c13d832b002a0b8445f427b8baa051c1b3866b0cda0ccc1988369037e283c14c82e1067e0eec26b827a867f09fc29782f50ba10cce17091f684f708cc05841478baa0b8413f800f08fa19b41a68147074e13620a3c34d0baa0b8413d8333037e0a7c28b866d0cd6283c4f98347067e0d641c8836f028e0d441c3436f845231ac4784359869a1754170827b066606fc14f866d0cd627cc1a382e906b209ec759900b045231ac89982e50392318c5458f0106fa0d221acc5d505c209ec19981bf053e19b433589f3068e39121a6c5d505c209ec19985170cda19ac507833f05d208cc05882e506990cce19f85d505c209fc00a853306650d3605581c886933c4c78b8d150aa63bda1a3c33f0a2e19b433589b8867f175417085170cda19ac85a81bf04f6183c14f90b513e609fc2db854b1dce088a199c5170b1a309c1998364867305bc6bc433381560eea0f8c80103e1056e00a835b09e2056a198c58d06a2283a195c5d5211e309c28b858c8653115446a4319844a08b40248c04807f00fc4684315807e407a15ac03f0a9d0a0601f8fea849700fc919420f807e1b8a05cc03f0171083601f87ce830f00fc0c34207807e1b320ffc03f0fa907f601f87cc837f19b4335869e8327360c2048ea4830708b46f0822680ff01fc518822680ff4b149b781a500fe32f20bcc635176505c65a58ff082af382c67693bc826b35042d18d4281cf10445a940018aae142c21a856f19321f7c3f4847500010346289897b09f5013e2d885b31ffa2684221869f212a00449f78527009e0d9c28a864b2255013e2d885b30c6a264c1bc8ba30022013c4d093ef00ae110c34f855f01ce2bd205ac4111bd1020e20885f880d7007c0fe81ce80cf0ecc238403f83fe00fc10381830922019c0b8833880cf055c0ff403f840e019c06884b7096a02d40bc806b02de12a43d787b50f261d8409a908b037e060c5d8803f180101ae0ff818309aa11540df819301a2020c2f18ab506f22e8c1078aa515ae28540358acf0a26149c4d085450a96119422185b116cd05e603380d10326020c1408179159e2b5c84583150eb505e603380d1004e12dc25a8178816b081c0c980d100ce2b2c106820f174e02d461183190ece1d6c8458c28841f060c0ff84d5037e020c1bc804b24b22e74363866512f6119428086450be90836520819315960344288824b041e2d8c10692488497081c0338db701a1083e04180d10f76308c2898b6116422a54577420781a2081c125840907ee302c5fc82b5174e083c1408c22841f0344125840907ee2fe410780828633020c40b833f14824684577424b840e064c0688acb158e0fbc56082b5156a0a041258ace862b1d9c40b833f142a468455242b5a82606fa140c0d10a06019c013882f062d092e041819301a22b2c1f78ac1041f174c1b742078326034420183fb159507fe25b84b5138e07fc25d8183075210da0ffc1ff030612ec25a83ab136107fe0c183bb01a20c441a783668327064c0dfc0d106220d9a0c9c19300e2020c64381938306020c25b84b50832107c0df81ff040e0de4225844d0d16064c24689c6840f060c0418419083e06fc46281ff897612dc0ff8379135e05c62f5868302e107fe2258591089906fe0df8157830612ec25c8156837f12dc25c84b5139e0d3c4fa418381a20c441b4417982de12a43da831482e31a040b8413587e627da068c135097612e425a80d11386055e1d389ac821b055c8b340d1821a060c558806701a2081c5c440d1830604d425d84b501a205e44d8818586f20d9a0bcc135021a083a068c135021a12ec25b80d1038205e40ab81fe81a3060c5b9810d1862019c04180d1097612dc0c28675096a271c4d8878702ae1bd40bc8873037e267415a824b0a262e445c6941b25dd092e1ac84f510ca34cc2088470830704d40868083097612dc25c84b50a2e060c1ae824b138e26c44e1878702ae0d642c68179066634f2125c183041f07040bc8157097612dc0ffc3a7135d060e03384bb06ba060c00d820f03fe05bc6148bc51b622c82107c35d09762b2c56b8abb24621de43cc87b503fe083c19c84a50a160d22107c0830a2e12dc25c84b507ca10542538ac10caa0f0c2e085f683070d740418517096e12e425a8183142a2b2c55d91c916e248c41f28ac10ef21e643da83c3094e170488c418386ba020c0c191c9040e29020c1c08307ca10540ff816f17f22f140c189f6826b04340338b7d157e04d45f2820782de07fe25d84b7096a22dc45e8b33117504d60b28067157e04d45f08be50106474451981ff0f5e1ee43b3871d102e2e7c5f787bb25de2fa40fb907e83ff020c25b84b5095a12a432a83f303fd04d65f28165157e))) (q (q (ReplayFast.packedGroup 6 0xf94060800923fe09fc0fb859905ee0cc45dd8d3882a300a40a840c1818200248ff827f03ee0d1c64083db18ba332462780c3004632c41ae8ca7240a0d5636f871b01590d1e2cc827f01820d1c00481f7170a320c061855319660d74654434d8d0e1b5c9024347a3fe07dc6208c510a0e49a44f487e8867f106c58183330016003416ec33f0291002600480c188360d1a004c27f23fe03041aa835f05ba09fc8ff80c1074a002465b8c5d01be1bbc6274009869a4ee41aa827f05ba03044778661190615cc00486bd12450d7e1ed866118a205bc0304009869a0d9400490d4869b0d5408e85410a860b7413f91ff01820d341ae80b710e212544394355823a0d521a6c11d0d760ecc26f80ab224215cc9dc81891902314c63c848d07e621ec20d834d19050d6619587d082d700241b240c1a3fe07dc08e859902d60d1c20d88ef01820d642b9835d069a018403b8d951a710d661a3841b23fe07dc1ac866100c201dc6824359823a0d1c20d835591de21721a6c66110ed03062d98347063e106c16e91ff06ca0304004c3530011030635d85b30d0a1a04341811d11de150c2a0834d06aa04cc19587d1186203021aac01100263b4c14f434d8d021a0c2a18541212a4fbc008829e868f0d1c35d8470868f0b742a183230016003419f80670b750cfe2d8858918420d94613939308d90b762a18541081e0ccc19188ef001a003c1a6833f01aa16c41b289d308d905ae8ff85430a820b742078323001e0ccc477834d067e03542c28bc725e6340c6c18ead1c8e05bc205816a867f150c2a085b30d760d94233849306aa0f5427d40d581aa0f7c1f08aed087e1212199c543081e0c8c0079275184a480421f81be85bb47fc13f82dd067e106c1998d02867f07dc5fa833199ba35747db81511a910cae4418885092e221a16ed1ff0a8615040fb859900360cc419f834706b20b7406f816f01161b5c36c87930d0e1cc4134832b047e2ddc237842f05be0f1c91385c51ee90cae08e882a85bb0d640fb83470b320184287924b0e361c5c36f873301120f741348073065608fc1ae82dc86b30fc41f98060869b2ddc2384347835a360c0a88eac867f47fc08e841b0666360c0b783f30bf20ba44164333978e0522198d1ff1bae05bc894808a865705446e042f7817a05bc58e92e91d310bd605687170fb2054417a80bd24d23a5a17ac0ad0e321f746a48661103a13ac2b64151815a1c6c37887130f26230c33d849d201d045608e859905c60b6c413884d10ba1c344c14009875a00242078470801300247fd86b516d500267fd86b50b124ee4020827f0a86150408e82f522ea2be41c581d516c2429c2f0826d08aa14dc4b6800902a2045442542f58a86150416ed3b900820d9414fd0a70ace2bcc2f0427f84fe04740208543053e11bc16e827f06d10b768a1925d20110a7e1d68cda853300bc8c3883102150a567258e5d146e35c213fc5b10b6639242a18541076611bc1d48be306cd09de06885510869079e2b380d082e738b44c688ad0e1a1e12092c54316c201540b991ff0a82049420f88ef05ea079c87382db0a92283440181df8722317a0b9c05523fe150c5b081f7221a01540b98a9308e105ce5e3805523fe150c2a0841f06ce0da41f690a705ea16cc2ec860908dd04964f6847080ab01545fb854316c2087c0fb8125221a190c8f883ad08c22eb2092c54316c201540b98125127d05ce56c8070824b01545fb854316c207dc0ee827f02864cfc4964055852a150c5b0821f0a8207dc0928085214e159c02a8643006603ac13b878923de0e741ae865f1ff62cba092c1f702e600cc1b293970752077c1a48bed23e204920b9c1f7221a05cc02ad1f1231e01520efc1f701d6042c0ef8ad9138205dc02a834910fe241a14ac54316c2087c2a090e70ff2075408e82e5052a21445f68beb11122ffc0c48ad90ff207746b38aed046e173214bcc4b194632fc2a98cba852b09fc56c8bff05b6062c0c6854901764b340f0847e80ab45748f880550b1209fc9098c0d046608bc34b8bdc84ff402c53b9022845324b44d28c9b1e7a363c3138f2683cf05d40bb81e7146228741188ac903e9079e0ba8177146236ca0bfce6327964452060d121018211ba0abd1d106ce05fc0ab91d10a82144c85385f103cd07c64bd90a683cf0bdc1b4417f9dde056e2898fc682af055c7ad90dc82af17e423883ad24ce055c1d9804082af1aec2a0851313e220545b385d30b621a940c58fa68293079c2fc413184c60e640dc86ab00be118c15d8c8d2326052433e818102fe04c20a3cfbd1c6d03c619985d50662051c2f9851301e206fc14f829904f619b433582e105ca09fc009833d02ae4cfc77386c50452318a0abd07b267e056a0a3c0f1037e0a7c14c833104f61754336866b02ae051c08e907b119a2fb417082e504fe004c19e815b823a02cc7228229042e318c555892a81e303c40a383310baa0b3c0ad85f32152043c170827f002a0cac1b3415b81e2051c0abc5d50bf609ec17086ed07ad03c6198866d0baa19ac0ab815b05c21a4c13f801301e207c41728a0a82b709ec336907b0baa028c2c791b908d6070c16e8a8a82af0cfc198827b0cda41ec5f6811d119a0a0c2ea82cf0cd607dc1a38157052a0a5c553834d011e0b841198f4f0e0e46e40ad875f06c50d367398e9f1bea) (ReplayFast.packedGroup 6 0x8a4020831f04720d4427d835327721f6c7c28d511f4a030c0f3c1e706b108a608e8003179a3edc1348d511bbe0d9485390d504523e92134c003179a166428581cf0e361c5c36f87d90ade154427d826f06ca166428581cf0e2e1ccc134823f023a09c45bd8277254e0cac989922684ef354c20a8afc84e33e0430d89e51ead09be62c8c4b103e32ea11ccfed097e0f3c054422982de4c1441541e798624b345a49330833b218c6d1418985d608bc0a1415d809e044c2b986b500d6150c0009320822701ac0278bc70a86150400085b3022610a40a4d0a706cd044e0ae81490a86150408e804f178e16cc000806b0226109c4be84fb0aa20ef41ae8e4907520e44549859903ee0a5c0c480bd14ee22943744189a0e635420aec1490a82013c2d985430226072c1ae8e4907222a4c0ae82bf05b60b8c62f415d809e000408e815d1e1a4a54789415d8002150408e85430396013c549815d10fa24fc56c906703122bb411b415da52a345478c8d970dba3c5a0a4c04f15264202089c04f06ba3924035831f075216cc5498bc70a820004068841502922fb411c839723e2044c111414980d610542d9835d1c9215040278bc701a23edc6308541009e2f1c0688551000216640fb865502b901ae0278a93178e150c2a0800103ee0674035814911dd05a619d822880d716cc23085990b9e01ac0b48f5d104a25f427d85510c5a15bc3f4871d0e6e4bbc69041698b3205a2035c59900d605a6724835d1f6e0a5c0f38d511bbe3db405e816883cf41cc2ab8f6f16f63da2035c5b300d506760ce804f0ae61af454984610002079c5e6821f22ea050a0f3c11d10aa013c2b986bd0d6a2a4c08e853708c21a44430887310ee0ae4267419d809e2a4c000836908c20474001936882270344630811306cd05ae9cb8bed00820c7c0b583cd214e0d920b5d2f518220d4c97a844f03362032027c04f024b00049cb9080816f0ecc230409982c60692027c0011afa3a7c2cc81f70052013c2cc80011d3e07dc67e92ef0e2e1f642b886550e3635f42fc83e5130a3a6a035c599222a348479e8f39004a1e9c5bd855101a23cfa030c2df077100e616682ea8023004401c8bed0002015411181f70b323a7c63d84b3003e47bc027cea116f63a6a01cc011000201542a1854103ee0474110802f240e2fb474f8df51caa39cc01c84eb0aa2155c73e9019182a013c0098c09244e0b140ce8e43050a3e6c390826e809f00bc7dd83351c8609c474840398b32284c74f4011800201542a181f70b32420474f8a130aa2155c34b8e7d010a004411184b3073a00cc6084011805e2a8c6e2804b066900266748d51189634a42858039209d00060fb89a5000200240278da91cda2a4c0fb847108de0f94217801108223cd406f806109ca0f1c3ce871d2375018600480011cda2a4c238801108223cd4237842f07ca09fc64f801f03ee073c389879300c2476c75e4011801200047368a9308e211bc0278da904fe327c00f81f71eba10ac0e7843d0e263ca47e8861b1e5a16cc008404f8012000413f8c9f003e39b454981f708e211bc68483e5082610bc7ae8f471e6a073c2e287130e361e4c36f83c7000e23fc6924001801209fc0fb8599009e2a4c04c8f5d016e049437d847108de0f94209842f02d63d0c6508e170002007c839803900d63cac273871305da3f4411f918d1ace4ab20b5c599018232747988e130b8a01ac38d879b078611cc1f640c18cc2014a05bc099009e2a4c5e380090a8615041b483670b6611c43a084fb0c32157a04cc04f178e00242a0836906ce16cc0f3404f801209fc639801f0a1639a42a081f70b320da483981cf0b6616c42a8871701a2013a033c97d12450046004827f193e04e4771821d1c2a2f1c07e85430a821d0427d80110c32159434f4011801215040fb846500223ca47cd82831571018613d93a0809f1f649348e6e80230eb493d400980120ea40b54009801209fc0fb859900c200442d985b106ba013c0338c4d16be3292033c54103ee16640338bbb0b323dcc13b8e7e80cf2eec69a8e7f1e9602f402bc03b1aa90046004827f002232b463e8a930729004613f800906ca4ee4020806123fe150c2a08067212a0cdc99493ef23e2002c008805716060a7a033ce2b06ca07dc2cc806715260e5469f8dc90a1610d497792a70e261c6c3c986df21aa0214385810307924ae47bc40679cea142c9a44061801247fc13f854303ee16640338de519820184207832308e211b47db800d0d760ecc549843d0b7632047468e7913a60e7c74040678012019c23880ab152617e4756406788363ec2030c0091d4a00240fb8a9308e211bc1f2842f1f3a171406f83c70f3a1c74056400980c2019c20585e311de0304004809901aa198405b840f137d03566dc8dce816f16640fb80c100ce0074030840b05ea002204cc06100ce102c060801d0012150c2a081f70b3216cc2d882f5081e28a406a4067818200248ff85430a820264207832300ce003c2d985b101a9026603085e311de030400491ff0a861504033835d016e0b746bd8d83013235da16ec5410a8602dc2f188ef23fe02f466e8cd70132334a033cd89018a3352030d1ff00ce0cfc0304067818200242a182f70646002c006806706660b72033c27f00ce36aa17bc0c1001209fc20d82f706ba36aa17bc40f0836)) (q (ReplayFast.packedGroup 6 0x3fa43ec820884bf027c954835d06a603cc67c4209a8163fc423a866119f62dc468241e787c6027c00a890300da4534682821b19c23804680851f07c600c420b8cfb09da33dc085835d2121074e1f180b300da07dc7008d031d261e020d1c8331d4505467428e8f02a235e20c8c19b1875061e16a8a8a82e319843da911d0961059e0008544800700c4773800282b73d9c7bc83eb1f1904fe8b88d5881534b546a280251f2240e438a8fe31f26168c28586fc814f122403840038a2a2d34001800101521e32009c0a7000201b400986bd0b6604745eb8839191e345478b8f01144207c2053c00100da1bec00986830d7614a40538fc51c6a08bc21d40a7979e2fb2009c00100da047400980af009a1bea009c0010d923fdc85b8529027e004c7fe83b316761b145a2857503e6029c05d413f80021b2409f815b00d60474117816717fe318c23b8a0482cf000408e837502ce10ec38186c5140a42044738851038e097c4ac416782ce071c7688c631a6d059e5f68a210d8a079c63182e506ad056e000815a827f00045a68d31187d004e000858b027e0be400993ed034504fe0008d610df600042c590b71a62144c1178d6b087627147598825064a4cfc51088e88253052c0c387470595029e22a83a927de00045f6887f0c9e029c22a800108c22fb42a58a2d0a2a4e6c1f6408d889e112c0949094806f0c9c8334023811a08241ae91c907ca2dc40628029006e142c03681f724921c4c38b8fe90fb2008c68b8d0f19e2344c91d93ad06d6000c68c4023818a02341048b7123920f941ae8029006e142c011806d03ee492438b87d90e361b7c3898fe9027e3be440f80b307c504fe285855315f640d472b836b0b46000c78d40379a363bec7878f1d01be09ba011c08d04122dc48e483e506ba00c423e80c50a16008c68b8d0f19e2344c68a8d0d08ea10c457387130fbe49249d681f7169a3462011c08d04122dc48e483e506ba0314011850b0062307c0e9871b0e2e06443ec813f02de037c77c86a7275a00dc50c8f1a811b178c1ae8209018a023468d8efb00463c740b78277240902361048507018a02346788e571c9e008c0b78170811b141c0468d171df2008c2ab81d30f461c4c2d18fe91e362bec1b58002811b059c687808d04ef1b7c38d87f2811b05bc011840b011a001c59841718cc205c2137c16f069908261378c971e4a031478f850b1cba08240fb820b169a3c8a137c0c5003a3c7c1378f230a2a34740b7835d1dfa481437087e91e4a142c2a9903503ee1a64707426f9e3e0314282821104130d7477e8ff91a3903166b882091b36082c4ef8d710412366c1058ccd1b3203146c98d9d0aa609da104cd9d041231546b88ccd018a364c2c1826f04ef0d746c8420980fa01bc6668d991b3a142c0628d9303ee492c2a9871b1b221d8c1ae91c51b1903160628ccc83f31514000854a818b0e440fc80c51ae107e61048c551b3a07e46c68b4d000635c40fb800106d6142c06183710b4a4bbc95384e30e3605946c8878f069e35a41d083731b3108266b8820903e236720fcc1f90cfe31520fcc31104de35c2062c0c518aa096c0fc4271818621d20fccd9b1b3a364c66685a7004a07e427387a6818b366c6c985a700b203142dc88da84df2b0c6c642698fc2000486e42398d7e071c17384dc845349bc18783ba83e302fc285924b202a1c6c002900683cf0aac56c90e68397089451c822c834700046f541a18002287c9708cde833b00042dc418981da2c9a081c103114505062ab81cf0282179c389416b84c601b463f41698002089a092c3ab0d9d045609281150d0a01f408e927103d6153493782232686057434981f724d624fc424415d849e023a092c11d266d045608e93348227110423440c7981244aa035c0011ac1019e000822c80ab1ab4063404f97be35cc1ff8e66808306fc587401197da21fc96089208013000408e834a800304940009397009e01042a1854100222f1c00482e90d6a15247fe836703e23e52004c04100222f1c0278009000201542a1854100d60184118917504660da41b383ed09f616cc0d0806680d7010400880090311013e004804100022fdc2108033272e23bc0088bc7009e3b4c117810705d5013e08e804117ee1084477854300024e5c01984170012150402781c9034602ec1a185bf09f616f432f8ffc809f01040008bf7272e004421080550b3207dc0b282df244e0d941c88e4904460a5c155801f009e35346a88b7b1aa5013e08e8599017a022c36c873104d649fc42c40098002010402a85430a8207dc35e93fb231e013c2b9839100d608840898bf7063e10841ae81cb052e007c08e82e30176042c184833b0f8e16f411f8009017a0452089c06b0442463c0208541000207dc17180bb02d101ae000804100aa04741118ad922dd013e00093fb00220106035815d0226150c2a0800102d6013c035815d063e044c2b986b515262f1c2a18541000204740fb822900822f3477383e307190106134850b0002013c0fb85410a862a4c03581130ae61ad435e815d04520dac08e859900823e046ed92490e361c5c3c787330742067413540418a86150408e804f03ee00045e38a9300d6044c2b986b502ba08a4020831f04720d4427d835327721f6c0f342698a86150408e804f03ee00045e38a9300d6044c2b986b502ba) (q (ReplayFast.packedGroup 6 0x3eac38987150362040409787671fc61b0c03a809300f601e4107417182a234247478171006607ce73184071d1107360218c771d161eec38a8fe30e261d9c2828dbf00a20ef45888e711d4e3eac5718a3f0e1e01d430a861d0b02155c2ad82b482e3151c028415380a2104c8f58e8f00e20ba49fb4151808631dc0289399081e034c43640df881e11b2028c05101be3a3c20f841b02a5037e028804301be054420e8d79015a055e0fb8dbf1a62288a0a8ce850b8a05420a9c1cd1af10546744804318ee398c00f93df1d19037e74285c500a20f9438987190f26054420e8d791d12037c1e3842f19f205c474641518e361d8c02883e5008631dc73180212419014674280511d1e05446bc81530e261e4c1fc415382a235e40288e8f008602b40fb8dbf144634c40e641519d0a01440a880431b7e31dc00f8e8f1d12136c46186611d1905460288e851d1e47fc73183f514b901460288e851a1235e41f98e8880a3010c0a88a2300a236fa0a8c1511a1235e20a8ce8502a23a2c7ad826882a314140f992e88087096c0218e3b02ae4f2c021c15723a234ac0a9825b02ae35e48e88e8f015a1c4c3b38eef1d163ffc6f9851f02a2103c2778e7100860cbc236415184b6055c8e8815082a7055c0a991d103f22d348e381f707ca103c0a8c1511d1107e60a991d11d1e39443118e8a82a7055c6bc8e6302a607e20abc02f1a123a3c6ff8e6302ae0fd42a38e8482af01b46ff815683f3245c4d241f381fa057c74441cd9cc63a141fb939882cf149c0fc415382a601b47318e8507ee055e0fb8e3a82a7054c0ab84112799054e12d8e63146e3a3a0a0ce8b0ec6398c90d8c76818701c406280bf8206258a035c07111420312016c0bf191e395401680b300fa391478a8cd91a2a00941968ce30e361c5c3c787330fb23c5c9a581530ae209ac09291f125a23c041b583a0805b39540618edd005a059c5e9402d81863b740168f171caa02fc64786c500d61cdc38b87d9039a050410f8f1502a64eb41014141839a030c76e86c5017e323c72a806b0e6e1c5c3ec87131fd2306c78b822502823bb44c992671dee0dac2ab91df068a12647894141839a089470380c31dba1b1405f8c8f1caa01ac39b87170fb2306c1f2802d1e2e142c29081f31dee477c0a086550b9e3c620f9c6c5017e323c72a806b01863b7439b87131fa20734112800103e6159c913808522063baa0e6c0bf00da323a035c1f719b22ebc03590b0818702fc64780c3039a07dc5b28bae8187059c2dc80c282a73c5478b8eed163e3c040e68bc88187395468a820d1e2e3c0405f8c8f0d8a00c40b38323150603cc0a98f151caa169c06187e7206e15c477b8655069e234c78940c386d6395406186df0ef61e3c0458afb07423bdc1a78f13092e25fa106cf0102ce3c542d382711a29059e78080bf191e059c76e8b4d03ee395478b8d151e26142c2d280c3004a2dec9538f1902de47bc06241f39c0e02fc647823f22ea2cdc9338eec82cf02fc64786c502ce1a7410f80132161059e1888252817f345405f8f1500b23c5c0f9816703ee07340f88f0083e7395402c8bac817f07cc780853700b2345405f8e550b7230620f9c53700b2085c0f9420397463bda0f9cbc9042e07361ae834882cf153468a8f17191e07340b38ef6839b0d74780811d191e02fc510883a82cf160c72a412d8002004c87e40e99dbe23d45c940518a5209a201bc52900a2015c87e8ff3006e004c0f9812b16de11ba01bc18b00ae2d6c0cd80cf1fe60144074812d274a00dc427412da1fa00cc8de4057843e07dc7f9805723fe19047f9821f0406015c0fb852904d24a2c8ff812d0a1e059c6aa8005007634344ff8ed882cf3fcc101805723fe02f45318d0a825b325c77989d50ca24d2202bc0570412087c7f9824303ee3fcc29481670892073477240578412080c10f81f700a23fcc02b812d0256477410640578bc63fcc2948edd00ae11240e6cb3f222904b602880e9025a10bc7f9820903ee178c000852904be112459f826d0a8a2e2c27e91150bc62cfc0e687130f263f0c8ed8eae84db445476d425f9fe6087c121c1f70c85015e647887d00ae3bb2106c1dd02860c3c43f42098a520642101c1f71fe614a488681918a2a07e20b6c2431142099445741678a52144c0b3412982da206c2aa812882bf0ce467c40c789ea13c40fc40818ffa0bea029c0010a2a42dc83f81f90b6216cc0f383b306ba014c23882d30d160c7c20780810ca60b9408e813704a230240cd8478810328ac0af80c680a714542d885b303ce0b4c0fc8001216e1a2c724859923fe0d740c88fb50102003419183e5081e122c329865505ca0b0c6a3863900a5064628a85b10b66079c00090b720fe1a2c1d9819104a1079e46481f8824301b467a8e011a02340c0fb821b03ce33848e88d0519fe048467785c7040637fc6654203a44202b2090cd03055609b40fd8ccb015a1c4c7e88f9b0e321f743b3802914b60f642cf859b0c2a40b409082910e7e083467f85c31039079e67a8cfd04060d740f34203843633847008d0119de188468291c916e20f940cc8cfa83cf38046808cfd19ea33dc67f86211a0a2dc42ea87e5059e33ec2458a1683a7079c1f1806d00e602cc0fb886903a5079e03981d300da07dc1f18e010406097c67b8cff03ce332c92487130e2e) (ReplayFast.packedGroup 6 0x1a7c7da82d3211238242398a9901322fb40fb915f0581061601b803300ce342409687cb04d212cc0c28a9921010616017814f83060b0a096c067005e003417482e505c219ac3368071058617c42f981a11fa626e405cc183037d019e03380370066439c9d24067805e02e4116800d00ce031c8814067861e0b6c17282e3005e02e4111806703ee077482a807107ca075401b803310ae05cc6b240b9805e003c00580b90f5a18e487e93ed025a0c3c2a68ad100262c1c2e5412d806600dc63193a4817300dc0198b3b2219026677089a51c7e39940d4903880af066c48940378172050c04c803700ae02e451d4037806e00bc0b480b90586026201bc0b9013200bc019800d006e04b46ad814f22ea06142a688cd090607320c2c099005e38220a7c0b9013204b451d8056825b050c05cc09900ae0af414380b904ae026401980b906120c2c02b82871d6e003c006814f1daa1c1c0579175053604b40d2414f813200cc05c823300ae0c2c15e854d001e00340058d090a32053c14d824f049a217c0b1c1e90c9a09020a7c54d1d86239a05cc09900ae0af475b802f0066003c00682e300e20b6c05c85b127fa440c98c814f16aa21fc7748c6911cd053e16d80b9162e0c2435e829d049a1a7c4cc812d890e090205cc6bd0b6e2fcc99e4099813200bc0fc80b9061e026402b802f001e002c2a68ad10df62c1c2e5812c81733adc04c805718c602e461b8057005e00cc0058163029e01c423682df1645058e37d812d03e5053e02b83b31dd102e604c8c63005e00cc2a692150c86015c01981850a5d0266017822d00ae088c0ee800d018e440c0a14057805e003c006800b0406015c05c8223061e08b4294800103ea0c8404c80371ab502e602b82bf05c601c411c82db05fe0aac10181f70066006407e8f5d153211941b39227047e228c4c581cf0e2e1ccc13380b91295015e017820300ae089c0ea803306d205361c8888880af00cc02b82030002053410e814f018e015c0068e10829f45d41dd8368829b0a1c15f4057840607dc01780330016088c116852903ea015c0699055127e41743214057840600bc11680010016088c29481f50066003c00680fd006e08bc126814f1d6e0eec1b38341069e058c1078057034a069c0a6820c841f3adc1c8814f001600bc101822d044614a40fa822f000200dc0ea8172829f080c017822d00020b9404c414d829a37e42618910829b05344ab814f130105363a5895512a605344a8420d9162227c45584c3029d080e00582c1005e1bec9f681f9a42a239a0f9d2150c8507261d590d4806f00bc17181f3039200da0f9c2e303f2080c0f941f985c607e2101c00d001604240178033001e080c15e82df02ea05dc030836706d201fc0ee8af904660d6c1dd918b20220aa44cb8b170d0a1372101c02f04460774171814283f300bc0e441f3805e213c0e4d139028500de427802f0e460724019806102ee05d412680370349072601792c2806f087417482df03360bac0bb8175034a00bc427822d127e00da04cc65b05d2002c017822d044614a40fa8033001e003449f8269006e08bc12681cd013241240b181a503920e9c1b4409985d21adc0e4915b013107361b483bb0d6e3e7a0d1c00100dd05fe0128d3e82e3269c0d1416780524c5a093c87901e503466228c890df614a464a81710ace059c35e8d67061e3ff42c5801327de43540688c91192e4b943308407121e049c6424171992a322401385991ada322a0b3cc710a52000408e81370ace02142c5822f05d6504435a83a901a23e520afcbed08de00b20a9d2c5028505463e385fd019d05063e58268825f04bc4088968827b04744e6412f898a0b9454082db05c60e543e941179002184a080cb8b21a503be8a383948127017c48492d7121901ee08b806e80a30e243c8404380620f8c80c869a803b0074036807a803b010c6bc801d1d0e014407780931d1e472464940ef83ee03bc7458505008635e40498e8f192610547428e8907ca057c97440ef808635e400e8e8701de04f472840ef803a3a1c0218d7919263804028409380862aba03dc0431af200747438051827631da021c01d1d0e010c74580510c42024a028c04300f6014471d407b83ee01b46df4051803a3a1c0288e6307f63a22028c01d1d0e47bc74783fd1d11010e00e8e8700a23a1403d83e507d2010a03dce8900f6398c028940d1d0902d628a816680f701ec049d1ef1d1d01ee746850b00a23a1400e8e870cc201ec3ff863e80f71dbc0288e851d1a198403d8c770b92394400f8515012616645bd8b611445024e0288e85003a01ec63b85c91ca2145474386951be60b240b38e7080f71454019807d0991014600e8e8700a239448f58ae080a347ac7478eef15fe31dc00f8e891d1a007474383fd1cc629f43b2871d21b1010e5fb8e62807708b4000851327b5007601d801d03ee05fc0218e8f00a201d628b8a6880872abc01dc153003a0144021822d044e34242ef90871d1e39042e381cc803b01440a883e5003a00ec03a807b23fe34aa03dc05102a20f9400e803b00ea07cc747407584d20e8c61589ef0a9900ee028815107ca007400780ef23da4f2a00ec15102e20074695804318ee3a2c02887bb0e3602d4007847d028100760b881511af23a2c28280431b7e31dc738803b003a01441de8b110f76))))) (q (q (q (ReplayFast.packedGroup 6 0x5047008483000247fc28a80c70e562fb41e984e10da104268ff82c305b60b9417184e11a5d041628a8b60819b0da412d8156819701f411983b680cb439c0af4051814a0142025c09504ba3f3200bc01700da033406588930bfa08c4087812f0285005e087801706ba0ed4025806d00c6019406580cd00fa04744678109022604848a282e31412041421389bd08c2124c58a41218212012c08980170196033409082e9141204142138fdd00450486089801700da0ed406580cd0246020411881510242008a091c143021d048608e86c12545044e089810f025e01b40aa814282273ffc097804b021e032c0898a8f04a2050a089c12f076a2bc40368109002e0d740328063119e0ed4137410980da01941d583b5019603340848113025e4b7415f4113802e0d7493b88a9004601b40318065270e033406583ab02120ed41c8807d1c8a07542378aad127e451416d8172821f0ed4025806d00ca032c0668391021e0aac09781130246115409089d1035a374a090c017021e0334065806d00ca0eac09181090242012c58e835d03ee02cc18e88a91a964d144204123802e0d740368113021e04bc1da81f715e20762089c06d03ee005c1ae810f076a033406588930bfa287408981d903a604bc5a8410f802e0ed4025806d0196033403e810f112617f450e889b0227103c089410f80fa005c025806d00ca07dc06580cd0166043c0918963035a122446e4123963a0d741f2831d1152008c6a5818f24921c6c37886df11661a3c916826d1d05043e03e8e45024a005c1ae83b5009601b4031806503ee07645f684611d820e5c5f6887f0e5613d411d81f4802f012c036806300ca032c066807d002d04261bb851a802f0eac1b3801721aa1924240894f0a32126a025c06d00c6019406580cd0096059c2fc87cb18c2042408783ab06ce02145ac911b1ab60efa087c1091ffe012c0b3806d00c6019406580cd24de1a0400bc3ab06ce021486a8017112604ca084c04b0bf2059c036806300ca03340879385161a0422087c0cb019a282403e8e45025e0afc0258c6100da018c03282351ab600e400b81591126048a025c10f03c20aac7ff806d01e204bc15f8ba90cda19ac025806500c617c42f9894705c2489c32e82e9076a21fc66141e1821e17cc2f880cb019a0ba4504806d03c2065c1058022821f0eac8a4806d00ca448c03180cb019a0d9c5ac81970462435400b8893021d09be05982371f41059e71c851716e247440b38c610e55059e28b806d00ca018c06691ef00fa4e145b8835d119e38e48e88a83016617dc5f685c102ce0b6411b8fa51eae3d547b4426d9df2188c7b84137926a047409b42338282088a0bdc6af0afe16b40bd8c8c82830404289800105860c2c119814084d7002c2df4089800a0222074c0e9018909a605a8abc84cf318c0af425f8c0a0acc317420580e222bc062410382060812129c12f057d012e025833c838f071c833424f83aa14d2121c4611b79013e5ef804f1cd109064128fdc835306a41824135995e02f409a42019f1238ac100883e84730e440ce42338cd6079a10fc14b0c7a0c5210ecee70531085e054801c841f0f8c61d420d823a24d206bc20d0d161a0c22189fd240e25d406b846e841b082c855841b083e04bc08e88cd0be617c432a911708de10bc1068d7f028608cc6d2420d80da36942a8849b0286396c7258cb92065082e09790e68407047494641f9a2e6464a0f9ceb3114907c615b853d22d20c1c33c8384839b46e40df41a98f5243d20d2c2690f96149429181be8343082c9bf41898982397a0adc15b1de105e67908727005904064668100824f0e44093416387d229ba098c53d0261051e00f881280c3104403040999c6210b2033c3111f7100fe2cf803e80c3066c3844037806e378c6d383ef1ba900de79984090f3d00be1d3801c801f5004473400d8c0207f2005c037005e00cc007800d0016019c04c80610a3206840b18a75112a376488a8e6d034a19840c48147044e0b944864061806600dc0338061013200bc007817903ee08740008b8b160e07344cb83e503510736007817900022e2c58381f7013200cc01b802f05c629d40d4c8951bb226940d2ce6d0cc2243c71f412d877604b20bcc067018e0184006800b0586153416084bd0616440c03886c9263205e4454406180ce00dc019800f001a0694063806103ee15341608ad1160e0b0c18591030d924c6462184b280c3069403380370066003c0e6800103522e2c0388b0705c6018415f8a43267e12ca0e6c1a500ce00dc01982c30a9a4c6489884b28353069404c800f00022e2c58383e50a6e00dc019802f0032380c88a8cf326e231cc7368b011cde38fc0e7890f03e225ac2e387130d46195c7a6861705010696033803700660264017800f001a002c28c81a1150e01c41f2818502c61884770416383ee4bac16182c107a20b6c185829b141a1a7c895824d02c50686033802f05c6382403041858762380a096d1c10039018601980608133019c684803700660034259812d0bf21f2c630841901321a4c0c28a9922062fb42ca92f4830b02643468033025a17e420c800d1246423c379409980ce00cc01b8d09096604b401781a10bf2106400786db003200340c28098834317e420c868106162bc44918eb71f5e1bca04cc7cb04d217e41f2897b0bee) (ReplayFast.packedGroup 6 0x314130875c807b002c01e81be811704bc1da839112d2114c0354087876a057a01ec03b001600f404585f3010d022e097820c810f047401d9301007604bc6318019076a005c08e8267085e0d9c2958d7e807b04741d5932a8077002c08e81010075002e00b803d025e318c155808b24e2021c1748019001642ac21582e12629022e01e812f127d021e01e82e900e20aac0978019002e0b8449f8fdd24e242ac98a87a4807b0eac0438655025e00641da80170722047404582e1013a0f945ba815f0a9a4acc2ee803d133e49fc6339130813b04bc04382e9002e0e445ba927300d5022e045808d80320d9a045c01709060ed408e90d50c8a057c930848d07963f2c56d400b802e49c4855801906ce0eac1da80bb0016042c5898479174642541154087876a25a201ecf23121e3ad201dc0170459006e70d808a80330ed400c835d007a047400d81f70a9a00641da8c670efe027a00dc01711be0d741da8391003600ec0438d2f0b5e23b201dc01724c20d7485789668037047400d82e50076023428a85450a52032a01dc01908aa0ed41c888ea8037006c1ae811d016600ec42080871216168c2a68c64810f021c046c019076a005c3bf8b46810f0824065403b88e6005c46f8019076a0474249831d083600ec2418ada807711cc98387fb092e225a00cc03b003205040f540198032094c01d40198142021c2fc80a1013a0064043801b06ba0eac1da80170166195407888a51ec62fb4285808d1fe21f9c3f486df0e3a038c62587bb1a9d028601d809f802e120c09782c2813b021c01d812f002e448c5ba408d9ed63d243f18ca2810f005c01d808d010e232c00b835d007604bc1da926109160aac661408d8076021c09783b515e1021e0978017082a2dd201dc3ab076a005c08e803b005a021c0e18229019e1a0c5f68461013e02841e78658810f00ec016846300760eac1da808d0286021a046c3b5027a267400b80a3019e069c93083b5249e00ec1ae822f05ae263c85781c5138d021e08e899d126627344d8809d125d00ee01d8017045a005c01d811d0a2a2b6a01dc7030756005c08e90e7038608a482a926124e2033c341809f054e08241168d631779006e00d90e70076021c00d82ab0756005c08e81c30452415493880cf0d06028404684510a5e0aac595822b0e05023600b926106ba0eac00d82ab023a08a4340848f228a00ec04683b517da08dc7d2403b810e00ec00d82ab07560ed400b811d08de11c42078e3d24e224fc1148683187647c41158668811b0d741da8017011a00f446f408d810e006c1558179002e47bc46f40878036005c1558515023a4f6a01dc01b0556005c08e81f700762f9c636403b8036005c01d8ea90432320201dc2150426331200dc017023a006c0fb854d018d006e097835d07560ed400b88e7021e14540c885250076120c64a8efb1a36006c04391ff073a00b40468bec810f346c05980868077050401d410f91ce0ed400b81110076043c230841515e104461ae83b5002e02cc2418179192a3bec68d803d0036021a087c3b50efe47bc00b8ddf1aa23e9465f8fa902de08441da877f02823ea46a880b319c5021e03c8f1d1e4a03140b78355010d03b689c8d5a81d7027c829823481cb3c6c72b85a31e39031e0d091aa809b4cfc016403d915211c2019c369019a00cc8f7803d018e4a1c01e91ff083a47bc10b80a7003a16e411680d30402242c7e08135107a0fc43118f7a807b292401e841d00e24134453836501a6043c026403d841200f45248cab1f0a3e0c27f801d2512051c839871509ce3f8c59c403d88aa00f48f780c784120a8a01ed2871492075410488e7003a115401e84e102a500f622a8bed20162222019c0cd06d200cc063803d1c4a47bc3108e28807b0394310803c81cb031c7c791ef1f22350497787190fba039476486eb1f1103967c88f8f1a824bbc38b87d90e263f4407682cd04f23cbc141855310363d8427381d7244d00ce1b480cd006600f606391ef042d00ce1b480cd007a031c072803301d5043e1c182df027d00ce019841d0222036c0389287055603f40878e271f1e3df47c58ecb1a860fc40128a6b0c3a0a0c14582bf22a2451c4bb410f8a1e00cc20e811101b60594943810f1c3e3dec5ec8ec51a763de401292ef0cc2076c5358713254e2dec7b2861d000a0a347e8859b0aaa07fc5c7872f2105043e019841d0222036c0898ce5021e388a089c5c50a1e05940898f891a7e3b1c0bf851f25de1c4c0ed80d90e1e00145fd8551058a28d2089c3f10cc2043c461801f09123122087c66107e2009446140eba50e3e147bb85e31f02056c2ae40e5a50e031c01980ed03f60b447c18e211eee3e1428f80eb091a3e042768f5f059a35d201ec5e306d20334063803d03f60a8a01ec369019a031c01e8ec90c463ac201ec5e3018e0a8c943810f16ae38146888f051dfe143c01280e503a229ac3898717124e0a2c06c87d909e23c1c5fd82c5146a001401e8f030252076a087c0c7250e188c7128d411ef60a1449d41098ece49e2063d1ff02122d340638ebf17ae20da063c0c702124a1c75f810f23fe044ca0f91308227095c00e410fa3fe00cc00983d304622b341cb913282133afc10e8223018f4a1c8ff85370556050408480c716323e1c7c28f77003e056c4da8f80818f042400e9287016a)) (q (ReplayFast.packedGroup 6 0x1f4036922326123914031805106a60d442fe8dc50fda45746684073800e002c036821b24464c24887807323de11f45b887b101e60d9407f91750ace2bcc07d85fc80e7002c1b4406b855e24f2013ce731cce0db474e4009801204740378001044a012403d9183277616e40fb806b17e62ffc6f386bd0b26062c7fe83191a4e248449684050e8626da004c11d00de00042dc802704ea0022013c11d00de000403d800103ee16648738013004d01ae1d9806a803700f400d406b823a068c2dc406580e2015e2fc810280a718f4333403d8002431a01dc3a90339009e6788e4b004e00ea010cea31cd231f40108e7506da39a200ec013003900ee7268e5906da392a01ac00b0032489c1b24019800e002c16682bf05522ea46c286831efe049a009c013001600640fb89148033004c0058019028600d401d8fff01a500d6051800b22ea303c01a403b802600640a188e712b202044a0873b03aa0c0a01ac0f3000d006609780138026006401d82548027006401d803d00de1af417182db2632004c5f986c905ca0c2447382c1006a02bc12693ef10fe2edc584846f1fca015a01ac58b22f23fdc4cc826b216e082414e8445006a25c48444013803200ec01e806f0d7a0b8c5f986c90026014c4738b3b10a2034405e89e0807b006401d8476803337b400c88e712d6098c428403b8032000454985b9072225a49768958803700049dd8318803300640008de68033006416d801a803300ec8b082bd061e006200dc01b12c221444b5894b05c6250404b82e5036215f435488a312da052c31e824a8077006c99782db036a00ec179811912c221444b5894b012e0e4c2be86af0c0a1f043de873f03fa081c16392b4807745844a0401ba65e45d40ea822f15f20b8c4a0894b11460b947d9896d0e7a1d148924019939a257443940078016034c03e800b019a00cc05980071a863e3c6e68ce302de3e2a003c07d0016033401980b306ca006400d8d3f25de21a43898717000e01cc2b380d90e661f6400e8fa323f208fc2758af3244e3b1c16282728037002c01980cd06d201f400c83651e2202cc81c87170e66159c042801d00da488c98485a31f4617f45bd823f01522bcc2574019801602cc6a08f8900ee372a00bc0d3001700ec01e86930d06002c09783b5002e2a7c5ba8065003211542378611044624fc930828f037a377200cc017025e00ec349800b0d0600f454f8b75076a00640af803b0d0600f400b812f0d26002c54f8b7500ca006429b83b50722047449f899524ca020403582888033005c097803b0d26002c341803d153e2dd400d868b00320ed4308893f03ce108c7e54065972e00f601d812f002e060c005812f00ca005c01d803d029e319c08e890b076a17e41f285e3116a006c2ff8019072202cc63186b9010e1154899853104f9021e7ea8a711016223426988fc80cb005c89c82df244e023201ec12f076a006428c800b002e0e4408e82c3156e1d6200dc00b025e005c076803b025e0ed400b801b007a2dd40328c63010e10fc0f78143246d021e03283b5025e006c00b8b7504cd019600d8017025e2dd401e803b076a08ac043861100c9021e0ea83b5029900f6097803b0a6e0ed41c8811d007a24fc4ca828924ca1844035c7f708b6050c0bd403d8036005c0978b75172e07dc01d8019002e190c2238086803700ec2eb800b21a6005c097803b029e006c1168c628037005c097800b0bf2106400c80b3018a050c7258cf118e2396472b816f003500ee00c83670076005c1d7803d00d6002c0978019076a047428c811505d6339c0e4406b807a00ec005812f076a005c08e85131ab603ac1758fb50392022c11386c100d6416a045c03d025e144c161800b025e356c00c83b5023a319c631890b01ca224410683e51ac900f6005803d09ee17dc0e48085007a13dc01d8017001604bc1da811d0116126c241823d2646339a045c085007a005c0978b7509ee005c097801901160ac404789470da604dc424408f803204bc00580171ab60ac40f680bb0da604dc14a408b8076005c9388b1b054e07a4579403d8076005c93084fb007a174c42381c8807b00ec27d801724c200f483281c8807b005c005812f00e200e46ad8b75007901ae1bd8596807b005c938812f00320a9401e893f0ced00f60978019023a24c44ad8943055a202201dc01919d5002e005803d037e04bc01d8017001605040a7403d876a00f4238803b001604bc16182bf011607942b08258807b023c097803b057e00f4005814101e200641da801700d60f942f981850b1a2d12035c12f00760b0c15f869301160794035803d001605041da8017023a02cc8a4937d00221c12047c12f00760afc035803d001605041da8017023a02cc27c85f10ba64df419484710e09022e01d812f0586002c0a08017044d01ae01d812f05860afc00580f1002e01aa01ec00b007603c40978017057e0b0c01e806ba26e07749388c06807b002c097803b0586050400b808f017100ee00582e9007604bc631808b00d617cc01e86930d161a0c00c83b506ce099c306861e811700f401d812f18c60ed417488b50016178c1c8811d0116233406b802d1102080c898809d01ee396204ec6b303e100f601e803b025e318c174800b013a0734045409d807a00ec0978c6305d2002c0e6806b825e0474038820500d6) (ReplayFast.packedGroup 6 0xc5a000c00100da00440038011003a008435e8ffb01dd021e7fa900a804300041614011802200040078020810701b463e408183724b1c3de8729210501fe04a824680fb0e64386407ba3e20bc2022c1dd03c5001e1c88006805b4cfc03882410059000e0288045071e000a03bc579204d00e64b2836112b1005e2bb8038800f16640038017058101ce749924880332694736400b80160062037c00b27a9003e005800e80d3002c09640038016000a033c00b00fd018e005886c80c3002c058405180164022023c00b10ad010e0058ee68083002c478403d801645ba01dc00b10c500e6005884c806f002c42840358016212a018c00b10ed009e005883a804b002c4214023801621ca004c00b104d0016002802700d2011c03780230436002454c80250a2e02ac52c4027804600c4012402380122a648738009000a01bc0fb802d0046004c72b8e4b07f63592011d1ef00450096002821d000a01bc11080091532009c2da8035006e137434180250336065415f803926b10096002806f04360aac0fb85e304a217e402082bf07ca13cc0c39359175230c44148024806f00140378221004e16d410d82ab153207dc2f181a7031a070412885f9057e00e41f28ba9004b009470180f51bb233cc0b788b8806b00140378009004e1adc26e818d000a01bc10d825120320d9c2b3888e804f2a64349868509ba435c0c582bf26b203c401c4009a3a20d9c68491d1199e001403781f723a206947a280271dce1b6c7d78473006a002426290390e361d8c01b925700cd00de92b871b0f6e1c4c3c980371496361c68389fb1d7100de7988da113f6347a01ac037132244546d38d231d7605bc5d04025800a0164303880510890026004800500de086c01391d11dce406401a836708da1354172803b15be009201dc161117e265a01ac2e50be600142f8800909aa474480c82bf0cd6052427a860f028a223a004c4d5034a4744002806f03ee4064722830f00120f9423285f1006a24fc6b283a702ba34b408b869e806b001403786f9032d002600281a500de072c187800905d2009c8e881f721ce0314074816d1ac9009e0028411034a01bc0138225010603c41728996804f001477384111856135c03080e7087e3ffc51c830f021a17e4002806f01e24d6449f80c2804b157c1d3835a803700141f14017800225aa003c01d0766001c008c0011675001e008801705c62674009800710c206c400088fb00be006a010c01318e1005e4b48001002e001c41581b90026367c00d4017802e06bc0008013000e003c00dd2830f861b940fc4017800e2142008c011002e25a200cc45d10dd0046009801913d6115440c80110002006c17480210b162a3c07889cb1805008622a86b5003a231c34f864508b2402c1d481f28037004c00c89eb098a2b4a00cc2ff0002318a008c0070d6625b426282ff0002004c00e8c63103227ac24a845517da11841d4915f135e21c404990e88003006401e86a100220bfc873811d002621440db83070ea21cfc00080910302025c7fb8b2903aa0a4c01d89888003004400c803d0d420bfc8738013036e0c1c3aa86e7000216e41c880c900b24b1200cc239003a0ecc00892ed00220bfc08e90e71c3a1d3439487550dce004c4398933012a1eac02c824502d1005e1d9801c802300644ac80010b720ecc01283e505c6000435e85930b0e16248c193bb0b722fcc0fb8599002600d400b801b0086086c8f88c05264a004405d80511972009c237929f046e0082028c35d18760762021c2e3023a00048c185b903ee004c0b48ee7086601441ae804320120764023820e80a300042c985b902d2349c0fb85991dc232e4028831306da37c2028ccb907b237ba00bc001057a005a01ac2e30002077c2dc4025802611c42fc82428033000400982e90b724eec8c18a1f0b0e0ecc41a80b700e202fc1804017801208b2005c017000b002c1b4800500160d92002c567010a001400c807300164c6c03680850ace086c0979309004a08bc01a807300da159c0428025059a086c097800b221e1a4c9af402580a201b4039821b025e08f401282ea803301440368073043604bc005801910b608f2012ca8f177d00660368063066a001c03e817100160b8416f81610d121ec411b400580da07dc028801300fa00147548eab1a022e14751400580da01cc02880850bfa036c2b3821b03ee04bc0059309000e004c05980191bfa34147568939004a4bbc43480051cf50066028806d00e6004c58e821b03ee00646818dfb10ce492a00cc06d03ee03040368073010a17f406d8567043607dc097800b2612001c00980b31bee33fc49c802525de21a473a80058e2600149ca8019146901ce03681f700a2001c009807d00e6396c72c8cf11cba16840128b7b1cad01ce028801300fa2c74722806d03ee001c059807300ee341475692a725de49342d087171cf61e9c3ec91f10c5215542b8936102fa04f203bc62300e70144009807d163a01cc03681f701663aa47558d01254e407438c87170fba1f6475190e30cc2206c94384eb08f63a52039c01300da07dc886807d00a201b40fb80131b8e19fc3118e6a80a3001c03b80f300e64f9c873806d03ee004c0288073221901de0288073002601b40fb910d0016029453d90e680a3001c005803108fa1ec407980a50a2e2dc48f791c900e6))) (q (q (ReplayFast.packedGroup 6 0x128426887c90eae001c00286ff12b1001600e8007003e008c155896908be06bc0008015094213443de872902ca0b940148027000a2492013c57f00961fc48a98248803b007c00e8969035e000400a84a109a21efc3f5802b12b20b94013402b803a000400f8007001600d44b4845f10a5001e0118165000e00ec014c2e5000a00c2003c01f003a25a40d78001002a128426887bf0fd60594132895905ca009c0028006804f458416d894900a624f200fc0130046007c15d8026803f25a40008015094200ac22f801f005214ec2f6862a805714e42bd8700803f25a40d78001002a1284268802305761efc3f5816500a6007c16d88e2805325a400080150046117c01480210c5500a625085e50c4619cc03b87008047008c172896d02ca0012011c969035e000400a84a109a21f243ab934f12b10076014801d0556008a00ec01d12d206bc410896c803b0b9400e4029800225a40d78015094213443e0880708be05941f28605050601c438182c10c66031429e875c8047000400a867112d100764b481af0002005425084d10f921d5c97b8958803306ac10f4015806e00a49e983911666259c00a914712b10056001896d00260e4400a88a303520d041b2401584ca1ac41778391000600cc15c896d22c640fc59987510e9a1d3c4b388070fd618ec00a859d0b4207f4301861512ca198c2328962802b115400180e127d24fdc2328964800b0f94038865500ad000e1748003000a01c40558013009e258a002c0ab05ca000c2368005002a011c35b80190cd603c48a482bf1c660a741d3802280331adc3378647000a005400c804709ae14640224015800a000c02386b705ca0e9c16182bf002a135c236899701e219bc547864705a22e1c7f2802b0086158c97c4015800a0b9415f801505c2021a00ac2e90006196c009933f017e35f2002c00305d201c41728015127e0074055800500061adc948846d009203c4150401d85ca00540018fdc800b001400ac00305d2030a002c0050d6e071c49f400580061adc002818b02561b2a002c005054a03c4001899b1352011c17480ab05ca0e9c71e846d005900163088005000611b454c8c630099001600290e70d6e071a002c6b7038e42ac002851703ba00740a18014803b000c32d401583ee031472b830d1c950016855860b0bf6000e05582e5002a000c8738013003a3f5a001c047002a0b841d380ab05ca178c15f800300822d740028425077a00e2002c0150d6e0b94023800505860b840a085f309ae089c022c2c3057e077414d8631008901068f8804108ca021a020cc3500f5005602386b701560e9c02080151f3d01060558041008e0e9c05586b705d215247cf40498cde14b43d2404781560da2020c6b713362a3c215897d0131002e57c800a807b0ae422e811b036646bc8178a26803f239400f919f11150006000896a80670004037402b80020182014c001008d008e000859680430004522401f8002010200ec0011199006e00088f6803300049d84003803201c42108369084200745248a9b0036026c0a08f4508320f9468480130006007c0fb8b40803f37646799115039e1c4c3c98e651c7e154c8ed8e61085e299a00ec14108420f9400c803d1536004c7a28ec3039e1c4c7e89115044e3b84639801d1bdd006e00c803d028210847a283e501fa178c1558a9b0026000c00d831b0eca1c7400f8c750f7639da00fcd09084212cc0a08f4508320f9407e85e3055600842608ee1003e3a52010cd09084212cc20c83e5028231e47a9801f82c63b0c04d8c6e803739ac0c48c72803305dc0ba82e3190e041c2108141057e12f41b48367010a27e4033401180021532003c001000d002e0008068800f24949b280308007001c0058c81000601b40fb801107ca107488a8e6c8023002c6408007000601b40fb80a70031000e74f800b1902007c73680031d52006c74f801f002239b200fc01f1d5a002c640800700da475c0fb819f1d2d007e200800b1902096c88a400b80163aa400f8e9f003600440058059018e006200fc0071a123ab4681801f001601640638ea90f76006438d86df00423a041ae80d501123552010c00b000e01640638019083a340c74982fd1c5d006e3108eac802347bc003400b8016298c736400b800214dc4b5800723fe3a7c28a8ea500160e442d487ef0e7e0e7474b8bf707ca153410480b503ee37ec73c8199256a25ca005d1ff00660354263802304d2002a003c011000e3aa46c1801b1cda050494d8eac800f001c29b93810036006200ecc4715a9006e6c18007190204ec74f8ea51a0605bc00d80c71d26295474b840f003a102c03a8eac803b001c0638e93002232046c18ba100c6391c07c8226803700040088d83000e32040a08ead02763a7c2a681f7015a1c4c38d87670de2004405a810502823ab40108d828023396c6c1800702723202003cd8300da001c74f80111d52006c3148e5a8037360c0148fff1bf601b40038e9f00223aa400e801b1cf207dc81c81090e25007603681f7003900460fb8003185e39b2003c00700060042003c06d03ee360c00387650e3a01ca003cd8300da07dc003801b00a2474475680ad0e261c6c3b386f10092008673c8dfb205a10bc06f8d031d4a28f474b401d9cda44540c98e6c802301b40fb8018800f39b46c1802b20263ab40d28ea9164a) (ReplayFast.packedGroup 4 0x1423182e3002e128c0138009123d001615e896908c600141718016800b25a423184a3000a00044b48015010100160048005000200544b480071231005e0048001002a25a404088988013002400b82e3003625a425188a28037005c172896c802f000400a895904ca002e4078968801325a4000801b05b6002c004801705c623cc4718969000201f4445401792d204c4000400b801225a400087350f921d5c172895918c64562004c009000245844ac826500150026004801712920b944b480010037441c4ac401792d2000439a80090f921d5c00a916312b20b6c49e82e30e1a2272004c969000208fc0028015000f4b2430282f30e6a1efc3f587c1100e1cfc37b87bd0d5e118c15992b512be133412f92bd0b8e037429d811f0e4a1f7439c85ef04e600fc8df40058012001c000801512d200744ac81bb09a21f243ab8005004a0a248ac4005800a0b7c00282e9003a25644b4801b002e00c200dc00500360ba400489690002005400e8959037613443e4875704ca4564157800b129215dc035401b92d200744ac80090002005400d8c63103100761718005800a228a003c007001325a424f800512da0ba44514007800208fc00a8969000e25640a190e0800f000400a896908be132c3de8729000a0b8c8418008800b25a40d78001002a)) (q (ReplayFast.packedGroup 3 0x1e01b800712c2025c000857d00121ac41328015036e0bbc17f90e722b243a43a985db0b5601543a887550e9a017402d853b0a7215a43d0878321ee01e401e91e10ed218dc006871080130014001896c800f00dc0008265002a00bc002c037001200140a1895900020054005400585ca25b400989690002005400b857f05c6001480287bd0e5201fa002c001002e15fc002801312d21abc00a888b000e1cb43fa8249049e16b200bc009002e0b8c44c4017800a25a4251800911b2004c02f8082800f000400a89690f8a40144514005801225a400082e3000a097444c82db00fa246a002c001002a25a494187bd0e52) (q (ReplayFast.packedGroup 1 0x16002800712b22a642328929061e0af416d82e3128a0024351803712c225044c588a31296025c2be82f30031000e005800500060f94032400b8bd2) (ReplayFast.packedGroup 0 0x10006258c01b800500420044007816b11cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30807 : (runProg 6 (evenMask 217) (s30807,get4 s30807 0) p30807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h70 h76 h82 h88 h90 h100 h102 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u86 := (R (R (R (R (R Z5330 u22 22) u26 26) u36 36) u90 90) u100 100)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have u85 := (R (R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88) u118 118)
  have u94 := (R (R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88) u118 118)
  have u30 := (R u94 Z1500 94)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s30807 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,Z5870,Z977,Z977⟩,⟨Z2150,(R Z6667 u118 118),Z2150,Z2150⟩,⟨(R u63 (R u60 Z3019 60) 63),Z7333,(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4891,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R Z1287 u81 81),(R Z6076 u70 70),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2338,(R (R Z6804 u88 88) u118 118),Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z5269 u36 36) u100 100),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1627 u30 30),(R Z6361 u88 88),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2543 49),(R (R Z6956 u70 70) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,Z7668,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5580 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,Z6548,Z2015,Z2015⟩,⟨(R u63 Z2820 63),(R Z7092 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3684,(R Z7823 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z5982,Z1016,Z1016⟩,⟨Z2182,(R Z6690 u110 110),Z2182,Z2182⟩,⟨(R u60 Z3085 60),Z7378,(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5104 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,(R Z6099 u70 70),Z1388,Z1388⟩,⟨Z2361,Z6847,Z2361,Z2361⟩,⟨Z3264,(R Z7560 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5427 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1757 102),(R (R Z6387 u88 88) u110 110),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2610 49),(R Z6996 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7685 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z754 79),Z5726,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2054 u38 38),Z6576,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2871,Z7131,Z2871,Z2871⟩,⟨Z3719,(R Z7842 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4802,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1135,(R Z6015 u110 110),Z1135,Z1135⟩,⟨Z2219,(R Z6713 u70 70),Z2219,Z2219⟩,⟨(R u127 Z3151 127),(R Z7494 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z367,(R (R Z5156 u36 36) u100 100),Z367,Z367⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6147,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6879 u110 110) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u124 124),Z7604,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u12 Z585 12),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨Z2680,(R Z7019 u70 70),Z2680,Z2680⟩,⟨Z3578,(R Z7763 u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5774 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2102,Z6611,Z2102,Z2102⟩,⟨Z2912,(R Z7150 u118 118),Z2912,Z2912⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4849 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1200,(R (R Z6048 u70 70) u88 88),Z1200,Z1200⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6765 u88 88),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3194,(R Z7523 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5222 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z6244,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2505,(R (R Z6918 u70 70) u88 88),Z2505,Z2505⟩,⟨Z3380,Z7649,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z6476,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u113 (R u85 Z2739 85) 113),Z7056,(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,⟨Z3637,Z7800,Z3637,Z3637⟩⟩,⟨⟨Z950,Z5825,Z950,Z950⟩,⟨(R Z2134 u97 97),Z6635,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2961,Z7166,Z2961,Z2961⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3861,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u18 Z982 18),Z5934,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2154,(R Z6674 u110 110),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7339 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4902,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1350,(R Z6081 u70 70),Z1350,Z1350⟩,⟨(R Z2342 u110 110),Z6819,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3252 127),(R (R Z7548 u88 88) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z503,(R (R Z5273 u36 36) u100 100),Z503,Z503⟩,⟨(R u94 Z1644 94),(R Z6367 u88 88),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2547 49),(R Z6970 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,Z7672,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5609 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2025,(R Z6555 u110 110),Z2025,Z2025⟩,⟨(R u127 Z2840 127),Z7102,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3690,(R Z7827 u110 110),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4757,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1020 u82 82),Z5994,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2186,(R (R Z6695 u110 110) u118 118),Z2186,Z2186⟩,⟨(R u60 Z3091 60),Z7382,(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5109 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R Z6116 u88 88),Z1393,Z1393⟩,⟨(R Z2370 u38 38),Z6862,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 (R u60 Z3269 60) 63),(R (R Z7564 u88 88) u118 118),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5458,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6395 u88 88) u118 118),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2624 113),(R Z7004 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7739 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5751,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u102 Z2059 102),(R Z6588 u110 110),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2882,(R Z7135 u118 118),Z2882,Z2882⟩,⟨Z3735,(R Z7846 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4812,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z6020,Z1154,Z1154⟩,⟨Z2230,(R Z6724 u70 70),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z7500 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z378,Z5174,Z378,Z378⟩,⟨(R Z1470 u30 30),Z6152,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2470,(R Z6883 u118 118),Z2470,Z2470⟩,⟨Z3322,Z7615,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5520 u26 26) u90 90),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6446,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2696 u100 100),(R (R Z7025 u70 70) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3596,Z7771,Z3596,Z3596⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5780 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2108 u33 33),Z6618,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2930 49),(R Z7154 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4858,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),(R Z6054 u70 70),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6774,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3201 u30 30),(R (R Z7527 u88 88) u110 110),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5228 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6263,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2515 49),(R Z6927 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3403,Z7653,Z3403,Z3403⟩⟩,⟨⟨Z678,(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),Z678,Z678⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118),(R Z6487 u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118)⟩,⟨Z2755,Z7063,Z2755,Z2755⟩,⟨Z3644,(R Z7808 u110 110),Z3644,Z3644⟩⟩,⟨⟨Z961,Z5836,Z961,Z961⟩,⟨Z2138,Z6643,Z2138,Z2138⟩,⟨(R u60 Z2976 60),Z7171,(R u60 Z2976 60),(R u60 Z2976 60)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z986 18),(R Z5955 u70 70),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2165,Z6680,Z2165,Z2165⟩,⟨(R u127 Z3063 127),Z7357,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z5066,Z300,Z300⟩,⟨Z1364,(R (R Z6087 u70 70) u110 110),Z1364,Z1364⟩,⟨Z2347,(R Z6825 u110 110),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R Z7552 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5297,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1712,(R Z6373 u88 88),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6975 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3467,Z7677,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5669 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2030,(R Z6563 u118 118),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z7110,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3696,Z7831,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 (R u85 Z1052 85) 86),Z6000,(R u86 (R u85 Z1052 85) 86),(R u86 (R u85 Z1052 85) 86)⟩,⟨Z2191,(R Z6702 u118 118),Z2191,Z2191⟩,⟨(R u60 Z3095 60),(R Z7388 u110 110),(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩,⟨⟨Z349,(R (R Z5114 u26 26) u90 90),Z349,Z349⟩,⟨(R u12 Z1402 12),Z6131,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2374 u38 38),(R Z6867 u118 118),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3273 63),Z7571,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5466 u36 36) u100 100),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1791 u33 33),Z6410,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2635 113),(R Z7010 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,(R Z7755 u110 110),Z3546,Z3546⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5764 u36 36) u100 100),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2066,(R Z6595 u118 118),Z2066,Z2066⟩,⟨Z2891,Z7139,Z2891,Z2891⟩,⟨Z3743,(R (R Z7851 u110 110) u118 118),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),Z6027,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2240,(R Z6730 u70 70),Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R Z7505 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z401 u70 70),Z5186,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u94 Z1480 94),Z6160,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2478,(R Z6892 u70 70),Z2478,Z2478⟩,⟨Z3352,Z7626,Z3352,Z3352⟩⟩,⟨⟨Z643,(R (R Z5527 u26 26) u90 90),Z643,Z643⟩,⟨(R u102 Z1900 102),Z6456,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2700,(R (R Z7029 u70 70) u118 118),Z2700,Z2700⟩,⟨Z3616,Z7782,Z3616,Z3616⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R Z5787 u36 36) u100 100),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z2115,(R Z6623 u118 118),Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z7158,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4863 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6066 u70 70),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6794 u88 88),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3233 63),(R Z7532 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5232 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6280 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z7658 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5562 u26 26) u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1989,Z6534,Z1989,Z1989⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7083 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3651,(R Z7812 u110 110),Z3651,Z3651⟩⟩,⟨⟨(R Z966 u81 81),Z5846,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2142,Z6651,Z2142,Z2142⟩,⟨Z2997,(R Z7311 u88 88),Z2997,Z2997⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z990,Z5968,Z990,Z990⟩,⟨Z2172,(R Z6684 u118 118),Z2172,Z2172⟩,⟨(R u60 Z3075 60),Z7372,(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5088 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,(R Z6092 u70 70),Z1371,Z1371⟩,⟨Z2354,Z6842,Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R Z7556 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5418 u26 26) u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6382 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6979 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3493,Z7681,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5711 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,Z6570,Z2050,Z2050⟩,⟨Z2859,(R Z7114 u110 110),Z2859,Z2859⟩,⟨Z3703,Z7836,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R u85 Z1059 85) 86),Z6010,(R u86 (R u85 Z1059 85) 86),(R u86 (R u85 Z1059 85) 86)⟩,⟨Z2212,Z6707,Z2212,Z2212⟩,⟨(R u63 Z3126 63),(R Z7394 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z359,(R (R Z5151 u36 36) u100 100),Z359,Z359⟩,⟨(R u60 (R u12 Z1413 12) 60),Z6137,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6873,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7593 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u12 Z579 12),Z5505,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6422,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u60 Z2652 60),(R Z7015 u70 70),(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3559,(R Z7759 u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5769 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2076,Z6607,Z2076,Z2076⟩,⟨(R (R Z2908 u88 88) u118 118),Z7144,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3749⟩⟩,⟨⟨⟨Z141,(R (R Z4822 u26 26) u90 90),Z141,Z141⟩,⟨Z1190,(R Z6040 u70 70),Z1190,Z1190⟩,⟨(R u60 Z2248 60),Z6743,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3183,(R Z7509 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5208 u26 26) u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u85 Z1493 85),(R Z6164 u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2501 u110 110),(R Z6896 u70 70),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3373,Z7643,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1911,Z6466,Z1911,Z1911⟩,⟨(R u49 Z2712 49),(R (R Z7033 u70 70) u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3620,(R Z7789 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z940 u17 17),Z5820,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2128,Z6629,Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z7162,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4877,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6071 u70 70),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2302,(R Z6800 u88 88),Z2302,Z2302⟩,⟨(R u63 Z3241 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5248 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6292,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6952 u70 70) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R Z7663 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5569 u26 26) u90 90),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2004,Z6539,Z2004,Z2004⟩,⟨(R u63 Z2808 63),(R Z7088 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,(R Z7819 u110 110),Z3666,Z3666⟩⟩,⟨⟨(R u18 Z971 18),Z5859,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2146,(R Z6659 u110 110),Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7317 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z5882,Z979,Z979⟩,⟨Z2151,(R Z6668 u118 118),Z2151,Z2151⟩,⟨(R u63 (R u60 Z3024 60) 63),Z7335,(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4894,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R Z6077 u70 70),Z1341,Z1341⟩,⟨Z2339,(R Z6805 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R Z7545 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5270 u36 36) u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1629 u30 30),(R Z6362 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2544 49),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z7669 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5581 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2016,Z6551,Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R (R Z7093 u88 88) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7824,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5990,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2183 u110 110),(R Z6691 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u60 Z3086 60),(R Z7379 u110 110),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,(R Z6100 u70 70),Z1389,Z1389⟩,⟨Z2364,Z6858,Z2364,Z2364⟩,⟨(R u63 (R u60 Z3265 60) 63),(R (R Z7561 u88 88) u110 110),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5428 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6388 u88 88) u110 110),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2621 113),(R Z6998 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,Z7686,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z755 79),Z5729,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2055 u36 36),Z6579,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2872,Z7132,Z2872,Z2872⟩,⟨Z3721,(R Z7843 u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4803 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,(R Z6016 u110 110),Z1136,Z1136⟩,⟨Z2223,(R (R Z6717 u70 70) u88 88),Z2223,Z2223⟩,⟨(R u127 Z3152 127),(R Z7496 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z369,Z5166,Z369,Z369⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z6148,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6880 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7611,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5514 u26 26) u90 90),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1885,(R Z6442 u118 118),Z1885,Z1885⟩,⟨Z2686,(R (R Z7020 u70 70) u118 118),Z2686,Z2686⟩,⟨Z3589,(R Z7765 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5775 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2104 u33 33),Z6612,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2917 49),Z7151,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3761⟩⟩,⟨⟨⟨Z173,Z4853,Z173,Z173⟩,⟨Z1201,(R Z6050 u70 70),Z1201,Z1201⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6767,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3198,(R Z7524 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5223 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6246,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2510 49),(R Z6920 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R Z7650 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z669,(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),Z669,Z669⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z6479 u110 110),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u113 Z2743 113),Z7060,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7803,Z3639,Z3639⟩⟩,⟨⟨Z951,Z5827,Z951,Z951⟩,⟨(R Z2135 u97 97),Z6636,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2965,(R Z7167 u110 110),Z2965,Z2965⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z983 18),(R Z5938 u110 110),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2155,(R Z6675 u110 110),Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z7340,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5059 u26 26) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1355,(R Z6082 u70 70),Z1355,Z1355⟩,⟨(R Z2343 u110 110),Z6821,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3253 127),(R Z7549 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5274 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 Z1645 94),(R Z6368 u88 88),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6972 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3463,Z7673,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5611 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2027,(R Z6556 u110 110),Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z7106,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3691,(R (R Z7828 u110 110) u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4758 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1021 u88 88),Z5995,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2187 u110 110),(R (R Z6696 u110 110) u118 118),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u60 Z3092 60),Z7383,(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5110 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨Z2371,Z6864,Z2371,Z2371⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7565 u88 88),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5461,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6396 u88 88) u118 118),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z7005 u70 70) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,Z7747,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5761 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z2060 102),Z6591,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2883,Z7136,Z2883,Z2883⟩,⟨Z3739,Z7847,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4813 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1155 u21 21),(R Z6022 u118 118),(R Z1155 u21 21),(R Z1155 u21 21)⟩,⟨Z2236,(R Z6726 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R Z7502 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z386,Z5177,Z386,Z386⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z6155 u110 110),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨Z2475,(R (R Z6887 u70 70) u88 88),Z2475,Z2475⟩,⟨Z3324,(R Z7616 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6447,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7026 u70 70),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3613,(R Z7772 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R Z5782 u36 36) u100 100),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z2110,Z6619,Z2110,Z2110⟩,⟨(R u49 Z2932 49),Z7155,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4860 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1208 u22 22),(R Z6062 u70 70),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6776,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u94 Z3210 94),(R Z7528 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5229 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6272,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2518 49),(R (R Z6928 u70 70) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z7654,Z3412,Z3412⟩⟩,⟨⟨Z680,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),Z680,Z680⟩,⟨Z1977,Z6490,Z1977,Z1977⟩,⟨(R Z2774 u38 38),(R Z7064 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3645,Z7809,Z3645,Z3645⟩⟩,⟨⟨Z962,Z5838,Z962,Z962⟩,⟨Z2139,Z6644,Z2139,Z2139⟩,⟨(R u60 Z2977 60),(R Z7172 u118 118),(R u60 Z2977 60),(R u60 Z2977 60)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,Z5958,Z987,Z987⟩,⟨Z2166,(R Z6681 u118 118),Z2166,Z2166⟩,⟨(R Z3068 u124 124),(R Z7358 u110 110),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z302 15),Z5068,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1366,(R (R Z6088 u70 70) u110 110),Z1366,Z1366⟩,⟨Z2349,Z6826,Z2349,Z2349⟩,⟨(R u127 Z3257 127),(R (R Z7553 u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z510 u90 90),Z5299,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6374 u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2569 113),(R Z6976 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,(R Z7678 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),Z5683,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2038,(R Z6564 u118 118),Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z7111,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R Z7832 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u85 Z1053 85) 86),Z6003,(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,⟨Z2203,(R Z6703 u118 118),Z2203,Z2203⟩,⟨(R u60 Z3096 60),Z7389,(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨Z353,(R (R Z5138 u36 36) u100 100),Z353,Z353⟩,⟨(R u60 (R u12 Z1404 12) 60),Z6132,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨Z2401,Z6868,Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z7573,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5469 u36 36) u100 100),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1808,Z6414,Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R Z7011 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,Z7756,Z3547,Z3547⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5765 u36 36) u100 100),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u102 Z2070 102),(R Z6596 u118 118),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2902,Z7140,Z2902,Z2902⟩,⟨Z3745,(R Z7852 u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4818 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R Z6031 u70 70),Z1187,Z1187⟩,⟨Z2241,(R Z6734 u88 88),Z2241,Z2241⟩,⟨Z3175,(R Z7506 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z5187,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z6161 u118 118),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2479,(R Z6893 u70 70),Z2479,Z2479⟩,⟨Z3357,(R Z7629 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5528 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1901 102),Z6458,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2701 49),(R Z7030 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3617,(R Z7783 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z5817,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2116,Z6625,Z2116,Z2116⟩,⟨(R u113 Z2946 113),(R Z7159 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩,⟨⟨⟨Z194,(R (R Z4864 u36 36) u100 100),Z194,Z194⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6067 u70 70),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2295,(R Z6796 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7534 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5234 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6284,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6949 u70 70) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7659,Z3420,Z3420⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5566 u26 26) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1990,Z6535,Z1990,Z1990⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7085 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3661,(R Z7814 u110 110),Z3661,Z3661⟩⟩,⟨⟨(R Z967 u81 81),Z5849,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2143,Z6652,Z2143,Z2143⟩,⟨Z3008,(R Z7313 u88 88),Z3008,Z3008⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R Z5974 u88 88),Z1004,Z1004⟩,⟨Z2176,Z6686,Z2176,Z2176⟩,⟨(R u60 Z3080 60),(R Z7373 u110 110),(R u60 Z3080 60),(R u60 Z3080 60)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5092 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,(R (R Z6094 u70 70) u118 118),Z1375,Z1375⟩,⟨Z2355,Z6843,Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R (R Z7557 u88 88) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5419 u26 26) u90 90),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6383 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2594,(R (R Z6980 u70 70) u118 118),Z2594,Z2594⟩,⟨Z3495,(R Z7682 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5712 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6571,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2860,Z7115,Z2860,Z2860⟩,⟨Z3704,(R Z7837 u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4774 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1065 85),Z6011,(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z2214,Z6708,Z2214,Z2214⟩,⟨(R u63 Z3127 63),(R Z7397 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,(R (R Z5152 u36 36) u100 100),Z364,Z364⟩,⟨(R u60 (R u12 Z1414 12) 60),Z6139,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6874 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),Z7594,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u12 Z580 12),Z5507,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6432,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u60 Z2658 60),(R Z7016 u70 70),(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3572,Z7760,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5770 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2081 u100 100),Z6608,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7146,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4823 u26 26) u90 90),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1191,(R (R Z6045 u70 70) u88 88),Z1191,Z1191⟩,⟨(R u12 Z2249 12),(R Z6744 u110 110),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3185,(R (R Z7510 u88 88) u118 118),Z3185,Z3185⟩⟩,⟨⟨Z406,Z5211,Z406,Z406⟩,⟨(R u94 (R u86 Z1528 86) 94),Z6166,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2502 u110 110),(R (R Z6897 u70 70) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3375,Z7646,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5535 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1923 u97 97),Z6470,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2717 49),(R (R Z7034 u70 70) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3632,(R Z7793 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R Z941 u17 17),Z5822,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2130 u97 97),Z6631,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2955 113),(R Z7163 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4884,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6072 u70 70),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2303,(R Z6801 u88 88),Z2303,Z2303⟩,⟨(R u63 Z3242 63),(R Z7538 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z455,(R (R Z5258 u36 36) u100 100),Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z6953 u70 70) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3439,(R Z7665 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5571 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2006,Z6540,Z2006,Z2006⟩,⟨(R u63 Z2811 63),(R Z7089 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,Z7820,Z3668,Z3668⟩⟩,⟨⟨(R u18 Z972 18),Z5863,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2147,(R Z6660 u110 110),Z2147,Z2147⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7318 u88 88) u118 118),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z5899 u88 88),Z980,Z980⟩,⟨Z2152,Z6671,Z2152,Z2152⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7336,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4897,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1343,(R Z6079 u70 70),Z1343,Z1343⟩,⟨Z2340,Z6806,Z2340,Z2340⟩,⟨(R u127 Z3250 127),(R Z7546 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5271 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1630 u30 30),(R Z6363 u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6958 u70 70) u88 88),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3458,Z7670,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5588 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2022,Z6552,Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R Z7094 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3688,(R Z7825 u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3886,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5991,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2184 u110 110),(R Z6692 u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u60 Z3087 60),Z7380,(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5107 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,Z6107,Z1390,Z1390⟩,⟨Z2367,(R Z6859 u110 110),Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R (R (R Z7562 u88 88) u110 110) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5430 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,(R Z6390 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3503,(R Z7687 u118 118),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z757 79),Z5740,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6584,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2875,(R Z7133 u110 110),Z2875,Z2875⟩,⟨Z3722,(R (R Z7844 u110 110) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4807,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u21 21),Z6018,(R Z1150 u21 21),(R Z1150 u21 21)⟩,⟨Z2224,(R Z6719 u70 70),Z2224,Z2224⟩,⟨(R u127 Z3153 127),(R Z7498 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z372,Z5169,Z372,Z372⟩,⟨Z1447,Z6150,Z1447,Z1447⟩,⟨Z2454,(R Z6881 u118 118),Z2454,Z2454⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z5515 u26 26) u90 90),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6444 u118 118),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7021 u70 70),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3591,(R Z7766 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5778 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2105 u33 33),(R Z6615 u110 110),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2920 49),Z7152,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩⟩,⟨⟨⟨Z179,Z4855,Z179,Z179⟩,⟨Z1202,(R Z6051 u70 70),Z1202,Z1202⟩,⟨Z2269,Z6769,Z2269,Z2269⟩,⟨(R Z3199 u30 30),(R Z7525 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5224 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6255,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2511 49),(R Z6925 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,Z7651,Z3395,Z3395⟩⟩,⟨⟨Z671,(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),Z671,Z671⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118),(R Z6480 u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118)⟩,⟨(R u113 (R u85 Z2744 85) 113),Z7061,(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,⟨Z3641,(R Z7804 u110 110),Z3641,Z3641⟩⟩,⟨⟨Z952,Z5828,Z952,Z952⟩,⟨Z2136,(R Z6639 u110 110),Z2136,Z2136⟩,⟨(R u60 Z2968 60),(R (R Z7168 u110 110) u118 118),(R u60 Z2968 60),(R u60 Z2968 60)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z984 18),Z5942,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2156,(R Z6676 u110 110),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z7341 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5062,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1356,(R Z6083 u70 70),Z1356,Z1356⟩,⟨(R Z2344 u110 110),Z6822,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3254 127),(R (R Z7550 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5276 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u94 Z1648 94),(R Z6370 u88 88),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u49 Z2549 49),(R Z6973 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R Z7674 u110 110),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5613 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2028,Z6559,Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z7108,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3692,(R Z7829 u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4761,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5996,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2188 u110 110),(R Z6699 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u60 Z3093 60),(R Z7384 u110 110),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5111 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u12 Z1400 12),Z6122,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2372 u38 38),(R Z6865 u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z7566 u88 88) u118 118),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R Z562 u76 76),Z5463,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6399 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7752 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5762 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2064,Z6592,Z2064,Z2064⟩,⟨Z2884,Z7137,Z2884,Z2884⟩,⟨Z3741,(R Z7848 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4814 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1167 85),(R Z6023 u118 118),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z2237,(R (R Z6727 u70 70) u110 110),Z2237,Z2237⟩,⟨(R u127 Z3164 127),(R Z7503 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z397,Z5183,Z397,Z397⟩,⟨(R u94 (R u85 Z1478 85) 94),(R Z6156 u110 110),(R u94 (R u85 Z1478 85) 94),(R u94 (R u85 Z1478 85) 94)⟩,⟨Z2476,(R Z6889 u70 70),Z2476,Z2476⟩,⟨Z3325,Z7617,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5524 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1897 u33 33),Z6448,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7027 u70 70) u110 110),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3614,Z7775,Z3614,Z3614⟩⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R Z5783 u36 36) u100 100),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z2112,Z6620,Z2112,Z2112⟩,⟨Z2935,(R Z7156 u118 118),Z2935,Z2935⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4861 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1235,(R Z6063 u70 70),Z1235,Z1235⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6777 u118 118),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u94 Z3216 94),(R (R Z7529 u88 88) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5230 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z6276,Z1553,Z1553⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6931 u70 70),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3415,Z7655,Z3415,Z3415⟩⟩,⟨⟨Z686,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),Z686,Z686⟩,⟨Z1978,Z6491,Z1978,Z1978⟩,⟨(R Z2775 u22 22),(R Z7066 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3647,(R Z7810 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R Z964 u81 81),Z5839,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2140,(R Z6646 u118 118),Z2140,Z2140⟩,⟨(R u60 Z2979 60),(R Z7308 u88 88),(R u60 Z2979 60),(R u60 Z2979 60)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z5959,Z988,Z988⟩,⟨Z2170,(R Z6682 u118 118),Z2170,Z2170⟩,⟨(R u60 Z3073 60),(R Z7360 u118 118),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u15 Z308 15),Z5069,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z6090 u70 70),Z1369,Z1369⟩,⟨Z2351,(R Z6827 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3258 127),(R Z7554 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5307,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6379 u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2570 113),(R Z6977 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,Z7679,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5709 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2039,Z6567,Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z7112,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3699,(R Z7833 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4769,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u86 (R u85 Z1057 85) 86),Z6006,(R u86 (R u85 Z1057 85) 86),(R u86 (R u85 Z1057 85) 86)⟩,⟨Z2204,(R Z6704 u118 118),Z2204,Z2204⟩,⟨(R u60 Z3097 60),(R Z7390 u118 118),(R u60 Z3097 60),(R u60 Z3097 60)⟩⟩,⟨⟨Z354,Z5144,Z354,Z354⟩,⟨(R u12 Z1411 12),Z6135,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6870 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z7575,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z5470 u36 36) u100 100),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1809,Z6416,Z1809,Z1809⟩,⟨Z2645,(R (R Z7012 u70 70) u110 110),Z2645,Z2645⟩,⟨Z3553,(R Z7757 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5767 u36 36) u100 100),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u102 Z2071 102),Z6599,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2906 u118 118),(R Z7141 u110 110),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4819 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,(R Z6032 u70 70),Z1188,Z1188⟩,⟨Z2242,Z6736,Z2242,Z2242⟩,⟨Z3177,(R Z7507 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5189,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u85 Z1490 85),(R Z6162 u118 118),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2497,(R Z6894 u70 70),Z2497,Z2497⟩,⟨Z3359,Z7631,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5529 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1905 102),Z6461,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2705 49),(R (R Z7031 u70 70) u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3618,Z7786,Z3618,Z3618⟩⟩,⟨⟨Z917,Z5818,Z917,Z917⟩,⟨Z2121,Z6627,Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z7160,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4865 u36 36) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1274,(R Z6068 u70 70),Z1274,Z1274⟩,⟨Z2300,(R Z6797 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R (R Z7535 u88 88) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5237 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6288 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6950 u70 70) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z7661,Z3432,Z3432⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5567 u26 26) u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2001,Z6536,Z2001,Z2001⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7086 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3663,(R Z7817 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R Z969 u81 81),Z5853,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2144,Z6655,Z2144,Z2144⟩,⟨(R Z3012 u124 124),(R Z7315 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R Z5975 u88 88),Z1005,Z1005⟩,⟨Z2177,Z6687,Z2177,Z2177⟩,⟨(R u60 Z3082 60),Z7376,(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5102 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R (R Z6095 u70 70) u118 118),Z1376,Z1376⟩,⟨Z2358,(R Z6844 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3262 127),(R Z7558 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5420 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1755 102),(R Z6384 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2597 49),(R Z6981 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R (R Z7683 u110 110) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5713 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6574,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2865,(R Z7116 u118 118),Z2865,Z2865⟩,⟨Z3706,(R (R Z7838 u110 110) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4777,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1075 u81 81) 85),Z6012,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z2217,(R Z6711 u118 118),Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R Z7489 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z365,(R (R Z5153 u36 36) u100 100),Z365,Z365⟩,⟨Z1425,Z6140,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6875,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7595 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5509 u26 26) u90 90),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6436 u110 110),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u60 Z2665 60),(R Z7017 u70 70),(R u60 Z2665 60),(R u60 Z2665 60)⟩,⟨Z3574,(R Z7761 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5771 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z6609,Z2083,Z2083⟩,⟨(R Z2910 u88 88),Z7147,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4825 u26 26) u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1192,(R (R Z6046 u70 70) u88 88),Z1192,Z1192⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6746 u118 118),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3189,(R Z7511 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5212 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1530 94),Z6167,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2503 u110 110),(R (R Z6899 u70 70) u118 118),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3376,Z7647,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5538 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1951 102),Z6472,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2724 u21 21),(R (R Z7036 u70 70) u118 118),(R Z2724 u21 21),(R Z2724 u21 21)⟩,⟨Z3633,(R Z7796 u118 118),Z3633,Z3633⟩⟩,⟨⟨Z948,Z5823,Z948,Z948⟩,⟨(R Z2131 u97 97),Z6633,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2956 113),Z7164,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3806⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4888,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6074 u70 70),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2318,(R (R Z6802 u88 88) u110 110),Z2318,Z2318⟩,⟨(R u63 Z3245 63),(R Z7541 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z459,Z5264,Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6352 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R (R Z6954 u70 70) u88 88),Z2541,Z2541⟩,⟨Z3449,Z7666,Z3449,Z3449⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5577 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2007,Z6543,Z2007,Z2007⟩,⟨(R u63 Z2814 63),(R Z7090 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7821 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u18 Z973 18),Z5865,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2148,Z6663,Z2148,Z2148⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7319 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z981 18),Z5915,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2153,Z6672,Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z7338,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4900,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1349,(R Z6080 u70 70),Z1349,Z1349⟩,⟨Z2341,Z6817,Z2341,Z2341⟩,⟨(R u127 Z3251 127),(R Z7547 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z492,(R (R Z5272 u36 36) u100 100),Z492,Z492⟩,⟨Z1631,(R Z6366 u88 88),Z1631,Z1631⟩,⟨(R u49 Z2546 49),(R Z6961 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,(R Z7671 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5598 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2024,(R Z6554 u110 110),Z2024,Z2024⟩,⟨(R u127 Z2837 127),Z7097,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3689,Z7826,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4754 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5992,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2185 u110 110),(R (R Z6694 u110 110) u118 118),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u60 Z3089 60),(R Z7381 u118 118),(R u60 Z3089 60),(R u60 Z3089 60)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5108 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z6108,Z1392,Z1392⟩,⟨(R Z2369 u38 38),(R Z6861 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3268 63),(R (R Z7563 u88 88) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5454 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1783,(R (R Z6394 u88 88) u118 118),Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R Z7003 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7736,Z3505,Z3505⟩⟩,⟨⟨Z758,Z5749,Z758,Z758⟩,⟨(R u102 Z2058 102),(R Z6587 u110 110),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2878,Z7134,Z2878,Z2878⟩,⟨Z3724,(R Z7845 u110 110),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u21 21),Z6019,(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨Z2229,(R Z6721 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z377,Z5173,Z377,Z377⟩,⟨Z1466,Z6151,Z1466,Z1466⟩,⟨Z2465,Z6882,Z2465,Z2465⟩,⟨Z3320,(R Z7614 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5518 u26 26) u90 90),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6445,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2695 u124 124),(R (R Z7023 u70 70) u110 110),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3595,(R Z7768 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5779 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2107 u33 33),(R Z6616 u110 110),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2921 49),Z7153,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4856,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1203 u22 22),(R Z6052 u70 70),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6772,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R Z3200 u30 30),(R Z7526 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z429,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),Z429,Z429⟩,⟨(R u94 Z1542 94),Z6256,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2514 49),(R Z6926 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z7652,Z3397,Z3397⟩⟩,⟨⟨Z676,(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),Z676,Z676⟩,⟨(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118),Z6484,(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118)⟩,⟨(R u113 (R u85 Z2745 85) 113),Z7062,(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,⟨Z3642,Z7807,Z3642,Z3642⟩⟩,⟨⟨Z960,Z5829,Z960,Z960⟩,⟨Z2137,(R Z6640 u110 110),Z2137,Z2137⟩,⟨Z2971,(R Z7169 u110 110),Z2971,Z2971⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z985 18),(R Z5954 u70 70),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2164,Z6679,Z2164,Z2164⟩,⟨(R u127 Z3062 127),Z7342,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5063 u36 36) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1363,(R Z6084 u70 70),Z1363,Z1363⟩,⟨(R Z2345 u110 110),Z6824,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3255 127),(R Z7551 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5294,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1657 u88 88),(R Z6371 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6974 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3465,(R Z7676 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5668 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2029,Z6560,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z7109,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3694,(R Z7830 u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 (R u85 Z1051 85) 86),Z5999,(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,⟨Z2189,(R Z6700 u110 110),Z2189,Z2189⟩,⟨(R u60 Z3094 60),(R Z7386 u118 118),(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5112 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u60 Z1401 60),Z6130,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R Z2373 u38 38),Z6866,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3272 63),Z7568,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5465 u36 36) u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6400 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2634 113),(R Z7008 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,Z7754,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5763 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2065,(R Z6594 u118 118),Z2065,Z2065⟩,⟨Z2885,Z7138,Z2885,Z2885⟩,⟨Z3742,(R (R Z7849 u110 110) u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4815 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1168 85),Z6026,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2238,(R (R Z6729 u70 70) u118 118),Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R Z7504 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5184,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u94 Z1479 94),Z6159,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2477,(R Z6891 u70 70),Z2477,Z2477⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5526 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1899 102),Z6455,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7028 u70 70),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3615,Z7781,Z3615,Z3615⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5785 u36 36) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2113,(R Z6622 u118 118),Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z7157,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4862 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z6064 u70 70),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6793 u88 88),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7530 u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5231 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6279 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6946 u70 70) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7656 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z689,(R (R Z5559 u26 26) u90 90),Z689,Z689⟩,⟨Z1984,Z6492,Z1984,Z1984⟩,⟨(R (R Z2776 u22 22) u38 38),Z7067,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3649,Z7811,Z3649,Z3649⟩⟩,⟨⟨(R Z965 u81 81),Z5843,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2141,(R Z6647 u118 118),Z2141,Z2141⟩,⟨(R Z2990 u26 26),(R Z7310 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3879,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z989,Z5960,Z989,Z989⟩,⟨Z2171,(R Z6683 u118 118),Z2171,Z2171⟩,⟨(R u60 Z3074 60),Z7361,(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩,⟨⟨(R u15 Z309 15),Z5072,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R Z6091 u70 70),Z1370,Z1370⟩,⟨Z2352,Z6828,Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,Z5309,Z512,Z512⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6380 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2575 113),(R (R Z6978 u70 70) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7680 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5710 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2040,Z6568,Z2040,Z2040⟩,⟨Z2855,Z7113,Z2855,Z2855⟩,⟨Z3701,(R Z7835 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4770 u26 26) u90 90),Z88,Z88⟩,⟨(R u86 (R u85 Z1058 85) 86),Z6008,(R u86 (R u85 Z1058 85) 86),(R u86 (R u85 Z1058 85) 86)⟩,⟨Z2210,Z6706,Z2210,Z2210⟩,⟨(R u63 Z3125 63),Z7391,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z356,(R (R Z5149 u36 36) u100 100),Z356,Z356⟩,⟨(R u60 Z1412 60),Z6136,(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6872 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7577,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u12 Z578 12),Z5496,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6418,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2647,(R (R Z7014 u70 70) u118 118),Z2647,Z2647⟩,⟨Z3555,Z7758,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5768 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2072 102),Z6600,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7143 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3747⟩⟩,⟨⟨⟨Z139,(R (R Z4820 u26 26) u90 90),Z139,Z139⟩,⟨Z1189,(R Z6039 u70 70),Z1189,Z1189⟩,⟨(R u60 Z2245 60),Z6742,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3182,(R (R Z7508 u88 88) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R Z404 u88 88),Z5191,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u85 Z1491 85),(R Z6163 u118 118),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2498,(R Z6895 u70 70),Z2498,Z2498⟩,⟨Z3372,(R Z7632 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5531 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1906 102),Z6465,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2706 49),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R Z7787 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R Z939 u17 17),Z5819,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2125,Z6628,Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z7161 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4867 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1277,(R Z6070 u70 70),Z1277,Z1277⟩,⟨Z2301,(R Z6799 u88 88),Z2301,Z2301⟩,⟨(R u63 Z3239 63),(R Z7536 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z450 65),Z5243,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6291,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z6951 u70 70) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7662,Z3434,Z3434⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5568 u26 26) u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2002,Z6538,Z2002,Z2002⟩,⟨Z2806,(R Z7087 u88 88),Z2806,Z2806⟩,⟨Z3665,Z7818,Z3665,Z3665⟩⟩,⟨⟨Z970,Z5854,Z970,Z970⟩,⟨Z2145,Z6656,Z2145,Z2145⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7316 u88 88) u110 110),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3883,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1006,Z5978,Z1006,Z1006⟩,⟨Z2178,Z6688,Z2178,Z2178⟩,⟨(R u60 Z3084 60),Z7377,(R u60 Z3084 60),(R u60 Z3084 60)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5103 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,(R (R Z6096 u70 70) u118 118),Z1382,Z1382⟩,⟨Z2360,(R Z6846 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3263 127),(R (R Z7559 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u102 Z1756 102),(R (R Z6386 u88 88) u110 110),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2598 49),(R Z6995 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7684 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5714 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6575,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2870,Z7117,Z2870,Z2870⟩,⟨Z3716,(R Z7839 u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4781,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,(R Z6014 u110 110),Z1129,Z1129⟩,⟨Z2218,(R Z6712 u118 118),Z2218,Z2218⟩,⟨(R u63 Z3140 63),(R Z7491 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z366,(R (R Z5154 u36 36) u100 100),Z366,Z366⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6143,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6876 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),Z7596,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u12 Z584 12),(R (R Z5510 u26 26) u90 90),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R Z1817 u97 97),Z6438,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2670 u36 36),(R (R Z7018 u70 70) u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3575,Z7762,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5773 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2084,Z6610,Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7148 u110 110),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4827,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1199,(R (R Z6047 u70 70) u88 88),Z1199,Z1199⟩,⟨(R u60 Z2254 60),Z6747,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3191,(R Z7522 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u1 Z415 1),Z5219,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z6168,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2504 u110 110),(R Z6900 u70 70),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3378,(R Z7648 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5539 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6474,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u113 Z2738 113),(R Z7054 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,Z7798,Z3635,Z3635⟩⟩,⟨⟨Z949,Z5824,Z949,Z949⟩,⟨(R Z2133 u97 97),Z6634,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2958 113),(R Z7165 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4890,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6075 u70 70),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2319,(R Z6803 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R (R Z7542 u88 88) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u12 Z460 12),Z5265,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1606,(R Z6354 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2542 49),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,Z7667,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5578 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2009,Z6547,Z2009,Z2009⟩,⟨(R u63 Z2815 63),(R (R Z7091 u88 88) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,Z7822,Z3680,Z3680⟩⟩,⟨⟨(R u18 Z974 18),Z5867,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2149,Z6664,Z2149,Z2149⟩,⟨Z3018,Z7331,Z3018,Z3018⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30807 ok30807)
