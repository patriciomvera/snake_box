import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180221) (lf 990866690986606600) (lf 57349)) (node (lf 1826967) (lf 79168327057424) (lf 882796790993518630) (lf 1826967)) (node (lf 105565801365660) (lf 16107044940) (lf 105565801365660) (lf 105565801365660)) (node (lf 1810525) (lf 1004393987374891044) (lf 1810525) (lf 1810525))) (node (node (lf 79790579942186610048679940) (lf 3408159) (lf 882782497342357516) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 92365419511832) (lf 1062960569982206000) (lf 31339370061863)) (node (lf 581641) (lf 116553870311476) (lf 581641) (lf 581641)) (node (lf 7047258181) (lf 105015977410608) (lf 7047258181) (lf 7047258181))) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 6936777493816350752788) (lf 82209907429036952849072140)) (node (lf 62126769446953) (lf 136347495694360) (lf 8707773031077955321912) (lf 62126769446953)) (node (lf 53331750412365) (lf 1080977167783559246) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 1004418178241675324) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946378251) (lf 117658683621400) (lf 765702103586127908) (lf 1946378251)) (node (lf 35737953558553) (lf 8855301938875533361192) (lf 990906274210873424) (lf 35737953558553)) (node (lf 51132995510293) (lf 860278797688422412) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498644) (lf 5460866824533992112136) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1204363) (lf 2056431) (lf 828737105206640648) (lf 1204363)) (node (lf 303139) (lf 116557896908816) (lf 9003074048749571244070) (lf 303139)) (node (lf 35738222010417) (lf 16107044960) (lf 35738222010417) (lf 35738222010417)) (node (lf 68725987057693) (lf 1004417077119418404) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 9597722763) (lf 3195179) (lf 846753702739410956) (lf 9597722763)) (node (lf 101716168335525) (lf 95661001654296) (lf 7231952437086679138354) (lf 101716168335525)) (node (lf 58829979639883) (lf 1135039055815114804) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 129755190755376) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570207763) (lf 3211625) (lf 9002839851673342902292) (lf 5570207763)) (node (lf 1089971177395601554) (lf 7084387479601361141788) (lf 891816087292264508) (lf 1089971177395601554)) (node (lf 7583965201) (lf 1117012562409160794) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 990899682979577924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944730714125) (lf 1080956280485314600) (lf 7674647265562168016932) (lf 15944730714125)) (node (lf 106115288719529) (lf 100067235512366) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098995421161226388) (lf 909832137485139980) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 666607514862911496) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 8657969249) (lf 9002920909869565952008) (lf 9463472261)) (node (lf 125355601207458) (lf 9297996761853464100880) (lf 846777889042399280) (lf 125355601207458)) (node (lf 1728707) (lf 8855301942174068244526) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 1004403883113906214) (lf 778327) (lf 778327))) (node (node (lf 9887797112474236461060) (lf 3424567) (lf 936825695286984716) (lf 9887797112474236461060)) (node (lf 102816082649227) (lf 864791188308672536) (lf 891810589734125618) (lf 102816082649227)) (node (lf 59928551710789) (lf 963875879816708160) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 990896933328093234) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3309941) (lf 891794097059708948) (lf 46731190542357)) (node (lf 31339638464533) (lf 9298140883638609985564) (lf 7674755369545411149892) (lf 31339638464533)) (node (lf 102157552558725185994768402) (lf 860268901815189512) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 1099000917913403462) (lf 7852679219) (lf 7852679219))) (node (node (lf 121508719730843) (lf 864791194952532022) (lf 7674692301558441803812) (lf 121508719730843)) (node (lf 94905178124558541550600218) (lf 14362001460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5839167513) (lf 1004392886789505044) (lf 5839167513) (lf 5839167513)) (node (lf 136905708437688) (lf 7231862342004387381256) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 6125057699778824273932) (lf 9597689991)) (node (lf 100616656707719) (lf 10469212184) (lf 1062952873400696880) (lf 100616656707719)) (node (lf 56630687883271) (lf 981884780365135924) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 105014769352746) (lf 1990885) (lf 1990885))) (node (node (lf 5301985295) (lf 3547567) (lf 738671709728833556) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 136347495530520) (lf 9003074055346641010738) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 117654187327564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630988) (lf 936853738202202168) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 116558702747780) (lf 3473791) (lf 1062930883168501780) (lf 116558702747780)) (node (lf 101717107957927) (lf 783718699239850024) (lf 9003074065242245660740) (lf 101717107957927)) (node (lf 5704933445) (lf 1004411577682149384) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 115461539561554) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615890572) (lf 131952334995532) (lf 909817291662245924) (lf 8117414157133615890572)) (node (lf 35738222026805) (lf 12483035194) (lf 35738222026805) (lf 35738222026805)) (node (lf 991257) (lf 1004411578487455764) (lf 991257) (lf 991257)) (node (lf 16846119099) (lf 747672311913824264) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 548869) (lf 139104664395965) (lf 7231925392399170682888) (lf 548869)) (node (lf 1318945) (lf 92368640737296) (lf 7231925408891845099558) (lf 1318945)) (node (lf 138551150198940) (lf 131955220676686) (lf 138551150198940) (lf 138551150198940)) (node (lf 53332555816989) (lf 122606552743972) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 79174032212100) (lf 3522847) (lf 76972793659404) (lf 79174032212100)) (node (lf 57728185999399) (lf 426008) (lf 114356189265968) (lf 57728185999399)) (node (lf 5436383241) (lf 981897974504865844) (lf 5436383241) (lf 5436383241)) (node (lf 7315693605) (lf 108864469516336) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059465) (lf 3539291) (lf 7674647256766074994708) (lf 114908697059465)) (node (lf 11216124826914795094032) (lf 10469408796) (lf 9002947957855609290808) (lf 11216124826914795094032)) (node (lf 5436465169) (lf 8855401042256591503444) (lf 5436465169) (lf 5436465169)) (node (lf 16175194347) (lf 122608163815484) (lf 16175194347) (lf 16175194347))) (node (node (lf 6107389979) (lf 131952334995480) (lf 882795691481890852) (lf 6107389979)) (node (lf 66524279136281) (lf 1080956277062467624) (lf 990907373722501202) (lf 66524279136281)) (node (lf 134705007206611) (lf 105012756086796) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147495) (lf 6789032397843495747592) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 2023647) (lf 846751503716155400) (lf 7158066364012550996100)) (node (lf 1351843) (lf 138548129792016) (lf 7674647268860702900266) (lf 1351843)) (node (lf 106115557171361) (lf 138554572243056) (lf 106115557171361) (lf 106115557171361)) (node (lf 121510733455517) (lf 1004423674189283364) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 11476787339) (lf 3359023) (lf 8117450174931155845132) (lf 11476787339)) (node (lf 828755251310133384) (lf 1080959575597105176) (lf 7231970451485188653106) (lf 828755251310133384)) (node (lf 129207314800843) (lf 9298023804341949300790) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 860288695843356722) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 3309933) (lf 7674692292762348781588) (lf 10403094675)) (node (lf 31339638579237) (lf 9150449837458353291292) (lf 8707773033276978577468) (lf 31339638579237)) (node (lf 14027440272) (lf 1117024657037197408) (lf 14027440272) (lf 14027440272)) (node (lf 111225898279995991999184976) (lf 1062957277017636932) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 33537050976269) (lf 12886237248) (lf 8707664933691781955620) (lf 33537050976269)) (node (lf 105565532897448) (lf 113261375242286) (lf 105565532897448) (lf 105565532897448)) (node (lf 5839151175) (lf 1004418175020449804) (lf 5839151175) (lf 5839151175)) (node (lf 66528440393833) (lf 7305577260705321746440) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 990866691792273416) (lf 10000375941)) (node (lf 30239724216359) (lf 9150449830861283524624) (lf 936849882931986480) (lf 30239724216359)) (node (lf 125908377182341) (lf 8855364992568851546158) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023))) (node (node (lf 702640716170477700) (lf 3391803) (lf 990868890815528972) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 105558217064472) (lf 8117477217419641045042) (lf 1053944579064422562)) (node (lf 59928551710733) (lf 1080969471202164800) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 1062954527366152242) (lf 7181262891) (lf 7181262891))) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 909808495569223700) (lf 83418980732527781374738436)) (node (lf 64325524299813) (lf 100066832859176) (lf 8117504248913009967172) (lf 64325524299813)) (node (lf 120410953392339) (lf 1004392885984198664) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 111063493050442) (lf 7718199347) (lf 7718199347))) (node (node (lf 103914654638221) (lf 1116992774085738550) (lf 7453367401470543560740) (lf 103914654638221)) (node (lf 103916399583387) (lf 16643981364) (lf 103916399583387) (lf 103916399583387)) (node (lf 991319) (lf 1004396185324437524) (lf 991319) (lf 991319)) (node (lf 8389615731) (lf 8117306057544056471560) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 6789140486433576091660) (lf 11208351879)) (node (lf 127005338427527) (lf 954848888546885656) (lf 936856480001851440) (lf 127005338427527)) (node (lf 963883583311200390) (lf 1135007169977434164) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990887) (lf 860290894329774122) (lf 1990887) (lf 1990887))) (node (node (lf 13892722831) (lf 3293509) (lf 6789149498030877360148) (lf 13892722831)) (node (lf 855780147877691534) (lf 1080977167783411736) (lf 8707709980683172020280) (lf 855780147877691534)) (node (lf 114912858300559) (lf 1080983764853276748) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788191944845590604) (lf 105015709335608) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5838921751) (lf 89619861766160) (lf 747687701318516772) (lf 5838921751)) (node (lf 135802102669479) (lf 819747494782468136) (lf 1062958370959196230) (lf 135802102669479)) (node (lf 64327672045651) (lf 1004423672310235144) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 120959097700444) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86441664369572614215221262) (lf 981897979403911246) (lf 9002947946860493013028) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 12885524544) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 1004417076045676564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 7305676339897124077576) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054572732) (lf 8117369107938839773192) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 7600815242275805528080) (lf 846767996390572070) (lf 2214797329)) (node (lf 516155) (lf 131955623329876) (lf 516155) (lf 516155)) (node (lf 68725718605901) (lf 860290893927120932) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 92368641532036) (lf 3260709) (lf 9002812825677532119052) (lf 92368641532036)) (node (lf 57727649128485) (lf 622616) (lf 1098993765584617520) (lf 57727649128485)) (node (lf 860241) (lf 981901273039798324) (lf 860241) (lf 860241)) (node (lf 16443613413) (lf 114362027737136) (lf 16443613413) (lf 16443613413))) (node (node (lf 114909770817673) (lf 3490145) (lf 7231952420594004721684) (lf 114909770817673)) (node (lf 32439284424723) (lf 10469769244) (lf 9003074058645175894072) (lf 32439284424723)) (node (lf 6510223437) (lf 1117009263874277460) (lf 6510223437) (lf 6510223437)) (node (lf 16040943823) (lf 1099000917242314812) (lf 16040943823) (lf 16040943823))) (node (node (lf 14698127515) (lf 11275624488) (lf 90166933192740) (lf 14698127515)) (node (lf 31339638497305) (lf 8855392010868080934952) (lf 9003074078436385194076) (lf 31339638497305)) (node (lf 134704470319253) (lf 860288693293219852) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 7674476113383164837896) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483101701) (lf 1827007) (lf 882780300735184904) (lf 2483101701)) (node (lf 1351717) (lf 783705506442493968) (lf 828760191729549360) (lf 1351717)) (node (lf 106115624272032) (lf 864786790262145070) (lf 106115624272032) (lf 106115624272032)) (node (lf 121510666338460) (lf 1098983323445657636) (lf 121510666338460) (lf 121510666338460))) (node (node (lf 13624500363) (lf 3162419) (lf 7674737324360576057356) (lf 13624500363)) (node (lf 101166412497032) (lf 105557411659800) (lf 9002857882564526833714) (lf 101166412497032)) (node (lf 1053955576127045770) (lf 1135009369001033786) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1108016365720617126) (lf 882810542271004722) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161207443) (lf 3408241) (lf 7305793440084505690132) (lf 14161207443)) (node (lf 33538661834773) (lf 1116978477548535836) (lf 990895279094595644) (lf 33538661834773)) (node (lf 16107839632) (lf 122606687084582) (lf 16107839632) (lf 16107839632)) (node (lf 132507124990160) (lf 1004413780866187334) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 85837127537679366701088780) (lf 1597536) (lf 7305739405685070168100) (lf 85837127537679366701088780)) (node (lf 1116998273120780456) (lf 136351119769646) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1108007568553951430) (lf 105012756545548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 8707529810309797806088) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 1098953083654569992) (lf 13221666949)) (node (lf 56628003266567) (lf 927820694518611984) (lf 1062950674377408560) (lf 56628003266567)) (node (lf 1026937276495052932) (lf 9150548926545760272430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 1004418176765280294) (lf 876645) (lf 876645))) (node (node (lf 85771571798148) (lf 3277117) (lf 9003074034455920082956) (lf 85771571798148)) (node (lf 1433647) (lf 1080969471201902616) (lf 8117504239017405317170) (lf 1433647)) (node (lf 59929625501773) (lf 113256140750924) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726059) (lf 1098976173398679602) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 936830093333495828) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 117659019165736) (lf 8117513256112264724548) (lf 93091568025198314593337364)) (node (lf 120410819158163) (lf 860285394489851912) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 990906280049344592) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 1116994973108994106) (lf 8707745998485074772004) (lf 121506572181645)) (node (lf 138001260109995) (lf 117659958689846) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120967253) (lf 1004400583371014164) (lf 8120967253) (lf 8120967253)) (node (lf 16980599027) (lf 6272640657369000624136) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13356032135) (lf 3522833) (lf 8707601870102859120652) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 1116978477548142616) (lf 1062957271447273520) (lf 8486285992611741450374)) (node (lf 5436399685) (lf 102261024309300) (lf 5436399685) (lf 5436399685)) (node (lf 1925315) (lf 990896932791222314) (lf 1925315) (lf 1925315))) (node (node (lf 13892706439) (lf 3244363) (lf 846758097833033748) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 117654187327512) (lf 7674728341350577111096) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 136347495694412) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 1099000916973879352) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429642887) (lf 89619862126608) (lf 7305658340891777351716) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 819747496258879528) (lf 936859780147445834) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 1098953083654234120) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 1098999268176199772) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1564833) (lf 117660831187030) (lf 9003001990056021557284) (lf 1564833)) (node (lf 68723839311901) (lf 131954281152576) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733373595) (lf 1004423673115541524) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 801715503818473480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1335429) (lf 1007727) (lf 7231952413996934955016) (lf 1335429)) (node (lf 6510092321) (lf 95667175669776) (lf 945847188192903206) (lf 6510092321)) (node (lf 1564859) (lf 131955757547606) (lf 1564859) (lf 1564859)) (node (lf 68725987057749) (lf 891817740586237988) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 5033271307) (lf 3211559) (lf 7674674273965792755724) (lf 5033271307)) (node (lf 31339370061833) (lf 786456) (lf 129749620686896) (lf 31339370061833)) (node (lf 1663051) (lf 1080981565829988404) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 120959097602096) (lf 16443547813) (lf 16443547813))) (node (node (lf 936836693155233928) (lf 3228003) (lf 7748461254658811691028) (lf 936836693155233928)) (node (lf 92487031319405306755432466) (lf 837755296490618908) (lf 8117450201319434911804) (lf 92487031319405306755432466)) (node (lf 53331750395921) (lf 1080981565830070358) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698111115) (lf 837761900606865448) (lf 6936777502612443775012) (lf 14698111115)) (node (lf 66524816023593) (lf 1080956277062631464) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704470204565) (lf 882810539720867852) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 9002641686692668473352) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 8658067553) (lf 891787499989942280) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 79169937899536) (lf 936846584397054000) (lf 10773348921001831055364)) (node (lf 680003) (lf 864786791067549742) (lf 680003) (lf 680003)) (node (lf 138553297895580) (lf 122606686961702) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 9887580933094851559428) (lf 3326259) (lf 8117477196528920117260) (lf 9887580933094851559428)) (node (lf 10994736881380318601250) (lf 119852807651352) (lf 882803390479368242) (lf 10994736881380318601250)) (node (lf 51132727140427) (lf 1116998268757835840) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584161833) (lf 909832140035276850) (lf 7584161833) (lf 7584161833))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 8117450179329202356244) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 8043744272225569259548) (lf 9003074060844199149628) (lf 64324987412501)) (node (lf 63228026216531) (lf 134153237332063) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 1004423676470984774) (lf 1990771) (lf 1990771))) (node (node (lf 103914386186389) (lf 116553870114851) (lf 8707691955289546227748) (lf 103914386186389)) (node (lf 32439015923739) (lf 12885426228) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 1062972117002059788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 738665108900970504) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2617319431) (lf 3408135) (lf 6936642381429482881036) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 8855419019271705673744) (lf 936852081955274800) (lf 88859811120685952352403462)) (node (lf 6912925767) (lf 837769590141796404) (lf 6912925767) (lf 6912925767)) (node (lf 942187) (lf 1062954526560845862) (lf 942187) (lf 942187))) (node (node (lf 5301739535) (lf 3440961) (lf 6936714443421567451156) (lf 5301739535)) (node (lf 25841409253391) (lf 117653516156952) (lf 9002956961756329164850) (lf 25841409253391)) (node (lf 51132458639373) (lf 981901273039798348) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 882810542673657912) (lf 16846250155) (lf 16846250155))) (node (node (lf 954848892909928580) (lf 3359103) (lf 9002956945263654748180) (lf 954848892909928580)) (node (lf 31339772796951) (lf 138549740404776) (lf 8707854102468317904964) (lf 31339772796951)) (node (lf 8929206032956583854226) (lf 1004406080123928584) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 1062972121565462608) (lf 16846315731) (lf 16846315731))) (node (node (lf 8117288054694580748428) (lf 116553870311459) (lf 8707755005684329529380) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 136351656640566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120868889) (lf 1004406080929234964) (lf 8120868889) (lf 8120868889)) (node (lf 16846315739) (lf 7231871349203642138632) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 22541666230281) (lf 3326229) (lf 9002758782482003574796) (lf 22541666230281)) (node (lf 26940786663461) (lf 819747494782369816) (lf 1062958370958917680) (lf 26940786663461)) (node (lf 663623) (lf 105559559241780) (lf 663623) (lf 663623)) (node (lf 8929278100447367282850) (lf 105015306240048) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 3408207) (lf 945837291111579668) (lf 26939175837705)) (node (lf 35737416622097) (lf 119853210615832) (lf 891813888269008952) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 1135043453861691468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371817700) (lf 909832140706365500) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1677910037) (lf 10939170840) (lf 8707610890496253411364) (lf 1677910037)) (node (lf 35737953558581) (lf 864783492532666408) (lf 8707854105766852788298) (lf 35737953558581)) (node (lf 7852433477) (lf 860268902083624972) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 134153237332072) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1564827) (lf 1117024657037197347) (lf 765703203097755686) (lf 1564827)) (node (lf 106115557187741) (lf 14227767372) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956933029675210) (lf 1062972117538930708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 891787497708060680) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 90117) (lf 139105067049149) (lf 74773770403848) (lf 90117)) (node (lf 1564815) (lf 864770297587499024) (lf 936839987327270950) (lf 1564815)) (node (lf 138551351550138) (lf 16643981388) (lf 138551351550138) (lf 138551351550138)) (node (lf 53332555817045) (lf 860280998322323492) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 92918464454791) (lf 3440927) (lf 909804095509233676) (lf 92918464454791)) (node (lf 26940786663433) (lf 1080956277062172696) (lf 1098989367538040880) (lf 26940786663433)) (node (lf 7047012361) (lf 119852807847988) (lf 7047012361) (lf 7047012361)) (node (lf 7047258149) (lf 122608163455024) (lf 7047258149) (lf 7047258149))) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 7231925398996240449556) (lf 82209907429036952849072136)) (node (lf 62125695639569) (lf 138546787385368) (lf 9002920936257845018680) (lf 62125695639569)) (node (lf 62127843434573) (lf 1117005965339394126) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 990896933999181884) (lf 7584210991) (lf 7584210991))) (node (node (lf 3959660571) (lf 117660831105048) (lf 801730896981262372) (lf 3959660571)) (node (lf 66524816023607) (lf 9150449844055423057960) (lf 8707854109065387671632) (lf 66524816023607)) (node (lf 64327672045589) (lf 1004393985764278284) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 6051162634893771505672) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1335435) (lf 2056415) (lf 8707691939896383438856) (lf 1335435)) (node (lf 319523) (lf 9664462864) (lf 936842186350526506) (lf 319523)) (node (lf 96718788228421268288241696) (lf 16643981408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556701) (lf 945860936114782244) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 10403029131) (lf 3244331) (lf 7305793435686459179020) (lf 10403029131)) (node (lf 92919941079177) (lf 864786790262095896) (lf 7674674294856513683506) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 864791189114060854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 129757338239024) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570256915) (lf 3178861) (lf 7231970434992514236436) (lf 5570256915)) (node (lf 1089973376418857106) (lf 9297996768450533867548) (lf 7674755365147364638780) (lf 1089973376418857106)) (node (lf 62128917192721) (lf 1135026961187078234) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 1004423676336767044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537051025429) (lf 11678277678) (lf 7748434241857140441124) (lf 33537051025429)) (node (lf 136902151184567) (lf 102266258800686) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002017000365523092) (lf 1004413776973873164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 6567707497755597504520) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 8657969217) (lf 936823496263729160) (lf 10000343173)) (node (lf 1026913085091496068) (lf 7896071233846752313360) (lf 882806686598234160) (lf 1026913085091496068)) (node (lf 1613893) (lf 9150449847353957941294) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 860290894061338662) (lf 778319) (lf 778319))) (node (node (lf 86321394720907) (lf 3522871) (lf 8707800028486463782924) (lf 86321394720907)) (node (lf 129205167055019) (lf 100060658843672) (lf 9002902918560800620594) (lf 129205167055019)) (node (lf 42336231399437) (lf 8855401031261475225664) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255283307) (lf 1004423675128807474) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801155093) (lf 3342709) (lf 9002902902068126203924) (lf 46732801155093)) (node (lf 64325255864357) (lf 1134992876326617116) (lf 8117477227315245695044) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 666607518017028104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 1004417079669555274) (lf 7986896947) (lf 7986896947))) (node (node (lf 88521223348365) (lf 927841589735833654) (lf 846766896878944292) (lf 88521223348365)) (node (lf 103916399648939) (lf 14630469684) (lf 103916399648939) (lf 103916399648939)) (node (lf 794711) (lf 860278798225293332) (lf 794711) (lf 794711)) (node (lf 16712122552) (lf 7305649318299359805448) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 10134560903) (lf 3178765) (lf 6272631652368769122316) (lf 10134560903)) (node (lf 127005875314855) (lf 85765396856856) (lf 1098981670956531760) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 100062001020980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 122606955397162) (lf 1876163) (lf 1876163))) (node (node (lf 9731956875) (lf 3178821) (lf 8707601874500905631764) (lf 9731956875)) (node (lf 96218744414351) (lf 138546787221528) (lf 7231970454783723536440) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 1117010363385823308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 1004418177973239864) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1677910023) (lf 3506559) (lf 1098959680724336660) (lf 1677910023)) (node (lf 101717107957911) (lf 783718700582027304) (lf 936857581124190278) (lf 101717107957911)) (node (lf 7852433491) (lf 1004413776705437704) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867061) (lf 122609640210514) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 221207) (lf 136347495530531) (lf 8707773020082839044132) (lf 221207)) (node (lf 35738222026781) (lf 131953878499386) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794139) (lf 909832138022010900) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 8707610875103090622472) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 90119) (lf 139104127525053) (lf 7453286321284087955464) (lf 90119)) (node (lf 2214830105) (lf 6420223621556246741008) (lf 801732000116785190) (lf 2214830105)) (node (lf 138551351550108) (lf 117661971955796) (lf 138551351550108) (lf 138551351550108)) (node (lf 51133398294605) (lf 1004400584444756004) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 756683911430455428) (lf 3178789) (lf 1062926485121531916) (lf 756683911430455428)) (node (lf 57727112241161) (lf 12214255640) (lf 1062963868517138480) (lf 57727112241161)) (node (lf 860229) (lf 113256140750900) (lf 860229) (lf 860229)) (node (lf 7852564549) (lf 122608834625584) (lf 7852564549) (lf 7852564549))) (node (node (lf 88520417976457) (lf 3318163) (lf 801722104512135188) (lf 88520417976457)) (node (lf 1466419) (lf 105563585773596) (lf 9003002001051137835064) (lf 1466419)) (node (lf 62128917192783) (lf 9150548947436481200212) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 1062954528037240892) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537361555) (lf 136352529055768) (lf 909817289648767012) (lf 10537361555)) (node (lf 35737953542185) (lf 1116985074618302504) (lf 9003002015344788996178) (lf 35737953542185)) (node (lf 121510330785941) (lf 122604942131212) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 7231754255613330292744) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1089541) (lf 2023615) (lf 9002857859474782650376) (lf 1089541)) (node (lf 1368227) (lf 783705503489703952) (lf 9002812842170206535722) (lf 1368227)) (node (lf 869299194305118368) (lf 138555109113976) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103053766813) (lf 105014367158308) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 13624270987) (lf 3457327) (lf 882782499758440460) (lf 13624270987)) (node (lf 101166412513444) (lf 1116988373152940056) (lf 7674692309255023198258) (lf 101166412513444)) (node (lf 129206509461643) (lf 9150539923744552026166) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781959) (lf 1004403883919212594) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3342701) (lf 846758100785922068) (lf 12013707411)) (node (lf 31339638579221) (lf 9298023790048298139676) (lf 936852083566051388) (lf 31339638579221)) (node (lf 131955422773392) (lf 1135039055815114848) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991998988336) (lf 1062972120760156228) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 51129237020685) (lf 14362632278) (lf 9002812838871671652388) (lf 51129237020685)) (node (lf 1116998273120780456) (lf 116559910174766) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804116164807) (lf 990896930777956364) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 7453151213295266594824) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 8707854069482969071624) (lf 11074117765)) (node (lf 56627600613383) (lf 927820693310636048) (lf 945857082320945200) (lf 56627600613383)) (node (lf 125358554259650) (lf 8855392014166615818286) (lf 125358554259650) (lf 125358554259650)) (node (lf 6510321745) (lf 909832139229970470) (lf 6510321745) (lf 6510321745))) (node (node (lf 79174300680324) (lf 3440955) (lf 8707854071681992327180) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 954868679756480536) (lf 909824988243640370) (lf 1053937981793255562)) (node (lf 51132727140421) (lf 1116998268757999680) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040960235) (lf 1062972119552196658) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237074) (lf 3449251) (lf 8707773011286746021908) (lf 83418980840616371656237074)) (node (lf 64325524299797) (lf 105564391079976) (lf 936856481612562500) (lf 64325524299797)) (node (lf 133605092925651) (lf 860278797419986952) (lf 133605092925651) (lf 133605092925651)) (node (lf 111830139851395719213236274) (lf 122609103339594) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 121506840682637) (lf 927843788759089210) (lf 7674728330355460833316) (lf 121506840682637)) (node (lf 138001394393259) (lf 16912449588) (lf 138001394393259) (lf 138001394393259)) (node (lf 712729) (lf 105013292957716) (lf 712729) (lf 712729)) (node (lf 8389615707) (lf 738665112659066888) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355835527) (lf 3375377) (lf 6936714439023520940044) (lf 13355835527)) (node (lf 127005875298439) (lf 963856087935844376) (lf 945863679390810160) (lf 127005875298439)) (node (lf 1035941177349128326) (lf 864793387331960884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3342661) (lf 747678908983590932) (lf 11745222795)) (node (lf 1071961176664260774) (lf 1117005965339246616) (lf 9002857885863061717048) (lf 1071961176664260774)) (node (lf 131405666967751) (lf 1117012562409111628) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314358860) (lf 122607895380024) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12282159251) (lf 819744752043212816) (lf 6789149506826970382372) (lf 12282159251)) (node (lf 135802102669463) (lf 864783491727261736) (lf 1098987168515031110) (lf 135802102669463)) (node (lf 51132995624981) (lf 105012488110088) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 122610311299164) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1319067) (lf 113260637192270) (lf 945846088681275428) (lf 1319067)) (node (lf 68723570860061) (lf 113262583201856) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439179) (lf 945860935041040404) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 765686710423339016) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 1139548160517701820) (lf 801715507442368520) (lf 1106053)) (node (lf 4362346521) (lf 756683908678221840) (lf 882796793409601574) (lf 4362346521)) (node (lf 516151) (lf 136353669906516) (lf 516151) (lf 516151)) (node (lf 51133398229021) (lf 1004406082002976804) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 1138699) (lf 3309861) (lf 6936804511016068513804) (lf 1138699)) (node (lf 31338833158153) (lf 14227767320) (lf 120953259130928) (lf 31338833158153)) (node (lf 663561) (lf 116554675683380) (lf 663561) (lf 663561)) (node (lf 15906676933) (lf 122609505796144) (lf 15906676933) (lf 15906676933))) (node (node (lf 720655664502898824) (lf 3514795) (lf 7305739396888977145876) (lf 720655664502898824)) (node (lf 63225878470707) (lf 138548935098396) (lf 7305793462074738245692) (lf 63225878470707)) (node (lf 7583965261) (lf 1135023662652194900) (lf 7583965261) (lf 7583965261)) (node (lf 16040943791) (lf 891820491177246788) (lf 16040943791) (lf 16040943791))) (node (node (lf 12550627475) (lf 783718705078321192) (lf 1062939679261065252) (lf 12550627475)) (node (lf 66524279119913) (lf 963862685677174824) (lf 1099008059235991656) (lf 66524279119913)) (node (lf 134705007206597) (lf 1004403881369075724) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 8117197971152999383048) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630585349) (lf 1126035162746568894) (lf 9002893888271801679880) (lf 4630585349)) (node (lf 55528894308389) (lf 8855220860888101011472) (lf 846774590507466800) (lf 55528894308389)) (node (lf 565315) (lf 954858784151732270) (lf 565315) (lf 565315)) (node (lf 1135028616763703452) (lf 1099000915631702052) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1155085) (lf 3195187) (lf 8117459182130410602508) (lf 1155085)) (node (lf 1400875) (lf 5100699672) (lf 7305793456577180106802) (lf 1400875)) (node (lf 1053962173196812426) (lf 9298239979323086733370) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7047258153) (lf 1004410480989077554) (lf 7047258153) (lf 7047258153))) (node (node (lf 12013756563) (lf 3457393) (lf 7453367392674450538516) (lf 12013756563)) (node (lf 64325524299827) (lf 8043735265026314502172) (lf 8707854098070271393852) (lf 64325524299827)) (node (lf 1728595) (lf 122607895044152) (lf 1728595) (lf 1728595)) (node (lf 16175186156) (lf 936857586962661446) (lf 16175186156) (lf 16175186156))) (node (node (lf 85837127663781805736280084) (lf 16107462768) (lf 7674674287159932289060) (lf 85837127663781805736280084)) (node (lf 136352328261800) (lf 138550143057966) (lf 136352328261800) (lf 136352328261800)) (node (lf 999917328870719638) (lf 76972794044428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 9002677715489687502856) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 9003074032256896827400) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 9150512881256066826256) (lf 1098979471933243440) (lf 88859811120685952419553314)) (node (lf 1026937276495052932) (lf 8855419035764380090414) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 990896932522786854) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3350935) (lf 738671705970737172) (lf 1171471)) (node (lf 26941189349415) (lf 1116998268757737496) (lf 936846586007912498) (lf 26941189349415)) (node (lf 51132727140365) (lf 1080977167783411788) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670547) (lf 3375485) (lf 8707800032884510294036) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 11275075624) (lf 945863680867319876) (lf 93091568025198314593222676)) (node (lf 8929206034056162730178) (lf 1004400582565707784) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 1004423677142073424) (lf 16443662515) (lf 16443662515))) (node (node (lf 121508719730837) (lf 105564055797824) (lf 9002893903664964468772) (lf 121508719730837)) (node (lf 138001260044443) (lf 119858981978166) (lf 138001260044443) (lf 138001260044443)) (node (lf 6510256153) (lf 860288693830090772) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 747672308155727880) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7305658333200028598407) (lf 3178773) (lf 9002749775282748817420) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 11274616856) (lf 1098986069003108400) (lf 8486322021408760414342)) (node (lf 581701) (lf 1135009369000722484) (lf 581701) (lf 581701)) (node (lf 1925283) (lf 105014769811498) (lf 1925283) (lf 1925283))) (node (node (lf 13892968591) (lf 3260747) (lf 882786895388868628) (lf 13892968591)) (node (lf 35737416622121) (lf 1080981565829988376) (lf 882806689014251576) (lf 35737416622121)) (node (lf 131405532717199) (lf 138546787385420) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416036) (lf 882810542942093372) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429905047) (lf 1080953530431176720) (lf 7453232293481722200100) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 7600878305864728363048) (lf 8707800062571324244042) (lf 9076653869361651826838)) (node (lf 6241820741) (lf 1098983321566609416) (lf 6241820741) (lf 6241820741)) (node (lf 139104664576213) (lf 1099000919389798492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1826977) (lf 131952334995552) (lf 1062939679261524004) (lf 1826977)) (node (lf 68723570810909) (lf 136352327729216) (lf 68723570810909) (lf 68723570810909)) (node (lf 138003407855819) (lf 105013293416468) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 828737101985349640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138823) (lf 974959) (lf 7305739390291907379208) (lf 1138823)) (node (lf 10805813393) (lf 9664102416) (lf 990883184466690086) (lf 10805813393)) (node (lf 1564855) (lf 14630518874) (lf 1564855) (lf 1564855)) (node (lf 53332555767837) (lf 1004411579561197604) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 2885804043) (lf 3309863) (lf 828739304229896204) (lf 2885804043)) (node (lf 57728186064937) (lf 16107044888) (lf 134148204068912) (lf 57728186064937)) (node (lf 50033081294923) (lf 119853210615860) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 122610311200816) (lf 15369543845) (lf 15369543845))) (node (node (lf 936836693155217544) (lf 3260771) (lf 8117396136133673811988) (lf 936836693155217544)) (node (lf 133603213631667) (lf 864776894657495068) (lf 882808888037507132) (lf 133603213631667)) (node (lf 62127843418129) (lf 1117010363385905238) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1004417079266902084) (lf 1974385) (lf 1974385))) (node (node (lf 14698373275) (lf 864783498371137576) (lf 7231925407792333471780) (lf 14698373275)) (node (lf 66524816023577) (lf 1116985074618466344) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098999269653364932) (lf 1004410478438940684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 6051198663690790535176) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483200005) (lf 8658067521) (lf 8707754990291166740488) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 79171280076816) (lf 990889780730806320) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 7600923345159537033262) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 860285396503117862) (lf 1826911) (lf 1826911))) (node (node (lf 9887797105876965343236) (lf 3375413) (lf 909804097522712588) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 6442876952) (lf 9002893911361545863218) (lf 10994736874783047434250)) (node (lf 59928820162635) (lf 927847082797678656) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121032745) (lf 1004413779524010034) (lf 8121032745) (lf 8121032745))) (node (node (lf 1220629) (lf 3424627) (lf 882786897804951572) (lf 1220629)) (node (lf 33538930286629) (lf 963856088607408156) (lf 7674737355146901635140) (lf 33538930286629)) (node (lf 50033618214931) (lf 860264503768612872) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986913395) (lf 108864469794886) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572230805) (lf 116559171977268) (lf 9002839860469435924516) (lf 121506572230805)) (node (lf 67623924949035) (lf 622644) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510272597) (lf 1098983321835044876) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554745) (lf 6567779555349635563528) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4764803079) (lf 3424519) (lf 7674512144379207122956) (lf 4764803079)) (node (lf 100617059377319) (lf 1080943082923098128) (lf 945859281344233520) (lf 100617059377319)) (node (lf 5839052807) (lf 864791188308672564) (lf 5839052807) (lf 5839052807)) (node (lf 106994141370981130044981282) (lf 1062972118746890278) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154239499) (lf 3473729) (lf 7231862348601457147924) (lf 3154239499)) (node (lf 61026049810471) (lf 119852807847960) (lf 990889781536456754) (lf 61026049810471)) (node (lf 59928551661581) (lf 116554675683404) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1004410481391730744) (lf 15772246187) (lf 15772246187))) (node (node (lf 116558702747794) (lf 3383707) (lf 990873288862040084) (lf 116558702747794)) (node (lf 30239992635415) (lf 783718697629237288) (lf 9003002007648207601732) (lf 30239992635415)) (node (lf 8929206034056095482002) (lf 882810539452432392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1098992671106433104) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117414157133615939732) (lf 117653516156963) (lf 9002902910864219226148) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 138550679928886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 991329) (lf 882810540257738772) (lf 991329) (lf 991329)) (node (lf 16846315707) (lf 7453232278088559411208) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1677860873) (lf 3375389) (lf 765688909446594572) (lf 1677860873)) (node (lf 31338833174565) (lf 864783491727163416) (lf 936859778536783920) (lf 31338833174565)) (node (lf 7047094343) (lf 1080969471201902644) (lf 7047094343) (lf 7047094343)) (node (lf 1876069) (lf 122607492284464) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3490127) (lf 990873288056373268) (lf 44531361882121)) (node (lf 62126769446959) (lf 1117012562409111576) (lf 8707755016679445807160) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 963883576398102606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573168868) (lf 1004413780195098684) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 31337759285257) (lf 100066497314840) (lf 6567806592340562624548) (lf 31337759285257)) (node (lf 31339772813337) (lf 7600923341861002149928) (lf 1062960569982451786) (lf 31339772813337)) (node (lf 5704818709) (lf 1004384090159480844) (lf 5704818709) (lf 5704818709)) (node (lf 139104664461525) (lf 134155384815720) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1826971) (lf 702640708586242064) (lf 801731996492890150) (lf 1826971)) (node (lf 139101174472891) (lf 14362001484) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 1098983322371915796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 909801896485978120) (lf 139105067245789) (lf 139105067245789)))))) (node (node (node (node (node (lf 155653) (lf 139104664527069) (lf 1062924286098276360) (lf 155653)) (node (lf 1826959) (lf 1080943082922508304) (lf 91266444820518) (lf 1826959)) (node (lf 1135012671898730652) (lf 16912449612) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332555817037) (lf 1004396186398179364) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 92918464454789) (lf 3473695) (lf 936825693676109836) (lf 92918464454789)) (node (lf 57727649128487) (lf 1116985074618007576) (lf 945870276460675120) (lf 57727649128487)) (node (lf 663621) (lf 6443073588) (lf 663621) (lf 663621)) (node (lf 7852630117) (lf 107764957872176) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 3342675) (lf 7305712375291212873748) (lf 79724190736521)) (node (lf 62126769446929) (lf 1117024657037197336) (lf 936849884542795832) (lf 62126769446929)) (node (lf 6510223439) (lf 9150666037728258162766) (lf 6510223439) (lf 6510223439)) (node (lf 7449927727) (lf 1004423675799896124) (lf 7449927727) (lf 7449927727))) (node (node (lf 6107144219) (lf 10939531288) (lf 828752495148138532) (lf 6107144219)) (node (lf 31339772715033) (lf 927833887450169384) (lf 1062963868517335120) (lf 31339772715033)) (node (lf 64327135043605) (lf 860280996711710732) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 6124949611188743929864) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 1597579) (lf 2056383) (lf 9002839845076273135624) (lf 1597579)) (node (lf 352291) (lf 131951059927056) (lf 93465468076074) (lf 352291)) (node (lf 96718788228421268288176160) (lf 16912449632) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68725718491165) (lf 1004418176631062564) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476770955) (lf 3309867) (lf 7453367388276404027404) (lf 11476770955)) (node (lf 101716168335497) (lf 963865983540641816) (lf 8117396152626348228658) (lf 101716168335497)) (node (lf 99740291233316286277107722) (lf 8855301946572114755638) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6912794663) (lf 134153237332016) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570453523) (lf 3244397) (lf 7305757411287486660628) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 7822284264148849655836) (lf 8117477222917199183932) (lf 8929061901273685835922)) (node (lf 132505178595473) (lf 9298239996915272777818) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722499121) (lf 107764958167108) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143888187405) (lf 1335348) (lf 8117369123332002562084) (lf 18143888187405)) (node (lf 136901614297257) (lf 105564793733166) (lf 136901614297257) (lf 136901614297257)) (node (lf 1098999269653250196) (lf 1004417075508805644) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 6789068426640514777096) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11074084997) (lf 8657838145) (lf 8707800026287440527368) (lf 11074084997)) (node (lf 125355399856260) (lf 864770299735310352) (lf 891813885987192880) (lf 125355399856260)) (node (lf 5704884293) (lf 9298023799943902789678) (lf 5704884293) (lf 5704884293)) (node (lf 1827035) (lf 882810541465698342) (lf 1827035) (lf 1827035))) (node (node (lf 86321394720901) (lf 3277113) (lf 9002947933666353479692) (lf 86321394720901)) (node (lf 129204361715851) (lf 1080963973643681816) (lf 7674755359649806499890) (lf 129204361715851)) (node (lf 59929625469003) (lf 9150548936441364922432) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 105015306682418) (lf 7315742795) (lf 7315742795))) (node (node (lf 46732801187861) (lf 3252619) (lf 7674755343157132083220) (lf 46732801187861)) (node (lf 64325255864341) (lf 95668786282536) (lf 909834883848290372) (lf 64325255864341)) (node (lf 102158438020455122562727954) (lf 1004384089891045384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 1004418179181199434) (lf 8255332435) (lf 8255332435))) (node (node (lf 103914654638229) (lf 100066497658934) (lf 9002857874867945439268) (lf 103914654638229)) (node (lf 103916399648923) (lf 786484) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120967255) (lf 1004393986301149204) (lf 8120967255) (lf 8120967255)) (node (lf 16712106168) (lf 7453223270889304653832) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 738667307924226060) (lf 11208302727)) (node (lf 100617059360903) (lf 864776894657298456) (lf 891820483057057840) (lf 100617059360903)) (node (lf 127008023109831) (lf 1080963973643681844) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 860285396771553322) (lf 1876131) (lf 1876131))) (node (node (lf 9731956871) (lf 3227973) (lf 9002749779680795328532) (lf 9731956871)) (node (lf 131403384971431) (lf 963883575726948376) (lf 7674692312553558081592) (lf 131403384971431)) (node (lf 114912858300615) (lf 1135024762163740748) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429734148749317144652) (lf 990896933730746424) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3691192343) (lf 3539327) (lf 9003074038853966594068) (lf 3691192343)) (node (lf 135802102669491) (lf 8855220874082240544808) (lf 8707800060372300988486) (lf 135802102669491)) (node (lf 5704933397) (lf 1004418174752014344) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 1062972121699680338) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 221199) (lf 138546787221539) (lf 936838889426518052) (lf 221199)) (node (lf 68723839311931) (lf 136351925076026) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398278219) (lf 1004413777510744084) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 9002758780282980319240) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155655) (lf 1139548161054703836) (lf 7674647250169005228040) (lf 155655)) (node (lf 4362346525) (lf 756683905725431824) (lf 9002812839971183280166) (lf 4362346525)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 68725718605909) (lf 860288694903832612) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 92368171745412) (lf 3195173) (lf 1098955282677366796) (lf 92368171745412)) (node (lf 31339370061861) (lf 12482723864) (lf 1098992666072973360) (lf 31339370061861)) (node (lf 565257) (lf 1080977167783411764) (lf 565257) (lf 565257)) (node (lf 7852564517) (lf 111063492804656) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 3408225) (lf 9002812830075578630164) (lf 114908697043081)) (node (lf 32439284441139) (lf 116558702215196) (lf 1062950674377801784) (lf 32439284441139)) (node (lf 53331750412305) (lf 981901273442500692) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 1062972120223285308) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537361547) (lf 85767007526940) (lf 936838887815643172) (lf 10537361547)) (node (lf 35737953542169) (lf 927833888658145320) (lf 9003074072938827055186) (lf 35737953542169)) (node (lf 134704470319301) (lf 860285394758287372) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798679) (lf 7305541231908302716936) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 872488965) (lf 1958111) (lf 7305793433487435923464) (lf 872488965)) (node (lf 1400995) (lf 7084333429808762830864) (lf 882798992432857130) (lf 1400995)) (node (lf 106115624304824) (lf 819750793317351470) (lf 106115624304824) (lf 106115624304824)) (node (lf 139103053717661) (lf 122606553202724) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 11476885643) (lf 3211569) (lf 8707745985290935238668) (lf 11476885643)) (node (lf 92919873962120) (lf 100059182432280) (lf 846774593460338738) (lf 92919873962120)) (node (lf 1053962173398212802) (lf 9150666024534118629430) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781927) (lf 860290894866645042) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3285391) (lf 8707709960891962720276) (lf 14161191059)) (node (lf 64325255864371) (lf 954848888547278876) (lf 8707800054874742849596) (lf 64325255864371)) (node (lf 131955422773392) (lf 1135043453861691488) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991730552880) (lf 1098986074036666436) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51131384569877) (lf 14362894422) (lf 6936804524210208047140) (lf 51131384569877)) (node (lf 136352328261814) (lf 11677728814) (lf 136352328261814) (lf 136352328261814)) (node (lf 118211661586583) (lf 1004423672578670604) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034805) (lf 8117233999950018412552) (lf 8658034805) (lf 8658034805)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 9003001974662858768392) (lf 13221601413)) (node (lf 30239724199943) (lf 79171280273424) (lf 990893079265738800) (lf 30239724199943)) (node (lf 116561454579844) (lf 963865984212058158) (lf 116561454579844) (lf 116561454579844)) (node (lf 106390194929471084095471648) (lf 1004413778718703654) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 85771571798154) (lf 3506491) (lf 1062926485121990668) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 963875879145439256) (lf 9002920932959310135346) (lf 1053944578863022218)) (node (lf 59928820162629) (lf 9150666030031676768320) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 1098976173398417458) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840614172431630340) (lf 3473785) (lf 9002920916466635718676) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 11274911784) (lf 8707800059272789360708) (lf 64324987297813)) (node (lf 118211795902611) (lf 1004393985495842824) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 1062972121162809418) (lf 16577896691) (lf 16577896691))) (node (node (lf 121508719763613) (lf 102265520914490) (lf 8117450188125295378468) (lf 121508719763613)) (node (lf 138001394393243) (lf 105565330604086) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120885273) (lf 122605479002132) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 8707601867903835865096) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 7305649320498383061004) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 981870486713761816) (lf 990899676335603760) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 102259682132020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 1004410480452206634) (lf 1892515) (lf 1892515))) (node (node (lf 13892706443) (lf 3162439) (lf 801722100888240148) (lf 13892706443)) (node (lf 1071961176664260750) (lf 1135020364117164056) (lf 7305793459875714990136) (lf 1071961176664260750)) (node (lf 114912858267791) (lf 1135026961187029068) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091627) (lf 1062972119954849848) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642899) (lf 837759150552727568) (lf 6936723459416915230756) (lf 14429642899)) (node (lf 100617327796375) (lf 1080956277062271016) (lf 9003074066341757288518) (lf 100617327796375)) (node (lf 64327135158341) (lf 122604674154504) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187076642734132) (lf 1062970471157170268) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1319063) (lf 1080977171206242382) (lf 990882084955062308) (lf 1319063)) (node (lf 35738221977629) (lf 116561118134336) (lf 35738221977629) (lf 35738221977629)) (node (lf 138003542139091) (lf 1004418175557320724) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 8707628889501600137224) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1138821) (lf 1139544861982818492) (lf 9002812823478508863496) (lf 1138821)) (node (lf 4362346513) (lf 8855193839290336739344) (lf 909818391173873702) (lf 4362346513)) (node (lf 516143) (lf 138552693194836) (lf 516143) (lf 516143)) (node (lf 68725718605853) (lf 882810541331480612) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1006739467) (lf 3326245) (lf 7231952416195958210572) (lf 1006739467)) (node (lf 57728185999397) (lf 14362001432) (lf 1062970465587003440) (lf 57728185999397)) (node (lf 7047094281) (lf 981902372551442484) (lf 7047094281) (lf 7047094281)) (node (lf 15906676901) (lf 115461539381296) (lf 15906676901) (lf 15906676901))) (node (node (lf 936828446616682632) (lf 3539297) (lf 7453313349478921994260) (lf 936828446616682632)) (node (lf 92484965266054652776169490) (lf 783712100559470620) (lf 7453367414664683094076) (lf 92484965266054652776169490)) (node (lf 5436448785) (lf 981902372954128470) (lf 5436448785) (lf 5436448785)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 92369915904040) (lf 1098968476816900132) (lf 14698111123)) (node (lf 66524279119897) (lf 9150548923247225389096) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510330671253) (lf 860290892316508172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 630578721601978376) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409392645) (lf 8658067577) (lf 7453376393276635529224) (lf 1409392645)) (node (lf 10773132748219717271556) (lf 9150368766067990708240) (lf 882803388063301680) (lf 10773132748219717271556)) (node (lf 581699) (lf 1135002771930906670) (lf 581699) (lf 581699)) (node (lf 138553297944732) (lf 860280998456541222) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 42333143932939) (lf 3227955) (lf 891789699013197836) (lf 42333143932939)) (node (lf 32438747488267) (lf 116553870114840) (lf 7453367409167124955186) (lf 32438747488267)) (node (lf 8634058124478159274122) (lf 927847081589702720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121098345) (lf 891817741525762098) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161240211) (lf 3482023) (lf 7674728321559367811092) (lf 14161240211)) (node (lf 29140480991253) (lf 954848889352650780) (lf 1062952873401057340) (lf 29140480991253)) (node (lf 50033618231379) (lf 107764958093380) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175186128) (lf 1004417079401119814) (lf 16175186128) (lf 16175186128))) (node (node (lf 85837127663781805736280076) (lf 16107044931) (lf 8117396144929766834212) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 12214255668) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 122604942589964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621024313) (lf 6125057697579801018376) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 666609713886167052) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 8855391997673941401616) (lf 882808885621522480) (lf 88859811084653856798556166)) (node (lf 5839118407) (lf 1080959575597514798) (lf 5839118407) (lf 5839118407)) (node (lf 876647) (lf 1004423674323501094) (lf 876647) (lf 876647))) (node (node (lf 1140973575) (lf 3375425) (lf 6567779561946705330196) (lf 1140973575)) (node (lf 26941189316623) (lf 113254932774936) (lf 9002947954557074407474) (lf 26941189316623)) (node (lf 59928820162573) (lf 1117005965339246668) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 860290895269298232) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 3391869) (lf 9002947938064399990804) (lf 117108525670533)) (node (lf 1499191) (lf 131952670539816) (lf 9002956971651933814852) (lf 1499191)) (node (lf 8043744303020015894674) (lf 860288693024784392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 114362027933776) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719730829) (lf 1080969474624847936) (lf 7453376408669798318116) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 12214599734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 991317) (lf 1004403881905946644) (lf 991317) (lf 991317)) (node (lf 16980599003) (lf 6567788562548890320904) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1122313) (lf 3277077) (lf 747674507178983436) (lf 1122313)) (node (lf 8486322024707295297670) (lf 783718697226534936) (lf 936857579513495600) (lf 8486322024707295297670)) (node (lf 7047012421) (lf 105558217064500) (lf 7047012421) (lf 7047012421)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851))) (node (node (lf 7600842263877932630150) (lf 3293515) (lf 909808493555744788) (lf 7600842263877932630150)) (node (lf 26941189333009) (lf 1117010363385823256) (lf 8707746009480191049784) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 1117024657037197388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302051044) (lf 1004410481660166204) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 963870385950048390) (lf 1335320) (lf 7674593222366639472676) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 945866979402203210) (lf 9076653868811560468630)) (node (lf 7852499029) (lf 1098953083654496264) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028069) (lf 129755190755432) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269911) (lf 136350381572192) (lf 1098968476817358884) (lf 1269911)) (node (lf 11658900736126696767540) (lf 138551351017536) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138003407855771) (lf 122605479460884) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 846751500763267080) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204359) (lf 115457138689183988937637950) (lf 7453313342881852227592) (lf 1204359)) (node (lf 12953329821) (lf 105562780467216) (lf 1062940778773151782) (lf 12953329821)) (node (lf 1564847) (lf 131956025983066) (lf 1564847) (lf 1564847)) (node (lf 68725987057741) (lf 909832139095752740) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 2885902347) (lf 3326247) (lf 8707691942095406694412) (lf 2885902347)) (node (lf 57727649128457) (lf 16643981336) (lf 1099008059235991600) (lf 57727649128457)) (node (lf 58829174317131) (lf 1080983764853276724) (lf 58829174317131) (lf 58829174317131)) (node (lf 1099008066820014244) (lf 12818645040) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1204243) (lf 3309923) (lf 828743702276407316) (lf 1204243)) (node (lf 837769598262853778) (lf 981870486713958428) (lf 8707746011679214305340) (lf 837769598262853778)) (node (lf 7584096337) (lf 1135024762163822678) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 945863686705791044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8043618171440365453450) (lf 954855490918711336) (lf 7305712384087305895972) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 9150666016837537234984) (lf 66524279021593) (lf 66524279021593)) (node (lf 990909030104334484) (lf 891817738975625228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 6124985639985762959368) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 8658034801) (lf 9002902895471056437256) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 1080943082922737680) (lf 97863514603568) (lf 10773348927598900822020)) (node (lf 1630403) (lf 7896071250339426730030) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 1004400584578973734) (lf 794719) (lf 794719))) (node (node (lf 9887797112474236461066) (lf 3424565) (lf 8707773006888699510796) (lf 9887797112474236461066)) (node (lf 10994736881380117200906) (lf 131948911951896) (lf 7748524321546269409330) (lf 10994736881380117200906)) (node (lf 44535388921869) (lf 8855365002464456196160) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487820840) (lf 936853737799548978) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 15944596496403) (lf 3178869) (lf 8707745989688981749780) (lf 15944596496403)) (node (lf 33538930286613) (lf 981870487116922908) (lf 891820485338775620) (lf 33538930286613)) (node (lf 63228026183699) (lf 1004379691844468744) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255348851) (lf 122608834904134) (lf 8255348851) (lf 8255348851))) (node (node (lf 103914386186381) (lf 10939531316) (lf 7231970443788607258660) (lf 103914386186381)) (node (lf 67623924883483) (lf 13825065012) (lf 67623924883483) (lf 67623924883483)) (node (lf 712789) (lf 1099000914021089292) (lf 712789) (lf 712789)) (node (lf 16712122612) (lf 6789140484234552836104) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 4765048839) (lf 3457287) (lf 666609717644263436) (lf 4765048839)) (node (lf 96218610196615) (lf 1116971880478933008) (lf 990895278289027120) (lf 96218610196615)) (node (lf 47834057990151) (lf 954863182198259764) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892581) (lf 1098983323579875366) (lf 1892581) (lf 1892581))) (node (node (lf 5301723147) (lf 3506497) (lf 7305649324896429572116) (lf 5301723147)) (node (lf 91277957943850287122169870) (lf 6443073560) (lf 9003001997752602951730) (lf 91277957943850287122169870)) (node (lf 59929625468941) (lf 1135023662652096588) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 1004411580903374904) (lf 1941613) (lf 1941613))) (node (node (lf 116558232961156) (lf 3408255) (lf 8707854076080038838292) (lf 116558232961156)) (node (lf 65424633258023) (lf 6715398561528040243240) (lf 1062957271447568452) (lf 65424633258023)) (node (lf 1744981) (lf 1004410478170505224) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 1099000918584492112) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939724) (lf 6443073571) (lf 7674755351953225105444) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 105565599039546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794649) (lf 1004410478975811604) (lf 794649) (lf 794649)) (node (lf 16846250203) (lf 7748380183268449107976) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2751602697) (lf 3391773) (lf 801717702841729036) (lf 2751602697)) (node (lf 22542605918217) (lf 92364077334552) (lf 990902974870536240) (lf 22542605918217)) (node (lf 5436399625) (lf 1116998268757737524) (lf 5436399625) (lf 5436399625)) (node (lf 7315726437) (lf 105015708942384) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398541) (lf 3162451) (lf 81370840170516) (lf 44533509398541)) (node (lf 62125695688721) (lf 1135026961187029016) (lf 9002902921859335503928) (lf 62125695688721)) (node (lf 1712209) (lf 8855401038958056620110) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 936853738470637628) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 102265520603160) (lf 6789167521225479897124) (lf 1677893641)) (node (lf 66524279136309) (lf 7896071247040891846696) (lf 1098989367538286666) (lf 66524279136309)) (node (lf 7852433429) (lf 860277698176778252) (lf 7852433429) (lf 7852433429)) (node (lf 1135043461982863588) (lf 1099008064269221996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237135) (lf 9663873040) (lf 828753594659766310) (lf 1237135)) (node (lf 139100906021021) (lf 14630469708) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029609626) (lf 1099000914557960212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 936823494652854280) (lf 139105067245757) (lf 139105067245757)))))) (node (node (node (node (node (lf 286725) (lf 139104664527037) (lf 1098953083654111240) (lf 286725)) (node (lf 8191210140627507527822) (lf 85771570872336) (lf 1098969576328527910) (lf 8191210140627507527822)) (node (lf 1135012671898730652) (lf 13825212494) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057755) (lf 105014366699556) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 756683911430455428) (lf 3490079) (lf 990868890009862156) (lf 756683911430455428)) (node (lf 31338833174537) (lf 11677319192) (lf 990906273405468720) (lf 31338833174537)) (node (lf 7047094341) (lf 131948912148532) (lf 7047094341) (lf 7047094341)) (node (lf 7315693637) (lf 122608700391472) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059469) (lf 3391835) (lf 7453286327881157722132) (lf 114908697059469)) (node (lf 11216124835161333678120) (lf 92369446043676) (lf 8707800052675719594040) (lf 11216124835161333678120)) (node (lf 7583965263) (lf 963886874932985940) (lf 7583965263) (lf 7583965263)) (node (lf 7449731119) (lf 105015977771068) (lf 7449731119) (lf 7449731119))) (node (node (lf 3959644179) (lf 13087014936) (lf 846766893926055972) (lf 3959644179)) (node (lf 66524279136297) (lf 92365419806760) (lf 9003074071839315427408) (lf 66524279136297)) (node (lf 121510330785989) (lf 1004396184787566604) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147507) (lf 630578717843881992) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1335443) (lf 2023663) (lf 7231970428395444469768) (lf 1335443)) (node (lf 417827) (lf 136349106503696) (lf 7231925411090868355114) (lf 417827)) (node (lf 96718788228421268019740704) (lf 136355548954736) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139103053766869) (lf 990896932388569124) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 13624254603) (lf 3326251) (lf 7674728317161321299980) (lf 13624254603)) (node (lf 101716168319113) (lf 95663954444312) (lf 9002839868166017318962) (lf 101716168319113)) (node (lf 99740291233317385788735498) (lf 9150449851752004452406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 134155384815664) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3260781) (lf 7453331363877431509012) (lf 10134659219)) (node (lf 33538930286643) (lf 8043645193033766928412) (lf 909830485801779260) (lf 33538930286643)) (node (lf 16107839694) (lf 9298276025712291807322) (lf 16107839694) (lf 16107839694)) (node (lf 62129454063665) (lf 122608700686404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537319477269) (lf 12483584058) (lf 801730900605157412) (lf 33537319477269)) (node (lf 136902151184553) (lf 11677564974) (lf 136902151184553) (lf 136902151184553)) (node (lf 1761367) (lf 945860934504169484) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 6936642379230459625480) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 9002947931467330224136) (lf 13221568645)) (node (lf 1368103) (lf 8855301925681393827856) (lf 909828284765110320) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 1080959575597350958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 1004410480183771174) (lf 1827031) (lf 1827031))) (node (node (lf 702640716170477700) (lf 3359035) (lf 945832894541742092) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 1116992771199516696) (lf 7748542335944778924082) (lf 837765199679471754)) (node (lf 51132458688525) (lf 8855419045659984740416) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 122607492726834) (lf 7315742763) (lf 7315742763))) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 8117477200926966628372) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 11274715176) (lf 8707773037675025088580) (lf 33538661720085)) (node (lf 102158438020456222074355730) (lf 860277697908342792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 1004423676739420234) (lf 8255332403) (lf 8255332403))) (node (node (lf 121506840682645) (lf 1080963977066709046) (lf 7305793448880598712356) (lf 121506840682645)) (node (lf 138001394393267) (lf 16107044916) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510272537) (lf 860280997248581652) (lf 6510272537) (lf 6510272537)) (node (lf 2056315) (lf 7674584199774221926408) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 6567779557548658819084) (lf 13355786375)) (node (lf 127005875364007) (lf 85767007469592) (lf 909834881834975280) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 1116992771199516724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925351) (lf 1004403883382341674) (lf 1925351) (lf 1925351))) (node (node (lf 11745239183) (lf 3260741) (lf 747678905225494548) (lf 11745239183)) (node (lf 131403384938639) (lf 113256140750872) (lf 846777891995222072) (lf 131403384938639)) (node (lf 131405666967755) (lf 119853210615884) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408012) (lf 1004423675531460664) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5838659591) (lf 10939924496) (lf 6272640672762163413028) (lf 5838659591)) (node (lf 101717107859607) (lf 9150368779262130241576) (lf 8707854103567829532742) (lf 101717107859607)) (node (lf 51132995625029) (lf 990896930509520904) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582258228) (lf 1099000918718709842) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 778263) (lf 138551552344140) (lf 8707800041680603316260) (lf 778263)) (node (lf 33539064504349) (lf 138550948364346) (lf 33539064504349) (lf 33539064504349)) (node (lf 67626072694859) (lf 936853735786283028) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558125) (lf 765686706665242632) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 155659) (lf 1139548161054703804) (lf 7748434226463977652232) (lf 155659)) (node (lf 6509830173) (lf 7084306408210998558736) (lf 828753597881057318) (lf 6509830173)) (node (lf 532543) (lf 14227865684) (lf 532543) (lf 532543)) (node (lf 51133398294557) (lf 1004403882979688484) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 92368641532038) (lf 3227941) (lf 801717706465624076) (lf 92368641532038)) (node (lf 26940786647049) (lf 12885426200) (lf 990907372917112880) (lf 26940786647049)) (node (lf 7046995977) (lf 963886874261880884) (lf 7046995977) (lf 7046995977)) (node (lf 6778560549) (lf 122609103093808) (lf 6778560549) (lf 6778560549))) (node (node (lf 114909770817677) (lf 3473761) (lf 6936804515414115024916) (lf 114909770817677)) (node (lf 63225878454323) (lf 119857237147676) (lf 1098979471933636664) (lf 63225878454323)) (node (lf 62127843434513) (lf 9298140914424935563348) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 1098983325056270396) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550643867) (lf 927831143905607708) (lf 990882084149395492) (lf 12550643867)) (node (lf 66524816023605) (lf 8855364989270316662824) (lf 1098999263142936668) (lf 66524816023605)) (node (lf 117112149942421) (lf 1004400582834143244) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 7453115184498247565320) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1409359877) (lf 1958079) (lf 7674728314962298044424) (lf 1409359877)) (node (lf 1466531) (lf 7895990169053459496976) (lf 9003074050948594499626) (lf 1466531)) (node (lf 106115624304800) (lf 837765192095268910) (lf 106115624304800) (lf 106115624304800)) (node (lf 138553297944788) (lf 1062972118612672548) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 13624369291) (lf 3244337) (lf 9002893890470824935436) (lf 13624369291)) (node (lf 101166412513416) (lf 102258474123288) (lf 8707709977384637136946) (lf 101166412513416)) (node (lf 981897982089117834) (lf 9298023806540972556346) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15503777959) (lf 1004406082942500914) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3375473) (lf 9002857866071852417044) (lf 12013723795)) (node (lf 33538661834789) (lf 85768350040092) (lf 9002947960054632546364) (lf 33538661834789)) (node (lf 131955422773392) (lf 9298276037806919712880) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192107217) (lf 1099000917779185732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 51131384569869) (lf 1335392) (lf 7231952429390097743908) (lf 51131384569869)) (node (lf 136351858475176) (lf 131953073193006) (lf 136351858475176) (lf 136351858475176)) (node (lf 135804116066455) (lf 76972793782284) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 666607518621007880) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1062924286098735112) (lf 11074183301)) (node (lf 56628540203047) (lf 1080943082922934288) (lf 101162049536048) (lf 56628540203047)) (node (lf 125357547602052) (lf 8855401021365870575662) (lf 125357547602052) (lf 125357547602052)) (node (lf 843877) (lf 945860936248999974) (lf 843877) (lf 843877))) (node (node (lf 85771370446980) (lf 3522875) (lf 1098955282677825548) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 105559559241752) (lf 7748569357542543196210) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 954876376337989708) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1098983324385181746) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 8117504222524730900500) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 116559507521576) (lf 9002947964452679057476) (lf 93091568025198314593337380)) (node (lf 133605361361107) (lf 105012487651336) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 1099000918181838922) (lf 16846332147) (lf 16846332147))) (node (node (lf 103914386137229) (lf 1080966176089964602) (lf 882795693897973796) (lf 103914386137229)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (node (lf 794709) (lf 860285395295158292) (lf 794709) (lf 794709)) (node (lf 8255135803) (lf 9002749773083725561864) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355901063) (lf 3490065) (lf 738667311682322444) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 85768349646872) (lf 107759119401008) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 954865381221548084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 1004411579963850794) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3162443) (lf 828743699055116308) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1117009263874179096) (lf 7453367412465659838520) (lf 1071961176664227982)) (node (lf 131405666967695) (lf 131948912312396) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 1098983324787834936) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159239) (lf 927831143100301328) (lf 7231871364596804927524) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 7084369471799921393704) (lf 8117504252211544850506) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 1062972116733624328) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 1062972122370768988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 8707854084876131860516) (lf 1319055)) (node (lf 68723839311925) (lf 12885688384) (lf 68723839311925) (lf 68723839311925)) (node (lf 138003542139083) (lf 990896931314827284) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 9002776794681489833992) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1204357) (lf 1007735) (lf 6936804508817045258248) (lf 1204357)) (node (lf 6509830161) (lf 9150341744470226436112) (lf 936839988938145830) (lf 6509830161)) (node (lf 1581247) (lf 14362083414) (lf 1581247) (lf 1581247)) (node (lf 53332555767885) (lf 1004410480049553444) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 2885787659) (lf 3162407) (lf 7453313345080875483148) (lf 2885787659)) (node (lf 57727112224777) (lf 14630469656) (lf 1098999263142838320) (lf 57727112224777)) (node (lf 860169) (lf 117654187327540) (lf 860169) (lf 860169)) (node (lf 16443547845) (lf 122609640030256) (lf 16443547845) (lf 16443547845))) (node (node (lf 936836693155233932) (lf 3162467) (lf 7674674278363839266836) (lf 936836693155233932)) (node (lf 92487031301390908245950482) (lf 819740897712701468) (lf 7674728343549600366652) (lf 92487031301390908245950482)) (node (lf 62128917192781) (lf 9150566962934502342742) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 819747502097350696) (lf 6789203550022498926628) (lf 12550627467)) (node (lf 35737953443865) (lf 8855419032465845207080) (lf 35737953443865) (lf 35737953443865)) (node (lf 134705007206549) (lf 1004406080392364044) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 8707493781512778776584) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2483134469) (lf 8658067569) (lf 7674737322161552801800) (lf 2483134469)) (node (lf 10773348927599102173218) (lf 864770297587728400) (lf 909824986230177840) (lf 10773348927599102173218)) (node (lf 614467) (lf 9297996778346138517550) (lf 614467) (lf 614467)) (node (lf 1135028616763703452) (lf 105014500917286) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 42333143965709) (lf 3309875) (lf 7674755338759085572108) (lf 42333143965709)) (node (lf 58827831894059) (lf 117653515960344) (lf 7674728338052042227762) (lf 58827831894059)) (node (lf 44535388921925) (lf 1080969471202000960) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 1004411580500721714) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161436819) (lf 3506545) (lf 7748515297854340235284) (lf 14161436819)) (node (lf 64324987412517) (lf 9298113862040845713436) (lf 1098981670956892220) (lf 64324987412517)) (node (lf 63228026200147) (lf 122608834625599) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175169744) (lf 1004418178912763974) (lf 16175169744) (lf 16175169744))) (node (node (lf 86322065875085) (lf 864786790463569966) (lf 828752498369429540) (lf 86322065875085)) (node (lf 33539064487979) (lf 12482723892) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553853078) (lf 1062954524816015372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 6272631650169745866760) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1105927) (lf 3350935) (lf 6789068428839538032652) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 8855401004873196158992) (lf 909830483788398640) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 1116988373153349678) (lf 6912860231) (lf 6912860231)) (node (lf 942183) (lf 105014501376038) (lf 942183) (lf 942183))) (node (node (lf 3154255887) (lf 3408193) (lf 6789140490831622602772) (lf 3154255887)) (node (lf 61026184060967) (lf 116553870311448) (lf 945853785262669874) (lf 61026184060967)) (node (lf 59929625468997) (lf 963886874261880908) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250187) (lf 1004406083345154104) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771907383428) (lf 3416479) (lf 8117513229723985657876) (lf 85771907383428)) (node (lf 31339772796967) (lf 136350717116456) (lf 990899677141106756) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 860290892048072712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 122609505992784) (lf 16577880243) (lf 16577880243))) (node (node (lf 6936696433977169445004) (lf 113254932774947) (lf 891802893152731172) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 131953610063926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 696345) (lf 860290892853379092) (lf 696345) (lf 696345)) (node (lf 16980598971) (lf 6936723444023752441864) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1677795335) (lf 3293461) (lf 747674510937079820) (lf 1677795335)) (node (lf 1384489) (lf 92362466721816) (lf 108858631045168) (lf 1384489)) (node (lf 4765294601) (lf 954868679756480564) (lf 4765294601) (lf 4765294601)) (node (lf 1990819) (lf 1099000916034355242) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3342667) (lf 936830091722620948) (lf 1187857)) (node (lf 62125695688745) (lf 1135024762163740696) (lf 7674737348549831868472) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 1135039055815114828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554573168874) (lf 1004411581171810364) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13745439023113) (lf 1597464) (lf 747687705076613156) (lf 13745439023113)) (node (lf 1515577) (lf 9150404808059149271080) (lf 990902975675990090) (lf 1515577)) (node (lf 6241820693) (lf 1099000913752653832) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028053) (lf 129757338239080) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269903) (lf 136352529055840) (lf 9003074047650059616292) (lf 1269903)) (node (lf 11658900734477227950108) (lf 13825065036) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 138003407790235) (lf 1062954525352886292) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 882780298319101960) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1335431) (lf 2056439) (lf 7674674271766769500168) (lf 1335431)) (node (lf 12953329809) (lf 9664299024) (lf 1098969576328986662) (lf 12953329809)) (node (lf 1581121) (lf 138553095848026) (lf 1581121) (lf 1581121)) (node (lf 53332555702301) (lf 1004413778584485924) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 5033517067) (lf 3162411) (lf 9002839847275296391180) (lf 5033517067)) (node (lf 57728185999369) (lf 16912449560) (lf 6936804531906789441586) (lf 57728185999369)) (node (lf 58829979623499) (lf 131948912312372) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 14966128688) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3342691) (lf 8707691946493453205524) (lf 3422724115)) (node (lf 1089973376620322978) (lf 1134992876326256668) (lf 9002893916859104002108) (lf 1089973376620322978)) (node (lf 6510223377) (lf 9150666042126304673878) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946225) (lf 1004418178778546244) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1286173) (lf 92369916264488) (lf 7453286336677250744356) (lf 1286173)) (node (lf 94300641436780481642561560) (lf 11677368366) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1098999269653364884) (lf 1004411577950584844) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 6272559592575707807752) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 8658034785) (lf 909801898499457032) (lf 4630814725)) (node (lf 92370051022980) (lf 9150404794865009737744) (lf 1098976173398310960) (lf 92370051022980)) (node (lf 1663171) (lf 864786792409727022) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 860288695038050342) (lf 778331) (lf 778331))) (node (node (lf 9887797112474035109892) (lf 3359031) (lf 8117504218126684389388) (lf 9887797112474035109892)) (node (lf 90068884532267569981440010) (lf 136347495333912) (lf 8117459203021131530290) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 8855392024062220468288) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 945860937054306354) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 3277173) (lf 9002893894868871446548) (lf 29139004497941)) (node (lf 64325524332597) (lf 9150566931048665137180) (lf 9002902928456405270596) (lf 64325524332597)) (node (lf 102158438020456222141603906) (lf 666607515869544456) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 1062972120894373958) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506572230797) (lf 131952334995508) (lf 7305757420083579682852) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 14227767348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120885333) (lf 860277698713649172) (lf 8120885333) (lf 8120885333)) (node (lf 136905708437688) (lf 6936714436824497684488) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 79187223900077411688054791) (lf 3211529) (lf 9002677717688710758412) (lf 79187223900077411688054791)) (node (lf 127005338443943) (lf 9150666003643397701648) (lf 103361072824368) (lf 127005338443943)) (node (lf 56630151012359) (lf 963870381587218484) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925349) (lf 1099000915765919782) (lf 1925349) (lf 1925349))) (node (node (lf 3154239495) (lf 3522881) (lf 7674584206371291693076) (lf 3154239495)) (node (lf 91277957943850287122137102) (lf 131948912148504) (lf 1098976173398753330) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 981902372551442508) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 1004413779926663224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954848892909928580) (lf 3441023) (lf 9003001981259928535060) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 7084333443002902364200) (lf 1098986069003403332) (lf 93696104730989123407855638)) (node (lf 6241820755) (lf 891817738707189768) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056519836713138) (lf 1004423677276291154) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414155484147122316) (lf 10939531340) (lf 8117477209723059650596) (lf 8117414155484147122316)) (node (lf 1548349) (lf 116560715481146) (lf 1548349) (lf 1548349)) (node (lf 8120967193) (lf 891817739512496148) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 8117315064743311228936) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2751668233) (lf 3490077) (lf 828739301008605196) (lf 2751668233)) (node (lf 57727112241189) (lf 927833887449874456) (lf 111057654333488) (lf 57727112241189)) (node (lf 860231) (lf 1135012667535654964) (lf 860231) (lf 860231)) (node (lf 7852597349) (lf 122607894986800) (lf 7852597349) (lf 7852597349))) (node (node (lf 82209907356971112272592904) (lf 3227987) (lf 1098959680723877908) (lf 82209907356971112272592904)) (node (lf 35737416572945) (lf 131948912312344) (lf 909828286778523704) (lf 35737416572945)) (node (lf 5436465229) (lf 9150548944137946316878) (lf 5436465229) (lf 5436465229)) (node (lf 7584211047) (lf 945860937725395004) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 105564055535640) (lf 7305676355290286866468) (lf 3825410069)) (node (lf 35737953558569) (lf 864783493874843688) (lf 9003074068540780544074) (lf 35737953558569)) (node (lf 64327672045637) (lf 1004392886252634124) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863572) (lf 1099008066416705644) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1564823) (lf 783705503086870544) (lf 846767993437683750) (lf 1564823)) (node (lf 139101174472861) (lf 786508) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956382669815962) (lf 860278799299035172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 945830694041813000) (lf 139105067180253) (lf 139105067180253)))))))
set_option maxRecDepth 524288 in
private def p32111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2a5bbc81f1019155e3ae8556950b2ddc54254b5a4e643fc2b792908aaf04dc2ab54b3887e1b6c33c43d988320f62653c04500ca021a453c8d3114d2dde653839707022dda653cb83070a329a563c05308a52a165638a8506fe2b4aa58d4a9295552be00e8086a95b38a42af8e24a957019413945538c8a191c2a954a98d5a1aa44194317844e0c5aa53c441025a155aa52c7d707b124be220855690c3242c43048a98e5a24bc45442df81ae0b7aa51c65b04ae215c48f43db88320f6aa50c4190fae0f6aa4fc18f03b9527636d80b105990bbe20e82eea937105c10e842a848b08a434c8244a9330baca4bc7170e2619e2a4ac225012e0af263ecc7d292a42a426090caa92b31f4a4a84bf215952562628c7da17a42e426b90a498cf134c26784bd26852afe9de8abf18fa316c1cd8c6698fb0e041c48c7c957f4ef455f8aad07062ac2a49c04f02ad33de40f87c299d333a467b860719dd524614e828320ed523e7f19005050a413aa46d201051649baa45c4c709864d62a44c0392909521e112809f057951ee114947aa90b1a1c223489f89b61a1c3638433044a025c01c82bd113e111a474c90b11d1520e34c877ca903048401d834d0ae24faca3fd3e5029921de4858876a8fb012c11f547b80960912a3cc691100e1df2a3bc43309b206ac9f8942911d621e64698878a8eb014c9e454738cce19a43f153c38d5e4f0a134c825104209a417842dd8e06105417e80d705b924c64aa8957126151c60738116a8df0ffc217546d9076108aa35c21f085d501e3428031280d51a634287eb0dd1519e34486c7044a025ca0582bb28cb24044455463a89e20caa30c43d0c92191c237545f82fa15f40a6545d813e0aea458c94f1161046e5ff86df1849045608d81ef0229090e114804f048528b617b83011459516e09b855a86bf104c1af45bb8b76171c56b545986c24f0aa2bc04b2791515605384aea8a7191c37b80290316081aa28c95b115106c631e864d0362243443ec95710f9513e3e987d10cf151363048bfc81a34634901827d1ff90336066801501a109c61158270a897029c25853c384564f0aa22d28b098249ea218c417074610c2861d0c3269a51149a050c3a896130c26090c2a8974dcc26d90b6a893105c2185447830a17a2a22c4c90982429a27bc64901e613daa21c0a70965153e3ec854f0bf55106817904509b63e42a1fd43f269a1364861543f89ae1374853543da17e4e0c26d9348a87318f410c94390c9a50ee46e891192262442a1cc219084d50de3e78189077d50d620c87df28671c2441954318c8a10643f08832889f0144227542f8eee2042a16c75d026e0c82a15c0e7043e044a0f0c74d0cf21e543c041df83be07ac0f054298672161408f814e99470e5c1c28ca2a84f1a0c11d485f911a254442f54258092055aa11c10d0191507e095941ea843067c31b541f8092073c0ab541d8fae20caa0dc1d5019d5066492888ea82f0a5c9d554158fd213743745413805a135407d80baa8230a449d5540f8cc61974235540d8fd2160c3b5540b844200dc11e54098d8a1b92a03c221280b0d2411e54038fd61b9aa00c89712454ffe4728925928a24929fec34927f31fac3b5489fa7f2227a9f9c04127e54fee3d1817306e14fe64a788e2a7ef1c6c29553f58036005404448ef91de253c4454025804a00542274239807208943478238a7e7043404453f18d1600f42c28446a7df1d6c3f08322a7db15c4090814ea7d71a341a6823ca7d31e8c0b985b4a7cf053c9f2c89110eb24b443a53e3809a113a9eec1ef03da0bbc413837282c31c3c177415b8faa17ea048c161002e056a047c0910026023a375c43f27b91b9e37586510dcd4f869ed8156a7bf1b1426286e8a7bb1b6c05884b0a7b704a40938206a7b308a4150823ea7af10ec349844e89ef1c6427b53d5883a1c6417753d388761394227865f09614f4620e82eca79f192438c84faa76f08bc9db48b38012000c459489d8c9213da42bc857113924be4ad892e91db253c4774849909223b29e4c2290485248621d93c89203253c44f484f909e2402426c84d12414f3634d886c91671b1425148999132254445953cb92a222629e4c6970b321142174c41d05d123d621d844e90a7214c47a53c7913225444504897929e225a451c945114521b611482448df7243c49a886c8def05b40b8802882df1bec32f86f682d705bc0b58028885f105c21753c58faa06442fd53c380e209ca9e0c3f9043a10ba212c40f08494efe09583208f0b020c04280288eff1e14330877ea77b4ef49df839506fa2b029dfd3bd194e0dec56953bd871e0de41c68ac6a777174c2e885bb15e94ee6393872526194ede095875306414ed60f681f503b94ece5708cf10b8e338a980d3b32602136c97753b38992130c97a53b183de07dc0ee53af86c20eb29d6c49126354eae1108238a7474e9c9d193ab238a0ca495853a7a74e0cfc193833b23554e969d2833f067646529d5c32d068646629d4d187066e48ca9d1d3a3274f4e9c1998349232d4e9e8dd832f254d4e968c2834924a54e8e8d6929f066e4baa930d2610e4a1c8492f5261a4c21c9c99a539fa73e4e86289851d0a0e33429cfca5119de147c5274a518a22145427f8a50a73b01a40368206a737013422953998092057a9cbc5610ae6455a9cac2190845) (ReplayFast.packedGroup 6 0x1d5e3ab8832aa23013c436550f90a62212a86c0670111542ea8584d9098e499aa85d26d098649f2080c0d70e060402a84c62110721932a83c82107b50f063e683c0aa0b1b4416455038d2e114a46bc93f11ad5146026844c90d70ba4177871305991e3e44a88ea8bff514443545e98f9e126c2f445fd8bfe17f42a486388dff22c444483170f1e1bfc48c44e381b2138c241872caa03198419048818092032243ec87d110153fe0748118a9fb019413854fb85960f72a40d4810c9953e6349844aa9ef1a5412054f5832217f2a79c70109c153c6357846ca9df201c2d254eda8321ba2a75c19b0fc217f2a74c8430849539e43788dca9cb039c9e854c5808a4f22a5fc845084a50eea1d864ca96b49b42679086a963029c0674939899a420246fc8df12715266a23808a926f1934488893690e321c4081548b8e1e4f42a44c71927a15216a5f94b4a9031fd4a3bc93f121951b61459190a8bf229c443545d843a5122a23c06100c6081aa1fc851110950f60f4891c82030404395887190e224e2a1cc01b010d50ce3868734a853011411f54278e1e0baaa0ac8cf1229504609b940d8eba0c8a9fec41d29890bb611582eca7d71074a4c53dd845652c20d8c20f03614e56017945e950b1a14a064a2d8d1a4ff24b2c6852829103e207943892c750fca1e49618992522a4afc4db291125763e9943285bf105416f4387870e2a124adc30314592566207946c92af0884a404955886652124a8c03d28ed253e364945c929718fca23494583e24f7249ac03b27d5244e1109426921700f4a1448fb8d06504218ac227062908d61108234884f103c21342b9844a0ae215ec22505790afe11282be8577089415d44a7886e129a326c63d0c99095e111825684a7088c12942558446095212cc22304b1128e21b84a285c31054170423b844208ea11bc221046d08f6110823c8633089c18c48e1881e4e52211c40f0845111e21984468a8710e42a14463886a118a29fc4390a7d151e21c85468a8310e42a045e98c7e17a2270c64309c12176470885c91bf238446f48cf91c2233a461c8e1118521c6470887083d3244c0f4487f922621fa469c91311f521be489886e8023234c008489591a62252434c8d310d122e646988b890a3242c42848679216219a481c90b1205215649a8854926724d449948ab926a22aa3a5c94b0e95216e4a5885a917b252c45e493f92ae2552483c957120d23264ab88c89233256c48c48c792b6231a45fc95b117d24b6496893e91a324b446848c5925a2312478c94511e122be4a288ae90cb251443248ad92a222b2444c94f1111211e4a7884691fb253c47e481d92c2207249dc9651039247e4ae881c923b258c40e491b92be207248cc95910391d2e49d874a8cb7246c32d49179232196a444c9170cb5221e48f865a910b247432d41e9910e07a2441c88503d1217644481e890b3220c0f4405f90b2017a42dc85b00bd215642e805e80232154008485190a20042425c84b0021211e4238010a80b08843429404a9c701442ca8452877f10441df43c188220f02271c64309c5129621b84a48a8b10e42a253978af64e5aa64c43b29912b0620c8ac088a310ec228415b8c8a056a653c2a3194d52ae11594aaa73710ec9cd4ac788762b1aa59c22d2965529620c94a4a8b31abca2c547d845251f2a43c6c9290d51c610f947084d303bc1345455887e5152a2dc75d28b5510e21f9442a7e310cc9f8540b8d12502aa70c067281d4fbe11793eea86f1044a1b544b887e512a227c43b089d4f8e21d93e28a9f19142a74161883a05829e2c62b27894f6602793d885d7107417542f1883a0bc211fc229047d0906114824089f7192427d42c7845a0b1a165c22d05950b2611682c88bf319142fc444d88761132229c43b08a5112e21d844a896b10fc25a44af887e12ba256c43f09594efe11793be89eb192427a44f98c9213e21b7c41b06dd0dce20d837286eb106c1ba43dd88320f721ebc41907ad0f5620c83d484e708ac139426f845609ba13ac22b04e90b3611682cc863b08bc18e4321845e0c822adc4410ab51556220855484db08ac136446d887a11b22dcc6470b7116de32385b68b6b191c2da437188360dc29e0c41927810c961178324863f08bc18f4323845e0c8a167c22d059d11be21e846e88d710f42354467887a119a234c43d08d112c621f84b0896710fc2594559888215622d8c6470b6116ce32385b2885b105c216442b882e10aa2ffc6450bfd17ee32285fa8bfb19142fe54c3887a530aa2bc69528ad154e2208552a93b08b4a4e54df8d32090aa37c21d28dd4fa632393e8a85b08bca1653fb88364fea490c05112415376387873485db09b413986a905d9536e096815ea9b30ba407794d781ce021a440c88103d123064a588c0a9ab01a410354d38e1e1ccaa68c8e91281533e10e842ea99b21dc4a054cb8d5a1efaa64c69308a5531e37686ef0cf1531641982e7040d530e03886af08dd530607780eb005152fe2b1857d0af244daa5ec7d50c5620422abc4410aad331e2b8935095831f5c1eb4451808e11422dfc5d90ba216fc5784a7b8e161c2433c4387870e2b0453d838314f12b061cd838916dd0e1e1ce838707322b0265fccc7197d52ee8148f9503523eba663ccc30a6a331aa5cc0650086021aa3ac69b28e952de8af935b0ade)) (q (ReplayFast.packedGroup 6 0x37fc20c841b2bc6390c71a8e5d86960cc471dce5d1c7657be3a9831e9c6b29e46ff95c11b02370caf18e43035207c40fc81d7082e38d458d55e3ab8210640f881f9082e202caf14e3594f237fcae081f103f2390c71a81d71611570634a947a9c6b10641f18bb6963f29e46ff804f163e549c72c4b1f9c6a570472e841b0832551c71d8825082e1b74af78e43101e0ccc3f58c7f163e31ce1f18c72abdf38d420c8417080138d6ae0841b0832551c71d8a791bfe013c412841d082e21b432f86950592396471a95ef03a6203420155ef8dba397441284191c86203c19987eb2bdb0edc63955c194f237fcadfc04f0489392e010815c9c8b1b1ca4a4a79846609dc53c8e3b2b820cd419783371b86390c72e95ed1cae1a0c72581cf1b0200dc9d58e451ca721944474e4b8832105cadf80909c8b106420e819f03a6073c7298d811c8a02fc0498097013238d472586db059d391626c89211c8957b653c8e3b2b820ca471f95eb883657a620b83acab83395cae0848b1c89579e0e89398abcb1d444028782abc707642004b1996362c641f28b1eabc31ef4aefc7af1791570611982312b820ab2aeec0a5058d57661898888ab8357642ae80472b8223d2aedc14d27ca244aae0c2332b82395c3418a791c7609dc20d84170d2e39743a08237112224b43b487a707595766ae0841708360eb4225882b0d2e1ef2ae6c03b029a4f9411d55cb8e9204942a155c780861644ae1c12d02b9570611882ab046556ce55f8e4f90561f0253cc23304ee106420d8417063e50b4aa387531c9e370c72e8571069a00ec346823b112224b4ae687a7075a2afc71f4233846638ecad98a78ab7b08f43b495bb925a2242119c2331bfe106c20b95c114f3106cae1841718b62da420e8a78955b1f940cf84048467570c20d841d082e2ab4aea8e3b28ea391411995c30836105c72e95bd1b86572c01e85852b8e316c3a08317116e22c443b893d029a1da41cd95baabab106420d831f063a198400b93c8ab8f56cc19c8e3aab7b397420c841b082e551cae38e3b065a38fcadcd5c5075508ce1198e5d0d1a1a2caea4233ab7237fc34782331c8a24846e155b9ab86106c20e8417155b56f462d8b6914f356e46164233abb2352cae1841b02fa29e41198aacabb319eca628dff0d1e3914aebc04711e957566ff94751c89570e20d84170752570aae9c69708a157463a08768ab9f201c20155cd8832106c18f87390ea61da472e55cb8832106c08e811f063a38eaae1d5c3082e38fc53bca7706fe0e145584a7794ee0e045b555c98836105c1d455c79cba106c20b8e572b8a2f241d587b11c7d571641587bcab87106c41584172b6638ecae18dff2b7a39741968e3f0f7a0eaaae1d5b31c76106c20b95c1865256eaadfc777080956f6ad98e3b0836105ca6f8dc3065656ee1d48e3eab730bcc71b55b7808a56d634c93c8ab67106420d831f063a551c3308753002e370c9e48e5d069a37faad8c41b083a2356032826c8f230fbc4ac416987ca05a43c8830d06f20d7c4ac88bf11a956be3c793aaab5b08b411582ea8eaf1d6c3ab47f58f9a1fd2ad5d11726120d348d955a9807608d2ad3c69727c5138607084e0ab4b209c39955a390be08eaad0c19b0fc217eaacfc7770f81567607180e50051539ea738426830302d40c081b4ab37060c3e683beab331e841ba5597843e56561d39448ab274f0443555919192247aac7c895110d51de14991908fef51dc3fb4ff39fe6563c8db828f249d563e14e829723093fce7f9902105223ef2ac6c6f70b6d562e05280ce8237046c6104d138c2a183c6894d078b9a176468355898b96178468d55879846178454c5585ab06307c3048b12ab07181c3108b0eaaff1774abf55818f9620e2abfc5db15eb170c57a53798cce0b329a1cc7d12c24d0c26d9378826b177c9d94131826a04c4103557d8c3a187c3028b40aaf7011c0465579953e1b7c54d55778a9216c2abac4fb0a4d55ce009801b019d559610983ef10760e342114d058832063c1034a5f831e0f6a52ed5651a51294e5298d2914be14346824a5394a6148c2878d0294a729742858a52aae31c6407984f8aa8305a4aa0556f838a4f6aab6d547274555ae05295698da20b2aa8fc3fd2a3d559e28e956599ea14046825563831e5292ab0c7530f01557e02080c6aabb15242da554daa9a065418e555b8d221df2aacc05904ad550e38c9542aaaf0ba4aaac1fd06e95536a16954d063d554e36c82ccaaa31a6ca71554f841e145ca84554d8eb617eaaa5c0430111552618694368c8305a4320554782560c72a40c1730b6d190632084110f220c341af88c3127520e641c948084cb0bbc12e8265075d5516a6082eeaa8703cc17755418f220d7aa9fc4f7293a5222a9ec01d02ad54ee1d09448aa1f543c25255398a924fa2a44c0f3291154de02694c8aa271064a8955358086511c014553383ee0462a98c047089954be355846ca97f0864a5f552d82560572a22d44524d154ae34c8240aa530114a93c69510d9549643f88dcaa473ff4934848f2511252e3e7894a831b062c0c68784aa430314a2943c183060f02483c18b031a00a21e0c3eb078123e648388f8aa3f063ca50551d8316054c0ed551b903e204aa8cd087210212fc8415517898649c2a8ac79b10651c1e24d84e18e0e1382a89c7db07b2) (ReplayFast.packedGroup 6 0x30361298657062d2c566a08c2d1afa38dc20c841b082e0c74aa3831f00421d4c58a84031c4638546df856f104a10644188417080207549e28e270b462034afa8e1d0bca303258ac4190cde10741678e031c62388c70a8dbf0ade08cc708834b162a0b4c7034b158832107420b8c33185e30c42d183e507c630d43168b14985b106420d9607063e1984616947b1b7530b620c841b063a0c7c330866f083a00841678739023a59946e982331a765754a3d8d991b0a36241698585007a0d1420d841d082e30b463d8c30abab51ec6bc4d3b8832106c18f86612baa34eca3d8d989a7751ec69d8d90abf321dcb274d3b854e34ec2478db09ec3225c12a4dd39a82374c34586851c2a3664ae08f289ba7350420c841b2cce1a1caf78e311b7657047be4d4186163504347868d2bf135066a08dd31ec259b4b328d411ba635e471b8da7007e59dc119967b84f23622b3cc01b019557ce02095f2acdf005c01080c8acb7111cb1ed3ff0dc9374e20c841b063a367600b802101953506b36803f2cca38dc1198d4106ee09ec6ce8deb2c0e37ec6e9856d0e7e08ec448892d2c7936761198d4104f659b401f834104762244496965b2cf215ec119803f01ee09ec1a0823b11262184b37888f115e23a4223823304f6367407b82330cde1d4cb118f5b1d4a39d428982d3061159e62c28d9d0e7258f63b487a72c7959d640586f8acb708cc01f827b068208ec44988771c6e369c090856f2c9d3506b36803f2cca596c71b96751a82369c6bc96771ec3581c6dd4d419a8200fc71b96071ec23de4b3bc34d2ce208ea6a0c48d1a8204342428de6aceb08cc13c82770836105c1d48e7cacdb599471b830b04663c746ed803b2cda599cb38823b2ce709e474256718e7e15c4090888b1126224447e8877125a150c0a685cd0ed159be02c817b010159b61a695f8a7f315c439f93f8acd71da4b34c5cd0a85599e18595f8accb106420d9546856f093c15b8888acc708ecb30c27904f639f2b2fc2d3060d588e20c841d2c4559763d88768acb7122cb2d4f5b9ae604347ad565b8616106420d965b2a8e57e41a68ddaacb738dc78e84391b3208cc351827f0616088c20c841b083a0c74aa3831f2bf204740108ddb0e7219bc01d8571059e244c735888b11fa22242a286c70d92178c79495f51e2d5966735965785a63a12b2ac419083a1b44b1149658d8e2592b29c5e509495946a0c86e4a7bf02fc30a93deac9f05fc0a64da19b0a587c6d0564d85fa1b92b25c2fd060a2a8a6e9c343069a374ab24c59902b9591e3d38768ac8b1b24a2f9486ac8702d442356418cba51eab1fca1b173e0be45dc563d8836105c55f4f1384ea004c43642358cce1be2119c2351e2608cab1dc8c110b158e65a282f91695512e42686bc96d31b3ca254a7794ee2da2b1bc7bf2c6b1ec45e456338f861df2b18c0f9108e218c05c562f825a1644497562d802600740ae4eb59d6a11d4762562b8836105cadc5629866e3ac2b13c41908361074b12c31f063a19a400e8274abf3106420d8f2d2bde3ac2789cf132bf23c92b11c0a5059d57e6afc8f3b88e63ceab10c09701753c4eafc848b08fe3c4ab0fc419083a587636d80b1059d357e25d86e4846b08cc11a841d0836197413a80652bf2357ab0dc6c71111357e6af8481092e3cea6afcd5f08fe35aa09ad61119c204d456c56198bbe3382b0bc2a1048558563d383ad1d51584e423888b047558462d393b30b8a173456e560f8cce12c2b06c01311e908d6119844b046a23d2b05d4cd272958262ef8d14ac0f106420d95eeabff19fc19c95feac0b2bec690c5c71a41580e3468337047538663e18abe9b3b106420d831e846b1574afc8419083610740098017005601440238053009a09b413a82770cd20c946ce82351e76357c6ef8e191d6a5806341811f066a4eac449887702fa053211ac2351be6120c6a053f789be03dc9fb42358832106c192855d0902351c6b58d510d06047c19a82351126224443b892d029e06ac6b385931ae657fe3a08e42abfb222c449884710ee02d40a74d9d9b6236742418d3aabf7240c44955f988361074afbc6af00e209d2777ceef0f6e1ecc7bc4eef9dd21ebc77755db80760d040bd95daabeb1b3ca2155f3811257c600d80c8abc7222c449888f11da219c49284a30176143c37255058132224c43380be9cbb13943754e5980ce11b272bc7230dc5101e40581d5080d390e3d7857d0ed138fe26d8abc9c771a5c2c9939a9c6f106420d8e35826e1d741924dff8d9e1bc26e1ce53017533363f286f0994b33341c48ca49b03106420e95dc9a97106420e950498f70e0c1c08c65829a53343b44b1f8cfa2af639186e494f3073c2004233905e2c7c6e18e351cb208cc7218e5d1c6e395c3998723178d08ce58f8e3514f237fcaf18233104a106420b947b08021a640ea880c846738dc71a8e591b8629e46ff8233105e080c0f88d81157a38ec71f82a71a96044c72b873301f21c8c5124abd9c6a57c471f8e371cb220bc20d84171cae1ccc3918c6518f60e0455e55f19b0238dc72c8a791bfe08cc417820303e20a9c6a581131cae1ccc07c87231479578e20c8417080538ee20c841b06560d1471d4e358832105c71a84031c6a29e46ff95c11b02370c20c81f103f2105c72181d703522c6472ec4190836397271acdc314f2))) (q (q (ReplayFast.packedGroup 6 0x224c43b814f029a093c1ab8180849f067c24684851aaa37ac77041818836177463141778aba08cc6c68d791b22047c19a827b047657e4449409b9a7606d4347803f013e157458a809b1b1a35e408f833502ee36ec12793e5057105de3a08335023e08ccb3d82b4813734ec0da809f162a026c6be85a50832105c203409d891637ca04dcd810d1e00fc219855d0466088c0ff882b05b20adc04d8dcf1b8e37dc6fd86c70e8208f44458893111223a434f86a5088e377c26684c11bce378c05384e5095e5574233409b85b20adc6c083df0d1e00fc219855d0466088c2068311023e0c4c73a8d391efa08f4445889310ee23a40a7814d088e067c10584d7099a389c02c8177108e026c04e887d03010c4e347803f195208f2188c2b70d1e00fc2ae823304463b2476789352ce2224c75f88e9088e135c26684c11d823af475c85eb28aa139475a42b7856e373c1a68ece85b3157462282d9060f0c1c6fb83351d910c1e347803f0622111c4758895060e3682188c2d5060f0cd463642d98d1e00fc2ae82b9112621dc474844705aa093c08f8c6d1d910b566f784d71bed0ae620c841b082e08ec13b84030eee0eaa127c55d0832106c20b814f033e0b520dac09f0aba34ec58a82330832106c20b8eb11b32376c01d8335023e093c1ab835b06ba3b6415c82d906223ca411e889310ee053c0cf81b51e5a0b562028777075906d601d8b151d62047c19a8d991b0239ac11e889310ee053c0a6820b111e22bc448892d111622c436383df1a6a08cc111840d083a105c3a083190ed62a141dc83bb0fce380c0da8e8505aa26dc43d82790dfe0c1a188c11f066a08cc6be8f2d0e8259cc15a42d98832105c34686891e5a573c79442b99d6208cc6ed824f06ae3b6408f833500763bcc16c823d0ca2194c3448f292caa39ac1db95a90632092445a88a305710b667798eb11bb6047c19a803b0aba106c20b888b1126224447e8877125a053c0a681ad1e420b6479683ad0d1a1d04b2342d9823e15742c48f1d0e9230b2127c2332ce600ec19a811f04660c44189409f9a760b6404f824e86270c4c445823b0ca6193c18b889904a50c4e44b88b118190c466c09658849f366458a8eb11bb60cd420e824f18663604735965704650ad601d868d062208ea127cddb0afa15dc7968c451e41027e16c8d3b162a027c6bc857b162a363415a8d85023e0cd4347803f086608cc20c841b083a31746378c330626092411d888b112a093a15ac11f066a15ec11984190836107462e8c6f056a30ca04fc09f0ae6027c2bd8def188a15e46fd409f9b02027c6e38d811cca0cd45df43118832105c449889110ee24b40a78aad0ed5027e188809f1b9e3b3c1a68e79046610741698c329c4f35cc7ad95f28623027c1884e03862e0c641ab83b9036a54944ac4ca98e82047c449889110ee24b40a685e10ed10c4615b8e270466106420e8bdf17560c4415ac2b504990ade19b83351bf5027e347803f056e027c6228def097e111c47588951b41027e04f8233083a32a47018335023e389c619824d8d1e00fc219822304920934b094e2788362f3a701c419082e573c7644ca98d1e00fc260844711d6225411e8335188a31b215bc2b70d1e00fc2198eb91952378a6f5c10d2be535f620c84172b9d0ade6be8db71bee3b24347803f066a08f421982b69b6f201c7014d7d8d1e00fc6be8dcf1b42222c44988fd11d2111c26b8def03aa202431b85e30bd637ac3a3c1250e8d3686347803f04664eac13f8df29afb1a3c01f8433188a31b4654c335047a0ade15b888a98db1a3c01f82331d82135c22388eb112a4eac13f8ec4988b106420b81d511a3202420247478e92151216ccd3b162a0b647568ef31bae365401f868f066a047c18a889310ee23a43a38f0b11a225540a784c1033e3be405380cf008212346ab48d18af6375a3a3c03f0d1e3ab46eb8335062a222c21996551cd20adc2b785810b0a3bfc7818d7d1e1d1d0e3488782856f08cc11184190836107462e8c6f18660c4c15b4315846608ec13c8e8085b334ec58a81f103f20b646c681d7065e0c521fbc3b71b42361408f84330836107420b81ad07d60f8c6d583f71b6e20146548c450626093a1fbc4c10d8a1ba2127c2330446106420e824e87eb08cc1118419083a105c18983e31862093e127824d110e211c35f8093059d0c5620c8417176e2ee41f18b0885b334ec58a8c6d1bb62c54758832f0466106420e82d91cd60edcb2b8c2e85b3047c01d832f2c3e5954b118f171e521afc32f866f086e1a2411e888b112a22c418a87e505b10c561198223083a1e0c79687410fd6221c18b824f18690b6601d832f1a6a1a2411e888b1122223c48088b111a2249416c8e6b2c461afc74286e305b71c8c79242d9823e08cc20683b70d8e0ae415e831907ea0fdc18a86e305b60b6404e87430e8e210c0d3835b2879388e2458ec49c3b003c18c4e038d22374e36786f89a830b4c6e54c6d883231b46e98dcf065e31bc1db8d409ba71a3c01f8419082e0d1c6378c7707c608f44498877192617740a84c6d98da15ec6e74c6d98da15ec6a04dbf87ca2ee26bec6912bc935066c08dc698db0cbc1db8419088a31b269dce15091638aa493c92d124d0b56119840d05aa0b5ca1e4c7b833e100258bc4190836105c62c8c5b07c62c5a616c5cb0a85) (ReplayFast.packedGroup 6 0x1d1c2f184b30c6e3eac0cf8099099202fa0dac323076a0f0c7228f9e816b0884330867b066e0d241a18fa31f4e3e94190832306c20ed41e18f9d1f3e1a8c04fc6c728be391203bc6610cbe19ec32e802b002e00540098121013e1cfc03b81b51f9a3e0c1888fbf04ae241447e88a7127a02d419c8fbb06460fd61da83c31c8a3eda12bc4390a8615142d385e308da12cc7e18fc50d42026436284c913b2116ca1f41b58e7e048421c8221069a095c7cb81b50a8615142d385e308da12cc7c68f8f0d421b142f2865b1f2624b443a876b27da0c4e3f29420836b08840da42b7912a24d212bc34d0e7e095c48288fd112a24f448986bb0ed1095e12b873f0242150c2d3846d0b5240ea12bc34d0e7e502c127c891125a390a03bc1210cc219ec32e825700ee093c1a68406849f1cfc090867b049e0c4c19c83f5056d0c4e24a865f0cba468420688ff11e21bfc264919f0962139418946ff892a468432e8483233a11ac0d184df233e026436284a2881b150c2d3846d0627120c8ce42b7928202d2127c73f23520ce412789411c85093e09083f480ef19ec32e824f00ee09dc14f828b056e46e41fb9178856f1cfc09086610cbe19ec32e83112a020c8c145829f09060ada188c34b27f206a44a0887727d90ade21c82b7114a240c2a185450b4e178c23684b306250ade15b83611fe501de32e867b049e1cfc09086610cbe10e403b834b068a0c841918311120a150c2a285a70bc611b4259848306270ed48d891bf23b247541b083c3099245c48bf89d90d465912188c3b506aa229c42b8313056e0d848dc91ad1c8a0f0c8be42b7876a45e4722916d0786459a03bc12108720adc4a0894310ee01da15bc67b016b1cfc7214077a7da053403b8c81137202d4008424f824210e4110834d052e093a12bc73f024210e415b831104ae101e14b823b11260fd643b939484af0fd412b43f786c209ca12bc73f0242241412b854287eb10e439f8311024221e49ca43138d465562188c34d06960d14190832320e241ac834835506c20f0c830906304461a8c14580590d8e528a15bc2b706720d3483342b7856e0a7414b9064856f1cfc090817d029a21cc43a88fd1122150c48982578b4e11b4241906c813f198433d802b002e0adc8398f99052e027cb009090813f048483982972bb6427c14b832106aa0d8483c86a300b2095c04f93aa856f0484330867b0056005c21c82b723ee414c11082972bb64c4418892e106260d1c190832326720d541b083c3244248bc3518059012e095c18ad3cb10950c4e8fb822120a6093e127823a86230a5c0159600856f198433d802b002e125c7e78bbf066a0d1c80a902b060e0c8c7f283b5078609fc15b8fee860f0d04190836120490b6626484a285730d84190424f912621dc0a68c8100ee57f2126c6610cba00ac00b8013049a45848b190e11f5e417412785a708da16a48a0424f849e11b42409140856f1b1c9d594652929093e39f853327d20adca05888b11fa150c092824e856f0cdc127c32122150936299824f08da169c9f482b9049a413c15b93928573433c7ca82b782fa0ada126c121057205f412642b982420adc8fa82b905ab51fca0542b9866a0c8496f42b782421cfc2a1890510f2053419c834d0642469a127c24f23ae4dac81c82b582fa255a127c1210b521204126d0511f961cfc1108543036b57ec49a41a78aca158c8b141a38cbe1974272846b0303006c2584177807e08f209ec021019d036e13c93aa813f4f2c446409d8832105c0e988d0813734ec58a809f0aba06d401f868f0136027406d8d8d1af2365419a811f047a222c449888f112a22c443b8925029e06b41fb8dab063216243a48da681b7388c06d832f066a375a06dce230d1e00fc2ae80db1bae0c5408f889310ee053c0cf848d090a355c6f58efc81b7388c347803f0aba08f4449887701b6047c0a7819f091612342428d6b1bd63d5206dc233083210740c0409d8d1e00fc2ae841903e207e420d8417056e05dc04e8ead1d9e08f4449889110ee24b406d8b1718b2316c0ed862d07ca31a206dc13d1d5a157420b80db07d60f8c3b685db18f1036e7568dcf0aba105c0a880db0bba31e206dc41b082e0f9406d413d9d5a373c2ae8419082e31ac0d1813d02a21774638413d9b9e106409e8aae8347106c20b814f029a0fc406dc3812c2a1db204ec68f007e10cc2ae82330832103420e8417013a37ec7878d39023e08f44458893112a21dc474814f088e067c0d681a703462c5c1ad824f18d630bc12680db10ba31c448a8511108a1932127c19f162e0edc1fa8e74813b08cc20c841d013a375c0c0cd811b8e0edc6a08c2e813b1d04347803f0466106c20b811f013a0c544458891116224b418b876906ae1e9c1d68ed4813b047c3a0868f007e027411e4177856e1a3c01f8d8d1af236546dd811f047a1d0404ec88b112622444588877125a0c6448583eb0ed5026e0da809f1a762c5404d81770aba0adc1278891125a224c43b868f007e106420d8417013a1004201819f0fca053c08f8ecf1d522afc3d3876c82ef1a3c01f855d0832105c0bb8181188a573c18341818d1e00fc2ae824f112623a42238181188a37bc16a84bf1b6e378a0c0c03f049e224c43b8419082e06047548c7b0aba05fc0a8424f8d1e00fcb3182328303047c01f855d0466)) (q (ReplayFast.packedGroup 6 0xac00b84391f9a3f147dd86d101323edc0b38905120621e44538011034222141288fbd068a593a128c66f0d7e0c8c19083b506c20afc1288fb4834319fc7e541798132131cb2941678aba011c02980130342150a06fc221044a3f343688fb680bf048c3378667008e014c0158017002614cc342831100be037c1108fc51f6e3eec7df84c907860c949f481a113b5037e34286bf0e7e10e40b380df1111059e02f802b0d0a0c44337804700a6005c44589351f6e3eec2068fbe81bf00ac09186670e7e15740238053002610e447e85430b4e11b406f884708c23f0c1a685cb05a9037e04c84592069017e015868506221afc39f855d0872089406f805f1111037e04b822500561a1433786bf0e7e15740238053002e004c445893501be3eea02fc097044a2404a4a805f0575048e33786bf0e7e1574023805300a200ac00b80130d9e1b6c2a081231f363f347db81210d0a089404b80df860e216a02fc43911fa211c2a2854302ce037c1288461286e232402f41238a820c2c00980170056014402980470aba05e436d86cf0d7e1cfc21c82210d1a105411e81210246222c4488d431a7e3ec47cf8901111224b45169467292a1dac3b487050f9a20d43c4891f11920efa2a0c04700a2150420a812502423e8a20ac55d0d1a004c00b802b00a2014c02381790e7e1b3c36d823d112224b43b4876b106a088435f84391116222447e86670a8a150c31f85a70f9611b43a284150b523fa220ac78d0442025ca338847082a1c140b380df04a2118442a881c8e8b3fb481d809708c2211a2a0c013002e00ac0288053008e15740bc86db0d9e199c35f873f08723e6c7e68fb71f7604843428225012e0c1c15d82d10342150c482884f1172004432d831704a20d5413a8fb48343169c2d481a0860f199c35f8439114a228c4818851122e150c2d38461034105e60bc81e983d20cdc19c8f9a83d33e8c1a68fba82f31b6c367866f0cce1cfc21c832306420ed40bc8f9b1f9a3edc0908345044a025c7228fbd114a0d8448188511f6a150c02e85a7034311b47e141798db61b3c35f8221069a1a341a18fb11f3e3e94722836111463e7448b86a31f5d058e023805300a200ac00b80131f663f3c1838047005601447d9812100a63f3c4dc855d10b2414c34488992056058c8208017002a240447e8179066a40540d084b30bc6151439c8c62834319bc36d83231fde0ed4722417991fa2404023802b00a23ecc09080531f9e26e42ae885920a61a2444c8163208208846b88d75002a10e462c82d5034a06840d581790a8212cc36d8fef012e3914a33884701be07a442e88cd12121d144a585448a8315742f185cb0a81216602381632082014c7e780511f6604844dc855d034e00ac00b80150a661b3c25985e310b2240447e85450e8e19643298739202a22648158aaf1fde216ea4a83b50645216602380531f9e01447d9802b002e004c183c88b18d9058e02380511f66014c7e789b90aba069c0158017002631a48298c6f060e41340b19050860f026409081ab098e17940a7887311da23f425286590a89058e0908683113240ac04c82211ae235d421c8aad060e3fbc44588930d9224044238877292a253c0a7814d01be06940d0816303d2216446687451112316c350885a8e8b1d143a483be98df011c63490530132014c7e7822100a23ecc09081a70056005c0098439066a0d1c1a090152056409463784c7209a2ab47f786c920a21a0c183888b120252541da8323063a1ce41b08c5b1fc931be00a804700a63f3c0288fb3066a40541a3902b0682409463490530442069c0158017002631b404c8d731aee222c449890111da219c05f80bb033e06ac07b904d10162ab47f786c9292a253c25184a5076a0b4426f85e3063a10140ce80f506c610a41034c69808e01447d980531f9e00ac00b80130d1231bc63684c91116223c63488ed124a116c8234c6f90ce224c636c30720a131a604c86c52bc5318e19183b5078639147f7488390aa220a62dc6c91202211c4448251129d31669f3940a988b11a47e1409f8d0a0ce47dd8323076a0f0c7db8225013d30ce2358fc2985f0ed41e18fbb06720c62616c46d1f5130363de88270e612c5e2d48fa88bf314cc30085f8955f1b4455695a105992ab640588d09373069c22549b7869606a49f645f98bf217942638cd8922b179466c487b92ae21ec49a48d18da21be245ac6d10de90c1e341823d27560cd41a0827704fe40548128fe506c20c1c334827291330d1c0d493e7047921f636784b090f7222c44888fd125a59aa43ac66704e1215e36d84b2834f0134023805300a200ac00a86970d26112403b8565034d1f9e26a87210dc91bfe14e919488b71b142648257049a4fdc372424d8132132405d41a7834e09342b18fb2849b197c33d824d08b6158c8a684b10906450c272849522a9116e22d856322c9116e22d856321c9116e26486c501320a5c9d5888b1126223c4768867124a095c2529413017602fc37286e909be178c30680f7033e1c6c3f2852b0c6e453a126c56320bd02d636287211abd01de0158017002a093403b8497016910361e18322880f4fa419042d987fa0c8a12bc0990d8a0b6205ac6610cbe19ec21c8fb11f363ecc7c0873f016a502c44588931122240447e8867125a1dac51687e50fd23e9c7d681b51f46) (q (ReplayFast.packedGroup 6 0xcd47638b271ec6217445c491f91fe37d47b58f7b069a28b242ec91f1ed623fc6fa8a69066a3b1c5938f630c8a1ddc58b8f4b0bca217457d4b278c8e19142f84b178c8e1914324846708d2199c00d84b491ff23fc7b58a61162e182454c4b178c8a2a5a578c03f2b5e111a47fc82311fe38b422f8ab9ab7e203247fc8ff1d8e3dac3228a89066e3dec55c8a990c062a5a55cc8b915322a4c3bb85c5153923fe0d683fd02560c8ca06866911fd2ab626c844691ff22e47b186470c9216a42338f3c835b3dac45c88230c8e07cc0fd86451e1220444098a69035a23fc0ee80492b8257d47168f4b065e3b1c3a9812b2c5e05747b187770bca2be4536c5c515f523fe0d6882310220ffc45c82010c8e07cc414864901221ddc2c88f630b523cf4a6188ff02560dd421783ac91ff19243238157002611a20d6cf091ed607cc0fd86451bea076c0d68a6f11fe29b24edd4cd0ed523fe3028a6687ff0ffc4ed8f7b1dd63dac516834511fe37d24edcf6b155a276c581861115b92abe3028ae2955b3dac3228af915fa187456d43ff87fe29a67b58a2d8c8a2aec55c860515650ffe7b5864507fe2a6454b89db8c0e2a7a4dbc7532c652506a2493bc87ff3bac7b588b90402191c414864907fe26dc7168341065237d47638091276e16444a08372936f3bac0f986450d3251ec6da95bf1bea06ac5378a6d0c0629a43bb8a71071e5124532494b86e22afa1ffceeb104607cc0fd83ff1e120774409833b2b8238b21ffcf6b0c8a0ffc54c8a970c062a4a4a0d4c31ec6247e2d48f3c87ff0ffc1fe8eeb040220a43bb877b0ee62afc48f837102a60c8a48fc1f303f637d40ec947b068238b243dc6470c8a34543248cfb19c2515443d49098c8e191466f860719c923fe4118761101a0d0c22f8e2c919b2334478c20503e61a4caeb93e302252336416873291931914324945508b236d426d8f768f9f1f3cac895489173191c54a487b89363d2a42ec6470b92176c2f08af090b70fd46da48598c8e191439c873f1b522156096855a8f970d841d4478d8b9a325a31fc6470c8a18fa3c4c12b29251d163a885528e0b075c318463f825a15522f8c44128b5150634a94c48a7f074c31944f3869a08ea230cd9f2986360a22fc6952a211166322864908af1b3c25644158c8a202c317440d80ce11a21fac6470c9211d46cf848f08d2019c69e4311966e181c59943078fc2066c1ed42bf8d8a095e343965a836b542ca8c4167a0aa43d426190f282c708ac11482aa81bf01c4a78409f8c02181c2fd8b2680bf037c023805300a23e6c0b189b900be06d41a28fbd06963efc0f481211a8e352439f855d034e005c00a85330b3e027c7e284b10966178c2f886290bde189c2a28905114e059c1fa86f91f99059e18e840506ca0d8c214820709e620ca04fc04700a601447cd81b5068a3ef41a58fbf03d2048439f81a70056005c00984390132027c48288ff109e22e447896751f9a1a14362825702ce088c1128fb51f6e0d84617831c82cf137c00883070cb5027e029804700a23e6c0da834b1f7e048439f81a7002e10e40b386690d3e027cb3a8fcc836b014c02380511f36048439f855d002a004c0da8fcd057e240c42985450a86178c2d384b31f8a095c2d484df18890c1e34f845f186506d60da82bf9282014c02380511f361cfc7e5867f1c8506d6029804700a23e6c090873f0aba00ac43b8903136e4fb42a28fbf033e06ac2f18fc90343202c31a40df8342058c4dc81b501bd0ade1da82cc849721dc4819669029906d6346855d069a088439f887a8247017412a40df82c61a3439f89b90aba011c02980510056037c0f4823d112224b412540df82c61a3439f89b90aba011c028802b01be3e941a1823d112224b43d9876881bf0144023805f0342058c346873f137215740d3802b002e004c06f93ab11162244446890111fa24b442685430b4e16a47d4846d0cd21a7c0918faf1f621ebc35e87650e36333206fc277056e19a4190836101be3e720d0c04700a200ac09081a1111606d215bcfaf04fe0fdc7ce41b59f4223ec7d741a1802a0144023805f024204947d181630d1a088439f89b9002e004c21c890111da23f40d083491f4e0adc7d881b50cd20afc2598fab0d8a095c44484df08d6115c7d442bf8e7e157402380510026178c29f85a708da2c5a15bc12100a2011c0b189b900be06841a48fa70a660adc405859e856f069c37c42518f5e1af20d0c051008e1cfc090868d005608f4448892d0aba1a341254123945a06d47d3405f82c61cfc4dc855d008e014c028802b002e1afc337805f024a04847d18f9b0d1a048c4458891120224b40d0824b8ed21ebc7d741a186920c8c7d383b5078652547cf41238d1a19bc11e834306423e941b08f9d2756037e13c8fa080bf26e40b181230cde1afc39f855d008e014c028802b002e004c21c805f1f363eac110868d0132037c445823d03d20d241a1832306423e9c7d283b507860d847cf8f9d292a4eacb2288a50496214206fc6670d7e10e447e8889108e150c2d384611859017e4dc81630cce1cfc023805300be037c0b388fd127a57fc7e540df82c61a344dc805f0672089c39f855d10f5017e023805300be037c0d082b703421a341a6873f0aba24144a185430ed217344ab41a180a6011c02f80df0246199c35f873f0aba) (ReplayFast.packedGroup 6 0x17945fe41af83e607ec3228cd919b6181c3048cdd035e2cb211cc7451e8a3d1c78c856709b22fe20d7c80703b905e63a280b303e607ec3228df11bca07646f685e502f2157c59941799bca37c43a28ded0bca131c41185f90c8a186c673409f816606b40f981fb0aba027c6f88de503b2131c04c82391bf21d1c2c68ddd0d0200e455688e311d621a405f81af02f237623a3cdf1016607cc0fd81d91bda17943228b0f183606bcac18dd9100e307a0bcc80711fa23b42ae8409114a37b42f281790e8e1b246e883c31b9122962c688538916377211cc099098e15740d6867d0d8a08e46f6858d1bba00e422388e311d623944768869124a2ce211cc6c5098e06b40bc88ed12461b1433e8abd1b99027e2ae81ad0b32164404f8b1d04722cdc36388f31a0e0ed4a4a889f114a3c7c78c8f2310a605e2479c6c70cfa025c11285910b32157447b84dd11e63d1478c8ebb0e9200e422388e311d623f468a48f398f63c7c2f2817911e6213c3a38eb298f7137401c844711c623ac47288ed10d2249463d48f79e8e3c8c4b08039057e1c8c74d4239835a15742cc8591013e2c7404b822504723d7c7a38f2308721b2434080390986111c47188eb120223f46908d071d8604943a48543002222242d48057114f1a7ca308f38847306b42ae85990b22027c58e8097044a07ec4118829114e3d1478c86810072136422388e311d623f444a88f70cb2345475d87531a0e0f6c22f94791c3e1f0c11c837704fe333268ac5911e8a10e42ae86470c9204942a180110b52015c2348f3091ef23f44808439012e08946908d071d7604943a48543002222242d480570d3e518479848a78d92345478f85e502f223dc47988a7109e1d1c7598d071a430ed4a4a4d158d92131c3408039088e238c47588ed112a05e4adf8e2511f63a5a683c75319f704ac1914b1d891639b204fc5910b32191c322809f19ca3c7c78c8f230bca258458e4ce5891606b263dc0990d8a2ce6252809927bd2cde32386451e9a3dbc7b28f2b0986179458eccdf19ce171c56d409f8d2206b463d85990b2202cc411864703e607ec32281dd09163c7c78c8f231dea17940d78b39167a2cdc3bb8b1d168210bc1f7809e999b393476f8ebb19530d849db4c7b900e23420bbc68f02ed31b634c855490bb067c0ab4555808a21b21ffc6450c9251520d6c85d07fe15540d685991bea05f46b68c698d2e575a382c7050c8e342c2e38d108e0b191c2ef8d0688a338ec0f981fb0c8a248438243ff8aaa0ffc7938451124237d2228c55507fe3c9c34b81ad02fa11446b64c5b901218ba43dc73f13b64fb22aac55510bb0ffc793455598da1914324885d1eae21ec6da94551e9631a47bb84c51ed6316c2aa8d6d18e304342944c698c9231b4322887b1b6a51547a586932a6e575c6b68c710aaa3daa43dc1ad10f63d2c26484c71eee3dac61786931bea575c0be8d6c90f719143248aaf08b212b47bb865f09ba575c7b585551ad92176636887b1b6a12f426a885c90f731b40d686471052191432494551e9612ec25c8f771ed654dc2c385550f7a31a47b18d6d0936311479e85a910f631e62ef8cfe98e306b4634817d0bca37d457e8f628aab06b42ca8c708aa7191c32285870aaa154c00e866928c131c60be8df498db31bc0d6864718d931be32388290f7a4eca42ec85d1e9531b62e6961898d306b432388290c8a1ef46348d211a2d31a632386450b9a5822631c06728c1316e41186450c5e18c40ea880e988b191c324840c87ff0ffc2398f3c846b197411a4c33900a19142cb862e985f1a4ca714c2d8986111a59fc1f303f61914318841503ad2cde3228b3d0b8a2cfa57ec58f0c7d2bee029886c95f3111c3c7817695db191c3228649095e12b40108ae98cde156a56ac6450c5d29a62ca863093f720a43e148cd8c8a192405886db09692326404863291731d4c191485d88b23dda1ffc6470c92123423480671ad906b645c81ad0b862b720d6c645035a0ffc3f286350c5e22e442e84591e9623242c985971e4e37d42618db503aa3c24ae08e2d068e170c55d48c9917220a432489fa90bb06b432283ff0fca18bc7bb88c91e4e16542c985871bea3dec7b189571c5a155e02993cc87ff192442e8f7714d23d5c1ff88c91e4e149c466852887ff155c42e88b910462b8c1ff880f0eee58421ffc1ad15c622e440483fe8aaf21740d688b90c8e191456a8adb15ae14d47b185530aae18fc3a88ec71bea3dec19c8ab295ab191431786311eee208c4648f27155e3d2c2648db503aa38ec4074aaf8c8a192425784ad002a197c22948c9919213047a54a69905a13f43988a6914da2b742818afe94db14042858ade94d319245738a2d95aa145c574485d8c8a192422c8f4b10ba2bf4576849b15c5217622c8f4b035a201445c88290c9221744fdc7bd13f6126c57385c515d527ee3228af9117220a43de8a6c90bb22e41ffc8290f7a58420d6c6451ed606b41ff885d1ed5247e46b87f091ff1a64a3d485d8c8a2a5c3038a9887ff2bf45578b02835b0ffc7b58823040a07cc0fd88ff1bea217471681ad101a53dcae082a71b6a076474f81131ada06ac07c89fa835b217471688ff1bea06b47b581f303f6201c34c8f7728f636d40ec81ab09ba299a42ecf6b11fe37d453483351d8e2c9c7b1856b152623fc6fa891f14d2))))) (q (q (q (ReplayFast.packedGroup 6 0x24943418007119a20b43248733005a37246fc86c70fce149c6f4402d905a1ccc0d6802d013e18fc29f888f124a224c47480370d0619143248aaf095a1afc1288f6f1eca3cac2b38aac84a32af426d84dd1e45027e29f888f124a222c01b86830442191c322864915da12bc256809300361afc3339461013e1c8c55e8c19183a30244da84dd1ebe2cdc79c409f8aba224c4748895006e1a0c1108f6f1eca3cfc55684390d423cac44385990e7e3dfa016c82d0e6606b40168595105a1ccc0d6853f111e249434186450c9212b435f8527013d03f65a98b510b8e29ca04fc82d0e6602cc0d6820503e6192408b939f1eb238fc78d402d8a7e223c492889310ce00dc34186450c9212bc318862f095a024c0cf87e50d7e02e407b80fd0a5a395c7ac4007835a191404f8415000e08843418037005a126c29f889310ce1f2c1288f4d062618c4411809915aa203c0cf80bf08a2336a189c6451a2909460d682210d0600dc29f888d109a0a443918313167233741288f4e8f9716542458f1906263caa24dc09f082a001c0168037035a1a0c1108e8f1d461b14189849b1d06074c4648ea713f20242189c4c90d8a026458783130aba16542cb8ce2893707cc1ef842f006e1a0c9d5940b04ee0a5413f832f1cfe38e43e58e7a805b126c672802c893730bc0d686830b2e126c38d8cff052214fc446884d09162ccc1288f2e893730bc245849a8e0b04ac0ab453f806e23ea24dc649092206be2938f1a800f027c20a849b007214fc003402d961e30bc78f81ad105230cc3de8f2f0f5e158c004c70515dd001e0d6882d0e6600e40158b0f1252001c71281af1e3d001e016867d0072002400180070c8e3c647438b330d8a13243918abd124623b444484a50e7e14e429b8f2f0b2e3422016c02d0b2a2b1c6a48c4508fe386a563c69b158d2956323864514a924a66908e2e893710540d6849b1252345c7174d219e5606be2ca81ae9a2f013c436869b09163caa675c5271e8524a604f8415035a122c29fcc2f08be385a24dc415013e06b441686dd0e6614fc24d855d0b2a165c7a78ea71e5e132439182be89372c3c675849b1a2e1c8c75395bf1c11126e26486c5013219f474b8abd1252219c24d80be9a2f191c3228c11183214d460e4ceb961e02cc102864703e619147a28e1f1d1e3d3c39188c929be10bc77d8cbf08423b7c15381131ac603e452a453f905a1b7439981ad013e10545878ceb0a7e3d1470f8e8f009e1c8c0d78f190ada304229fc1ad0cfa191436284c91a2e21a449586e928d22af43f2853f1d05345e26480990c8a02fc0cf86309a2b074c3184ceb835a027c20a859519d627e267fc48b1d0d33ae362848b1e3127e604f84150b2a15740d6867d161e27e47a28e8f1e3210e439184db2c7a257a4fcc8290ec2027c20a87bd0b2a20b436e8733035a2c3c21b84c9091619f478f8b331d0e1cfc3d78abd0e46248c4fc888899c710dc445889311d230b478f8f2f16661cfc4444cdf988a386a189c6451126223c4338925017e0c4c3744cdd9192165c5878f45112623a466e84511e31337621c856112bd296635180590516095252aca5514b214d452b4cdb89863caa667c683282d316e34193aa967f3cfca618e5a9193074c322859711912cc636882cc961f162c31f453d8d461a8470094c31c35126e0cf8090882b027c6f284150936377423a81ac893702cc0d688290aa637f429e84c91bf22cfc3de87af0b0e126c2d48dec8aa719142c98c5b08a114f60d68647105237f43de87af276510566f2809f035a378420a8b0f1bba14f46fc86930c8e1924b0684688a7b192432394c31b8a31146a28059051600b42a98ded0446026421b8c7b0cfa1b1429e888b2756155c6e0453d908e14f44444b0f9bc22c3c0d648f791ee1b82587c6470c92123c23480671a8923de3918dcc882b37840f981fb01662c3c0eb841519ca377220ac6490c8e530c6e28223013210dc0d68c7b0c8a154c6f688f70c5e10544048df91bfa19f436284c90e7e543a47bc1ad0c8e20a432288f6961f06b432388290c8a33946ee863111ef164c6fe87bd0f5e23da04fc0b303e607ec04f8b0f1be237940ec8b3098f7191c32486a30d423714a618de09663131c6fe81ad10521ef43d78ccf166218246784c6f892e11fc6a28c451bc12c3e04f823918f62c3c2638c6e99b3191c9d94ccf8c8a33aa587c239013e2c3c63d84c715fa06b43d786451ece179467386470c8a171466f4ccd8f5e1edc7784c7b835a125c23f8d63188a3cc259cc6470c921a8c3508e4d29863cc259bc53b08ba211a599c6470c921a8c3508e4729863c52587c239013e06b432388290c921ef46728f191e5e1ebc58785e51e3e11fc3a38f150cd2119a58ec47f1e292c3e323864511ef581468b48f380860a94453c0650119229632386491cbe530c7a047478c8e191442a4239835a125c11c449b8c8e19143248d1719fe126c67142399ad2311423f8f38835f1a6c22941798c8e192435186a11caa530c79c409f835a027c0bc8921047206bc79184c3007206b434087451ebe026421b86470c8a19243a38cd719b2333c4ec84470a7214ec25088e3108e222402b845d114d1d1e3a285611ebd17e6089852c835f08e441187470d0217e42b984c70e8a02cc63d81af1ec917e62b385f88e8f131c3a286451e3e) (ReplayFast.packedGroup 6 0xfda004c6a30d42002449488a480131a843518009136a1d142c689fa801305e400486a10d46193c32b869f0c8e27ec34b812500a614f429982510b32324c2e38c8e8a67214c5e48533040207ec09d8121007605f44a58c451c92245c1aa836107463adc09c831712ca22dc43b8903029e150c0cf85c719261ddc205405387ea014c9e482a102fa0a9c6a6412593f605e409286a30d421f2e24b894a824b002435086a30cae1a7c6228e49122e0a9403283f706aa51d475b853d024a0c5c45b88770f96279e01d814c92cb00ec21d882d040a05f44a58c45008e392477b822b054a0194a7e88990052118405293d087ff074431841798d421a8c2ae8179114a1d141ff89b50ac22cca0bcc6a10d46158c2ba857d136a05e4587825087ff157435086a30e8a26d42b2855f000e05e471d846080131a8435189e7000e118452989b50012157c2b0856302f22ccc71d88a480131a8c3508a53136a249c4f383f50a7a0a54128800708c21edc41487c30c9e195c322848b16660ffc59c8009114a259449e894311fa225411d80050a8a17940bc81d114d100262cc800894a7279c1288afd13f7122c59949f99d6e530c71e49e78d421a8c493817f10521f0c3db8b010c8e2bd24dac6470c923944a618f3692cb193c32b965c929f191c32484669297191c3248d6129863532494c76110525782493c6470c923b74a618e4088c3191c3248460922f0a94a5549158cde198437c453d8c8e192429e48f7844a0b4c4a74887814a0b2a42dc12b039e4e62325c5a90c963cd242cc567097e2452429c6470f1b214c3c68aba90a717142ef8ab68c7f164431f47e790b6366a3e5c92104a1127e1b0831e893b1914324849f093a32223bec69327c517e63228649014e12d21fac09f035a214c1fa85358d3651ea04fc3f52b82027c1fa81d10c8a18c404f83f5093616540d685350bf23cd42438f148bf3191c324964108cd14d623f81ac893720b432487330a4d0fd604f8007035a35ec1fa95bf1b7a06b424d8d9f161e36a432388290f7a1ebc2d485631a15126e2fc849b1b722c3c6d481ad105a081432381f30c8a1924a6183f50efa36f4a6f88c9054e10bc6c5873305de044c3918cbf14aa0be46278c4b0a6a314a3bec6490c8e530c6c183f50cfa2c3c6d4843910b2158c3be893d0f961ebc3b247cb8c8a1f943f5863303a6365a3bec6a3044619f43f345f9835a08044148d930bf20dcc6c1877d0f7e36f43d883f50f951f9e44483130d8a361c4668da28f971df46de8b0f1b52013c2b18cab06ae363c095815f1792074c19f8d968efb2c3c6d486470c8a165c46493b71b2e363c193835718c2317c29a8c5c8c5f1b1444443f58b2a0fd46cd45f98c92191ca618d9f1b26126c6dc81ad105a20a46c5829b0e661c8c2fc82a329be1efc6de87b1173917e62418d3c8937216c6178d9a8627089433e961a813f208c189849b1572126c1898007013e18bc3e587e7009e07cc122877d085e17e23f3c82d104608140fd81cf28f651f49ec82ef0816102432f86610742524c9df802129f51f2e6d68db90fd256fc6de477d9efe3dcc3f78f108c5f07cc3178699289227ec3be947b1b251df610088290efa1d4c4a5462f8c5e07cc6de8f7f1ee61fbc78881cf2892102a317c1f3289217e631787e90fda36e42fc8f0c8c5f36b47b787eb1e0a17e60e7840a8a770c841ee409f89360c4c4168733009e06b44148645048a027c3df853b0bf23a9c73f87b11a5a349c3028cf88bf317e43918f7f1dda1ec461545f98a76191469285f91a5514ee7b78e9b1ee63b9c39187b11a5d027e0279511047e197c330869b054e1d1c04f8f23091e35a204fc6450c9212b404f8c1f0a76046c39185f98c0a33a229dcf4d0bca3d9204fc6451d1e3a8c74b84c5013d126e1898007035a208c32386450c9235ec63d8df91be219f424d8dfd101a1fa4a2a8de5086e1b1426289e513ce33b42f28ded28b637443a08917124a23da24dc00711fe35ea189c00708be57046bd409f8bca33b2003c00708b2027c128cc6f035902e62c48744813f027c0168007119a06b41288e05062638a42458e1715fa3894a56849b017238ca24dc67d0f5e1cfc4b2892708290c4e189848b1c2d11760e9863484a3027c1288006882b1fa43b2425184a206b42458b171639094646680b3035a20b410281f310521a6c05c8aaf0b2a1ef41288e771ee6137466c8ccd2c2e090c9e887331d4e397c153872305a635dc08980f91465094655780b3035a1ebc41480b90f7a208c2ca880d0d3606b44168733040a07cc32482512bae17e2128c20503e6192408b8a531ea63a4c3f487231a5d02e62cc8aae813f001c6fc802d1c5e191432484ad0cbe5442016c007035a027c128802d1bf2105405c8aed1ec9105632386490d461a8459f40b981721a0c11086450c92105435f84ac8173025c01b86830c8a1924431888b2756333c13b827f1ade396c02194b901ee02e40cf84af08a300840ab44158872240444494950e921cfc1da8ecb1a0e3dfa016c02d1b9a09443638097000e00b401b81ad0d060884322864915da12bc2568e970036199c32f94611d161a8420a84dd09b63a6ca718e86882b10e432386450c922ff45fb8bfb0a76117429c943e862716545574251800e23340168e62813f1164003402d800e11640d6853f111e)) (q (ReplayFast.packedGroup 6 0x1c8c5aa45398ae214e2526cff3051a0a6c7e54a4b812e1b1c15d49fb8bd612ca4fcc86b058d26d63d19480930318a44c0435f8f160d7a4c1c0a501424f424c0c54913011fde42086df0fee553a4c0c1910bf51d7e41388210ebe29ea4b2c06f08d1252e353846a925301ac103450994a224a4526850919a124a628f85051495249e493851f0a3a14445274927924e296c2898a4c924f148428a8cee92070a6414f947691b7086c07282069103236c481888309062202481c8db10f640bc23d903091b7236c4814917854e023a46dc88311b62202481c87b2059236e441849526752206440934a91071224441449b823e126a468c6a304a922de45b8335069a4b5245bd155066e4422452c8a5066e0cd48a148a5a20a0d34961489991324b7c1a6910a91330cdc19a91629107123c23b93629103125423e933c90f721ec8218475206d21ee2438471207121beb30823290bf537cb15464b84fa192a429c23304fa09e46a748478eae0c8a418c64901d2081a3e5c981130619e23d8c7b109ae130499247b1a632131498a47498e921ec463b813f15951ec60a2814115611d265328b1b02862c92271d3bb16024eec2e08d1a86a30c341a840d98e02036446e88db10de234c49984e302051d1eae087368e8b1c4433c440f908a103a325d3ab10be020231fc03f15f117e605282cc8bcb208440641b3841e06ca29ec62d03b114e601d834d10f514ce7a788cd1ced12863a8855a893b0194044449b80764f9c11d431186222cd2230c34104750d6623f802c862f0a9c04641258a062e32016c02d0f950356a32948680a74f944f3402d988a00b477b80d51c360c5c79a812500a6199c32e86450c920d6407b810d08c23a2c00380350a7e224c433849b100e12b4aeb88d11e623c5473784c32c410d6662283171e6a1924294402d988a035470d83171e6a19240168c7108c1035662280d4862f31141ac8ef71d161c9c27e882d0e6a392409280530cce00244b28e1b0d0600b414884610bf23cc424e8251068e0c5a24ec4370442191c32286490c7e26d424e8c8d1932327411b84a10a72563a24ec32f0676240c654892686b33114745872709fa20b439a8e49024a014c333864512ca386c1488359000e0944230863f119217e44da8f391e6217945cb8c9d04c60a949db89270652240a1accc45024a39244b28e1b09fa20b439a8e8b00ca014c3348831040a0c5c19a83411206249c1b082a5063e0f0c17643178e4e1924646824f8a0a327a016c12500a619a4341802d049e00ec44c855d0e8a15944da424f8c8e191408e81210ab626d20d2c1cf11010496029866b114a06946228124834b191c322873f0e8226d4a2d8902824b035470d82211c920194452867f00a619b433586690cce00240d2824f000e094423080430e8e04942fc89b51e6210e444486c91cde0294014811d025622dc481424f81aa386c452834d007619fc7458291049e08ea0d2c67f127a06941a68e42834b24f44458e490cfe014c334865d04a214f40218125047600fc78a88f3124e1ec43b4855d08a5049619b83431206249c1b093be81ab3924029865d05465312029c82918c6392406a8903024a249c0298e1b07ea259445287bf068a58d2029c0d5120604944938c631c920694029834304a222941ac848b1e29069606a8903024a249c6318829062e3c540d2825106b258dc452435990521a5c2cc87c32ac10c5e06a8903024a249c14a8683164e26d421c8c63007e08ec44988e9062e1184016856f02f2257c79884591e7d0c5e01f868318c61914324831728aa3cc425b8c711e690c5e06a8903164e26d42b08446844f01040529422834b03544818b27136a0494493803b052a1a0c11d889310ee04842b2964e830715c43b441798ade30b206acc631c92019403a8533001220b410282010c7620a4113830b02f2249c1b8827304ea09dc1518e1b27a21a0c19488cd1e6210dc42988a50c96047c01d823b1116224c458887710ce245c4da874911120c5c18c88b706b2118404c8847093a02fc05d8183034a035444148b7919a3cc421b80a5116d245e3a2855d2c9d22de458822711120c6435f82b68c9723347988e490546386c34182770616089c00486470c8a001c12884610c7e02944da8749116e23240e78f392abe17940868c9b0c96325245bc0a5119a3cc421b882303f60f6411b888b11121afc1664853924e20a43b0963682f3318c724891702f222dc70d8965114a0ce47248965114a19fc724874110a622c449e8e42916f05e472482a500ca191c3228683066a00ec74582910476222c45888530e721d244da855b002e023242dcb990a0a2e3a29ec2911d1505e672488f304a1002634f86a30d42125c4a58c631c920024128853d120605e447989268a7b1a7c35186a1092e252c631800904a2049449388b710b622942cc89fa824b318c09240098d461a8424b894b00121a7c72480530a7a0a8ca6289650cc222941a2834b0672249c494890280a70cd41a0890300a6249a4b2c2a32b6d05e60048329065605e2494c82d040a392477b836106420c7c00e83c327a209d2481c6470c9227e242dc0090d421a8c00383f504a2118429e832906763adc42d8ef6916f00241a1834502f1214e1aa83611d6e047c18b45338c8e192469b94c31a6105e61fa853c824b3924029c2a500ca) (q (ReplayFast.packedGroup 6 0x377c38b8713104e1ef43b889ad0cf123e671f88f89b3f17746074a4d9b3e29ca271c4e3149939363b887bc935b110421e89b10b62171c4d64d11845a08ac5f340c181822a24549814514c1174652685d1153a174c61145d18bb2174454c4a4d9a222a4a14cca4d05323fca724c2f31755391e51382f9176138167028a2291f32a4c2e78a98831302a416540e1831223e40704d118bba17846884e438d221ef2720c5df171521164228b469c7f177471ec5d7181d38e614882791fc1301e71c8c0709fe2ffa71cc5111c712c36586839b071e2a22717c21b2b3a3412716ce2d1c5d38e62828bf69c6314145de4e2fa3ca09e490b4e2d85220a148ba4e29853a0a0c1479176908b2114109861d28765592713c62b29e938965f482f9174d388e5d982f917e9387e54382f9151d38165f782f9175928761bb82b081eb008400e80f49433381470f8a1d05e6286270fca091c0b58e417f82f51749380e0b9837483d32264452848303d1030670180c11611380e09f8141177d380629688b68f9f104c3e74d3f87461efa625c8b70e4e226644c8c4b1bf647d245bc8b723d2437c19c91a083d307a469f4dfb86720d348d34df994460bf45d64df79f960cdc8094cad87360e046564df5843620c26f8c7bd1b9936568e7828f206131be637829d05223f1a6b7c16506bd31be8f2828f20852386422943b11c1252649f89489897226487048a5914a35ba5cbc2ad04b60eb41584a25989628945cb8bf0975f36546378bf105e62eba6f7ca8f1bdb2a1c17d8a9a9bd3568c0404c95992a564c0674de7807e111a6f2c5cb1a31378e9ed81749977141c65d43cf879e081a6f0c133040d377e6e688271bbe2a642e787bd0ef22a4a6efc8270bba1ef42eb8779181d37761c683811769375e23f92fa9ba32a3c2f08bf29b9f4c0484e90950982425a6e6d5870bb6177454e4dc984b60eb26e3c231056137165f78dbb85f62eb26d3cda7151d36de1bd8bc69b6b05cc1b94dad807e08ea6d5cf611115344e00e8088993341149c2848326c91bee2ed8c268d4b344c17e8c9881ff1bec07f41238d4a048a6d4c1d50bc934d60998d349b4f17745f74da18a4e04526cfc5d7169d36566378b549b2300dcb108e53275507a611881e91f660cd480a4d8d978a2a242e98bbe9b0f361c7d748ef91de12926c5c03b2755361e19a9012983b30745a94cff869a161431f4c1999fe2d5451282f5175d2bbe60c8b5515de28926c2c46b01de0ba26c1cd4300e21c644a54d1f8b8e347a6bdc1930f0935e614d828122ed284650a8a111aeb142c5094d73a7724c1c391930496eb2a0c5c0838116e935c6abf958915fd35be8ed90dd067246726b6c0a7019535a6a0883749ac3011c0444b9195062e442e98b989abf010466d4d4d854e50a25cec5df173902f605e91e323a212fc8f74d4380e209c26a0cfb5050a3f2a65eccbd0a0a3322684c06d1a1132560758c949a7f07a47e7486b83ee21ac1744d39a07a414423a90329a6f066c0c884089a6b0f141914d318bbe2f22697c723269934b669687270e4a4582696d1530e464542695cc210bba2a6a693c8270f85349600a801b01193486032806306e9346e00995f099ff33fc17b83031431345e54382f714e5345668a82f70bba2eb268ac5dd16a5344e2ed8a229807176c6014d0ba78e0952684c36704e533fe50482fd1689336667f872519b133fe8f9872723cd33e667c8fc108e63f0a67cc481091a471a674c9b519c755fcac34cdd89d601c42354cdb814606f40674cd98e464792668c9fd05fa2a1a667ca8f05f62a1a65fc2fb174d21ae1e480ad10d532ae1e482cc97bb2f7454d4ca999522a22629c5e118a532a62ef8bc4993332645434c9d83a6024264cc5df1759325605282e8991f2a3c18289fc98df31bc17d8301168931be5a582f717492f766378c26929b2f744a64c8982fa2a2263dca1b060a2ee2638c1fd022531be2ef8c2098c7087ca244c61860a289a62fcb5716a6177c5394c5d871e289a62cc2fd1761314e54e85dd1845312e62582fd05f62872625cba5060a2862619c1d5019930b61828a289857209c3de4c25853a523a586cbb9072a2a3a060c143161902f605e91cd098a472205ec4c109ae477a001c0c1000602f260ccc19143a0c045044c1f97d20c045a64c1d8bba29ca60cc303060a2d2a604cc2b153e177c6124c0589b630125fed21f050641425f3c0e705d12f764998728972f0be45d74b5196a20fbc1f08be696a32f741f48bf4967f2fcc5e4838d15392ce6073821b02312cde05280ca966b07ac0fb811296671c642964b25825e0c8258ec10d0082032a58bc21b03ad2c3e033846a96031d0418cc11f06312bf6027823e95f3003c05f4af58436044a577c2ff17e12bb600d82ca8c9700c432540d98a42036256ac03718b10b5601b82d4882b208439a426581de0992080c2fd020105e63428414807b00f40bc42bf89820afa441c6072b0121eead893dc8b7f220c43d44e38b7e138a31fc68f0c7d2b2e01b93aa88c300ec2304abd807230b2556c41928391c1e01c8aac816b19f405a45e98c12344a070c0e10e0d06260c485e8957700c46674ab987d6566a557c20f2a11257e219895e926b088449a48e1908a238204fc13b013d29a632293c494ab07ac0fb811694a7100c205818f07b9294602694b0949f) (ReplayFast.packedGroup 6 0x367c54949758cf225d44d885c713552fde5fb8bff0a163002765c6d309593b2676484bd099e4d1a764d0ad096e42f2737ce6f267611fc9a54e6f891611cc9b14c499c5a3122669ce6f27421416680850519a53b1e00c801f01193b0e033894a9d7f11cc245848526c539be9d08d0119dd311e1798c469a034e8428884ff1a01378634995d689e31a9c2788b0e9a8301946f04b85897e42da42dc4d309b249a2092c85b170a145c0924c5598aa43fc2bf90f298ab160c2c0927298934634944827f24052e561798c4896ff039c0894b638d5209ba49bcb9505e60c0462a472b908224dc395427d9a8209f246fc115166a31c473745d796c62dfa213c8df084d16f62eb85bc9d7729f45bc838116e13ae65a58a7307362d5a5c2cb870a162e1275bc5031a053ad646f94e8955f123c23b936a91bf237c5574ea38aca15dc9c54e398afa15d42b191569c531a4c72d4d419c5238e46a04e9f8d1647d267ec5c719f93a6e53e8b8b07362de273dc68d2539378635482709af7479c26091dc98fb1d043b5458b8092162ca6d427d84fa400c63e8fb884fb09f4a36916884fb0a5c13e92049993400c14a8fb8998743d487d90f310b243e209ec017027931f614b827f1fa530fe39f876a972b332417b8c3e96c72e6417d8b6293c3548c4f08487092a3fda4f0d003091249ba325c0590c95277e4ef85110a3a27824efc9df0a2627ca5c9cb950b92176c5c94c5d8e22510c6564c4fa5e2407c247930497371aec35c8cf494070b945cd475d8eba280a61ec68904752cae595927708e649ba595c47f0916499256fcadf200612349374adf892e122c7fb493b89761334933447195be24ec937847124ed2b7e934927508ea4a22396c6b50e5906ce8ab856d227106160c286090365109e4218426955f210c395493b88f6121c93248cf82fa443a1e0caaf282a0f02461d55d0c691046208878b06fa0c3449d88c3119e078e1af81e3077d189e313880c92c331f49a1896109ba13649a34ad181120ab2554c5df15bd0f9e1f383e91655296e15883670559295e1a391549493443c94f833523592916417882d1cf6535413a40ff81fe1932521d66f2849280e09b85589403280462e8a49072a280a500cbc9146e0e6c5004a3180820222517ca45148628ba502ca051461291652b82fd05f2330a502ca05060a291252bcc3d060a313a518ca3114b5290e52182fb14ad281666482f918a927fe502964b14060bec4ff4a4585fa30fa502cad1140a0be45544a3194620bec52245498b4216942a486349a3f04b42cd4ccfa89207b41b94c578d221bc2628c82f105a04bc6f04c4d832e35ea579c371054a0dd2553d2d5065e47a2552d1c125560cdc99745cd954a31342e68af3154d31365528c571a3e333a552cc510b9a2a9c2e28acd05f62a922e6c5df0b9a3132628cc57199e171c6284e93a65a1c8c99548838dbe220a745ce8b0e4e1c8c8224e8ba0861c948274e7f8ea60c82656c0e909e92b16562838315a132966568ca49cf701b47244e779cee122c24b90269cef4c6c24690289cdf20c42934e5780420c8a68cc6a708cd31c60f68c70999f333c5824ce7803e006c009826102d601ca667cad305f62aaa553caff159e0bec5534cc588825632591c3e107da0fbc5914cbd83da333a65dc5b719c5314662882fb1989313668c8c4c996b32f465d850b0a2e32d2312c6250c2a339a724c82f104220b47244d298da612c2665c0e90a4d315e6948ccb05f6315a68ccd1905f63302051c0a30142081a726c133078a0c72035c06b08d52e6e36a82ca972b2e6c2e18b949c9352a413a4e4783d654ca71ec1f707b9314e0f68c529877142c61d4af38b8a2bca0d8c61f03613896116822b045e555a605c5dd12e9175e2eb85cb18151906320870b0e1a1c246ef88271c4a38f454c89b11caa25da71ece25153238f4712c6410e161c343848e568c8319046954cdd8d4e3372711c01f08d5387e7128a1e884708341f684229bf32fb45d582f9144137167118a289a2b189c2a74cd19c922fb2667c1fd0231314e0fe811693032fac4c08c179c3e27f25f5ce4717e526062ef8e04929b07ac2174641982e314c3208cce8fef09d415747cf907a1d8c36f894d0f7119066e28c1719a2314c6318beb043e10bc1ef837710421bf43fb946f278234546fc8a9915162a745448a9f151a18f4420878b0f9a1f3c3208a9713022a523fbcdc5182e33446298beb043e10bc1ef86fd104e34546fc8a991516298454e8a890c7a21043c587f7153e0fec54687cf152e189c2e28a950a9255740fa815a8fef1d8c31087f71521371660b8cd118a62fac7264d15982e314c68b4bebab2e345a5d4cba917d5314e60b8c530bba3712629cc1718a63344acb8d148de71b2c3794ba985f62ea21b7c22b045e0dba734cbab05f62fb2732cbb91cc70bec5cf4e5b8d961bd26fcc3a118c5334660b8cd10bba37e23a2c7150e8916f654985bd15292c2e1f98b0a982f1c4c38b87191bbe209c72d89b11532172c2eb8c171caa303a72dc7130e2e1c6472bcddf104e17742e785c3152a25d45498e558a9616d42d8817108d51106220843d0b61394e11784410eba19e24bbc5cb182d25161d0953b04b625124bac97512ee19e24d8c9af136219e2728c0410119393654e85d5152526b66ef8827135a25dc7269496935b)))) (q (q (ReplayFast.packedGroup 6 0x191ca8a43258eae0c92742c6910de939ae2d289fb0b4138d60b987a327f60dd412d83b298cb1cfc0908c64960b086c0ed4ae7994a2c12441c517110529b62bb857521fd28b65168aff15ba140c5734a2d94da28b26a3c2331a8e0a0c7034e159ede26d26f1c33923291d1e3a3811485db01941764ddb900220ca2ffd0072536123c93942df8cba19a43c1418787d2061a081c3030492035c38182df0bfe040a6d5c3a30f321f0a6a5cd4b21a242bc26690c49b33134c26890ac9ab71a0c11b4d4b9a96133c26d93869a974d8426a934e9a17342c26784db2709342e9ae84d5269532de36784b2988f378c1034c398ce6199437c4be397c62de461c82f7196d2f8e74d8c4717111e2e266878a975711042da8207025a56725d0c2311ec64aec19a913e97031a0474f4ab98cba11b2463c22d1e4123064da8d431b690c5653d873284ab0c5412a47cd883610745cf830d17411afe01a81a9017d0b6e34496511dd5026e4608e8505b60bec20c841d0f9a0b24337841b058e00841928eb101363ca46c08d99293a3c5c26484370d7e08cc111882f1e4a1ccc3518b1f0cfa2f5c5f195d912450b6e742809b1e520b6c20b809b105e1ccc5f848c181363ca43e68d811b321064a4e8f17099210745d347cd81363a1420c841b083a39ac3e68ba3174223045cf9547061a3ac2460c8c11de6106c20e8ba108322e8c6ed88c71d620c345cf48c7904a106420d841d082e38d4b038f1d1e5a100c2008571101a18b45d548c1883a10645d18417174a20941ef83e5076e2ecc7589607101d026e7428419083a105c04d8d4b0f9a2e945d183e1173d079e79a8b1481373a1411988c71ab60a0c02c8ef31a961f347358d7d1e5a251c70a80311182079c04d4947883207c40fc841708be100c20095c11701232e27284b0918f54a47428ef31a961f3420e8e151afa3cb44608ddb069a2e7a460c419083610745cf95472c511f3611982d31cd51e2e2218963099e132c865471da7b61aee021815c8ca31b1c374464f891e06b21dfc82d27ae1cca1afc5171f1d0d4639f854483cf025c0f34195832a04e20f3c1e70ca2193c68582ba83cf4eac0f1888b0caa240415d41e39b564eaa0c3c37d061a1e2c3e688350ec6078c45d894712a60d441a787b90fe61fc42bb867d03ce232c55c83bf030e1aec01d93ab112621dc2f0814883cf1d8c3e68835061a0df40f189530fe21b743c589470f7223041c4835f03ce104437e871d0bb61ccc57f41e3917e231c0f150399a8603cc7b750379dce063ca4f81db009254b281ac7970b6140ce3bc87710cf140ae20e87171065409e53d87349f93164c7d6419983323f227d1c0411f453fbe33787828857087c2154fed89fa50ca7f4c19b0fc20f62509ca130a362e627e6c69708a6006433c4fad8d2e112a21fc43f0d223eb27e4c1950051114600a84509f8f575c08a47d98fb21f7433c4fc58e1a22727e1c68d0ad21fb41a48c3e9f7703a427c4fb780a2114a7dac0af09653ec6227859e9f5b1b3c33c4fab8cce1bd218bc045062d3e660248f989f53067c0664fa3814e00a2230c29508c13e7e349844e9f37165477f4f99839e52c206dc68f01b53e3e420864c91c308644704f8d8ede1dd43a24f8388361e6441948578162215a7c0c52501ce05847b7c0711edd3dee3cb87be9eef4e7413a4f639ec60d3419b9102995332a45e44f73943602dc5844f6f8d5e11aa7b5c47320713d961e595529ec7436c19c919a9e8f1c3c0b08f4705d53d8616686d910653d7e3ab831e9eb711cc7fc45d58baa2f227abc68d2b793d4e8ae913d097e452a3acc7590eaa20ca7a7c6cd0df13d2e2c394f89e8f03ac166474d8e9e1d344194f458fae0f727a0c15302aa530279fc7950f2619e279cc2151e7135a63d18d689e7b1e5c3de4f39a9ce040a79bc7770f793cd605981d69d93086c58b8b81901607625b2c76f0f792d7e0ec80b30135276e3cb85b692171a2c485874113b5282e5058b65142a0be45c0427b9d9209ec14a828922d1283e35588329417283c18282fb1415283e5af82fd141d346606f82ef0e323462793d5ad0052530403282ee9e4709e4146920e9e4308ac178408b8032007c04544a1842a3ad2212c5a50942167206cc21510860364212472d907a1cb24a4c9490fe1051e01d823b27ca051a63dcc7b178d3c7e5108bed060a3042786cbed177e0f845ef4e238cda388a035c66900d5315662a926d252e161487d4f0b8b0249aa784c08b00c2019c27c4ec9a49e3b248c24dbf976e36fc5e54f05a4da4a3c2b790fa9dff01442264efd8c5a20526b4c173136a4fa46a18d689df3207c3de4ef7903e1fec3de435986b206b20a8c047114d052e0a88005029530ee3628b1e926f0bdc61d45d7926e175a6b7d2f109164c1229cc68d0a71162e0e8858a87130e246b74eeb8d122b2a713c7d51c4d36d63d18db49a871abc6a14ee787fa558a125c12104953b66927924308ea491213dd20504f646426c1c6a91b0513ae275894a9d9309fc8fe4e9b86020bec5b04cf5a4a2490c26d907e95532aa467a4cb9a1863b2426684d509764292570ce9b1db22b8465c4ed987320e745644cef99de3b6426684d521293b6684c84db25e133be98392f5099e4272554caa919dd367e3d987b725352b861cb8ae09527005c00e808c9363132c25c92669357) (ReplayFast.packedGroup 6 0x171c5174c6197e631846134caf87e632ba749d2611d25390609f8d2c970f2e1c7208a7ca0cf1e5c831c7a3075d415689f85752271414e355879708dd413615395b69a17342c8668d0b209a4302807c4cd201d413668584cd215541062ae85610af647ac870903d825a1aea808d011050a0a448bc5011a3e609e490e500f89764d12717c1ad00ce10f41a38349065e43ac90f920b0086341c9db812b010e1c141b18e2ea017165c64e40a98da202a2804c09901753fbe8708f8f8662469a620cc4122de0a148e74c41852209e49094a47948e0a4413c9214948f4784142917294670a14837495b92b628cc17a82f3148d28ce51982ff18813e3607480e309613cd6791916b050a46da796c6410e693c8e1488f229e53260c0674f218ea210fa70ec8270e69092e2b2824a857b0edc70e82bc85930b4c1db8ba281532cc416480a905dd380ea16923897431e5c3e14ad59df2203a504c0e705dd26e604480450555255e4dc844c91971e5c2da464d841e182432648a58d421ef2450c6d10bf11a867c6877528c5196e8198f3c87071904399407f8706282403f89fc870701f403d8a7285ab1e8c70142b5a47e0cd487f42539742474a008c01109b6132495a82530162489c15a838320122294904805905a913a62c48f288707004426d84c9256a094c0589227056a135495b8d2527ea09dc07b92350e461a849048eb105a62284456830885ab232c91a42538022136c4529209056a135495b84c9256a48d4129900900b2120c46592b31cba489a129c01109b648d4452920909924ad415a84d5256e196c29f919b12ae0a9c9508253244e1b6c37584e905a9094e14287230d4619f475882d311424f2c42688ad04a61af41c1965e8cb70ad426d84d500224adc26492b51116240475892271cba196a4abc2b5114a0114046801109b648d490484c9256a015c03088cb244e1b6c16a86ea91970a1475882d311424f2c46848a5856a132426d8011256a135435092b690eb081c088808e909f12cc21d88748d43112432dc47f256517be36b85ef096511262728f6e8877215ca4484ae85ab4f5416542b589b6004495c41a3815613a425740778bc6215a008c4dd099200440d182b5090201da15acf212216165496d41a388fe01de00884d50992137403b81a300be4b447cd9108834744147cd92be80ef4b247cd910680bf068c27288f500260054b07846a802313542648011002a017c03b88f525824b4c0d192ca80ef137426484d500ee004400a805f056a157401a813b0aae23d434b843b0892068c96a91a1116e0b52224c55d1196467445282d4887700d4805919e85ab1ebc39f8f56856b23d415a8587257a4b3c0d192c6856b10ec968405f80be155c16a405f856a01dc02f85870aba00d41a6847f25ae1cfc21ac9570bc23d5a16ac2b50d0a01dc02f8587086a00442ae84c92346467c090873f0b5202c42a1917b109e0894363865b0d42469a15ac07700be164c23f92de832b1a5c47a405f89ba11fc96d401180ee135426484dd032a199c02f80110b0e4b24968844905a900460ca866709920ad400892c715aa4af4224c44927a52b56240805e8023017c0ca865f0cce01dc26484dd002223d40098481119611ac27292c90b264b32465d2bf0b264b0a008c05f02fa04840ca80770aba00d4264873f1e5a232c2ab919f233a1b6c8bd8225012e0042465c65f0cce155c47a919f0893004c272846a856b017c03b855d09aa137496892cf0b26048496a817d1e5a155c8d040118872016c2d48011120a150a02fc07709ba065432f82b50b0e164caeb900f00be23d215ad5d72021065603b84dd032a0ad4aeb84492022161c8074449856a01dc224858709ba132426a8f35258e12c427284812579112626e84c909aa0ad479a92c90962139416a42b5832a135426484dd056a4b2496884b12bae139480882d589024afa15ac0770b2604840ca855d027613542ab88f500be0ad48d088b702fa0b5215ac0770b26155c0ca88f500be12042648449056a4b3446592c28893467c465919c832b13542648697032a4b3496a92df034641020cac07709aa132426e81951e6a11242c392db08fe10ea224d2c725ae068c7f7443ba592068c95f4195887601dc2248665032a00a402b869b0aba13542648ad5233e46840d1903c95ab048421c803504420d3449a8ad52c86222a0cac0770d2e1a6c32e855d006a132426e8f8f032a4b1c8cf92cb20174b3439f87af069a3d5a0cac01d023a04ec25985e3032a05b4236903d2016411e96f904188fe4b0a81ed1a708fe4672805c935111623f41a892d71fdf11fc95e4f8f8b0e154425992c89e5b0d3416a407780ee005c22640779fde3e3c7968075158e04ec36e80b308963eb42268077092e4b5a7c7d00b1f1e3cb42648f25092e4b2a805cf2d09ba125c96d4fef9f1e132426e857d0aca3fbc8058f251f5a4b32805cfad25b93fbe7d692d89f1f19842254f35a5a24b144fd92ce9e5b132426e8f209e531d44792c5eb0ab13c862259531089a197c808900b002a069c4fd900e9e3b0cdc1a4834d220122a64548335068e4ac2454d12f065e44321c4c25b05dd05960b2963b07110b7645482dc9e2f0e0417d84269de7197c7f74eb185a6292a590c593158d2c6658c8b2307ce2c82383c57f0e0d29e620c841714f13a7e1698a589d37)) (q (ReplayFast.packedGroup 6 0x29766788cd50a1629725d3c59329912e46397874c936329b487d46b18f2a1ac2311c623136249f425b926c8c4749ec94384bf24d1186e9d492628c1f183c311861b1a452e061f58c7e9417390c37c420f845e08b43f083dc81ff083c30f8519016e03fa4adc95b141527de841926709b64a02080c2170a4604024f8d01b08ea40824c5c8211021261e40f8810888b111469747b18f624ca498e84bf26652446386873290ff18b42d1439187220e745e4466b81ce0e222b2d397227215949a846638abe44da220c4410cc6170c220866a8f9703a427d467590763ce2338c49126791936420850b0e022474488864c888311044c585dd0bc227da0c2c87f0309198e33189f0820701e4081466b93e2172c4c346638cea198c338866b0bba1f2a4c5c4411316176c4c34b23851e09e47ea4af183f620ca502c59702b926863478dac92970754a1144b58d1e2bc21ecc4b507b1230e38d84df0a5d1b9636284c10dc9035606a93aa91531a3c9d5427b894a09ea452cf1d115122661b4827290eb0874aca486389824dba427d1f1234a0cb48da47f5a4764a5c19b918e8e930fec4a694a488831e5c220472b81e64f3a359c3a3085910c61d1879906e207b421846a18cba19a418a428d8a2e1b7c395417782ee0a344d0808f1f021cd225ac3f116310f6658c8b2318e50f3e98491e906764cba146c17700ce0a341e780e7011d0a360478177051a0f649e186b31ede31146c194891a4a2e02129c8990916094a21ec43d069222a221ec43d21ca0ccc86a443d86620d2c8d543d981be4f0c0b986b30b6a51647b78067087a311411590391b0652247288a930d5e10741ec887507a620ca1ecd4890586107452a8117113a51c410d83b3114a102c1ec85f30cb61bc2146cf6f00ce05dc115903901be360c9e194890d66023402181730d5e12d4146841d27f61a844188111113a1b6c2da8e5318be1f143bc8f211722281453946a181be4f0c9fd8f6f188a05dc81c9489083a07ac35093e8896b019c25a43cfaa86252c177428d82ee1074622843d0fea08ac7b786af27861acc1e78749114a2f7421e8c4502ee10741158f6f0d5e4f0c35988a501be05cc2da808f1a4a52246c19039051a107435088631c691a861b69410851b019c04680470086394404793c30d661abc7b7822b02ee1074622843d043e04441468d2f19b234b4a2c82910af6342c31f8c4b0d420eca3a4c3cf0fea037c9e18f6f011e019c728808d008e010c69281771b0640e469583011186045c44e94711a5a086c3a49539109d230e06f81730d663dbca448c45089204445d388c312c325845d8cbff0bba2a425d3c1731a0a2e0620e8f6096db177454443cf879e05ba5b5c8330be61bc21e7c43d02ee1fd411590390d5e037c9e181730d6616d41e78067011a011c0218d83083a31143de89550b4a17424aac7ff1065230e4618638879f1d4434883ce91ef087c2184863a0e651aa3fac177083a3114033954312960bbc0fb81ef01ce52640238c410a561bea0bbc177011d1bee2428c488de31d642ac45ed9a6e0f34a39417782ee17b462f469f875e318a2f6c1770c8217b434f87330df60bdc2ed8bb08d3f05dc6a18067011a011425286410d3e0eca359c6ab0f46396234fc0671ca2105c34f86ab20c6396234fc21f188a1a7c37886b30cba2c3c07481170a4a05ba378cc450d951ace37c869f9bb651aa2f6c1772b0d15867ba84db1b6114de1f287f482ef019c0bb84b5808a02320bbc1771839111e35587971cb10c5e245809a82ef350c03384a5088e05dc18b8a46894b3c8c6bc8f34862f0c5c03384e508d6199c251cd250961111e015808c82ef350c18b810d1466026425a80f7061e310426181770176195434f8863161e23b426f84a2861f019cabd4177821a28cc04c81090222019c27580f7188a130c05d886910ce23ac449830f045a122c252827902ee1a3c1198e2f088e48442ae8537243e161438e90ea8a6f08cc3a687bb106615842b986d907961ff490c921b0bda1f8a252c067021a28cc24584c309d63114715904112aa2af4808867b17021b443dd88330ff21bc2187c09901ee130c05d8867112621a4475886312021acc24588ed1202130c04c843711ee088413c81770d1e47e43649495111212941da830f0a6e482ca0892188d672af4359868f11ef460447b9176896b0c5c03384eb188a1494829846b0e6612d420b946b1066293640082349467293413c8a32949b41dc1489060896b019c18b84eb0a4a5384aeb806708d61ccc82984b51e6e08d225ac067011a01146a18a4d188233442228be905e62e9a18bcd43188a019c5ad8baf082e087c631808d1ca234942178317008e2954629883120a61034235894b0f7a232c32e86670cd220cc3fe87832aba162425a86f112c2301c6248b4c96b71cd44d0c70d1d85094e7b1825293372d6c5b549939342264c17d899a96b72db417d8b5a8d971b2c3668832a1332dac50682f916b5425e3208a08879f525c33c86d127a10db61b683cea12b1fe43ff85a4a0f31b2c36894e49807300c5ff50739eca20ca5cccb8f0a1a2e62146ccd9051a35ca502ca051ae541c62a6906d82da232a835c76f0eea19e264fcbf917fe174c5484a3d993e146451e4d2fa0d61c9c697506ba6961c949ae5069859a19bc1914a0582fe34b24ffca0513fe) (q (ReplayFast.packedGroup 6 0x1dac32c94688ba70ce448545bb93421a3c3c78de688b30bec75a4025804a116456e802508b2191c2e58ce088b300943238645026a16ec22c88291e6d16ee2dd8ad90ba6335a22cc9090b8e2b8c3038ada835f18243108cec80b719bc33086f4804b009402d864911e212e425f81af08b20094478805b0c92149c26384b913dd1166012805b0c92149c4f640258c8a192422c8025095923c602d864911e23c642658cea91e3016c324852713da3d0c3be84d31b451f9e34986f480b720b4399882d0e6a23ec32486450fce12b402d88f11e31016e47d86490c8a1f9c25681ad09b2368c294810d091e358a016c05900b600b247dc4bf098e12e44168733035a19244f58d9b1e3614a447d95c11c2d23ee743810d1aba23ec736956b1f02120c78a48fb806223ec241888b13e600b24f5c6490efa23c46d2494f869a2f223f3c9eb0fce253c25c84c7097e3c6c4f7c77d1b49253e4f586cf0fce3d0c2698da309961df478c47e793d61b3c33387e7129e27bc79849f5802659e24f7c9eb0cce19cc337894b0d9e1f9c4f781ad0cbe4f8c23a8f1893df18040f981fb0c8a368c003813b03560764abe8b108fcf27ac32484c713de1f9c478c8f10a5127be4f5877d13dd27ce44b8e9e93df06b433384bf0c8e192423385291e2a04342418d5c93db27b426884c51e8527b67a684b91eb127ae32f86730cde0c52012c65f0c8a1924a2a84af004a27ac79584dd1b3527ae26b84d91b711d462ac87510fa22042437c44d0896004ca07428990de0a224f4c0152871275663183868b8b275457585c515c927562e38c78937326e404742bd8e821a143f586c70ed624f448088b105791e6e34d95108b671e6c0b685b293a7137493849d1845e08a44e7d239251a0cdc8c649cda0ca41f419b908c9397199433986f481a743fc876833721a5022e114822b0559007e045801f045208ac00c8ad08117022c0698990939330ac39a49c788e642d24e2c1f903e22d7a494c06f1251270e99384c5266127064b381d8937f02c436d82ca937b063c1fe8b04935f57d425986d71025269e8e283392331268e0788028933f55cc08948719a8613dc7b7450f8a1e35d23cdc5b1136a1e6c190414d800200340a6454582421512396c8270f7d0a3630e828c80f7084403d88710e5926660288997825a163c0ae46a78d4e283a220c44120d51a8622086a0932b1104aa2465b8882196a4c9c4412065263e2208fcc931311047d147d988821f6218ac441062906662208198930b1104813497f88823c9a4bec4411e8125ee2209520920f1104483497988823cfa4bac44112e925ce2208c4c831b11040c649718882339a3a2c4410e891d7e220875e92db1104ace496b8882525a4b3c4412a69252e22094c6918f110453d48a988824faa429c44128c51e4e220945283c311040f0478d8882513a0b5c44102d51bde22086f68f0b11043c24029888200a233cc4410cf11e2e3c68bc88e33378c8c1470784ee08a41158ec704f91c060ad8404851308cc71582891c191a2e0fc8af08a6f20ec29b46438082252a31ec04314090f6620f83d882cb05944c9443d87be10f2313c4fd0f1514363ea862681b700fc06d43b98f260ee2230c03f1151104e4298d4688231a2c38343e78d0611821f0c79316c90f5e0528f64877b110416880d129810eee62e8fba877319a472a435d8afa3a8a1adc3e107cd0c363548a44842b03a444e410190820402107c7971e6d059606882f305ee275206cc9af0cee1994339866d181503464d1822b045a2f9c06840d3845208ac13e40d181a2268c38c896b0a5903464d1816501a23444463835b0a1a25ac4b940d193460344688896681a303444d1822f045608b4ad682e9104e20840fb8e2507ba034c4cc899701b22652069c9a302ca034cad688271c4a08b411582e903de083c4e0959512f6177c4e4420f93460594069820f0bba25fa107c22f2b5a2084116822b05d207dc1ee81ef2b2a083c6988978841f08bc10780d913a1083e11785df12fa036618686412471034e0b2863d13461c64115822d041e0d741dc80d92b5a0ba441386fd01a6389410a89c28773268c107835d060a08bc1169239076e488a1aec96b1365083e4d18165041e08bc115822d2b5a509c17488211c7a273a1adc719045608b4a1389ec841f1c64117830506b652fc06c89cb041e27a43048607131e3b9c4f740d9860a03621adc3df07ae269a0b2c9a30e3227ac068899f12d627cc3808643045e08ac1168d112b5a0ba44b888c7104e208406981f703de38941ee89c5139a104c10a89d3085e56541ef898513ea26f4108883d08220c3491483bd02c90856209822f045608b41828843042a48e4911920307720eec1ad835d287925ae115822d284d03464d1822b045a509c06849699e8a1002068c9a30e32344463980d1118e25cc28689ec81a308bc4d195ad104208b411582e903ee0f744138e251a2209dc114801929b203444c4830312da25ac4b4830d164646824c4c22f12e6273c4e38989189626fa639c9a31a2209dc114822b045a00644f989710606231ca6c80d098970c3403c900c918f268c38c8c4b118e25c2625c9a30e32148c28789ea92df46848d9832b21bd231e285896e87af08bc11683d507ae07dc41088c68e3303cc38c88c6929b25341ea420f8336083a622c7990751) (ReplayFast.packedGroup 6 0x69ea0c94088343148c5c640b9a81600dc6e1409f804a001c3238649081a3c5404f803d8b86177455b402d93de00b2012c9ed004a00f46bb8ce51f5a3572012c025007b1d8401e4025804a08e46bb85930059027e00386470c92322c22a8c96800f001c01ec8290f7a00f2016c02d0359001e0d68007005b122c4784007805a001c012823910120c2c2c986970f061d4c4f68d52805b06b46728025047223c4004c5932ba5001e1858025047200b404f800901720d1c12880070b2e18f4095809103a2363a05cc02d035a27bc2458ef480130024016809f13de191c324840d1c3611cc70b409f805a00241858025047227b46ac8d491aa60d1c6a285970256579c0038d3c807b191c671402d801200b47198f11068e0c2c7698dfd004a08e400389a11b7900b601e830b1d5e0024709834d1bb204ac0128239000e00b46cb403d80120c2c012823906920d2c7058dc10256001c6bf802d83a25092004c30b004a08e40d3800901722c9c7694009834e0684185802504720024769904d1aa606b424785531d65002641181fb00120f6c0d38557005a35340d0402d835a00b43218d76805b06840128239105a081432387530d3222e424f831f002e0bc49e483a1074a520c402822515bd002612a81a70342027c0f981fb0402075c0d683f5069e413434c8241001234f44f7848f1b35002610281a103e64134100811304ee0fd40d688cd004a08e40048d651ac6026412286bf10d223ac0168681007909160128239098600b62a98d5c80130d640d6800907ea23340168351048a3a3a1a8c3f5035203e45034245813210dc01a82230ea63a5c090884b279655641aa8244869f080415981a10a6636f41a78d4d1aed0d3e0d4803501323d9c0908439034200b434782a11cbe3a9c111963084ab027c7808dd9087204841a882011b2e233477d80990342027c6ec81a71e2241346ac802f06162504118834f117622fc3a9882d040a191c0f981ad06b20024016828b0446095442882d1113655641aa954106420084ab487331d0610bc0898a2e86a3069c78886990ea606840128239105a208c102864703f60f6c45c849f063e005c17893c907420e947419483100a089639985cc8403012c0d0882d040a21b4a3e865f05420bbc44341a787ea0d2c0d385571de9069e0d083f50696193c6a68d58834325041008ef103423b5c1a4834b07ea383a0d0c9410c8a191c1858eab0be23b8c1008ef10e7e10e432481ad001219fc0d081a706a2383c1fa947b0ae2364c1ff8e67044a117477684571dbe155c3648edb1112238c55e445d9282080477880090c8a191c1858eab0be23b8c39f84390626238c4af8afb1db50ffe0f983c32892100a1a8c1a7128208047788645004a08e41a6845d1ba9069e4a082011de206b433f80090c8a191c1858eab0be23b8c39f8439004a08e432487e510163bb40d38edb0ada0d447078221069a001c6c98ccd28aa1d9476f862f12790d464a086450c8e0c2c75585f11dc6080477881a71db615b4012823910163bb40d081ad00121cfc21c947b1b26257c47183131cce0f0c4368015002e41a20d3c9410342080477881a7069a155c70741a7804a08e4a718dd48343080441487bf12823bc4322864706163aac2f88ee3004a08e40d0880b06a2383c34e834d034e375409581d313d50d46012823910163bb43f2865f035a19fc00486450c8e17c4771873f08720fd434d85711db60ffc1a8446f80420b321a8c571024219fc004873f087234cc31d86450c9212b476f86c509824fc447188e511fa2224492835113ae26344f189dd0dc2179c3d4864c87ff009411c880b1dda1914324862d03aa364c25684db12be3b7c4ec862f11c5068632f820112823bc4322864706163aac2f88ee3004a08e40d083f50d2a1a6c2b883ff03aa25046c98edb1dda080477881ad0cfe002441487bf0c8a191c1858eab0be23b8c39f84390c9212b46e78edf157a1b14474888513ca1d8c4f143ff8c8a009431a8238834325041008ef1004a08e43228e0f069a37540e986330342165434e420192820c2c75580250472080432388290c921d4c0d68359048e0dcc9db8321003a0ffc4848809136e197434b846f1db611d476e49b7905226da1ffc94106163aac3a9882904020d641238373048b0c8400b824486170c2c1998331065e0ffc6fe809f1c650ffe01282390c8a0fd412880070b2e0ffc6bf49ed892e06b2185c30b0c8e20a43e18ce286170c2c19a81ad13da11fc66f84971a9127b66a6830b13da06b44f78497091635724f7c0250aa608e24f6c1ad067235dc24785571e5d1a3ea3a8643891e3cba185c30b0d1e190c12848c9802654f2321c643066e009411c81d3034223244f641a1804a08e432281a093db3a9c41487bd035a20b43238f7f0e661c8c6b84643813e001c6bf80250472232441487bd0092027c0d681d3105a191c70484971a92055c01086431c421cd43938d708d1f27b434783f51c2527b66ec80250472165c322800707fe365a4a0c35906ee20a4100824706e607cc3e1894093d716540af49a180920744382490b80f2000a484c9091216375419d8dd892170d041a38ed69213383c6e0833d1c2523ee02181568d1f1a3c788832f1da523c623f86470c923c5424b840d1ab91e3e01b8f568d1f0cdc1a48eae8c131a3419b8c7c8c0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25da6a9c8211025352654f861d15210f9654f83e515192c4e54f83f114c10a7e1f783ed16250a562e185dd15290a4e6a4829523860a4c8144295852a0a7c7df4d49a5ce46b414b901692d325a42054cf1a13e1374985415980862a4c0ac4b49969629cc1c08b48988b091c1378bfb846608e2569c9931f59171e5488bfb0b8e2ffa46bc83b0fe2235cab24ab1a692319c854458d9e7a16344654a0b81b207740ef8043120d0e7601080af07392676383899c89731a446be84b893b331143de49859c3a261434887be8ce3125c7fc44b999e22b6223cc4d30972132c852439d84aa27621ccc6431415027e04f8ff2872739bc75f84790ce10e46242848b1ea90e2e1c8839907160e4c569439997920e741cc8ab092a34214934928d21ee48e44a8928687630ec413d4c4f883206b25a0c0311bd112563018b408913313c6a4849509124bca6a4d019090e408264cc4bb217511f664c847d26d2125481d447d88f611f48274d478db207ca6a2c01b04d934fe974909309b64b8a69ece1505a934de6718ce91ede0b52699d25f1fea0a2c8ff4d3184c63412697d0f1069a498a68ec77d0eb1341637686ef0f1a2daa678c8011e9d33b632189d699d71bbc6464ce7ab4a1f0a672c4411855338639a8cdf8e1a1d62526c247046609d4526893a896f1ea426784b721053366248926e99af296c1d64cc98d1239ea1b5c36b075927960858cc89177279445d834322a932ae0568caa82c355540b04cd582d60eba668cd5f1c8d33360e7813c999304140fd878491bf087c20b88de994b1e848af4c978c861bd258bc205162d32364bc87bc991712dc85c4acd8b862b324bdd4cb0f7e1e6413a4783818625ea323c6910c8e1e0a1eec193035a04bc1ee4c7d88ba556a63cc86d055931ce0f882030225317615882af0d2a3c4a626c00708d9312e036826c988f086c0ec4c0b8472115a5d5c80303e52e46087810703592e3637686ef10022dae3ce81f296cb107417593d100d22c9a5afc06904e527be00d89ee966f095404649f3847e090400989f2827b04f4a124b27847209ca2d9d42d0b652c8e2c081b2963b06cc2c294b6962f1f6c33c49ef802627ba3cfce9b0f3e19e24e3c9c7214611fc85549c78916271a57dc3cb0805269e38782d101a2107437789a695e323fc3e24aeb88821cb2573c04b166d24be098892e8f4315ec2be857726b51e763d0879d0cf126b616880d113592b964c98c2a95c70b4406887bb0ada110256ec6d703e52b6e5e48ab50bbe324a56cc7bb03e52b4605482ea958b1b4433c4abd86a207140dc89d8956f03cc2964aad900207ca2d7c0452792377c4ca82ef003a535a037c06f0b5d28be51787b70f664cda53dca7b263611fc9894a7b88e6122c99047d18df21f4433c4a459ede2202517d2eb0f5e4b9a507c6430c661be2503cb35162d2816396873293e7197413948998d5a2262467c8cf202d27be00e897e93db07dc0f781da93d7072c0df81ac93cb22ec86f49e3a91214b24eec78d1d3527660ba81ac93af1a4448486f893834bac1a6910e92131bbc32387f9121126de34986f890f721ec99749a792f2081a4d0c04d0195263622e867892cf4fd458e495d843e045a4aac345238925066938734927708e413a49298146032a484c2390cf1240e3e187c50d2225e238cc6910df10ad615a871891e3190450488f1071a37b2478ce63178d23be7328bc691b70d041a2919480a7014cad44199833217ea466c1f10406045a45fc6c52c9922ee1a0834523d122966528ac515cd226e17a82ff18610ad61a682b489e71a3401d84f2910f00dc80448858d8a23ba43dc34d2251214e1ac8320849f214c283824e90a7323428e8c8a90a3172c68e45f58bea1a2a0cec7d5033902e604c80b890975044a7585f0908f0d1c1a490fe906720cc1a08329221120ce88b8335254520b60cb8193005116be2d7952e905316347d64823a5e205fc89a43f587ea55ca3d4d08124d212f4933475988e23b0c4f047578e6e1df43498fc68e9b511449d9281096e49c238ec21b069d1bc645289a721b11b867dd8f088d970b040cb950727a11a3e118868f051e0a4482846c987865042036c06d00d206b2353c5972bcd159e78783371d5906ce0d9856722b215fc89b45678ace15a489f41b38366457a34ec7991a7d1a3e8ca929b052e401a33fc1ad120e0802327c10b020a00b40d64007800e24a2326c0070d4d192600389c08c8f001c5c84645800e3d7a321c0070d9518f60038b6a8c77001c3784633800e25521b6c00706d918be0038c468bcf001c5d54325800e0c922b6c0072055154e003871c8a67001c42340a3800e028a24fc0070eb11176003874c88af001c7bb43ff800e3e0a1fac00711b50efe0038aac86b3001c3ab4351800e55ba1a7c0071a0904c600381308617001c4b342f1800e544a12ac007288d094600393fc848b001c4ae4239800e52a2112c00710f5081e0038852840b001ca1a4201800e4f820fdc00727b507ce0038832835b001c103409f86ee240c14c8cc8805b001c0db93e0800f3394003402587e22382003c09f004a378404f802d10521ef400381ad03e607ecaef8f5c83f7027c01688290f7a20b40f98731035a19240fd87211efe1ebc52e95671d6d07ee04f802d10521ef441681f30e62191c6b841f3804a011c32483bf0a4d) (ReplayFast.packedGroup 6 0x2e3e64b87bc96f71f0c3de83a90836325a5bccb7b171e2de48454b8f89aa12ec8414b7ba10a49ec264928a96f312f49404b738cce41e4a7e45018a0233f2281cb931ae2140c624450ba10a49ec26392868a072dcc28585030d6e340a5b9d089097a49fa5b8cb7125e611cc97c4b7188fe122c97644ff8a2613fc5c74b6b93b60a525b0c4e52c1e2c3a5aec41b16d52d2683291890986462a2b7c56f2a2e422a3a4cfe90e924f0431a456f898215ba3eecd29096212bc3ee8ad8926f175c0928cb5126e14045ca463f8bde07ca2b7c4c921010566a44949d0e5502e6921907f00724944343808f01ee2a4c31f91850aba08f405c8893248e219c001819f02b243bc2b785850356494c274924c870b0e145a44a2da492493c23d924492ff19044bf8c18872f28b465a839702491c8692892490e42493a1c2cd59179a0e1454745af8b5e2eba53fd0f70b064a322dbcc0f0a4630422d8c8571fd258720b6c5b70b6205b42744a7592da25721c0c2fb16ba0e0453a4a7d94fe2dcc1c08b7a94db2d845bc8b8914fa269c5b84a1184360c2a2b7d24321de15bc925437186e23aea0b2cb8102c926c653689b10afa4a5a2e2ccaf24dd142e28585c48a1f367c92787af24a506865088b991422143c0d04cc19562307a64bc691192d32be900827f2311329632e8faa9947005ca574c8b861e33a260fcc1f180131ae6358347065e442a635d2ad066a44aa633d0fd23220cd491e4c658f76190c4c9403d807a2f1262ed24720fe130c9214b0d8746333a15ec3330579269e1098b0c88f313f423c49958dda269a0d7c61f035d22a6ad689948ba716142e9453b970222a2140c2810a752fee3ad8d628d9703ac3654b819a22007a5acc5eb0b0e197c25980210cc215625a7c3c30cc2197c72b82cc967f1bbc3768205003e19e259dc24717f52c8e3678e6a963b15c46324b0d8e063c5a585c3fd206d24de180893693bb08146d044a1860a12821b6c41b06d90bfe5f68b4f05fe28823d4c9dd249112de25b87a924f6130c8424acf868e0d24890438b87163ae2561c57315851e863d09054959343cc8c4833524692b0e2bc8ca49563081404748bba4e646241a690f286ff22ecad5437199460dfa1b7c37106de05aa537d25923820a44995479f88f24dbc85f84c3269111e623c879e940b15ac591935492732814845893921092816502926909b64a2a502c4d5099e49c231fd2430c7e46124eed247097a41fa4acd3e919c5247e24092ec850f04cc0d6428184660a1c1408d4e8a7708cc73e82831aa90dfe564837f1585064e0c98b90832f00840cb853a880b0e9c202483b9076247c4ac47b9906a1d8c3dc497b959e172c660494b94de172c59d4845970231aa1adc35b195d1f6637b85b48173132405c46a18d421ccc3848ce48f7f52dc58e8cc7036518ee098863a8f3f2ac46338c8a8eaf349476387d909651d1e5868b3e840b08146e643998dde27744a542058a4a37341cc870f1a220814399907912050e661cc8dcc8e3308d41374399840a0e646734699822204240d643998e320e6434c8247046608ac10282350e8e09843cc8ced12f51d1e13a806518b91c6634c822b040a1cdc48a89848d3308141cc82ab055e54a42aa869914090e6638c820518c60e645a58a7316b22d344228b528e3313f439b84fd040a387439a87bf0e121c62385c2ab082b54a41574205840a3732122c247046608ac69842398f3e07ca102c205082a091c119822b0472569439986a1048a339211cc239040a1054123823304561cbc37786ed1ac9149647c820f841e0a5220acdcd040a08ac5858239040a14947b7822b046a35da11ccdcd040a1cdc70e8415048e08cc32182391af90fc65e583f117710f965a88dbe856b04ec15a431587ca2a3a102cdcd0eae1c2c18a8d7f055a08a41028b0911f108166bf83a70e8e08a42008ceb2b4a1a841028d7c9aff0e6460e4ceb84521cbc37684b919d51d5e3858399183a0ab46e682290eae2c2e35087330e1235f214fc29f16162fd23abc6952b821be4639864307731e5c14a43158e161d5c2928399183a0ab410d82291b9a23e414a8f3d07721e5cadf869911fe231c18a8c73166a283c0ec470b8e163732628cc51063930e6a3783ac8e1730e4384870b1afb036447c865b8cb60a5261cc7570a4a1ccc61c86ef0dda036447c8d7992f23cda61cc733187208d45878d7791f20a544ed87970cb607fc32141a78982069a6bac70f16c535964bc8c8d0ff207ca6b1c3c7063d337e03682709627030c062802887330e646e64ad39c622f12383c3c70a651a7e5898a8e87331a7c3cc841b0732091456987330e161c1c6154ad38d3e0e643cc87570e5e0ffc3fc87bc8eaf1cd43ab89778c82337a1ccc97707321ccc1c187090e16036456f8ad318550e661cc869e8e3b102c38e840292ef25dc292869f04ee3b1c1cc86a1161e357e4da829487331e6420d83988e0f1c1c220469f9ac6357c13b869e9abf358c6af8dd09ac7357c4bb852511f20a546d383b928d6358c6314b6d96da2f120b8c1710f05358e79e87070ef2231c25c831492ef1cdc70e87350f7a1c2438586910e0e110437c4295852a25dc54c4d5f9b9a09dc20f83a91abb357454c8ba112ed35765d082949ab30e5c1bf8a8a96130f843bb8f37103e1e544a5880e87e30fc45844977852a)) (q (ReplayFast.packedGroup 6 0x2e601e8a9311f6008c04781110086023405c841704aa059e0dc842e817300f454988fb0046023c084811100860234031834f02ba3b1c1d983a90f32348427b8d0719f650440dd86612bae166a01ec0b92af6018c1878dcd13b6575c34b8661152651d40b3832101a600f20b3c0b92bae1a5c5378dcc817309ec0b380b9011e0dc463182ec86e32ac40118dcd02ce0dc413d83a9082e1eec29384bd010e0e5c273863e897b2a4c13d83712b6e2ac435c427b8046023c05c8dcd0f3216f420d8111021226d40b993e900ce13ac2f98698844b27ec3378f2482cf0dc405c8dcd011e3b1c2a0802309fa2ac425e88070ff217d4a3582250a4e550c1d4876f0dba1f0c13d8795087e059a2fac6910a46315c1f087f907fe1d1429345f38bea18ea1b8cdcd0f7a111c595436da1fa4a6c19c923c817317cc01180b9010e2d8459540b98172171a0b6cc6709162b2205cc63d0be6373401187970172021c1cb8b6102d902e631e85f315263734011808f022204243698c631a4e02e44608db527f622e41b694e4817356dc5498e7f06e213c405c46d38c7a2cac6e695b715263b1c0118ab100ce13ac5ca86b90a4e11944c987df0db252246b446b99cfe30045a68bbb0d72319a31ec5f3152618f436980870b8d1b4e2d085a51cd617ac574463d9e7a37322f9cdcd011e17cc3bc87770a821b7401184fd15622e1c6ff86f30d9a41e45b98b9518c609ec1ff816794da2d2462e8167068229da2f9cdcd011e008c55887c51646572461581090a4e13ec2238b8e8bdf04cc0978c4f063d175e46d918521de0d3492945c197362e2435a8b8a8a03140424588ba8adf2efc5e085c11511134e3bc87710f761f7456e874513262b6435888d508771cac21d85ef0be512a64ed957703fa13ec56e84b283430d1c0d044a381a61e2a1cbc3972102274c9364397872e135c26c908a872f4a5426d908685db0bb41c28cf485db0dc431e8bf883430cd491941659cd6168433784a90ab5021e2b789f680472ac40b287a9008e021c0d082ed0042008c0588a750ead0bb617687a9008e068452a88cd15510bb655881650f52021c0d086d3061e12c43208fba83431ea45588087194627a4023897e810f021c3d4830f024b4a2423f9274810f2ac425187a928ea011c1cb81a1010e318c55884a30f5251d41878047072e068404381252ae23eec2eb88271a82145c3e184a5173a2a0a092cab102ca128c3d49475061e011c1cb81a1010e23343758125196a24dc252830101ce53941768827136a1f0c6b84087810e01942528a12834306845708cc1072f1ea4a3a84a3156224e44ae84d318c60c3c5bd839689a7011c83f918509a613549269251185e2e9c87787c50a1e253c929495d92721ea4023947509462ac4043806504f6284a49cc7a9061e128c0d08939145a25745bdcfbb1a4e0e2a516c9390342128c6318ab1072d24e63d4830f094628b2418c6cf0fcd06863d48047061e51d42518ab1010e0194030827b1732068469384f88daf201c2164649882e23ec10e864929351b4e36986db0dad18f6921857b21dd13c68c290ef066a48c2251c4f102ca2ac404788cd14aa314c41883b312720c3caeb865f0d2e18f42514831843e20c4680493987262ac427883b307521e640bb8b7b12712e1e3bb8c5689e3023c278841718a6295410f88311562334a56ec6d315b92b96369871515c917ce2f9859c95c3105c6298a55043e20c45704649837219224aec0e912b92b865588bf689e32ac4278817717c655c466947578c821b5ea728bae89e30ea4278830f1abd18f66158fba89e305941d983a91a4a2764570808f0752314c1d981651a4a2a4c3ab84710f32106c2788ad90c7a1b5c9f484b301be4fbc1ba475795263494763808f0752106c1d987790ee21d1456c8fbb0dae1d5c25986af27de5662570c41b0fb913de20d84f693b327641d94a6f8f321ef250ad0a7098e4d02509ca130a32145c50a4a5d98d63e3c8e148db91b6434c1a190fe94230d2c8ca48f38c8227bc5d7463386660d248d0456d8c8218ca280cb93232113de4798a1106e912f67798c5684a315b4684825082cb023c62984f70f5251d418789db15c20594a388dab11aa12f20b2cae1011e13dc4668501156205943208baf13de53945048b3719ee1b6477c83a904ce1102280ca5d15c2023c62984f70f520c3c4ed8cad28ea2ac45d780e7022e1c7410d8c1f007a03f414f8e9314de30842808a9a897b03f425e85c6966f0ffc5934ae194ba2de40478c5309ee1ea418789db0b8d2aa610f8b3694bb37843d44a478eee1f123d4c7a9146528460218a110e0928ce5198cd924d128ce242848b25112756697918690e3462c91b833725051bee09688fa840f1dd410344f78df621c427b850382ee51d428144bd9c5a291c25e8a3290e313dc3d4c1770725140e62f8ce9075e129227bd42909ee21c45cc8871011e13dc1878cad1562140c4da83af13aa1ea2438c15109ed1bee0478c53119a01944388cbb19d2207c59344f7896e023c55884f714ba2e1c37d85c494bb350c67488d489ef51c427b83b315c24924927812514ba1adc5544b0d8f322c325cccc8b170e0ebc13d4a21a1ee0d3494646d58db21b5456c45b78b6e28825cad5c915b12e4e87e834d2535148e20d87990c850ad66438a390a463212069c2b501a5) (ReplayFast.packedGroup 6 0x3fdc24092648fb7166c4ae855a80d7522403544699a3203bc079846887b725341ed87db064125ee8248283243501ae0358f6f0cba3612355c1c30d55259667986131a45258e083957492bb347c2d246ffa4b24a341a4918c8d1f1a3c8fa86ff1f9d0b9eb12864505ce31424a7c285053a3f924a5c29d05223f02096c5a50b3604b4a494857a912215c39549399e0a15ac7854937855a0e94afb491fa31249bc14b8ff691ef03c413a48f386c2589246dc3310342460a29dd4250253290c093812917210ba606f93e92bed01aea448f6f0a7601ac174485b84b60ab2265c4cb296a4a1a265c85b2102132c842427184ea0e9413848d5848e08ca466c2ad074a115a31ac6351089230663788bba31a4a2414b8ffc90fb26b41de93d0908b463c9498297200102ae055887c8fc71ea40ae816b02560dd21ecc7e307b2122c24b902e87b31f8c9a5848d20850d6e4228b1907b20d6a453c94b0bba170c53540699a8609b45b1806909f521161ec88451631119623289b481db03b44d1487b86362b02425c38119f617ba1e8c09b091a122c6b5421187a20d2467c41038422040a2b3c5671c2117be2f78aa48fc7124c242849120611f7e0e381bb03591efe1a38349227d1ea600a8e4a8eb7551c9df875b14bd182e0b5837487ef00741fb46059922181464046038c16320c3018c848c674fa4271442784261c0c213460d9686183459e4617903e209c11c460b8c2e182c64d45ef8c662a9a1c8c391013512963678fb4876317bc19042b5894a0ad21c0c3b1070112962528a3c87630ec48f4834b21bd1e8626184db26f51b666188c43072a2a8a1bec1c3125106761378b3b0fae091c119826f04da312c59d801b003a06721bdc37d06f60e545ec446f840a1e8439b43d19a722abc99f848326bd0c9636c83d108de0c923d0c9110a511e7e00d8b308edb288c05b8b10870f0e1c73e45158a2214545114467825614ca0c0c46708d2199c0c045c18f2a170231dc3d10c751d9e98b932309824cb212bc4db04ad0df65458a9d06fa2a22154c2a90a811d166c08d470bf11c96157854084af00e412b46f18d8e095a370c0ab09651b4e05581ac8d731f5c20046ab82a606dc00380288cc7202ca77465392f61774566464f8ee61dec33c45058a0a247c80c42f997060be45b346498c82278231fd4b305e2527231ec4bf250118ee36c87e28c4f2cec66f43739ede0dca2fac497205901be03784fa8be711b468c8aec89ef081429444bda74a12f427b926286e736d423389650d560dca2ebc8070df117063cb846c8b5f005c47a45658eda194c3b3454b86924b922a0c4e72a56143e04f8c1c8a0b12344f8450388fe406a0c4c0e7031113fe4e091ac89ef0d0c8c344e78f8a3732269c165064512f69d29240860f212c4df8306894b146c28b8a3a892b183c30c849488f30cd49544455a72e15942bb8662887b2b0c3d043c5890a4eb21d8c34914ad0e0643d91c086af258c3138d9926b21354854412588f21e7c0928a14828b2fb42078c0e828705140a18a66850f0d8c1e281ac84f710f437841cd98d6470a0e0d1a72b9647aa0b3c7f916b9049626c8b84821707340e081ac8047008c020808f1d8e229c102810b082e04942d7810b00463944033808f021a3a44744847b1d3904960118e5100ce023c0868041021620bc3708233083620ac20e841700c608140b38be3024a0a2427f8f331dc22dd453e838108aa2dbc5be83570b7238dc75e416780463944033808f021a0104085882f0dc2106c20b82051d2204941448e7d16ea141c53e4125ab92042e0118e5100c6023c020864f0762155c0928023011e042c1d88e510efa0954031810504f610bc21d80231ca2019c047810d040a0104453864110d61b840b382871c5a40443928505184109ee0478205004623cc7284125876209ec0118e5100ce023c08682050082569c61586e119a604921d8c08f004604340858e5104aa0ec4668842e8763008c7288067011e081447984bc84f70ec40478023021651240118e5100ce09ea1d8c3b109a6155c1d980230082229c2528c5e89a7023c0118e5100ce04341c943b1804639440338041114e134c2ab83b089a7023c0118e5100ce12f60868470876333a41d88c5e8953081484b8bae887707240de81ac8857175c2878bc887172844869437181a2264417b89b2850f2c1c5a38e4116a9059e68b8a9a82cb04bc143403d840a05ba011c03d082e0594011808f1d8e349454981110616059c47d434f83f60572176c22b06ce19fa01ec03d02ca010c176808c82cb05941a7957b00c600f40bb8b6a869f059402388a70a0600f2176cab111e506ce3df81b30b0628120b2c8f9007a023c0b28c6305da05dc1c28b7085db00f40bb8d5e82cb3734176808f11ee105c0118109007a05dc5588ec71a4a2a4c293834f02ca1de43b884d30e8a13ea0b2cc2b02ca13ea1a7c797206a3cf4254854b0ef21d12176ca931a4a00f40bb83a9136a106c5588dcd0046023c084864105da2eba187c6d513250bb6293843b09f62b640b2427b99d20eba05cc2670d6100f6692803d1526023c05c8ec704f623ec21581d30c9109ee01e8043152605740468067017209ec3e28599165509ee05c803d152623ec011808f0222010c0468ab1071639f483f924f04aa06ec92685c109b213749218de124a1))) (q (q (ReplayFast.packedGroup 6 0x2f822a6cf530a9a44e4262913292e30eb44b883b297c332ac0ec4bdf8556008a0b8c0d902e24ed25e7c827105e262c64b8d52959700dca828aca978314645dd4bbd8a6218363068dcc80df07f4037491f8816247a03dcbc915122f1c5cf807b14352ede47d8b94976723541564bad883657141d64ba7831a008a5cec023093a0aaa215c7c508552e6e92a848b24bd2e661298a890bc2172c5e48f3d17810fde330865d07ee0ae21dccdcd0d220ee25cac2b10a812e4ea1695a12a992e2e32087331449081e12382330456081a5c4c70f0de513de27b852694c32c445304b87883a07cc1df878d04be3d1a5c2c3c7081101ee06b870305fa01ea5c1c3d7142d2c462ee8b1096fb008c2a048df8d9e3a121b8c02302290806011811882a723e40a9859918be3cf407e4153804623e446f820515be0f641b882010046237c10f841702a625b4089853b085d08061028023043e105c10080e90a4e0f6246fc2050086012446f4b7b8032009c0ae4a3783f628dc3174b75840a334a1bdc37b1951218e26b8862811f023c2a04b738b02135c2dd4b6f83e60d943224b6788d21caa5b0c49f0472156a580c33916012d56033954a9693122c2468f6a968f48f47f882972305215e42b8d4509652d0e1b4826e94db41947c38297211116c627d8a6d0b612cf60368898933f03944cf4b31809a3ca2557cc25155d06c60d8829d050a3f5a597cf932192120c8594b238772373229dc1cf0a75269e0e98ef9101921066108bad0236269a41fc83f108124ee0f9836912752bfe6f28afe96372c242ee8ae8908321046134b1984f62db2584cbef1b76308255cc9a905f626ba2a4c5d10a92338a4f8cab911e914764f891bc8a23144428e4b079f9605f487045118a22144c610451d97fe14746004a778b3e138a338ca7708fe19c21ebc82107ae5392576cbb317ea0bec61448598e460c2230fc61f147d0fa61f48a8d17c2177c5f2463b9e1a21621acc3590c7607ca570c2050c8228245704ae9840a37ba570cbe9197e3002470cbe911c22ffa56ec21f2b2a174256dc5d107730ee43de4ad3854251f2568c821101d02b605686d50599284634494ed1dd5263620b904d142124a634b86d513191936326846c923f0a7c73b468b9af6472a2fbc929123d02be27d80af0bee1a2a50ad0fd142a3e823abc2050ead216692d925d24aa216492b4acf9cd23042566c22b00e200a2564c6971f6d25a64b483d4896302bc25845f78bee12ca562cc210d6a308a561c46910ad2ac682782851fc52abe94c904f05064872374c3472b990fc634286e927fe4fc214fc29f07e111e623c91bc92df135c25a4833906625ba0e6cc6b1fde0732554cbb9168e0c045e347a18f4213249a2489b840a226c08a4701ab421c02039c36100e52a9e61a8ca105f631fa53bd003090249da51fcc1b14ee2ffa51acdf720a1285e20b8b352856312a44dcccb022517c6240932085e7226c17943078be20c1ca0840e195a603824bdc28b2535092651f82491469252e2668f968493092450b4929929636523ecc97b053a0a147ef454d89ae13048a34021804215343ec45b3936a16ca0e5c0cd039624a2552c32f21d91e063488780871319041c48a2493d327a451346038c0631dc2078c9295431904512841d03e527a662c8c26914b367445241a1a1e206848c340c7803e00a455080c690a727a442940e1977a2eec5cf8bc301c22eda1bec0cd00920df2551c23518c915b6a42856d036528de0dc81569457522c5af82ea8f03016c3c04187979e304c60a8bbf030e2f7a506cf87051641d247bc8f709f527363ce83ac90e321c426389cc914b01240ae4611967609d20f2c727114906c68148283242106be0d79585165e2d0c3088b3c81ff03fc0f281b09137226c84c42f3941a28dc1798a2a947b28f45e44aa1920e04e24ebc41b1a091486376852087eb0fd44fa402d83f200b2312d56d09fd06be0d786248deb081437a40b98e2e02e24d9c22d158926be00f82051365261611589d69213261439b452184562422016c1eb005901ee290807a91af029c4d7470790421c1a306c0d9161112561f788d686230c4424a860c95272fd46168c28950713fc38293a294532ecc51482fd185129fe48381dc94fb05540a9802894ef184c5884a758c822b445124a6d90ae3fa40ac4a6b864a07ca533c64105d62892369ca230c0b30841828bee82670c8418f81332941129625286d3196d180e30186051925297e1d9854094870ccc8c145d58baa2b6a4aac96b27a10e6e1cd8bc889ff13fc52f8a4312aa4362521c33f067a439227fc4ff0a972b3c8dd834b21ad0f3e2a583cf067e0d0c8e0454b879e152c8d949659486259252fc34106760d0c8974a57a482494c19992309487290c87f833d24c5290e19f834521e10e6e36c839b154128f658d839b14c525969209253069643ba0b2c1650639189631289648927124424990289477227427a871508d928b629c9284942b0a2c8734069a7861cac0344a1394fe4a1a2b8d28f21f615c494b4a11883656e2502c1c5037209524fdc8c92a9527de00b8d1293e3448c1a6931e93d3106418e44eb80ce13aa2a9c48b1e75075e2a981d693bb15e404d49d3854a008a4e0c0671461064e20c8192934752244ee4081806202024c8c06b2bed25fe2469344929b25342468f5a929b) (ReplayFast.packedGroup 6 0x295c193833f000100fe53c810104920b6c0ff882b083a105c01f858b0b6a57142e6403f85b63a9401f82f313b900fe05982f3162a00fc69d8d8103ca39e47408e61057a117c75041e585b63a9201fc2db1d4a02cc1798b151cf204040e882f3013600fc1188419082e0be47409603112224b430487e506b5040605982f3162a026c16d8281020234ec01f81e51d4a39e474c857f066e580c2dd8891097e24b474686091f321fb474041e594f20b6c0f282f304923c0c0598b151d823dc441288111b0205bc7388f6d0fd60c120f2c249083a105c58482f301360a0405981011a760b6c4128811162a07941448bca83cb186430e84b4820302cc1798b150136092416d841d082e360453c81e5144a20944088419083a3a9473c8e991cc23a042bf87ed076e0af46588a411966040461b41e594f2360405982f3162a092416d841b082e079418483772b650c26412881108320c247528e791cc23a0419987ed2bd90c2604d83091d8a3aa4247885f054e3542184c09b104a20441c383090fda1fbc22f8f7c870f3c1c76a848f10be0a9c6ab4309883a105c1828e7506662a9a182c2330832107416983b7186d0796179809b04920b6c74c841b082e3da42478d67004604341538f511dca393c0f2428184ee0be442f802305010be613b802308250bce17c95eb05e50be616d95c485e70b6c7278eff03fe20ac2c785b519c50a2620c841716a2159a124c2db105e105c3998249175a08cc123845f05550926417873305b6515cb158289040a08cc20d882b083a105c3de8eef04920be41c342e1883620ac20b8e1885b724841e8892101360e442a9810d16a90b5e34c88d517bd08de1798205133508b6518806517bd089e0268d6c841b063c3ad83d4841705f458e41e38416083454741a789fe2f220d2c81f16762d0a0c1c36510a5060639f81828247107437686ef040a007c3978b870c2e11a4a44954315862d9c0ac825f033618fc1fe8b3f10160fec3aa8700817f1bb464640b19f62166a04ac08d10221be2046c6cd0fa1015e34d95d680230d844f94001a5be219491f808d241a253c8d58001259a004444580db2576017c823401180024b34008894f235602549708689011a483413c8901112e23f409192c300be397427292bb245600fc3638a4b05764244005800f28aa078c2f181810cae169c2a392d90bd64b742b9896e800300444a791ab012a4b84046920d04f202c4848800109824aec02692df017e222c4478897115e234452c885900ae405407b8088817f0254970800109824aec26292dd129e46ac344808d241a09e46c58f9b22190006008894f235602549708689011a483413c80bf2756000496f8c3b2802234205fc09525c2223c4928c3b25bd02d608689c081630254970894f23561a24046920d04f200dc775888b1126223c4768867124a116a008c94f235602549708689011a483413c80b1212200447758893111e219c49280b5259a22fc44340b5811a4834169922b1cba411a058c08d241a0b4c91582d1016226fc96640b1812a4b8496f8723011a483435182d324560b5c4a791ab0d1209e41108ed11d9a10dc36280b1257602d4445888f111a2224492884d18761b8c35e84c50f9220d43c392dd12362464a288f9b0e96254c2ae910d02421fcc2f086e8816b0294116894f235602549708689011a483413c8ecf1576362c80a910d2a62089c0168a7c81631a240d380da812b025495d92df091e194204ac77d212202d44ea92bb1f3e02349068de1202a253c8d5910d02fa192c34192de811b4b7c91f80950e464b8404680b1212202d607c8650816348fc96f80950e4e4b5439192e1011a0c1417e871b01ee02c4066816f28de278c5d240b191420334773816e812b4b7c1f5809525c2023491f8de1202a03e44514095812a4b7c05892c309064054023808d01ee1272058d2df0162125c80a40b1812a01c404680f71ac102564a791ab247e4b7c14886832576118444789250dca11d496692c325be121c22492d4811b253c8d5923f25be0a443418aa3202a2aac9708723011a4aec230888f124a1b949668475258602c40bb408da5be48fc55592e1154640540328247129e46ac7688ecd008e023415292a7016a02549f99090812b1c8c1488683006e14fc0088d91017e0b6c449888f0f6a1eac36086c310ce22bc40e80bb10b222ac04a82e0816b4b7c96a80b5259a02c423d92c281632a8c80a82a525be48fc55592e10e4601944a791ab05221a0c1158ecf0d5e11b49fd95f713220b440588309115a223429f82371b1642449d1910d13ca069205acaab25c2253c8d5923f25be0a4425d80b508f6248c49592c311da22547b78c5b09be22ca555caa30ca3194480a4aa3892e4b7a527c7990f81275624592de929f4b7c2ab83ea85370a6c52746518ca24b7a451c77d2121219624892d48ca337841f5c48b257500b64648061002600b40e18254817f3bac16d888d0caa512a04bc097114621944928e45017e0fac32848478952286238cc94f17f90e2e4ea884707151b6601186d9075e05bc320871915462aac33386d114552aae38d89af07723232551c16f0db20ebc32084170e3626bc22e8aa30e851c6636c94f70e3209f236cc3a31b990e6e1cd86d9071e0e345554ad195a21cca3dfc633075914763df851c83d307a45dd4be18bf2)) (q (ReplayFast.packedGroup 6 0x15f424091d728a2161c8f581210e7e064c6fd863d272a1e9c4398ce311fa169c0e041939c7647d4a28858723d61cfc090857d005e082c67185a727d2150c48288790292067c190831f164a064cb37420ba8a2161c8f58e2b1c7647d4017804d0f4e082c1a591c303aa34d420389f1189a043c68d4407a0da101a31ec57d1bf6469c3b4811f2c15189626493e30a73155c83741e983d242ec26e93770dba1e8429c859500a22484a718ac72a6232749be867b23c240fc99387eb280e0d24448892d0c3e570c9ba461f8ac630fa29cc1e921761b743d085570dba07a485d87a109ba4ddc8a491e10d1214e49ba85872a6240fc0be8fc926fa15f41a68ab48a73255c2c9937d086b060449a41e983d210d49a284d726ee3d2424680b1207d07a60f49371021a40fc21a897e829b05345a0443583d24dc421a91490aae4784a28858f26ea16549bb859926fa14e481f861d821a00b6016954a8a733d24018853b264e5014add8fc2886b1874a2884350a724ddc0cf861f2b4e4df230fc55d0fd20d3449a8893112221dc496814b0bc2159229cc19f1c76161c0ea937d26ea4c9c3f585390c3910d630e81e926e210d46f5903e886b569c9be834d0d1251442ae817d019a03dc93f8053851e2d04006805283d3403c27e81e9086a514230ec55723c1092e2c3945083032244496889300760d3439f824b030110d625d900f09a24ddc71d937d0b0e4dd439f8595229215742ab91e1069a00ec21a4617840a55e20f4c1e909aa32620f4c1e92181185601f89e481331a2404c461380a25922016c03f00590f7620c83dc8c1b1334431460990562cf21bec03f06f9008600b80208307209c0c1406f904e01ba2f5c3a5004517364128706888f081422345c584e619a4115865d12aa09b22ddc8cd05610bb620d82ec8b5b0124355456796f61f8a2a9c9370561151e10d87828a3f036453f44ff98821712173d62705cd127e1ef88da864b2084192449d8fae18b41fe942e88f71e543e1446d8e1a13da11bc2ab046d1186028858f29b5113e1d6885b0765111e1dc88b4886f1a4c6e9441593720aba01ac0350d7e06a4007814886b70d6c89f848b22c5104e08680b087ab043429843d189ca2c3a16cc16f00b6367416c80cc86b70f547d9835b20be0f44086896687d7011ca86435b86b60f468aa849122c50d6e1ea8fb307a2439401b91630d0637848b283eb1dd6222c449888f11da219c492835b228611fc8b143eb87aa0e447d940998992026477588850d8a1324565861514210fa6491892b11da22544598c5a87ab125c8b143d1a8520a8c153912107a20f541f58a9b08260fa45f84413961a36dc5eb43eb854e0f5487f91630e4645946f0913f08ea450c22387c087d30a8c153912107a243fc320952911e22e2c4f789b887ab0f4487f916307aa2f721e8d163040a329ca1482a71372019c8a1847507a10f56391952922c90f4602b913e872309dc0114387808235b21adc05f08b64532194c329000109262728b6883d313249b84167846a245437c89b30d9e2644a4488f6825b37845ad8392816328c4af9806100c627aa04ac0950aae1bbcaeb82ad016204b439782450dda091c1198985056223d400b8013089e059c102885303d20846091852883d3091c119820512762934afb87d503be09ec53081e91786286c30980b7165d04b62ab95d7055a0ac447a80130e6a53743868e49074a0d8469b40b1812a155c37795d7055a0ac447a801500263d2c402880b0ffe2cec59f812d0e6a53740588a0310f63922096c247046608143978529024624ea058c205003e1cd4a6e88f30ebd025604a880b0c19025612481670dde1bb4102801f04220cb439a852902460d6c05895692a3e04b404a81df276a19a422f8cfb14fa0ab4acc80670d6230e2096c6ef0dda081400f8801100e2d746468c38816308441968735040a1bbc5de88070cc604b405886fb05590d6e00a93f518f10cb63978976861319043ac421184920a94108872f0c910846123823304921bbc3768735130a08441968b3e84231bb412382330e6a261415282a116761abc4008e7704222db2124c6ef0dda081400f8249057a1cbc184835b103e1e3440087f90fae2e1c1c382ab048a1abc3128abf2c7e3b621c3c6ef06b6544484a435b8dda081400f835b070e193c59d8414870f0d6c22f85a486b70af439786ef0dda081400f82ab048e2cec1198b3f0c9e0cb624f80b08613517436b842d025a198c4ae8bb6857b3cb46704249840a007c4bc959e82cf059c1248205019a18b4ae0877d1389059e0b3872f0e1a190468e4167840a033431686ef0dda007c6bc877d057a1694184816718710af63be86ed040a007c3778d79019a51bc31689f5041a073c0248a7d012a35b404486691c4e2e5415e83ad02ce1f6a184c205019a18b44fa8d9d0dde1bb400f85a5212a16743278b61040a007c3ea8e27167626243924305869a16ea179cbff0a3e287a16dca61147e187ca264095840a007c3278094857b00fc0e180a302e60eb2065c04901950a0626b863c841b2b9c06681d10aae56fc452859b0092032c053803f06fa3674ae081cf2a221984a3e820d1df21f14a7a82a7074e215443e8b8b0b5a2532106c5572b7e20546718173041a32a41408c02851348cc931832d24810a063d883e9181107960e888148203) (q (ReplayFast.packedGroup 6 0x1cd451240db883a08cc1238417108e00fa04ec03f0136107420b809d01b6256c011945118e5036e04c809b0466091c06ad5310559027604d882f29f21cca04cc557013500fe01f80d501b639f201fc0d51cfa00fc04e8d4f0136106420d882b082e047c74080990b32372caf4817d1e6e0c5208fc03f01362c8401f88ff0136035473e9475083207c40fc841b105602642cc95e903b23cdc2024099807e2b1c04d403f8466381c01f827f1d3900fe703803f1d4a026c34b8e9d08fe125c2488e891a9e3a4402f8de127c63f247468ea11b12026474c403f9d3a381c01f8dcb069a1a3401d823304fe244c4488181125a3a54aff8e371cf100fe08f803f1d49047e490809a807f381c01f8e9d1b12599473c809b066e1d043d7878f0aea3e6c74c40d586ee0b8204dc31701350276153898c813702747838419105e08cc123809b015202740f881f9083a105c74e8e7305a62e945d183b707c63b14530966503cd026e1198419083a026c05995dd162a3a7473982c91d89026e06a85610135035674e8233048e105c570841d082e387a04ec09b0296035408f809d1ed21364adf8e2b05f205362b984b4823f052c0598e9d023e38ac0a6841b082e56cc774411f9ef20354b328ec51d3a08cc123841d082e08c413c8337046e036e20b8bac81ab052c0598e9d013608cc20c84171be6055c71580db112623a406a8f7919fe10442b08f691016100a06ac1570466105c74e809b1c56036c44988771be6052c20c96071d8a100408f8335013600e40cf80d5029d055e0a580b31d3a08cc123841b083a105c423814d1dd20abc63695b2829b209420c882f040620ac20b8d4d128e100457a87331541052e74e82330832107458a8db11d8a360473982d30f9a2e8a0a4c47f24f1051e57c81488253012cac5412189b603763f586850c0d03562bd809a8103020432c83f081934a6c3a0923c81031a143b594d112bd01ce7d790131602414202ec48b21e500ae33c878d0c86204a002c539001a001486084d1219200ac863803196b2161c2298015002e0892015c005218213448648031005608ec82e402b800a43042688f9b219100166d8800d00be00ac82e80511242433c002833706860d24847909b214208bc09585b30b9a01742ca858f010219bc33095d70192153c5c9819903ea07dc03940c9825608bc0d184b30036055c0e28abd06c619fa040c12b0b9a4efc69a8cfb0bf6068c0ab81c5050d017649090cf066e423c029c12b00a20572002c05f216a014c49090cf1dfe1a242ae85950b1e432486387e90e7e187c49e894311fa22542a180050479014e2d385a9218e163ca5386611f6d00ae006805f216a014ca98802a80a7003402f90b509fa1a246d78db30aba014c867834d126a222c448888f1202212449689250102431c2c390c90fd22a142b286590cae1cf439d87b30f5a1b8c84d90890e3e247446980d50902032402e8f9481ab126426f94f309c21bac06e82bb20f5017602e8023054a41da064c5c908c50206344818080a71a5caeb802b89023e52006c1e90982132400690ab00a6057c34486c500563e6c82e402b805600c67e490ce80570d3449a81811116224c86388ed10ee161ca988f95272a003c08f908f0eba178c25384df090221bc85a400d83d213040af8053038212ec9a5800d002e00ac024913b0062010464490308063026c344834d068e0cd41a0935f26364ae49798753117239fc69a83c306c648b45c88080801b07a426084bb03824d2c04d805302be1a2429d935f001a00c489d803b068e0cd41a0931b25724bcc2038753245a0204087810709a60a1c1d840818ea60754118966f11720ae41da84ff01a900c60e88080801b07a426081c109764d2c029800d021a026c058400d83d213040e0853b26be12ec9a5809b00a60034018913b010304a43534031801a057c0f484c1038214ec9af84bb2696014c0498689206200c411e888f124a224c43b888b11da08c40be89e702424d4c2c4808101ee17dc0a640938aba23e2040c0c9012610d2006c15f0d1207a426081c1206200c411e84bb2696014c36e81d1227649bc818889310ee052c2ae819f10c208c4147817d028e003404080f70902173c2e88531267a2a04a6985528297067c0a5453b8ec22c8a21ac6c50c7218c43f285e30dc6230c2534407814a506a0a5c17d029508ee34484348383014c71d8b2280a707a4262815f09764e042609357099243240268f690d12014c490938f0c3a412429d89c3280e0d243f58891125a187c4cb938880a707a426084c526ae1324864945103d2131426490c909824d5c02995a7271d014e2ae81e9098a456c26490c909824d5c25d938100a605f4824810d07d628c427b806109f61904949405383d213148ad815f069a00ec26490c909764e043448053021a0e4411d889310ee052c0cf95f280a707a4262815f0992432482481c10d120d34029803b0476224c43b8fa90295014e07b805325250706147929282bf057c0f484c509824d5c2ab91ec82bf07a4260815f0382473a105c62d0c561d720e0c1e909821324855819391fe2c8a0afc1e90976057c2ab91e482bf07a4264853902be155c7e58e2b0825057e0f484c90a7201340c98595007e0744094815e832707a40c9855721c1064e03a84c90a7238ec312865d0cf6198434d91f5160e) (ReplayFast.packedGroup 6 0x289217bc8150d72203217ac35d1c720d6a175c5710ad6160c94840218042104a015c02100550b960108df485c300841a742dd80420e72058c02101610b5e0108a0485a7008451b4171804205c2166c02116dd0b26010864c858f008449d42bf80420d6215dc021125102b601080ac8573008418741658042059215bc0210ad90a760108b8c851700842524289804229aa0ebc02103ad0a1e01085ac850b00843ef4283804216ea13fc02108cd09f601089ea84f3008419242598042189a12bc02109a5042e010810a84ab00842a3424d80421b52123c021125d090e010843a848300845c7423f80421f7211ec021166d08ee010839884730084556423780423192119c0210d31089601086468447008411c421180423592101c021175507fe0108c7c83f700845c841f98042302a0fac021164d07ce0108ad883e3008462541e9804214820f3c021130901b6010806c8397008450741c180420fd2003c021000d06c60108644835b008432141a9804218ba0d1c0210bcd06660108532814700840514157804211720a7c02108ad050e010835082630084098414180420c2a099c02104a90486010879281f700840fd40dd804207ca064c021035902ee10294d304225372059c3110bd2183c68786211a1902a62c08156812f0d0c1ad408182662b0203ec021192d01de40f8b1680e71854011405985d60efc05494d280731b4401ac3b90df100cea4484f6804b1884012400f833e003c56b81431565003e09f81411901002e13b8023000709dc13e803300b200d401c807d012e000c142800b29ee2abc391895f09b60afc47186f11fb622c47e88afd2a560904a4e8f9d0e322d3c1da8b011fa9002e0198003050a0164340809700fa00d401c827d04ee06c40f48aaf0e46257c26d8257057e238c47388e50de219647ed88fd125a24947e881f10dce1c643f794df2b6a1f647ce801709d23f7403b85448007025c03e803500b200cc13e827700e6000ca7b8ab0800706c47f08039016609dc4af84db11c623ac44b887910d2020438c94df2b6a3ebca5d80170d7e000c005800f05ea0c0c0a7825706621954809825906aa39fa040c95f11ca2494473892d11d621a4471889709b600e413b80dd0102500ca3483331f5e0c0c17b86552026090c05d866100164efc1aa825880e709f401980971fc201f401a805904ee53dc557895f11c624044588eb11fd62bf4a958241047e197c5a78015056e01ca04bc03304fa09dc04b952b0e31025e019829d050609f402c803500fa03e404b90eb04ee03240d8808129ee4872040c34b09b61fac04040c9807253dc90e895f09b6238c47588b110d2588412691f9242a52741da83c31602482a04bc27715f901f602c803304fa09dc04b829d050615ec03e90ea812f0164019827d012e03242bd8fae819309dc03e409780b200cc13e8277050a15ec7ce807da9be15e438c4059806609f413b8059053a0a0ca3a921280b300cc13e827700b20a14a3a8fd880b309f413b9475206100d601a803304fa09dc02c828528fa3e1202cc03504fa09dca3e8f94806b00cc13e827728fa5242019c27d04ee079c019947d211100ce0f3827704fa00cca7b9298806701f469981c103ce481402c827704fa51d4a4681cb00661a1c4af84db11c623ac47388e5112e21e4434892d124a025c01a8a15009e090ca6f866103461fac09094690dce0ccc32a86590d8248f43b293bf025620f41aa8259019203ec16e40c990d221740014035806a06a4485407d83ce070413b827d28ea52340e594f72532257c47188b1019201f491240c984fa09dc11f80150482197c57e8a152a56079c5a782cd033203241b683b5063101f64af88eb10d2136c019807d2c4107c63f594690dce196435b876483cf070413b827d28ea123ca4641cb839615ec50a41cb84fa09dca6f85790345070613e8277038254ac80341c184ee09f480194751fee070450a85850396005c0258a0d03d2401426d895f03ce239432c87390e821cfc4928ff11ffe0c8c1da889f1fce1b24a348d3283d309f413b94f683cf400c13e81c1142a072c0258a0d04ee3f4ca3a8ff70b0a1a0421986a30446136c4af88e311ce23944588313111224b44928fe70d8a3feca4e8241076a2c047f88b4f1a660d2c06e41cb84ee08fc13e41c184ee2bf413e41a3a00e25ec9034199a3f63fc4145923c82bf1d9c3458cb9068e057c9a69341226a13140cc934882bf057c0cc91450982454a0ccc12b0d4d057e3069373097e4e0a037d12b00de125c7d3406f833201bc891814b07d5055e2bf835a8297052c0af820502ae14448944157a256055c896810d20b2136c2649123224e017c0ccc47f2249057e1028c0121e2055c89687232255052e0a58fa680df122c8954041804201040e5838700de13da0abd12b02963e9c6f0848b2245052e24b912a823f0144382410186760c9c19e90d481b756fc591409d82020a2204dc2c70e8a0b944fc40998e1e2cca01fc46d0a61008604c8417083a00845c5803e8133036c04c809b0466091c6f082ac8043008406d80991765008601084170132026c0ff81f905ae575c34b8bac8043036c04e809b03fe080c0f8811f0232020c08b802116ea3d5423f8f33081a16346e640218136011c4178203105613e444e93e30cca27c40108988823f00fc20b841d105e))))) (q (q (q (ReplayFast.packedGroup 6 0x7f4013837d08be07bc0fb80e528de3294298810501560a2c07880f30c56552c51282830996300a082c027124e14c40fe837d08be51bc08281d30ffe049463d8aa10bde04ac0c141258dfe12dc5dd4105824a2ec2072cb7d28de2762071cc450d5a09cc3cf8b64818b53dc1c140bd978a18045e094be81370e2c6c6402ba31a43dc516928c804f041401381070186043410d946f00562c8c47f8777013606dc07d80d916260a1c03689710551026e0158b230ee61ddc04d80e3020a009c08380c3018a086ca3789bd04ae02f41d683b301ca0324121818b01b2546c58982610c150396a37802b16461ddc05e83b3075a009c47f8105021a296a05ec105004e2c8c086854111fe0434158409b96460414013810704360814ae0802b01c6030c086946f100e237c3bb877b01b22f3ca8e8e2716264f8c04d828712e22e5204dc21b2a3a081403e809b0f46109204dc20511be01f402d8ca50f4a16742d589628057038c0828027020e043410d820528de044c585802b2b8254dc02d8257013601f43c087bb1729026e223820501361904a72843d159d00aea37802b020a009c06180c5020e038c40a82430436044c04586f70b79026e0698c55177d022e3328229045e045c22980d318aa26ea015c21b020a009c083811301c60314086946f11fe540c015822f022e022c04d8385075213c44d2409b8cee08bc11582d5048e11544ce402b81c6086c5858105004e041c06180c5021a0814a37802b02d60324121818b120e2f3ca8d88b90c160dbc566826b040e25c2015c027018a540c47f80e304362c2c08281070226030c102946f0ba21dd43b780e50322062c0de890711ae1564a8d802b1026026c1348c9f0a9a02f43d883471e1a23bc49c40e58ede1dd40828027020e086c07188ff02260434a3781db0ffa03945ca40e3820a009c08380c3018a18b413e80d90dee138ca378105004e043406280d90186041c13e816b043606fc59187fb11fe1dd43b780e301cb0ea40f982ad12d60c32071c8ff1729009e0c480270c5a202456d402782b6086c0988af5166a039407181d9004e29f477f40278262086c59a81d902b6266463882050cda19cc33280270cee272c3098b770b6a25d2098c0d902b6378410d8ba702622ddc6f84189843603640c4815b0c5a54c4503815f92422c8a0adc21b1136056c0af81d301b218b408280230212075a0afc21b02be03640c4d3b103ba2e9c57a415f82be51bc1fe8189031a5224223949d12c106361028b1a831313dc082416396d637320afc15f15ea041407484f682bf056c082821b040a008c04280830212282c0a181b902ba06240b1814109ee2ec41cb81b5194a016c0af4189810602146e685eb0eee3cf4169415f89560ee433c415b8312311c59a80d9174d045e55c80d0820b086c0828a55022e03a4071815b02be0764764862b095e32e45d8415f82be062631688f882bf086c082811701c60dc408a808514aa04cc0ad80e918a651bc0af95c314d20c6464f415f94fa034471189af13520bec238415b8436041408b80e306e204540428a550266056ca37813102be311c77f8a7d01a226bc4d289a905f627420afc62d089904c6490853d2ba504860e781e4820b048408280e7018a08140ad813101b225b4a37818d088e0624aee86eb0cbe3b9c1fe93e30256278443688ef1762057c1c0418d82420394098820528de063423586af0cba199c652800b27c63e341db8b4d0eae1d321dbc1050403064c156418d8242041444095a71645048610d82010232030c06c8083018a048414a4131843603a4100811901b204c20adc21b040a0edc5ba80e9040204644ef8131831a06f40ea808301d2030c062821b0f0a04840988a3b02b60eea0c6c08301d2030c062821b01b218540c68121160a28ec31583bba8860eec3338e5887c7082ca4243b7822e03a45ba4199900e202c1fe805b124e0edc22f86952b82155ca9389511cb6005c0cc43b7939e463467d8a2086130ad451c8c87094231d200ac72f002a0c221dad30b236a0cdc95243098e1a10dc18440158d9e081400f86ef0e6a190438688c7095a34a42588d15002a114c3ac439d8d22175a1ccc0b714c10c065a98c2106022fba1c3c2050c822aa433588ee86db081454d8641151e2ba4180866b14e50b263768902847b0b2411e894085930b241b687bb035a1a44102801f0ede231c108436d86da0b2211ec2c9047a1cbc0f987f906db1a443dd81ad0df108f61b6802305921c940f4836d28ae1cbc348820513ea1be4366823c86db570410289f5059228c439782ad0562079c36681f2859308144fa877d1e7a3be41648a31062908f6158823d0e490d7636786f51ad90d661748983159907863fc81e101b90d5e27284f686ab13745d8435189ae2ec21a7c4c517610d2e1a586ed0dde081438680dd003e088c4bc84e286971bbc3ff95c12a22077a0a2cdf902890cce03e87c0864f008c1bb8540864b408c80f84d51f11094644c8250831f063c1fc81da86330d5c1458124862f44c423f913a862b2d2418a848108fe40c218ac5f5267908961128c8c86271bbc376821084ab095457a400f801e330a0ebc21b031a04340eb400f801e2cb2188c4db17610c3e2178c9519b60c2e03681f482270b84021804902250c0e30882ac85d715c417590f90ad20d6a17cc64127a2) (ReplayFast.packedGroup 6 0x215c03440fb809203ec566411382260ac203dc37728ba1d1c102801f024201ec3378377120501ee0908205003e0ddc03d8667120501ee1bb812107721f0c3cc881f064e048c03d95270aaa004c3fb412386ee0484102801f12121f0c3e2843f0f2e2d9c27b412186ee339a089c5570629042e10d951d01b22c4c0ef81550a3d0346389871705a203443968aeb0d222e22082c44729c903ce0208afb03e50396048821b0225038627b823d1221018603084fa804f0814013841481ab081405d40a9815225ba03bc205003e100c03b8a52812f0d0404b40bf8eee23e2007c455001d02f65388a65071e298a05dc0150199026e102801f118d021e128825880f70aac15880650c2101063fe80dc802b005401fc8f90eee3732015c1a1093e2a94869402780ce0aba00acdcd0f8a009ca37807b010e02fc1fe801501aa02f4a9f803f10064e7c0158c7b0c820b3445b403f81aa02fc01f8041010e026c03d80e528de179405d81ef1b920bba05dc1d9017621aa05ec015004e14c2015c03f017e0ff41ef808700f6039413b802728de1f940cf802b231a50445108123143602f45dc40d5804e0054a378a25010e026c03d80d5124e46345108ca881ab02fc04d946f075a009c00a8a2507fa021c03d80d501a650441b283630b6a29dc101810b09de14b206ac09b195100fe05f83fd010e026c03d946f100200fc41382cd01aa034c1d687a30f15035605f801507fa021c04d80e5004e51bc53a8a2501770a945cb403f817e009c11c803f002a02fc02082390dfa2004013946f1542202c36e83df1c5206642658308802b02fc02080870136039413b802728de067c05d880b0dde1bb406a82390c821c3439780150a12041206ac01f139902ee05f83fd010e01ec1bb80e5004e51bc39986410bca1c3438786010c5618b460380e1028a034c05d88f301a902fe020807b03be18b404d85d081770f8c62a404180f6009ca378041017e0ff40ea8121014203cca0880bb024a0bd478f41259342168a05dc0bf07fa03cca088121017607545bb8041010e026c03d80270fca067c092887f026214b4a0881fd09da16e42714131a8220bac2db802a824b02844d040f38242028401389a101e5048e069918d247243dc5098cc9093503ce043807b01e6034c05f81d5017601040728277004e0ad4298918d250e43dc9348b73251503ce0908041010e01ec013946f144a31ec079939f1c01048605f8041010e026c03d80e5004e51bc12183ad02e60d8c1c484a2817f02ec40a8efd010e026c03d946f075a175413d820b0c6502ee05d8027008251bc043807b0fca067c315862d1016367402d85590a62249c1c08c7b005502ee013804128de021c03d80e504ee02ec4c389ed102252f40d687d72bea228417c838b0fce315429882b50c4602fa05dc09b004e0104a37808700f61f940cf83fd1002072409080dd059a048c2988927017622dc63d412393420dac0514121808238a401380410c8201ec3f2819f017502fe94690f724d20c148c640bb8a620b644939239251a43dc2e992688083026c03d80e5004e007c05d86ef0dda0254a9b8041017e2004196822319c502fe05d80e5012a54dc0138d9d28de261c4f6898b297a235c3a883bf0e8a0adca458df90c75010605d80e5012a54dc01389f50dda1bbc043801f0c561ffca21832d0e6a072c1118b5d008214a45b38302810f048404395c101772b446d48732810f02ec27e81210aae039404d812315a21ccc1ef86410bca1c343158ecb010e02fa091c027003e51bc04a872f0a520d2c14e83ac8243009c29880ba817f18041bb946f11c102ee2ab80e5054e0f6204dc0e5004e0e9405d809b0aae0a9c34a82a12a4e005c09080bf0a62278205fc027003e02fa090c027003e51bc32088531dce02fc53a409b8176009c00f809b0c820c4ca37802701ca026c0908641074a01ec63d8531070222dc1fe81b08243190427e8735124d026e05d807b024218b4405809a824302ec3de879507c22cfc01381210a6228ca090c02701761ef4072879507c22cfc03d8c2b074a261c1fe81b101a60ad44d8879728de0ddc4188e270242156c2cf860282431a4c2d740bb8f7a2ddc3168ada815701b4156407b80f602ec01380ab05ae552a055c07b01562b5403d89a7015701ec05580bb9dfa2b6a055c07b03a617945bb83fd02420394013946f0e6602ac2ab951127b2198467d83ad06ea05cc0fe8389072e04d2055d46f004e039403d812107fa074c2f28733015601440dc81c5055a01b4406827f0faa1f4c1d68b9705da28943708ca9180621c43fa40ab83a62e5c5128397180501ee072802728de02ac22f807b038a06e440081430192048c66b80c90246117c1d282ad00da07e40ba80bb0f2e090203dc45f01ca01ec15680e5024a01ec7cf802728de552c5aa962d012a12742988a7508e104960138f9f08be039403d82ad16aa02aca37954b13ee048c142898b130e0eb435d826515e626d4183859a8247018caa5407b81ca02ac09182a508be009c00f946f275e0eb45cb8ee706ce098c142898b13ae016c2988927109601ea091c0e501560e943de89870f2e18b40e381bb2c5a06a2055cf9f01550416285928d231a421493d868d159502ae22f802703fa03941be80ab057a00fc294812301e2552c1568245058e29343ff93b08157)) (q (ReplayFast.packedGroup 6 0x4092034d30300be4bf2020c041015e44440348fc906b501a6049911f008201a488b80af22224474035905704960262049c0931f4a125c88e40af815e447c04980b2815f02bc059c48d1f4902be188905700d2445c01080418082155c05790572236444426c8bb0808302bc82b911b21ae43bc88e82910082444426c814c808302bc82b911b016602bc82b911d22362ec42638041222902ce1aa911e8083024c7d28069222e017c02040af815e444488d8069222e02cc5d884bf222a0924889809308ee3e92059d11b015e44441a8911e815f446c05791150efa0d3c88f40af80d2445c02f911308fe4472056c0bb02dd01a688e84fd00d102663b0911f01323e94a9880210b3d02661ad8483222614d486b809911162aea04cc53521ae088402f91150d8a51442ae91190e7e10e4026867d11fa222435190e919ba037c2d38543023a0d62049cde1222244740498487222d024ea94911d012608148778bb100b2378488882ab08ea01948898449222a130c518905681272ec46f09111194a0f5482b84c3222a0f4423a911280d701ac88e407f843a063a035cbb10992136c26a91152222445c02f847f222501a6248911680b3307402c80691b99016601185410766016410284a9060201fc0358059004631c40b1407fa78617741b6406b80b2008c2a0875700fe17e432f824d00d6043c9f1809280d701640118205175e190459c8b3100d501fe01185410c8201fc0f98b2281270164011854109522b4c1028baf0c82260c3ab82e3062a4f0ca2c80fb04a60e1a03fc0590046150425487571df20f4c03f81fb06ce0ea203fc059004615042548757022e190465e806b05761abc0b1406b80460f6202cc06b15de286408b86410e661bb4377807f13ae099c3ce805880ff01fc1d58b7c80ff01ac57781170c82006a035c09305fe2bbc03f8a19022e190439980990f3229bc29189930172099c234806b02c254e415f409995de01fc32087330772024c17f8a19022e08d43998a2b0da2264c646407f8046297a02ac3b902cd01062419112803b172c5e8401b86261a82001c2770046000c00d807f04ee008c03489f3003a10a40208055015a20846ba81f50616093c0098cdb2856026445d40ad84ee01fc00e842900aa01044f9801b004601a405694d3049e22ec2968a1707ae039c09a80dc815b12e477c80e306160f245b2405580824f0c09081588083048c00a819c803b09dc5be401b84ee008c2a0827713e601fc034842900360fe4020805503ee02bc00e80d280ab09dc03f842900360fec1fc89f3004601a418587e11df20074805805480832fec726830a803b09dc03f842900360fec09183f913e6008c034801d061601b441083cb0fc22e0c13993d105be01541e3804080ab06bc422404183fa16242c98139077a033402a401d8f760fec1fc8277004601a41e6819b01ba26b431b80b31089006e03f842904ee27cc03482e70082005408180d3024609dc4f98023002a01fc21482e7278608ac0348159003607dc0fe80ef01ce2d7c075830b13b6199ca3982df0c5221140ec801d00521544063401d84ee008c026839d047e17dc14085c680371eec9e1822b020e004c00d801d00da3314056887d0b79041e00a81f504e61714333947305be18a45f0410384ee01a403f8429008200549e1822b03720c2c036860903e209cca39810305be55dc4be81a8820709dc03f842900d201040dc8ef90615010617389f3045610240ce804101a6232404888991e6d01063dd80410ede1dd44b540af919211440fa8f650b8901fe0348277085e533c0f780af001627cc03f81031192114413993790b89040e1c595ef005501fe21682770016036408187bb00fe1a440d6810702ae084411a8678820f1a444108d7516c62b8c379407f885e07b413b800b2786040c4ed80d900fe1aa45b18713132615ba03fc42f04ee002c9e189f3004602bc10f81ef00d201fa081c277001627cc9e180af085e087c0f7802300d2041c615807f8e6601fc29684fd04ee4f0c0ac8a1b176a2a245cf8103178d041e13b800b015e038a03fc4f900fd038e3de8c2b1df2038a062c349148502be21781eb04ee002c057826f04da199c00d801d05960f6a057c277001627cc21781eb299e008c03486cb015e09cc00e83db1406214c7f494a5035e18d2057c277001627cc21781ef299e008c03487950d522ceca1893d104f21f5c0d78749108901fe39a939f117501a613b802300fe002c11580c50c82041c03493c313e6027c057842f03d607bc10f8c192912056436d82f1024a19e41fb85b0824b002c13b93c30c821e5414485b0815f4f0c32084290242056413781f1034a199c0fb80ae824301a41fd81212912048e13781f10bda3112090c6db19560f2c18541078c821e6434e83a308621acc1ff804128ba2e12062c07f0e1a1cd4399800b04ee03143338b3b0d5e08d40f3869d0faa0482062c07f0e1a1ccc0058277018a0e8c36c899504dd031613b8023018a0a6203fc1230706048c13b8023020e318c293807f273e411480f829b2085041e13b80230006049413b852b026210a41d186410046285c083813501ba0f5c13681f1037a267a09ac81f034a2264009830e826310bc10f852e824b0e8c13b802319a609dc00589f318dd048e13b802309ee048ca7b8cd318dd048e27b8f2c8243) (q (ReplayFast.packedGroup 6 0x113c2ec8c16803b048402c8091002a048c08f804f0086004c156806b0066039463d801d152501ae3208a25171609c4333806a82470164027804300922cd404c8b230122086c00a82df05061dfa090c059009e010c158411f8086013c02c82b1020e016208ec9e90d4a2f7208dc9270011045e04880151de503d661587110e2a264a057c0af0769012e34a804a818f1c3c38680f48173373400ec7e500b202e443a85dd018e288c102801d1611031e07b86050066381205cc6410fca29841f9813f0172031c08b840b00de2324aa585dd0c0a1ccc7cf891e822f0164087c3a71ab9031e06380b980b21f94102801d2b2e02e2082c059020a041e1d38dcc820b0264079c0e50bba1b4a072cc8f1535026600e80590c82282412f94e51702003c04c82a1164603ec5cb824d0881026600e801518c6003c02c86411412097c12e94e50cd604141588099157e155c282848908d613945d881291b9d02660078059003a1904504825f04ba016c089805880b7037c2e082071ef500766e680590c82282412f94e51702026454f8a9901ca007405282c1058a2a344c9805b13a61f1202dc0e715ea016a00ec0e500b2565c04c8a8f1532086454f801d01e62a540838a8d02d22a2202dc64129ca0acc530805b0781041e5c080590c82282412f80e529ca0b0c32d40f395320164acb8a8f003a1904504825d01ce2e04838878504aa298402d802506f22a22072c0592b2e02645478a990432081454d8a9f0c82282412e94e501ce04145c089ab0c322ec430b835f121a24fc29b8a8d058216f407280852a6225cc37b82330889039654f8a8f1762185c54c8619040a2a6c10c835f121a24fc29b8a8d121e24cc28b883704aa1a7c31c88831072412c9999383152e1f1c40c83c90bfa1ca472e848326cd026671f80590c82282412f94e51702026415c8b228133003c02c809916fe2bc41584099801e086c0f680592b2e039c15887c50e3a0a7cadf80990295016e1028510803b190402c866b020e2f64acb8bcd003a3774545401d801e190402c866b040a2f5c0838bd92b2e2f344218a8b29ca282412f80e7020a2e04072801d002a2c445da805b027e108c1f687770a1a23745ea818517a5007632080590cd62ed432080590cd62f6c5c08a0901ce539412f810717b20394acb8bcd1516084c1f7879111b222f400e80f30ec21f12079cdc706a5007632080590cd62a2c504825d01ce2e0409f8a6104aa0072072c0592b2e2f341028bd7151619041508b2305722ed43b087bb03e603cc0728289040e1f1c0e68bdb0e461252083c64100b219ac2f08a8a82071b7c41b8763020e1f3c39488170205041e3b1881b103225243dc410392621fc207dcdcd2b2e0e8c0018c1c81df081427e94ff19a503ae19a8fa081a313d457284f8819f011c007808907d6018c0b140c180b20022045c05924bd020651787c5034d01860378a4906820cac8cc405380ce0182018c06f14ba122c23c4009810200249468c6914650026040805325121ebc011800921ee00c48c6834d17921a342be8277074a13cc4488181125a4a14ae88e0280a700c40048761085500c62ab8a32801300243cd8a32801328cc7cf803100124634944868301824a343d780532472273cae88943112a356a029d28901824a343d7928b146600c4004918d00a6163c2ca9285250e1cfc0bc8943112a3bac23f908524ea022c7fe8067023e507c08583ea80a7014c51940c1924228ca018c27700462302004ca3300623ff406092850abe158c9438009251903060188ffd0aba40f2018d289231a0a5c060928d0aea158c9439285006249ec617918d25121a0c2c58461210a2de40cf8aca81831574564408b892e4a22040d289092e3ff203ecd6f090a1244979405b81820244020400f9b9a35746e6805b00460e9c4e98377001e1904504818c801f0814288800f25161494102851100fa046a02dc5eb00460e9c4e9837709fa13dcaa1805b031a01f41028bd5153221045f7407d8bba35242078a8e80b7005401183a7001e016c05f82f680b70424088801513a613dcaa185eb00460e9c00780831dee02fc3de8c2b101e17043cb84010f9626fc16e83dd01b21e12007c20502de003c1078dcc801f081465284470046020c007870b0ba2016c13a80d129c9016e3cc807d149d003e2e8844713a62f9c102805b02de03ac00a95290bd6003c18f80810f7601f2040c40101222c62007c20502de00540488de1088e016c0118083010a02043eb8197100e202c067808b105a1e144b48137172604bc0d98cb704662b3c25b800e81d72b7401140af86ee02bc42740e3867e0cf41ad403b80762484273404b80960d72063c5dd144502ee57b85c3160502e62ee8b08800b135400240b3868e0d241ad40af86860ca204cc17f119d024e4338877035613740a340338e1e00cc102801f29a60ee400d8c8d012608d44c940338e1e1cd401994d28127534c387873500d600ce368803280d7081400f801b0e6a0ee41124069a0b644d426d9152807701a4634803a80d31d842734057808e2e7201dc093204a3784988803b00ae2ec4678810d045900ee020806b2622024c81280af0076008484f403b8aae46ec987868300763bac4458893111e23b443389250132116c03440af84ee0544005409988fe4c3a049c497261d01ae9878de1092e) (ReplayFast.packedGroup 6 0x1d41d38015040a0ddc67084fd173e2f2c50d8bb901ae19d202ac053003a00540618205005201541d3963f026a02e46e2405580aa014c06182051301015600e8015122a08d4029802901860e84a67821d278200cc0508b99040a02140dc814f0559005e00e8015122a08d40618205003e00a434a855708be04c443686f9011a026c01980170d9e015406e81df29ea060c2d280770ab20e9c1d0807f0366061a02ac0c300520a9c2ab801d002a1a5448a809b0026072c6e685c10629014e02a80c3040a14a40294055a9121b4400e80150069014ea6e80c2806302ec2ee8850802700c400980292a4e0ab4038805327ae0e4a029c4f70052030c01880132a4e0ab4130801d002a1c3402a40318186019c031801d002a08d448a8033006238744e48cba806300d436780308067030c102801f2ab608dc3a140318e5e014c27b401d8186081400f80310dde1bb4014809529f20af439781e1015632341d6801d09c500c601480c3040a03243978031074e0e840ff803301aa03444fd854881ab03240148031074200cc061872f074e07fc22f854881a3030c01482ad019200c41d0872f00aa13da019c0c30e5e00a434985571bc20ab40b384f68063035406480d100660a7c2058029054e030c397820513ee2db447d885300610356068891f0067030c0148557136e37849eb86cd055a004c30880330759034601480cb874a3732064c0c3057a1a4c06186f90e121cd2063c3a70149030e591803f02dd030600781148157041c01440a7812a1742014c029014e14c405580c0805302ac02c8009018e00a4001c003075d00a6a7b8023018e032405380ab00b2030c1b48361035a00d40f480d5002a08e43478a6d018a00a2064c00b018f02ac02c80c3014e007c1dc80c70dda084462f40c787721be40d6906701f9030e39780088157301c0538fed124d029e0538023040a045405580fb088e13f41bb86dd17ce002c695805914e62d2c2138b448157008c63884471346350c0b140a78efa008c02c8ade814b041408e40a380b23e847f88339066a401ca958fb8814306c418e80c702c9021e337831b059d02164fb954b05ae23ea041c7231a5501b65f9839b084201b2039d29d2726021c9c980a3014a008c0888109010a020c07b807323ee028486893930a7e224c433888b11fa122c9b0805f26fe221c26388f513e254c49c886610b4e15742c3938d27d2572c1d88000814b4e4c245847f26c20fac9b640a1a72602845188067014711fc9b640a1a7260434043c491270d01ce9c9848b0aae4d82036c70308b101267c5894b288100a67b98bba803b4fa44da85ab13ae0efc23294111a79001e09c801d0142070c0db806d054a01cc106800701b201240518a7d00520b84ae180a5010e0eb48368ab70aa627fc3384087838606dc050806d01b2028c0248a7d003a0e9404340a5838606dc050806d01b2028c0248a7d0272001c07080a4814704e400e80a103860a94039820d000e028c52d853101c20eb2052c0870759028603981b703860124050813301110286039820d055a0072043d5c30c6501ce00e800701b206dc0e180490186064c0fd810d024e02ac014401d800e03640db8049003a01cc0fd816b19aa021c001c0030751021e0a983a880e7032c00ec007003a070c0e7842f0765007606180e10a61001e0e780d903a206dc0e1804900e6547409c8007010e02941d983a901a2007406480a102d50296043820d00e603640db81c3014e036c05380a5010e08340e18a5b0145029e04381cf03860744039951d01b206dc05340a5810e001c09c81cf03860744039951d01b206dc1d680a501420502052c13900e60eb4043800701ce028606880a1014a050a073c073010e083406c81b70386036e0558a7c810f073c0e8807301b206dc024810b0186070437b8294800f001c01180db00e604e400383b301a2249a003c139039e070c0e880732a3a03640db8049000e021c053d3f50281021e02481c3036e07440e780730272001c10680d9015629f405080a7010e249a068c23d181a1cc43b887790135001ea8e80d9021625b4041800712e2034460340db838603ba043cfc5180d01ce09c8073010e1974011939b07b1021e043813f185601cc07681cf03a206dc0e180490b7a1e5c07380db2b86232a06dc1fd01b6289408d40e781b204bc0d140db819234241774087838606dc0398023027e012408b801505be1eecb1683a90ace021c3a7898f07b101ce09f81c300920b843d4815d01b62c8c00a82df00e627dc591892107b101ce06c81b7038601cc0738282827f0124ae1813e82870be4004413f8f7e04e60e794ce81db0814452401d803e0ef4076895b003904de014825d115104c6ae0846e81ff146407f40c5818a4ea2072c13101c904d60988c16825f07b409740e381c6152a098c09915d1031e10280c681ff02dc07f412f83fa05c2094c0fb18c504961cc8a26824714c4004412181f60eb208fc57b008101ae1a2834321c5013e538838d16510076297939f0011006e00e8059009e010c02882ad00360264591859105d20c5200dc11f0086013c02c82b10036113c4c0401b808600740aa811f0c82014400c891f003603ca00ec01d0246047c02c804f008601ac5cb8bea80d701ac00e8123023e01640278043172e37e2035c043009e00740918121023e)))) (q (q (ReplayFast.packedGroup 6 0xde0138030800b00c401d804d006e016c002849125fd001601b808f092200145d8405b89762ec2026d30508fe00e497b403b807600c201bc0370061012e1a68040806f378498680391bad00c602d80371f7a00c42ab9018806f08c404f8031203200dc7c4804d032a408411890250f8a1ebc0254037a0421a24031901f006e3bac4458893111e23b4433892500fe00c480c806300be407a03fc45b2039017e02f850280c72ec4018901900c6408c27e84bb064a023c80e40318062016e01290228063110c80c8bb10982133480e8031203d007e00b801f09ed012605f802515a9007e00f8910803b342c00e848f00910096012801f002a016c288801700a62ec4004807f0bb6025202dc01300b602b400f801706661e5c06f83930d26291c22540ad8556009c1574081810a1234024c049099e5102017c0810159006600c802e80c7006403140ad80320bca019c0190065029600c80a4815700644fd40a7803203ca042c0190109028606c81368137006436940998032047204ac0190249024e00c8a92811f0064113408d8032299a016c0190059022e00c8a28811300644fb40818032145203fc0190ed901ee00c8a2480ef0064630406d803228c2030c0191865015e00c93f480a7006406640458032288a010c9fd00332c8c01095a70031003e00780b0807b0c5c239848b2281009e022800f0112019c01385570725009e0078917004e14c201cc00f07d500d6007954a805f249c0914017802e14c200cc03d003100860078038801b00849738013266a00bc03d802125ce004c99a800d019e40a4036805f0be100be03090a1005e089c03b90a0805f00849738013266a00360068bb080432ec401a802f263601b426d8021214100d6017931b00da2ec401a90a109864c9c1ab8a7a805f155c02b933500a601bc067902902f600bc1bb91c3052602041a086971f9230f49f19331112642842bb809280af014c1bb855700ae02047e4933080a7014c03f933500c20834850808b06aa4cc2045c061041a428418895512635014e0458053143901fe0298f9f1ced01ee188931a80a7033c0294077a6360084036c06d019e0f14995406d89264caa031c01f124d018601e925e80af015c3be90a080af007c5d884c710624c9a029ce77078a29ec995801716a900862218bb1006a135c0109330806b4cd400f8017015900860108e768053007c2374027804e00a42ab820500ad00a600f873309d619045954027803e1cda008c2a100210026004848b2181002686090a7092e11fc7c890b107d600f4004402582de007e0128205003e004c16480a7011d0096029870d004e00d427d80f10e56081400980250f8611ec3cc82750e16023a012c0530e1a009c01a84fb004a004c0f7944900a6300c0788027040a37845188b71138e01ec50080b7005100d6367803480a713dc0968027004b004c0898024804f0814009808f002601841b9870d004e36d43d1824500a5009e06f802680c3081400f80270d5e037c7b789910e1a1b4411d8034804f004c013405b80460092029c1ad006900fe030810100820d1c1989196807b026400b80c1001e005c01e803f00b208047b780e90c82227452883d8807f003c0948135040a34ac32080171f760e4c2df8ba90efa141c745805502fa34b201ec017001e391c65e8129040a34ac02c821b002a2ec401e82e50232014c1db86df1ede11f201cc115002f2c8c01f8016800f001c09e4017802e04a4102803900a602e4072403186ae0c52012c0130a81005e00b8019801e2b7a00bc4f700b60ddc07d80631646569c41486971f5a23d400c80f503e61f1c3bb876109ee03a4007889b15ea31c414f82091196005c2e386530062229c27e82050dbe009457f40639646018c414895880c7048402dc557001e2e5202ac15f0039012e1588b56803b0024320805900c601549a6805b0546012c004805900c6016c151902f00aa4d3434a806d00120164031805b054601549a6801325e200744fe406d81f251ec853404b822a012c10a8a44803b117c00e405b801201dc5308055269a004c978934b00b60254695807f013202340f186b500d9023603f8055269a004c631407f812a016c03f813b0012016402a934d00260ac403a807714c24bc49a587b7011a2b1204acf2d00110236513883f01fe2ec202dc00900b201549a680130562018c32087350726019400986410d5e016c0b7407f801201549a680130c8201fc39a882301c901fe03f8055269a004ca24407fa69601549a6801325e2472c89a83e7112223141a0800900b209dc03f841f011a01549a6801326961edc978408d90460e7a03fc00900aa4d3400992f100c601fc411813480ff07bc00980590c82097c12d93d1157e1b445d085f3072501de02a934d00264bc403d801500aa05bc9a64071807231ea031c00900b201549a680130e15015636e800926961cdc0414053840a0264576404f9ae61c8201cc205013223ba019c0c700b100a651e80bd072a013a00ed02f02f644d200bc653107600c2009c01d002a00e400e8015122a08d406180330d26026c102801f011a005c02980291bc20ab400982c68067005c031801d002a245411a8033002601540618ca90a020814aa58ade80c7005c01480c300aa007400a8915046a014c10283a50066004c13a82ad2a9627dc19080d3055a) (ReplayFast.packedGroup 5 0x2db400b844c800b003c0028085006608c40b68b6c801f00140428b6d0462007a002c089072230740028e7f0196021400e4005810a02241c88c1d000a003c5b683a110a61904031400f810a001400a80890306274c02b83ad001e0d8c1e186c9064619a40439543161e16e42d084e2802b021400289d301120e4460e85eb074e0c741e1800f96da0144031400596da025c0128231072201d40208015000a0d34054930b004e01d400284db001e427a017c2310a39009e1c88075000a00dc25a401f805e007c41940198676006200ec01f004a017c018804f1a5a05fc0044019868201ba00ac04d2372012c9884009952200c454c800900aa00e4013801d00b2005443a894529362a74654837b07be006201cc02500a600e454f40558042002410b8a870e060bf41468015153d014e00a80098042146c0298399003e002201cc6df007100a601480a680a300a404640498052020a018c0291a55009e01480e4803b00a40824007800e56fc00e8091003a004c2cc8597004e02ac56f83d912c211241568058804f007405585990629007600e805e8037009c00d838b002e024200dc0331506006c071402780520054013803100b21904024949b274e038c03d83e50256006c36580a08093009c018801d8052007402c402780520054013808b01260414a4d402780720e2c00b8049232a009c0004049802a0d2406290652a5a0144602918880630e2c01c80310fd6000400b80278256057435d80510bfd00660148d2b18121ad42898102802f00a400b803300310076053810510ea026200bc02900aa144400e8557002e0f3a00ec05f00aa012401485111762009400b83cf00b6009ca4d805300390156014851100aa01842ab807080c3015403480610b4901a601480550a222ec4012801700d101560148511199a057c02a4049802a01ac024807700be006c01982db0e0a01f42ab8595015d01f601480150a22014c02ac0291762009400b808100a901de0148019005201dc2ab8025002a014c5d880330a22007c034cd4b00d20d1467740778052017c288803300e3005c1bf4033805200cc0534049809201c402f8029014901c60248015085a01dc03884bd0f120272038c02900e101de014896500e3039403b85df013501ae012850c80c714040138ade80bf00a400c405b8052024c07280b900e1000611880c50c360cbc00040398072401424b929880734a6402d80390291016e938848b2531013604b806b23ed00ee0058c1c806f047c0024031a326461c3f59194800b00140188037248601f48d792f3004a4bd45b88177055611247b792ef09be00ec05a8dce80771b1414883e9163d)) (q (ReplayFast.packedGroup 3 0x319a007c0030002361a001c00d000208c42878003001b08c400082b10066017a001c00d00063072006c36100750016000854104620ac4000c005005a00140008231000e2f7c0328034800b003c0028b6d046200fc019802a8003003c0028b6d04624e8c0008013003600340248073066e4aba007c015001e571c9db93e90529005600a8c69001d005600a8019002e00f200cc00516da0d1c53d801780ce01b200ac025002a00cc0028b6d1736005c1a390fc802f00145b68b9b068e017200ac00516da006402083471a7e009a007c00f008654b400b8b6c801f00145b680b3019e00bc245800c800b00146348005008e) (q (ReplayFast.packedGroup 2 0x4008800a800737340878002800f35746e6400580f20022001c02900bd00067dc8005001a30745b6801300060004118828f0522003c0038a34802700545b6800f002600560068c1c8027001c001800104622d1c347833716d9003e009828f0522003a009c003000208c40098b47052e03aa009c0030462) (ReplayFast.packedGroup 0 0x401085dd008900065b6800300463074003800500b2000457e80590146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32111 : (runProg 6 (evenMask 217) (s32111,get4 s32111 0) p32111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3212,(R Z6802 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z4737 u76 76) u90 90),(R Z7310 u88 88),(R u79 Z753 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5387 u22 22) u86 86) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2348,Z6172,Z2348,Z2348⟩⟩,⟨⟨Z162,Z3462,(R Z6949 u88 88),Z162⟩,⟨Z975,(R (R Z4933 u76 76) u112 112),(R Z7544 u88 88),Z975⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5552 u90 90) u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2544 49),(R Z6358 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z377,Z3703,Z7096,Z377⟩,⟨Z1200,(R (R Z5052 u76 76) u112 112),Z7665,Z1200⟩,⟨Z2032,(R Z5832 u112 112),Z2032,Z2032⟩,⟨(R u63 Z2814 63),Z6512,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4098 u76 76),(R Z7199 u116 116),(R u15 Z620 15)⟩,⟨Z1400,Z5265,(R Z7827 u116 116),Z1400⟩,⟨Z2154,Z6038,Z2154,Z2154⟩,⟨(R Z3015 u90 90),Z6713,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3254 127),(R Z6826 u116 116),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4792 u22 22) u86 86),Z7397,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1617,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1617,Z1617⟩,⟨Z2364,Z6208,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z221 65),Z3519,(R Z6989 u116 116),(R u65 Z221 65)⟩,⟨Z998,(R (R Z4952 u76 76) u90 90),Z7568,Z998⟩,⟨Z1885,(R Z5585 u90 90),Z1885,Z1885⟩,⟨(R u49 Z2597 49),(R Z6394 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3794,Z7117,(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z5127,(R Z7702 u116 116),(R Z1285 u90 90)⟩,⟨(R u36 Z2049 36),(R Z5864 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2871,Z6554,Z2871,Z2871⟩⟩,⟨⟨Z676,Z4242,Z7220,Z676⟩,⟨Z1425,(R (R Z5314 u22 22) u86 86),Z1425,Z1425⟩,⟨(R Z2186 u108 108),Z6070,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6734 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3272 63),Z6862,(R u65 Z62 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4848,(R Z7501 u88 88),(R (R Z912 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5461,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6248,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3575,(R Z7019 u116 116),(R Z273 u22 22)⟩,⟨Z1063,(R Z4980 u76 76),(R Z7602 u116 116),Z1063⟩,⟨Z1930,(R Z5739 u112 112),Z1930,Z1930⟩,⟨(R u49 Z2701 49),Z6434,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z472,Z3848,(R Z7142 u116 116),Z472⟩,⟨Z1302,Z5186,Z7741,Z1302⟩,⟨Z2105,Z5958,Z2105,Z2105⟩,⟨(R u49 Z2921 49),Z6600,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z707,Z4426,Z7241,Z707⟩,⟨Z1471,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1471,Z1471⟩,⟨(R u44 Z2246 44),Z6104,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6754,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z6901,(R u65 Z115 65)⟩,⟨Z951,(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7520 u88 88),Z951⟩,⟨Z1785,(R Z5516 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2527 113),(R Z6294 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3620,(R Z7050 u116 116),(R u15 Z320 15)⟩,⟨Z1155,(R (R Z5027 u76 76) u102 102),Z7632,Z1155⟩,⟨Z2001,(R (R Z5803 u102 102) u112 112),Z2001,Z2001⟩,⟨Z2774,Z6466,Z2774,Z2774⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3884,(R Z7170 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1369,(R Z5213 u102 102),Z7768,Z1369⟩,⟨(R u44 Z2138 44),Z5996,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2965,(R Z6662 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z723,(R Z4610 u102 102),(R Z7269 u116 116),Z723⟩,⟨Z1501,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1501,Z1501⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6136,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3166 127),(R Z6776 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3222,Z6808,(R u1 Z7 1)⟩,⟨Z758,(R (R Z4768 u22 22) u86 86),Z7322,Z758⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5394 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2352,(R Z6180 u88 88),Z2352,Z2352⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3467,(R (R Z6956 u88 88) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z979,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R (R Z7549 u88 88) u116 116),Z979⟩,⟨(R u36 Z1831 36),(R Z5561 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2548 49),(R Z6366 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z386,Z3741,Z7100,Z386⟩,⟨(R Z1205 u22 22),(R (R (R Z5074 u22 22) u86 86) u90 90),Z7672,(R Z1205 u22 22)⟩,⟨(R u36 Z2037 36),Z5840,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2834 127),(R Z6524 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4110 u76 76),(R Z7205 u88 88),(R u15 Z634 15)⟩,⟨Z1404,(R Z5282 u102 102),(R Z7837 u116 116),Z1404⟩,⟨Z2168,(R Z6046 u88 88),Z2168,Z2168⟩,⟨(R u63 Z3023 63),Z6719,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3258 127),(R Z6836 u116 116),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4798 u22 22) u86 86),Z7416,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1644,(R (R Z5416 u22 22) u86 86),Z1644,Z1644⟩,⟨Z2381,Z6220,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z232 65),Z3536,Z6997,(R u65 Z232 65)⟩,⟨(R Z1017 u88 88),(R Z4963 u76 76),Z7578,(R Z1017 u88 88)⟩,⟨Z1911,Z5607,Z1911,Z1911⟩,⟨(R u113 Z2633 113),Z6402,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3816,Z7121,(R u65 Z437 65)⟩,⟨Z1290,Z5146,Z7710,Z1290⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5869 u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2880,Z6562,Z2880,Z2880⟩⟩,⟨⟨Z688,(R (R Z4270 u22 22) u86 86),Z7225,Z688⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5319 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2191 44),Z6080,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3073,Z6739,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R Z6878 u116 116),(R u65 Z66 65)⟩,⟨Z922,Z4857,(R Z7505 u88 88),Z922⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3591,(R Z7031 u116 116),(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),(R (R Z5003 u76 76) u102 102),Z7608,(R Z1071 u86 86)⟩,⟨Z1934,(R Z5747 u112 112),Z1934,Z1934⟩,⟨(R u49 Z2719 49),Z6442,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z481,Z3859,(R Z7149 u116 116),Z481⟩,⟨Z1306,(R (R Z5195 u22 22) u86 86),Z7750,Z1306⟩,⟨Z2110,Z5964,Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R Z6618 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z711,Z4462,Z7249,Z711⟩,⟨Z1481,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1481,Z1481⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6112,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3125 63),Z6760,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,Z6905,(R u65 Z126 65)⟩,⟨Z962,(R Z4914 u76 76),(R Z7524 u88 88),Z962⟩,⟨(R Z1813 u100 100),(R Z5520 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2531 113),Z6306,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3639,Z7056,(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z5033 u76 76),Z7641,(R Z1176 u88 88)⟩,⟨Z2007,(R Z5808 u102 102),Z2007,Z2007⟩,⟨(R Z2778 u22 22),(R Z6482 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3994 u90 90),(R Z7174 u88 88),(R u15 Z531 15)⟩,⟨Z1376,(R Z5222 u90 90),(R Z7794 u116 116),Z1376⟩,⟨Z2142,Z6016,Z2142,Z2142⟩,⟨Z2989,(R Z6690 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z741 15),Z4630,Z7277,(R u15 Z741 15)⟩,⟨Z1507,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1507,Z1507⟩,⟨Z2319,Z6144,Z2319,Z2319⟩,⟨Z3194,Z6784,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3226 u128 128),Z6814,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z4776,(R Z7350 u116 116),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5400 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2356,Z6190,Z2356,Z2356⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3493,Z6970,(R (R Z193 u76 76) u100 100)⟩,⟨Z983,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R Z7556 u88 88),Z983⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5567 u90 90),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2572 113),(R Z6374 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z397,Z3762,Z7108,Z397⟩,⟨Z1247,(R (R (R Z5084 u22 22) u86 86) u112 112),Z7687,Z1247⟩,⟨(R u36 Z2041 36),(R Z5848 u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2846 127),Z6532,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4190 u22 22) u86 86),(R (R Z7212 u88 88) u116 116),(R u79 Z648 79)⟩,⟨Z1408,Z5295,Z7851,Z1408⟩,⟨Z2172,Z6054,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z6724,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3262 127),(R Z6845 u116 116),(R u1 Z38 1)⟩,⟨Z864,(R Z4809 u112 112),(R Z7489 u88 88),Z864⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5420 u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6230,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3553,Z7002,(R u65 Z239 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z4968 u76 76) u90 90),Z7587,(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z1920 u102 102),(R Z5704 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2645 u116 116),Z6410,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3827,Z7128,(R u65 Z447 65)⟩,⟨Z1294,(R Z5163 u102 102),(R Z7727 u116 116),Z1294⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5890,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2906 u116 116) u128 128),Z6572,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z693,(R (R (R Z4300 u22 22) u86 86) u112 112),Z7229,Z693⟩,⟨(R Z1445 u76 76),(R (R Z5325 u22 22) u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2236 u108 108),(R Z6090 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,Z6746,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R Z6882 u116 116),(R u65 Z70 65)⟩,⟨Z936,(R Z4879 u112 112),(R Z7510 u88 88),Z936⟩,⟨(R Z1762 u100 100),Z5497,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2510 49),Z6272,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3602,Z7036,(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,(R Z5009 u76 76),Z7614,Z1129⟩,⟨Z1938,(R (R Z5792 u102 102) u112 112),Z1938,Z1938⟩,⟨(R u113 Z2733 113),Z6447,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z485,Z3868,(R Z7155 u116 116),Z485⟩,⟨Z1311,(R (R Z5202 u22 22) u86 86),Z7755,Z1311⟩,⟨Z2116,Z5978,Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z6638,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z715,Z4506,Z7255,Z715⟩,⟨Z1491,(R (R Z5346 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u44 Z2254 44),Z6120,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3151 127),Z6764,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,Z6915,(R u65 Z130 65)⟩,⟨Z966,(R Z4919 u76 76),(R Z7529 u88 88),Z966⟩,⟨(R u36 Z1819 36),(R (R Z5528 u90 90) u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2535 113),Z6334,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3665,(R Z7084 u88 88),(R u79 Z344 79)⟩,⟨Z1181,(R (R Z5043 u76 76) u112 112),Z7645,Z1181⟩,⟨Z2015,(R (R Z5812 u102 102) u112 112),Z2015,Z2015⟩,⟨(R Z2800 u102 102),Z6492,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4034 u112 112),Z7179,(R u79 Z556 79)⟩,⟨Z1390,(R Z5238 u102 102),(R Z7800 u116 116),Z1390⟩,⟨Z2146,Z6025,Z2146,Z2146⟩,⟨Z2994,Z6698,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z745 79),(R Z4680 u112 112),Z7289,(R u79 Z745 79)⟩,⟨Z1516,(R (R Z5370 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2330,Z6156,Z2330,Z2330⟩,⟨Z3199,(R Z6793 u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3238 63),Z6819,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R (R Z4784 u22 22) u86 86),(R Z7385 u116 116),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5405 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2360,Z6198,Z2360,Z2360⟩⟩,⟨⟨(R u1 Z201 1),Z3500,Z6975,(R u1 Z201 1)⟩,⟨Z987,(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R (R Z7564 u88 88) u116 116),Z987⟩,⟨Z1871,(R Z5574 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2576 113),(R Z6386 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3769,Z7112,(R Z404 u88 88)⟩,⟨Z1260,(R Z5103 u90 90),Z7693,Z1260⟩,⟨Z2045,(R Z5857 u112 112),Z2045,Z2045⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4206,Z7216,(R u79 Z659 79)⟩,⟨Z1412,(R Z5307 u112 112),Z1412,Z1412⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨(R u127 Z3051 127),Z6730,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3267 63),(R Z6853 u116 116),(R u1 Z42 1)⟩,⟨(R Z887 u22 22),(R (R Z4817 u90 90) u102 102),(R Z7494 u88 88),(R Z887 u22 22)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6240 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩⟩,⟨⟨(R Z268 u22 22),Z3561,Z7012,(R Z268 u22 22)⟩,⟨(R Z1045 u22 22),(R (R Z4974 u76 76) u90 90),(R Z7594 u116 116),(R Z1045 u22 22)⟩,⟨Z1926,(R Z5723 u102 102),Z1926,Z1926⟩,⟨(R u36 Z2666 36),Z6418,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z455,Z3832,Z7133,Z455⟩,⟨Z1298,Z5178,Z7732,Z1298⟩,⟨Z2095,Z5951,Z2095,Z2095⟩,⟨Z2912,Z6588,Z2912,Z2912⟩⟩,⟨⟨Z703,(R Z4393 u90 90),Z7236,Z703⟩,⟨Z1464,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1464,Z1464⟩,⟨Z2241,Z6096,Z2241,Z2241⟩,⟨Z3093,(R Z6750 u88 88),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3342,Z6890,(R u1 Z91 1)⟩,⟨Z943,Z4895,(R Z7515 u88 88),Z943⟩,⟨(R u36 Z1773 36),(R Z5509 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2518 49),Z6286,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3616,Z7042,(R u15 Z309 15)⟩,⟨Z1141,(R (R Z5023 u76 76) u102 102),Z7622,Z1141⟩,⟨Z1942,(R Z5797 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2744 113),Z6454,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3880,Z7162,(R Z507 u76 76)⟩,⟨Z1344,(R (R Z5207 u22 22) u86 86),Z7764,Z1344⟩,⟨Z2134,Z5988,Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6648,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z719,(R Z4593 u102 102),Z7263,Z719⟩,⟨Z1496,(R (R Z5350 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u44 Z2258 44),Z6128,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3162 127),Z6769,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z158,Z3420,Z6931,Z158⟩,⟨Z971,(R Z4924 u76 76),(R Z7537 u88 88),Z971⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5538 u90 90) u112 112),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2540 113),(R Z6350 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z365,Z3682,(R Z7089 u88 88),Z365⟩,⟨Z1190,(R (R Z5047 u76 76) u112 112),(R Z7657 u116 116),Z1190⟩,⟨Z2028,(R Z5816 u102 102),Z2028,Z2028⟩,⟨(R (R Z2804 u86 86) u102 102),Z6502,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4066 u76 76) u90 90),Z7186,(R u44 Z569 44)⟩,⟨Z1395,(R Z5259 u102 102),Z7813,Z1395⟩,⟨(R u44 Z2150 44),Z6030,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3005,(R Z6706 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z749 79),Z4721,(R Z7304 u116 116),(R u79 Z749 79)⟩,⟨Z1529,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1529,Z1529⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨Z3208,(R Z6797 u88 88),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3213,(R (R Z6803 u88 88) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R Z4740 u76 76),(R Z7313 u88 88),(R u79 Z754 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2349,Z6174,Z2349,Z2349⟩⟩,⟨⟨Z173,Z3463,(R Z6951 u88 88),Z173⟩,⟨Z976,(R Z4934 u76 76),(R Z7545 u88 88),Z976⟩,⟨(R u36 Z1828 36),(R (R Z5554 u90 90) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2545 49),(R Z6360 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z378,Z3704,Z7097,Z378⟩,⟨Z1201,(R (R Z5053 u76 76) u112 112),Z7666,Z1201⟩,⟨Z2033,(R Z5833 u112 112),Z2033,Z2033⟩,⟨(R u63 Z2815 63),Z6518,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4100 u76 76),(R Z7202 u88 88),(R u15 Z621 15)⟩,⟨Z1401,Z5266,Z7828,Z1401⟩,⟨Z2155,Z6040,Z2155,Z2155⟩,⟨(R Z3016 u90 90),Z6714,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3255 127),Z6827,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4795 u22 22) u86 86) u112 112),(R Z7404 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1629,Z1629⟩,⟨Z2367,Z6210,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z225 65),Z3521,Z6992,(R u65 Z225 65)⟩,⟨Z999,(R Z4955 u76 76),Z7571,Z999⟩,⟨Z1894,(R Z5599 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2598 49),(R Z6396 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3810,Z7118,(R u1 Z424 1)⟩,⟨(R Z1286 u90 90),Z5137,Z7705,(R Z1286 u90 90)⟩,⟨Z2050,(R Z5865 u112 112),Z2050,Z2050⟩,⟨Z2872,Z6556,Z2872,Z2872⟩⟩,⟨⟨Z677,(R (R Z4254 u22 22) u86 86),Z7221,Z677⟩,⟨Z1427,(R (R Z5315 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2187,Z6072,Z2187,Z2187⟩,⟨(R u127 Z3063 127),Z6735,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3273 63),(R Z6866 u116 116),(R u65 Z63 65)⟩,⟨(R Z914 u90 90),Z4853,(R Z7502 u88 88),(R Z914 u90 90)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6250,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z275,Z3579,Z7020,Z275⟩,⟨Z1064,(R (R Z4982 u76 76) u102 102),Z7604,Z1064⟩,⟨Z1931,Z5740,Z1931,Z1931⟩,⟨(R u49 Z2705 49),Z6436,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z475,Z3849,Z7144,Z475⟩,⟨Z1303,(R Z5189 u112 112),Z7744,Z1303⟩,⟨Z2107,Z5959,Z2107,Z2107⟩,⟨(R u49 Z2927 49),Z6604,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z708,Z4438,(R Z7245 u116 116),Z708⟩,⟨Z1478,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1478,Z1478⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6106,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z6755,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3372,Z6902,(R u65 Z116 65)⟩,⟨Z952,(R (R Z4907 u76 76) u90 90),(R Z7521 u88 88),Z952⟩,⟨Z1791,(R (R Z5517 u90 90) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2528 113),(R Z6296 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3632,Z7051,(R u79 Z328 79)⟩,⟨Z1167,(R (R Z5028 u76 76) u102 102),Z7633,Z1167⟩,⟨Z2002,(R Z5805 u102 102),Z2002,Z2002⟩,⟨(R Z2775 u22 22),Z6472,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z517 15),Z3885,(R Z7171 u116 116),(R u15 Z517 15)⟩,⟨Z1370,(R Z5218 u112 112),(R Z7779 u116 116),Z1370⟩,⟨(R u44 Z2139 44),Z6000,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2978,(R Z6664 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z731 15),(R Z4613 u102 102),Z7270,(R u15 Z731 15)⟩,⟨Z1503,(R (R Z5360 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3175,Z6777,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3223,Z6810,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4769,(R Z7329 u116 116),(R u15 Z759 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5397 u22 22) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2353,Z6184,Z2353,Z2353⟩⟩,⟨⟨(R Z190 u100 100),Z3488,(R Z6957 u88 88),(R Z190 u100 100)⟩,⟨Z980,(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z7550 u88 88),Z980⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5562 u90 90) u112 112),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2549 49),(R Z6368 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z390,Z3756,(R Z7104 u116 116),Z390⟩,⟨Z1235,(R (R Z5077 u22 22) u86 86),Z7684,Z1235⟩,⟨Z2038,Z5841,Z2038,Z2038⟩,⟨(R u127 Z2837 127),Z6526,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4116 u76 76),(R Z7207 u88 88),(R u79 Z645 79)⟩,⟨Z1405,(R Z5283 u102 102),Z7839,Z1405⟩,⟨Z2169,(R Z6048 u88 88),Z2169,Z2169⟩,⟨(R u63 Z3025 63),Z6721,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3259 127),Z6838,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4799 u90 90),Z7422,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1653 u88 88),(R (R Z5417 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2384,(R Z6222 u116 116),Z2384,Z2384⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R Z6998 u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4964 u76 76),Z7581,(R (R Z1018 u88 88) u116 116)⟩,⟨Z1913,Z5636,Z1913,Z1913⟩,⟨(R u113 Z2634 113),Z6404,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,(R Z7125 u116 116),(R u65 Z440 65)⟩,⟨Z1291,Z5147,(R Z7715 u116 116),Z1291⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5870 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2883,Z6564,Z2883,Z2883⟩⟩,⟨⟨Z689,(R (R Z4290 u22 22) u86 86),Z7226,Z689⟩,⟨(R Z1442 u90 90),(R (R Z5320 u22 22) u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2229,Z6086,Z2229,Z2229⟩,⟨Z3080,Z6740,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,Z6879,(R u65 Z67 65)⟩,⟨Z927,(R Z4868 u102 102),(R Z7506 u88 88),Z927⟩,⟨(R (R Z1759 u100 100) u102 102),Z5491,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u44 Z2465 44),Z6262,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3593,Z7032,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z5005 u76 76),(R Z7609 u116 116),(R Z1072 u86 86)⟩,⟨Z1935,(R Z5748 u112 112),Z1935,Z1935⟩,⟨(R u113 Z2727 113),Z6444,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z482,Z3861,Z7150,Z482⟩,⟨Z1307,(R (R Z5197 u22 22) u86 86),(R Z7751 u116 116),Z1307⟩,⟨Z2112,Z5966,Z2112,Z2112⟩,⟨Z2935,(R Z6620 u116 116),Z2935,Z2935⟩⟩,⟨⟨Z712,Z4482,Z7250,Z712⟩,⟨Z1482,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1482,Z1482⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6114 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3127 63),(R Z6761 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3392,Z6906,(R u65 Z127 65)⟩,⟨Z963,(R Z4915 u76 76),(R Z7525 u88 88),Z963⟩,⟨(R Z1814 u100 100),(R Z5521 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3641,(R Z7065 u116 116),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z5034 u76 76),Z7642,(R Z1177 u88 88)⟩,⟨Z2009,(R Z5809 u102 102),Z2009,Z2009⟩,⟨(R Z2779 u22 22),(R Z6484 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z550 79),Z3998,Z7176,(R u79 Z550 79)⟩,⟨Z1377,(R Z5224 u90 90),(R Z7795 u116 116),Z1377⟩,⟨Z2143,(R Z6018 u116 116),Z2143,Z2143⟩,⟨Z2990,(R Z6692 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z742 79),(R Z4634 u112 112),(R Z7280 u116 116),(R u79 Z742 79)⟩,⟨Z1510,(R (R Z5365 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2326,Z6146,Z2326,Z2326⟩,⟨Z3195,(R Z6790 u116 116),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3227 u128 128),(R Z6815 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R Z4780 u112 112),(R Z7359 u116 116),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5401 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2357,Z6192,Z2357,Z2357⟩⟩,⟨⟨Z194,Z3495,Z6971,Z194⟩,⟨Z984,(R (R (R Z4945 u22 22) u76 76) u86 86),(R (R Z7561 u88 88) u116 116),Z984⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5568 u90 90) u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2573 113),(R Z6376 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3763,Z7109,(R Z400 u88 88)⟩,⟨Z1248,(R (R Z5087 u22 22) u86 86),Z7688,Z1248⟩,⟨(R u36 Z2042 36),(R Z5849 u112 112),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2847 127),Z6534,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4194,(R Z7213 u88 88),(R u79 Z656 79)⟩,⟨Z1409,(R Z5299 u112 112),(R Z7852 u116 116),Z1409⟩,⟨Z2179,Z6056,Z2179,Z2179⟩,⟨(R u127 Z3045 127),Z6727,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u127 Z3263 127) u128 128),Z6847,(R u1 Z39 1)⟩,⟨Z879,Z4810,(R Z7490 u88 88),Z879⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5424 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2397 u112 112),Z6232,(R Z2397 u112 112),(R Z2397 u112 112)⟩⟩,⟨⟨Z247,Z3555,Z7005,Z247⟩,⟨Z1023,(R (R (R Z4970 u76 76) u90 90) u102 102),Z7588,Z1023⟩,⟨(R Z1922 u102 102),Z5706,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u36 Z2663 36),Z6412,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,Z7129,(R u65 Z449 65)⟩,⟨Z1295,Z5173,Z7728,Z1295⟩,⟨Z2083,Z5906,Z2083,Z2083⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6574,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z694,(R (R Z4302 u22 22) u86 86),Z7231,Z694⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5326 u22 22) u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2237 u108 108),(R Z6091 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z6747,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,Z6883,(R u65 Z71 65)⟩,⟨Z939,Z4881,(R Z7511 u88 88),Z939⟩,⟨(R Z1763 u102 102),Z5500,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2511 49),Z6278,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z300,Z3613,(R Z7039 u88 88),Z300⟩,⟨Z1130,(R Z5010 u76 76),(R Z7615 u116 116),Z1130⟩,⟨Z1939,(R Z5793 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z492,Z3873,Z7156,Z492⟩,⟨Z1314,(R (R (R Z5204 u22 22) u86 86) u112 112),(R Z7756 u116 116),Z1314⟩,⟨Z2130,Z5980,Z2130,Z2130⟩,⟨(R u113 Z2947 113),Z6640,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z716,(R Z4538 u112 112),Z7256,Z716⟩,⟨Z1493,(R (R Z5347 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u44 Z2255 44),Z6122,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3152 127),(R Z6765 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z139,Z3412,Z6916,Z139⟩,⟨Z967,(R (R (R Z4921 u22 22) u76 76) u86 86),(R Z7530 u88 88),Z967⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5531 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2536 113),(R Z6338 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3666,(R Z7085 u88 88),(R u79 Z346 79)⟩,⟨Z1187,(R Z5044 u76 76),(R Z7649 u116 116),Z1187⟩,⟨Z2019,(R (R Z5813 u102 102) u112 112),Z2019,Z2019⟩,⟨(R Z2801 u86 86),Z6494,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z557 79),Z4038,Z7180,(R u79 Z557 79)⟩,⟨Z1392,Z5239,Z7801,Z1392⟩,⟨(R u44 Z2147 44),Z6026,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2997,Z6700,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z746 79),(R Z4710 u112 112),(R Z7290 u116 116),(R u79 Z746 79)⟩,⟨Z1519,(R (R Z5371 u22 22) u86 86),Z1519,Z1519⟩,⟨Z2338,(R Z6158 u116 116),Z2338,Z2338⟩,⟨Z3200,(R Z6794 u88 88),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3241 63),Z6820,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z7392 u116 116),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2361,Z6200,Z2361,Z2361⟩⟩,⟨⟨(R u1 Z206 1),Z3505,(R Z6979 u116 116),(R u1 Z206 1)⟩,⟨Z988,(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R Z7565 u88 88) u116 116),Z988⟩,⟨Z1873,(R (R Z5577 u90 90) u112 112),Z1873,Z1873⟩,⟨(R u113 Z2577 113),(R Z6388 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3771,Z7114,(R Z405 u88 88)⟩,⟨Z1274,(R Z5104 u90 90),(R Z7694 u116 116),Z1274⟩,⟨Z2046,(R Z5858 u112 112),Z2046,Z2046⟩,⟨Z2859,Z6544,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z660 79),Z4210,Z7217,(R u79 Z660 79)⟩,⟨Z1413,(R Z5308 u112 112),Z1413,Z1413⟩,⟨(R Z2183 u108 108),Z6064,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3056 127),Z6731,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3268 63),Z6854,(R u1 Z43 1)⟩,⟨Z888,(R (R Z4822 u90 90) u112 112),(R Z7497 u88 88),Z888⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5456,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z6242,Z2401,Z2401⟩⟩,⟨⟨(R Z270 u22 22),Z3563,(R Z7013 u116 116),(R Z270 u22 22)⟩,⟨(R Z1046 u22 22),(R (R (R Z4975 u76 76) u90 90) u112 112),Z7596,(R Z1046 u22 22)⟩,⟨Z1927,(R Z5728 u112 112),Z1927,Z1927⟩,⟨(R u36 Z2667 36),Z6420,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z459,Z3837,(R Z7134 u116 116),Z459⟩,⟨Z1299,(R Z5179 u112 112),Z7734,Z1299⟩,⟨Z2096,Z5954,Z2096,Z2096⟩,⟨(R u49 Z2914 49),(R Z6590 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z704,(R Z4394 u90 90),Z7237,Z704⟩,⟨Z1465,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1465,Z1465⟩,⟨(R u44 Z2243 44),Z6098,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3101,Z6751,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3343,Z6894,(R u1 Z92 1)⟩,⟨Z948,(R Z4898 u112 112),(R Z7516 u88 88),Z948⟩,⟨(R u36 Z1774 36),(R Z5510 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3617,Z7043,(R u15 Z314 15)⟩,⟨Z1142,(R (R Z5024 u76 76) u102 102),(R Z7627 u116 116),Z1142⟩,⟨Z1943,(R (R Z5798 u102 102) u112 112),Z1943,Z1943⟩,⟨(R u113 Z2745 113),Z6456,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3881,(R Z7167 u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1355,(R Z5208 u90 90),Z7765,Z1355⟩,⟨Z2135,Z5990,Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6650,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z720,(R Z4597 u102 102),Z7264,Z720⟩,⟨Z1497,(R (R Z5351 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6130,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3163 127),Z6771,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3451,(R Z6943 u116 116),(R u36 Z159 36)⟩,⟨Z972,(R Z4926 u76 76),(R Z7539 u88 88),Z972⟩,⟨(R u36 Z1824 36),(R Z5539 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2541,(R Z6352 u88 88),Z2541,Z2541⟩⟩,⟨⟨Z366,Z3686,(R Z7091 u88 88),Z366⟩,⟨Z1191,(R Z5049 u76 76),Z7658,Z1191⟩,⟨Z2029,(R Z5824 u112 112),Z2029,Z2029⟩,⟨(R (R Z2805 u86 86) u102 102),Z6504,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z579,(R Z4070 u76 76),Z7189,Z579⟩,⟨Z1397,Z5260,(R Z7815 u116 116),Z1397⟩,⟨(R u44 Z2151 44),Z6032,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3008,(R Z6708 u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z750 79),(R Z4733 u76 76),(R Z7307 u88 88),(R u79 Z750 79)⟩,⟨Z1530,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1530,Z1530⟩,⟨Z2344,Z6166,Z2344,Z2344⟩,⟨Z3209,(R Z6798 u88 88),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3220,(R Z6804 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4748 u76 76),(R (R Z7317 u88 88) u116 116),(R u79 Z755 79)⟩,⟨(R Z1549 u90 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2350,Z6176,Z2350,Z2350⟩⟩,⟨⟨Z179,Z3464,(R Z6952 u88 88),Z179⟩,⟨Z977,(R Z4935 u76 76),(R Z7546 u88 88),Z977⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R (R Z5555 u90 90) u102 102) u112 112),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2546 49),(R Z6362 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z380,Z3706,Z7098,Z380⟩,⟨Z1202,(R Z5054 u76 76),(R Z7670 u116 116),Z1202⟩,⟨(R u36 Z2035 36),Z5835,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2824 63),Z6520,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4106 u76 76) u112 112),(R Z7203 u88 88),(R u15 Z622 15)⟩,⟨Z1402,(R Z5277 u102 102),(R Z7830 u116 116),Z1402⟩,⟨Z2156,Z6042,Z2156,Z2156⟩,⟨(R Z3017 u90 90),Z6715,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3256 127),Z6828,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4796 u22 22) u86 86),(R (R Z7408 u88 88) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1630,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1630,Z1630⟩,⟨Z2368,Z6212,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z226 65),Z3524,Z6993,(R u65 Z226 65)⟩,⟨Z1004,(R Z4960 u76 76),Z7574,Z1004⟩,⟨Z1896,Z5605,Z1896,Z1896⟩,⟨(R u49 Z2610 49),(R Z6398 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3813,Z7119,(R u1 Z426 1)⟩,⟨Z1287,Z5141,Z7708,Z1287⟩,⟨Z2066,Z5867,Z2066,Z2066⟩,⟨Z2875,(R Z6558 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z682,(R (R (R Z4258 u22 22) u86 86) u90 90),Z7223,Z682⟩,⟨Z1429,(R (R Z5316 u22 22) u86 86),Z1429,Z1429⟩,⟨(R Z2188 u108 108),Z6076,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,Z6736,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3274 63),Z6867,(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4855 u112 112),(R Z7503 u88 88),(R (R Z915 u86 86) u90 90)⟩,⟨(R u36 Z1723 36),Z5463,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6254,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z284,Z3585,Z7021,Z284⟩,⟨Z1065,(R Z4988 u76 76),Z7605,Z1065⟩,⟨Z1932,Z5741,Z1932,Z1932⟩,⟨(R u49 Z2706 49),(R Z6438 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z478,Z3854,Z7145,Z478⟩,⟨Z1304,(R (R Z5193 u22 22) u86 86),(R Z7745 u116 116),Z1304⟩,⟨Z2108,Z5960,Z2108,Z2108⟩,⟨(R u49 Z2929 49),Z6608,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z709,(R Z4454 u112 112),Z7247,Z709⟩,⟨Z1479,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1479,Z1479⟩,⟨(R u44 Z2248 44),Z6108,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6756,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R Z6903 u88 88),(R u65 Z117 65)⟩,⟨Z960,(R Z4910 u76 76),(R Z7522 u88 88),Z960⟩,⟨Z1808,(R Z5518 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6298,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3635,Z7052,(R u79 Z331 79)⟩,⟨Z1168,(R Z5030 u76 76),Z7636,Z1168⟩,⟨Z2004,(R Z5806 u102 102),Z2004,Z2004⟩,⟨(R Z2776 u22 22),Z6478,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z518 15),Z3886,Z7172,(R u15 Z518 15)⟩,⟨Z1371,Z5219,Z7780,Z1371⟩,⟨(R u44 Z2140 44),Z6008,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z6668,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z732 15),(R Z4617 u102 102),(R Z7275 u116 116),(R u15 Z732 15)⟩,⟨Z1504,(R (R Z5361 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2300,Z6140,Z2300,Z2300⟩,⟨Z3177,Z6778,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3224 u128 128),Z6811,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z4770 u90 90),Z7331,(R u15 Z761 15)⟩,⟨Z1553,(R (R Z5398 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2354,Z6186,Z2354,Z2354⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3489,(R Z6958 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z981,(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7551 u88 88),Z981⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5563 u90 90),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2550 49),(R Z6370 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z392,Z3759,Z7106,Z392⟩,⟨Z1236,(R (R Z5081 u22 22) u86 86),(R Z7685 u116 116),Z1236⟩,⟨Z2039,(R Z5843 u112 112),Z2039,Z2039⟩,⟨(R u127 Z2840 127),Z6528,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4153 u102 102),(R Z7208 u88 88),(R u79 Z646 79)⟩,⟨Z1406,(R Z5288 u112 112),Z7842,Z1406⟩,⟨Z2170,Z6050,Z2170,Z2170⟩,⟨(R u63 Z3035 63),Z6722,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3260 127),Z6839,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4802,(R Z7450 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5418 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2393,(R Z6224 u116 116),Z2393,Z2393⟩⟩,⟨⟨(R u65 Z237 65),Z3546,Z6999,(R u65 Z237 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4966 u76 76) u90 90),(R Z7585 u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z1918 u102 102),Z5650,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2635 113),Z6406,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,Z7126,(R u65 Z441 65)⟩,⟨Z1292,(R Z5158 u102 102),Z7716,Z1292⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5871 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2884,Z6566,Z2884,Z2884⟩⟩,⟨⟨Z690,(R (R Z4292 u22 22) u86 86),Z7227,Z690⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5323 u22 22) u86 86) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2230,Z6088,Z2230,Z2230⟩,⟨(R u44 Z3083 44),Z6744,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,Z6880,(R u65 Z68 65)⟩,⟨Z934,(R (R Z4872 u102 102) u112 112),(R Z7508 u88 88),Z934⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5495 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2478,Z6264,Z2478,Z2478⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3595,(R Z7034 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R Z5006 u76 76),Z7611,(R Z1074 u86 86)⟩,⟨Z1936,Z5750,Z1936,Z1936⟩,⟨(R u113 Z2731 113),Z6445,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z483,Z3862,Z7151,Z483⟩,⟨Z1308,(R (R (R Z5199 u22 22) u86 86) u102 102),Z7752,Z1308⟩,⟨Z2113,Z5968,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z6624,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z713,(R Z4498 u112 112),Z7253,Z713⟩,⟨Z1483,(R (R Z5341 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u44 Z2252 44),(R Z6116 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3128 63),Z6762,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,Z6908,(R u65 Z128 65)⟩,⟨Z964,(R Z4916 u76 76),(R Z7527 u88 88),Z964⟩,⟨(R Z1815 u100 100),(R (R Z5523 u90 90) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2533 113),Z6312,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3642,(R Z7082 u88 88),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R Z5035 u76 76),Z7643,(R Z1179 u88 88)⟩,⟨Z2010,(R Z5810 u102 102),Z2010,Z2010⟩,⟨Z2781,Z6488,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z551 79),Z4002,Z7177,(R u79 Z551 79)⟩,⟨Z1381,(R Z5232 u90 90),Z7796,Z1381⟩,⟨Z2144,(R Z6020 u116 116),Z2144,Z2144⟩,⟨Z2991,Z6694,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z743 79),Z4638,(R Z7287 u116 116),(R u79 Z743 79)⟩,⟨Z1512,(R (R Z5366 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨Z3196,Z6791,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3229 u128 128),Z6817,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4781,(R Z7374 u116 116),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5402 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2358,Z6194,Z2358,Z2358⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z6972,(R u1 Z195 1)⟩,⟨Z985,(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z7562 u88 88),Z985⟩,⟨(R u36 Z1837 36),(R Z5572 u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2574 113),(R Z6378 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3764,Z7110,(R Z402 u88 88)⟩,⟨Z1256,(R Z5088 u90 90),Z7689,Z1256⟩,⟨(R u36 Z2043 36),(R Z5853 u112 112),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4198 u90 90),(R Z7214 u88 88),(R u79 Z657 79)⟩,⟨Z1410,Z5301,Z1410,Z1410⟩,⟨Z2180,Z6058,Z2180,Z2180⟩,⟨(R u127 Z3049 127),(R Z6728 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3265 63),Z6848,(R u1 Z40 1)⟩,⟨(R Z885 u22 22),Z4811,(R Z7491 u88 88),(R Z885 u22 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5430 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6234,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨Z256,Z3557,(R Z7006 u116 116),Z256⟩,⟨Z1037,(R (R Z4972 u76 76) u90 90),Z7589,Z1037⟩,⟨Z1923,(R Z5717 u102 102),Z1923,Z1923⟩,⟨(R u36 Z2664 36),Z6414,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,Z7130,(R u65 Z450 65)⟩,⟨Z1296,(R Z5174 u112 112),(R Z7730 u116 116),Z1296⟩,⟨Z2084,Z5915,Z2084,Z2084⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z6576,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z695,(R (R Z4303 u22 22) u86 86),Z7234,Z695⟩,⟨Z1447,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1447,Z1447⟩,⟨(R Z2238 u108 108),(R Z6092 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3089,Z6748,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z87,Z3327,(R Z6887 u88 88),Z87⟩,⟨Z940,Z4886,(R Z7512 u88 88),Z940⟩,⟨(R u36 Z1770 36),(R Z5503 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2514 49),Z6280,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3614,Z7040,(R u15 Z305 15)⟩,⟨Z1135,(R (R Z5021 u76 76) u102 102),Z7617,Z1135⟩,⟨Z1940,(R Z5794 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2739 113),Z6450,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z503,Z3874,Z7157,Z503⟩,⟨Z1341,(R (R Z5205 u22 22) u86 86),Z7758,Z1341⟩,⟨Z2131,Z5982,Z2131,Z2131⟩,⟨(R u113 Z2952 113),(R Z6642 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z717,Z4542,Z7257,Z717⟩,⟨Z1494,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1494,Z1494⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6124,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3153 127),Z6766,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z141,Z3417,(R Z6918 u88 88),Z141⟩,⟨Z969,(R Z4922 u76 76),(R Z7532 u88 88),Z969⟩,⟨(R u36 Z1821 36),(R (R Z5533 u90 90) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z349,Z3668,(R Z7087 u88 88),Z349⟩,⟨Z1188,(R Z5045 u76 76),Z7650,Z1188⟩,⟨Z2025,(R Z5814 u102 102),Z2025,Z2025⟩,⟨(R (R Z2802 u86 86) u102 102),Z6496,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7181,(R Z562 u76 76)⟩,⟨Z1393,Z5244,(R Z7805 u116 116),Z1393⟩,⟨(R u44 Z2148 44),Z6027,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3002,(R Z6702 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z747 79),(R Z4714 u112 112),(R Z7291 u116 116),(R u79 Z747 79)⟩,⟨(R Z1522 u22 22),(R (R Z5372 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2340,(R Z6160 u116 116),Z2340,Z2340⟩,⟨Z3201,(R Z6795 u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3247 63),Z6821,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R (R Z4788 u22 22) u86 86),(R Z7395 u116 116),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5409 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2362,Z6202,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z211 1),Z3506,Z6980,(R u1 Z211 1)⟩,⟨Z989,(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z7566 u88 88),Z989⟩,⟨Z1874,(R Z5578 u90 90),Z1874,Z1874⟩,⟨(R Z2593 u116 116),(R (R Z6390 u88 88) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z406,Z3773,(R Z7115 u116 116),Z406⟩,⟨(R Z1282 u90 90),(R Z5110 u90 90),Z7695,(R Z1282 u90 90)⟩,⟨(R u36 Z2047 36),(R Z5859 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2860,Z6546,Z2860,Z2860⟩⟩,⟨⟨Z669,Z4226,Z7218,Z669⟩,⟨Z1414,Z5310,Z1414,Z1414⟩,⟨(R Z2184 u108 108),Z6066,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3057 127),Z6732,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3269 63),Z6855,(R u1 Z44 1)⟩,⟨(R Z889 u22 22),(R Z4823 u90 90),(R (R Z7498 u88 88) u116 116),(R Z889 u22 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5458,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6244,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3566,Z7014,(R Z271 u22 22)⟩,⟨(R Z1048 u22 22),(R (R Z4976 u76 76) u90 90),Z7599,(R Z1048 u22 22)⟩,⟨Z1928,Z5729,Z1928,Z1928⟩,⟨Z2669,Z6422,Z2669,Z2669⟩⟩,⟨⟨Z460,Z3842,Z7135,Z460⟩,⟨Z1300,(R Z5183 u112 112),(R Z7738 u116 116),Z1300⟩,⟨Z2102,Z5956,Z2102,Z2102⟩,⟨(R u49 Z2917 49),(R Z6592 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z705,(R (R Z4406 u90 90) u112 112),Z7238,Z705⟩,⟨Z1467,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1467,Z1467⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6100,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6752,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3345,(R Z6898 u116 116),(R u1 Z104 1)⟩,⟨Z949,(R Z4899 u112 112),(R Z7518 u88 88),Z949⟩,⟨Z1783,(R Z5514 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2525 113),Z6290,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3618,Z7044,(R u15 Z315 15)⟩,⟨Z1153,(R (R (R Z5025 u76 76) u102 102) u112 112),Z7629,Z1153⟩,⟨Z1944,(R Z5801 u102 102),Z1944,Z1944⟩,⟨Z2753,Z6460,Z2753,Z2753⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3882,Z7168,(R (R Z509 u76 76) u90 90)⟩,⟨Z1356,Z5209,(R Z7766 u116 116),Z1356⟩,⟨Z2136,Z5992,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6652,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z721,(R (R Z4605 u102 102) u112 112),Z7265,Z721⟩,⟨Z1499,(R (R Z5352 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6132,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3164 127),Z6773,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3452,(R Z6946 u88 88),(R u36 Z160 36)⟩,⟨Z973,(R (R Z4928 u76 76) u102 102),(R Z7542 u88 88),Z973⟩,⟨(R u36 Z1825 36),(R Z5540 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2542 49),(R Z6354 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z369,Z3697,(R (R Z7092 u88 88) u116 116),Z369⟩,⟨Z1192,(R Z5050 u76 76),Z7659,Z1192⟩,⟨Z2030,Z5825,Z2030,Z2030⟩,⟨Z2806,Z6506,Z2806,Z2806⟩⟩,⟨⟨(R u44 Z580 44),(R Z4074 u76 76),Z7190,(R u44 Z580 44)⟩,⟨Z1398,Z5262,(R Z7816 u116 116),Z1398⟩,⟨(R u44 Z2152 44),Z6034,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3013 u90 90),Z6710,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7308 u88 88),(R u79 Z751 79)⟩,⟨Z1536,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1536,Z1536⟩,⟨Z2345,Z6168,Z2345,Z2345⟩,⟨Z3210,(R Z6799 u88 88),Z3210,Z3210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3221,(R Z6805 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R Z4752 u22 22) u86 86),(R Z7319 u88 88),(R u79 Z757 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5393 u22 22) u86 86) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2351,(R Z6178 u88 88),Z2351,Z2351⟩⟩,⟨⟨(R Z188 u76 76),Z3465,(R Z6955 u88 88),(R Z188 u76 76)⟩,⟨Z978,(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z7548 u88 88),Z978⟩,⟨(R u36 Z1830 36),(R (R Z5556 u90 90) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2547 49),(R Z6364 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z383,Z3735,Z7099,Z383⟩,⟨(R Z1204 u22 22),(R (R Z5057 u22 22) u86 86),Z7671,(R Z1204 u22 22)⟩,⟨(R u36 Z2036 36),(R Z5839 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2826 63),(R Z6522 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4108 u76 76) u112 112),(R Z7204 u88 88),(R u15 Z630 15)⟩,⟨Z1403,(R (R Z5281 u102 102) u112 112),Z7832,Z1403⟩,⟨Z2167,Z6044,Z2167,Z2167⟩,⟨(R u63 Z3019 63),(R Z6717 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3257 127),Z6829,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4797 u22 22) u86 86),Z7413,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1631,(R (R Z5415 u22 22) u86 86),Z1631,Z1631⟩,⟨Z2380,Z6218,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z227 65),Z3525,Z6994,(R u65 Z227 65)⟩,⟨Z1010,(R (R Z4962 u76 76) u112 112),Z7577,Z1010⟩,⟨Z1897,Z5606,Z1897,Z1897⟩,⟨(R u113 Z2632 113),(R Z6400 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3814,Z7120,(R u65 Z434 65)⟩,⟨Z1289,Z5143,(R Z7709 u116 116),Z1289⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5868,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2878,(R Z6560 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z683,(R (R Z4266 u22 22) u86 86),(R Z7224 u116 116),Z683⟩,⟨Z1438,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1438,Z1438⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,Z6868,(R u65 Z65 65)⟩,⟨Z917,Z4856,(R Z7504 u88 88),Z917⟩,⟨Z1737,(R Z5478 u102 102),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6256,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3589,(R Z7024 u116 116),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R Z4989 u76 76),Z7606,(R Z1070 u86 86)⟩,⟨Z1933,Z5744,Z1933,Z1933⟩,⟨(R u49 Z2707 49),(R Z6440 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z480,Z3858,Z7148,Z480⟩,⟨Z1305,(R (R (R Z5194 u22 22) u86 86) u90 90),Z7746,Z1305⟩,⟨Z2109,Z5962,Z2109,Z2109⟩,⟨(R u49 Z2930 49),Z6616,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z710,Z4458,Z7248,Z710⟩,⟨Z1480,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1480,Z1480⟩,⟨(R u44 Z2249 44),Z6110,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3124,Z6757,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,Z6904,(R u65 Z118 65)⟩,⟨Z961,(R (R Z4912 u76 76) u102 102),(R Z7523 u88 88),Z961⟩,⟨(R Z1812 u100 100),(R Z5519 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2530 113),Z6304,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3637,(R Z7054 u88 88),(R u79 Z334 79)⟩,⟨Z1174,(R (R Z5032 u76 76) u112 112),(R Z7640 u116 116),Z1174⟩,⟨Z2006,(R (R Z5807 u102 102) u112 112),Z2006,Z2006⟩,⟨(R Z2777 u22 22),Z6480,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z3986 u22 22) u86 86),Z7173,(R u15 Z530 15)⟩,⟨Z1375,Z5220,Z7792,Z1375⟩,⟨Z2141,Z6014,Z2141,Z2141⟩,⟨Z2988,Z6672,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z737 15),(R Z4620 u102 102),Z7276,(R u15 Z737 15)⟩,⟨Z1506,(R (R Z5362 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2312,Z6142,Z2312,Z2312⟩,⟨Z3188,(R Z6779 u88 88),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3225 u128 128),Z6812,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4773,(R Z7340 u116 116),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5399 u22 22) u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,Z6188,Z2355,Z2355⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3491,(R Z6968 u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨Z982,(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z7553 u88 88),Z982⟩,⟨(R u36 Z1834 36),(R Z5566 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2551 49),(R Z6372 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z394,Z3761,Z7107,Z394⟩,⟨Z1242,(R (R Z5083 u22 22) u86 86),(R Z7686 u116 116),Z1242⟩,⟨Z2040,Z5846,Z2040,Z2040⟩,⟨(R u127 Z2841 127),Z6530,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4158,(R Z7211 u88 88),(R u79 Z647 79)⟩,⟨Z1407,Z5289,(R Z7850 u116 116),Z1407⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R u63 Z3036 63),Z6723,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3261 127),Z6841,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4807,Z7488,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5419 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6228,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3547,Z7000,(R u65 Z238 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4967 u76 76) u90 90),Z7586,(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1919 u102 102),Z5662,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2636 113),Z6408,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,Z7127,(R u65 Z446 65)⟩,⟨Z1293,(R (R Z5161 u102 102) u112 112),Z7717,Z1293⟩,⟨(R (R Z2081 u100 100) u112 112),Z5872,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2888,Z6568,Z2888,Z2888⟩⟩,⟨⟨Z691,(R (R (R Z4298 u22 22) u86 86) u112 112),Z7228,Z691⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5324 u22 22) u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2235,(R Z6089 u116 116),Z2235,Z2235⟩,⟨(R u44 Z3085 44),(R Z6745 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R Z6881 u116 116),(R u65 Z69 65)⟩,⟨Z935,(R Z4873 u102 102),(R (R Z7509 u88 88) u116 116),Z935⟩,⟨(R (R Z1761 u100 100) u102 102),Z5496,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),Z6270,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3596,(R Z7035 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,(R (R Z5008 u76 76) u112 112),Z7612,Z1075⟩,⟨Z1937,(R Z5789 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2732 113),Z6446,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z484,Z3866,Z7154,Z484⟩,⟨Z1310,(R (R Z5201 u22 22) u86 86),Z7753,Z1310⟩,⟨Z2115,(R Z5974 u88 88),Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z6628,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z714,Z4502,(R Z7254 u116 116),Z714⟩,⟨Z1490,(R (R Z5345 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6118,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3140 63),Z6763,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3397,(R Z6914 u116 116),(R u65 Z129 65)⟩,⟨Z965,(R (R Z4917 u76 76) u112 112),(R (R Z7528 u88 88) u116 116),Z965⟩,⟨Z1817,(R Z5525 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z6316,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3661,(R Z7083 u88 88),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5040 u76 76),Z7644,(R Z1180 u88 88)⟩,⟨Z2013,(R (R Z5811 u102 102) u112 112),Z2013,Z2013⟩,⟨Z2790,Z6490,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z555 79),Z4018,Z7178,(R u79 Z555 79)⟩,⟨Z1389,Z5236,Z7799,Z1389⟩,⟨Z2145,Z6024,Z2145,Z2145⟩,⟨Z2992,Z6696,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z744 79),Z4646,Z7288,(R u79 Z744 79)⟩,⟨Z1513,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1513,Z1513⟩,⟨Z2329,Z6154,Z2329,Z2329⟩,⟨Z3197,Z6792,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3237 63),Z6818,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4782,(R Z7380 u116 116),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2359,Z6196,Z2359,Z2359⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z6974,(R u1 Z200 1)⟩,⟨Z986,(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z7563 u88 88),Z986⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5573 u90 90) u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2575 113),(R Z6380 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3765,Z7111,(R Z403 u88 88)⟩,⟨Z1259,(R Z5102 u90 90),Z7690,Z1259⟩,⟨Z2044,Z5855,Z2044,Z2044⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4202,Z7215,(R u79 Z658 79)⟩,⟨Z1411,Z5304,Z1411,Z1411⟩,⟨Z2181,Z6060,Z2181,Z2181⟩,⟨(R u127 Z3050 127),Z6729,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3266 63),Z6849,(R u1 Z41 1)⟩,⟨(R Z886 u22 22),(R Z4815 u90 90),(R Z7493 u88 88),(R Z886 u22 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5453,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2399 u102 102),(R Z6238 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z262,Z3560,Z7009,Z262⟩,⟨Z1038,(R (R Z4973 u76 76) u90 90),Z7590,Z1038⟩,⟨Z1925,(R Z5722 u102 102),Z1925,Z1925⟩,⟨Z2665,Z6416,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z452 65),Z3831,Z7131,(R u65 Z452 65)⟩,⟨Z1297,Z5177,(R Z7731 u116 116),Z1297⟩,⟨Z2089,Z5918,Z2089,Z2089⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z6580,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z702,Z4327,(R Z7235 u116 116),Z702⟩,⟨Z1452,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1452,Z1452⟩,⟨(R Z2240 u108 108),Z6094,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3091 44),Z6749,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z6889,Z88⟩,⟨Z941,Z4891,(R Z7514 u88 88),Z941⟩,⟨(R u36 Z1771 36),(R Z5504 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2515 49),(R Z6282 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3615,Z7041,(R u15 Z308 15)⟩,⟨Z1136,(R (R Z5022 u76 76) u102 102),(R Z7620 u116 116),Z1136⟩,⟨Z1941,(R Z5796 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2743 113),Z6452,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3875,Z7159,(R (R Z506 u76 76) u90 90)⟩,⟨Z1343,(R (R Z5206 u22 22) u86 86),(R Z7763 u116 116),Z1343⟩,⟨Z2133,Z5986,Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R Z6644 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z718,(R Z4589 u102 102),(R Z7262 u116 116),Z718⟩,⟨Z1495,(R (R Z5349 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6126,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3154 127),Z6768,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3418,(R Z6929 u116 116),(R u36 Z150 36)⟩,⟨Z970,(R (R Z4923 u76 76) u90 90),(R (R Z7536 u88 88) u116 116),Z970⟩,⟨(R u36 Z1822 36),(R Z5535 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2538 113),Z6348,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z353,Z3670,(R Z7088 u88 88),Z353⟩,⟨Z1189,(R Z5046 u76 76),Z7653,Z1189⟩,⟨Z2027,(R Z5815 u102 102),Z2027,Z2027⟩,⟨(R (R Z2803 u86 86) u102 102),Z6500,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z567,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7185 u116 116),Z567⟩,⟨Z1394,Z5245,(R Z7812 u116 116),Z1394⟩,⟨(R u44 Z2149 44),Z6028,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3003,(R Z6704 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z748 79),(R Z4716 u112 112),Z7292,(R u79 Z748 79)⟩,⟨(R Z1525 u22 22),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2341,Z6162,Z2341,Z2341⟩,⟨Z3203,(R Z6796 u88 88),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3253 127),Z6822,(R u65 Z26 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z7396 u116 116),(R u79 Z792 79)⟩,⟨Z1606,(R (R Z5411 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2363,Z6204,Z2363,Z2363⟩⟩,⟨⟨(R u1 Z213 1),Z3517,Z6981,(R u1 Z213 1)⟩,⟨Z990,(R (R (R Z4951 u22 22) u76 76) u86 86),Z7567,Z990⟩,⟨Z1879,(R (R Z5581 u90 90) u112 112),Z1879,Z1879⟩,⟨Z2594,(R (R Z6392 u88 88) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z414 1),Z3774,Z7116,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R Z5114 u90 90),Z7696,(R Z1283 u90 90)⟩,⟨(R u36 Z2048 36),Z5860,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2863,Z6548,Z2863,Z2863⟩⟩,⟨⟨Z671,(R Z4238 u112 112),Z7219,Z671⟩,⟨Z1420,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1420,Z1420⟩,⟨(R Z2185 u108 108),Z6068,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3061 127),Z6733,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3270 63),(R Z6860 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4836,(R Z7500 u88 88),(R (R Z911 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5460 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3572,Z7018,(R Z272 u22 22)⟩,⟨Z1049,(R (R Z4977 u76 76) u90 90),Z7601,Z1049⟩,⟨Z1929,Z5735,Z1929,Z1929⟩,⟨Z2700,Z6426,Z2700,Z2700⟩⟩,⟨⟨Z471,Z3847,Z7136,Z471⟩,⟨Z1301,Z5185,Z7740,Z1301⟩,⟨Z2104,Z5957,Z2104,Z2104⟩,⟨(R u49 Z2920 49),Z6596,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z706,(R Z4410 u90 90),Z7239,Z706⟩,⟨Z1470,(R (R (R Z5333 u22 22) u86 86) u90 90),Z1470,Z1470⟩,⟨(R u44 Z2245 44),Z6102,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6753,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z113,Z3352,Z6900,Z113⟩,⟨Z950,Z4901,(R (R Z7519 u88 88) u116 116),Z950⟩,⟨Z1784,(R Z5515 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2526 113),Z6292,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3619,Z7046,(R u15 Z317 15)⟩,⟨Z1154,(R (R Z5026 u76 76) u102 102),(R Z7631 u116 116),Z1154⟩,⟨Z1977,(R Z5802 u102 102),Z1977,Z1977⟩,⟨Z2767,Z6464,Z2767,Z2767⟩⟩,⟨⟨(R Z510 u90 90),Z3883,Z7169,(R Z510 u90 90)⟩,⟨Z1364,Z5211,(R Z7767 u116 116),Z1364⟩,⟨(R u44 Z2137 44),Z5994,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2961,Z6660,Z2961,Z2961⟩⟩,⟨⟨Z722,(R (R Z4606 u102 102) u112 112),Z7268,Z722⟩,⟨Z1500,(R (R Z5356 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u44 Z2261 44),Z6134,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3165 127),Z6775,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3456,(R Z6947 u88 88),(R u36 Z161 36)⟩,⟨Z974,(R Z4929 u76 76),(R (R Z7543 u88 88) u116 116),Z974⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5541 u90 90),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2543 49),(R Z6356 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z375,Z3701,(R Z7094 u88 88),Z375⟩,⟨Z1199,(R (R Z5051 u76 76) u112 112),(R Z7664 u116 116),Z1199⟩,⟨(R u36 Z2031 36),Z5826,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2811 63),Z6510,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4078 u76 76),Z7193,(R u44 Z581 44)⟩,⟨Z1399,(R Z5264 u112 112),Z7817,Z1399⟩,⟨Z2153,Z6036,Z2153,Z2153⟩,⟨(R Z3014 u90 90),Z6712,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4736 u76 76),(R Z7309 u88 88),(R u79 Z752 79)⟩,⟨Z1542,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z1542,Z1542⟩,⟨Z2347,Z6170,Z2347,Z2347⟩,⟨Z3211,(R Z6800 u88 88),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32111 ok32111)
