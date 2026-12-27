import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s9883 : Store4 := (node (node (node (node (node (lf 1106053) (lf 15638257863) (lf 129753513033766) (lf 1106053)) (node (lf 88520417976457) (lf 204517485224036) (lf 88520417976457) (lf 88520417976457)) (node (lf 57727112241161) (lf 3195211) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231119008) (lf 15570821224) (lf 1153027620231119008) (lf 1153027620231119008))) (node (node (lf 10000375941) (lf 16846266603) (lf 129755526299716) (lf 10000375941)) (node (lf 1286293) (lf 14020102025499227553884) (lf 1286293) (lf 1286293)) (node (lf 128655344099466) (lf 3391869) (lf 128655344099466) (lf 128655344099466)) (node (lf 1712209) (lf 8707610875103090622472) (lf 1712209) (lf 1712209))) (node (node (lf 92918464454791) (lf 7449731119) (lf 92918464454791) (lf 92918464454791)) (node (lf 1279072873654419468) (lf 1056881) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1466517) (lf 131952670539816) (lf 1466517) (lf 1466517)) (node (lf 14765670548) (lf 93467883945996) (lf 14765670548) (lf 14765670548))) (node (node (lf 702640716170477700) (lf 132507192107241) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10805813393) (lf 3506491) (lf 10805813393) (lf 10805813393)) (node (lf 12550758555) (lf 1785946) (lf 12550758555) (lf 12550758555)) (node (lf 1925349) (lf 1062940778772611108) (lf 1925349) (lf 1925349)))) (node (node (node (lf 1204359) (lf 15503777959) (lf 108863060230186) (lf 1204359)) (node (lf 720655664502898824) (lf 1900728) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 57728185999369) (lf 3490145) (lf 57728185999369) (lf 57728185999369)) (node (lf 1468229558850871302) (lf 107764958265412) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 4764803079) (lf 16846250155) (lf 115462680232016) (lf 4764803079)) (node (lf 1237127) (lf 17249050845) (lf 1237127) (lf 1237127)) (node (lf 7315169293) (lf 1179664) (lf 7315169293) (lf 7315169293)) (node (lf 1513271052884099088) (lf 101164197019656) (lf 1513271052884099088) (lf 1513271052884099088))) (node (node (lf 92368641532036) (lf 16175194287) (lf 92368641532036) (lf 92368641532036)) (node (lf 10537312397) (lf 2105585) (lf 10537312397) (lf 10537312397)) (node (lf 855785096552431766) (lf 100067235512366) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1720518) (lf 114358605185036) (lf 1720518) (lf 1720518))) (node (node (lf 5301985295) (lf 132507057856721) (lf 5301985295) (lf 5301985295)) (node (lf 30239724216359) (lf 3473729) (lf 30239724216359) (lf 30239724216359)) (node (lf 2072763) (lf 105012487553032) (lf 2072763) (lf 2072763)) (node (lf 7047258181) (lf 13153894436) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 4630585349) (lf 16175145191) (lf 129753781469226) (lf 4630585349)) (node (lf 936836693155217544) (lf 16980599027) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 128105521160329) (lf 3457393) (lf 128105521160329) (lf 128105521160329)) (node (lf 128656686538890) (lf 8707493781512778776584) (lf 128656686538890) (lf 128656686538890))) (node (node (lf 11208302727) (lf 1135039063399416036) (lf 13959594064) (lf 11208302727)) (node (lf 466953) (lf 1007727) (lf 466953) (lf 466953)) (node (lf 1071961176664260774) (lf 100066832859176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131955422773392) (lf 129751499767816) (lf 131955422773392) (lf 131955422773392))) (node (node (lf 11476770955) (lf 8855513644349823500462) (lf 11476770955) (lf 11476770955)) (node (lf 1319055) (lf 3219847) (lf 1319055) (lf 1319055)) (node (lf 4362543145) (lf 1490998) (lf 4362543145) (lf 4362543145)) (node (lf 6241869853) (lf 9932406804) (lf 6241869853) (lf 6241869853))) (node (node (lf 13892722831) (lf 1153054011731804368) (lf 13892722831) (lf 13892722831)) (node (lf 1035923583082487942) (lf 3178821) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 516155) (lf 1564708) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 15570108452) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 4630814725) (lf 16175145129) (lf 114361557975096) (lf 4630814725)) (node (lf 14161191059) (lf 16846315707) (lf 14161191059) (lf 14161191059)) (node (lf 1400875) (lf 3309941) (lf 1400875) (lf 1400875)) (node (lf 936862535504150670) (lf 765686706262540296) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 13356032135) (lf 138554371817700) (lf 8707746009480191049784) (lf 13356032135)) (node (lf 10537361555) (lf 2056431) (lf 10537361555) (lf 10537361555)) (node (lf 12550856883) (lf 105564391079976) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 81373255860236) (lf 1728659) (lf 1728659))) (node (node (lf 1155085) (lf 13577312605488510992464) (lf 1155085) (lf 1155085)) (node (lf 1237135) (lf 3260709) (lf 1237135) (lf 1237135)) (node (lf 1581241) (lf 1572928) (lf 1581241) (lf 1581241)) (node (lf 761937) (lf 129752305074196) (lf 761937) (lf 761937))) (node (node (lf 1187857) (lf 7852679219) (lf 1187857) (lf 1187857)) (node (lf 31338833174565) (lf 3342661) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564855) (lf 12819251250) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 93469628776486) (lf 15906676933) (lf 15906676933))))) (node (node (node (node (lf 1138821) (lf 15638257831) (lf 8707691956389057855526) (lf 1138821)) (node (lf 114908697043081) (lf 17248886969) (lf 114908697043081) (lf 114908697043081)) (node (lf 31338833158153) (lf 3211601) (lf 31338833158153) (lf 31338833158153)) (node (lf 178127595151364) (lf 15839256684) (lf 178127595151364) (lf 178127595151364))) (node (node (lf 13221601413) (lf 15906726059) (lf 13154287684) (lf 13221601413)) (node (lf 12282159251) (lf 16980599021) (lf 12282159251) (lf 12282159251)) (node (lf 2885984269) (lf 3416479) (lf 2885984269) (lf 2885984269)) (node (lf 7583965263) (lf 93467615510536) (lf 7583965263) (lf 7583965263))) (node (node (lf 92918464454789) (lf 16175194347) (lf 92918464454789) (lf 92918464454789)) (node (lf 86322065875085) (lf 8657969217) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515669) (lf 138549740404776) (lf 1515669) (lf 1515669)) (node (lf 14094467220) (lf 97865930522636) (lf 14094467220) (lf 14094467220))) (node (node (lf 85771571798154) (lf 132507192107217) (lf 85771571798154) (lf 85771571798154)) (node (lf 12953329821) (lf 3350935) (lf 12953329821) (lf 12953329821)) (node (lf 16845856939) (lf 1966192) (lf 16845856939) (lf 16845856939)) (node (lf 1925351) (lf 11408850980) (lf 1925351) (lf 1925351)))) (node (node (node (lf 1204363) (lf 1908841) (lf 111062083518506) (lf 1204363)) (node (lf 936828446616682632) (lf 17181769912) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716168335497) (lf 3514795) (lf 101716168335497) (lf 101716168335497)) (node (lf 126457663250566) (lf 630578717038575624) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 4765048839) (lf 9224444023324234301610) (lf 120960238452816) (lf 4765048839)) (node (lf 1499287) (lf 16980484317) (lf 1499287) (lf 1499287)) (node (lf 11142328850567594852366) (lf 92369446043676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178595473) (lf 107761266884616) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 5033517067) (lf 16040943823) (lf 5033517067) (lf 5033517067)) (node (lf 14832345229) (lf 2105537) (lf 14832345229) (lf 14832345229)) (node (lf 1515577) (lf 1425454) (lf 1515577) (lf 1515577)) (node (lf 1720470) (lf 127552744914956) (lf 1720470) (lf 1720470))) (node (node (lf 9731956875) (lf 1153054011731837160) (lf 9731956875) (lf 9731956875)) (node (lf 100617059360903) (lf 3506497) (lf 100617059360903) (lf 100617059360903)) (node (lf 2072733) (lf 860288693024784392) (lf 2072733) (lf 2072733)) (node (lf 7047258149) (lf 13288128548) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 4630618117) (lf 15638257833) (lf 114361155321906) (lf 4630618117)) (node (lf 10134659219) (lf 16980599019) (lf 10134659219) (lf 10134659219)) (node (lf 101166412513416) (lf 3482023) (lf 101166412513416) (lf 101166412513416)) (node (lf 128657491845258) (lf 81372987424776) (lf 128657491845258) (lf 128657491845258))) (node (node (lf 13355786375) (lf 1135039063399416036) (lf 129757942218856) (lf 13355786375)) (node (lf 3959660571) (lf 2105595) (lf 3959660571) (lf 3959660571)) (node (lf 1071961176664260750) (lf 8855256902879259574312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16107839632) (lf 9127755784) (lf 16107839632) (lf 16107839632))) (node (node (lf 13624254603) (lf 1974385) (lf 13624254603) (lf 13624254603)) (node (lf 1564833) (lf 3211529) (lf 1564833) (lf 1564833)) (node (lf 1515703) (lf 131953610063926) (lf 1515703) (lf 1515703)) (node (lf 8389369885) (lf 91269397528596) (lf 8389369885) (lf 8389369885))) (node (node (lf 11745222795) (lf 1153054011597586640) (lf 11745222795) (lf 11745222795)) (node (lf 1035927981128999046) (lf 3195205) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 516143) (lf 105015708942372) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 15838576676) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 9463472261) (lf 1080992019110461608) (lf 127555697705016) (lf 9463472261)) (node (lf 14161207443) (lf 16846250171) (lf 14161207443) (lf 14161207443)) (node (lf 102266259726474) (lf 3342709) (lf 102266259726474) (lf 102266259726474)) (node (lf 1071971074416656526) (lf 9127100424) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 2751537157) (lf 138554573168868) (lf 1062950674914705464) (lf 2751537157)) (node (lf 10537361547) (lf 1958079) (lf 10537361547) (lf 10537361547)) (node (lf 1089973376620322962) (lf 8855301938875533361192) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832787653) (lf 747674506507878412) (lf 14832787653) (lf 14832787653))) (node (node (lf 86321394720907) (lf 13577380161132323242064) (lf 86321394720907) (lf 86321394720907)) (node (lf 1564823) (lf 3326245) (lf 1564823) (lf 1564823)) (node (lf 1515689) (lf 131954281152576) (lf 1515689) (lf 1515689)) (node (lf 193522637176912) (lf 7674674278363839266836) (lf 193522637176912) (lf 193522637176912))) (node (node (lf 79724190736521) (lf 16309182643) (lf 79724190736521) (lf 79724190736521)) (node (lf 22542605918217) (lf 3162439) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564847) (lf 12819300408) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 101166210285606) (lf 7047274535) (lf 7047274535))))) (node (node (node (node (lf 1204357) (lf 16040911047) (lf 101166478721066) (lf 1204357)) (node (lf 114909770817677) (lf 2097384) (lf 114909770817677) (lf 114909770817677)) (node (lf 57728185999397) (lf 3244369) (lf 57728185999397) (lf 57728185999397)) (node (lf 178127595151364) (lf 1564788) (lf 178127595151364) (lf 178127595151364))) (node (node (lf 13221666949) (lf 16040943819) (lf 129755660517446) (lf 13221666949)) (node (lf 1237139) (lf 16980599005) (lf 1237139) (lf 1237139)) (node (lf 7315218469) (lf 3383707) (lf 7315218469) (lf 7315218469)) (node (lf 5436465169) (lf 8707628889501600137224) (lf 5436465169) (lf 5436465169))) (node (node (lf 92368171745412) (lf 16175194343) (lf 92368171745412) (lf 92368171745412)) (node (lf 10537361549) (lf 1056833) (lf 10537361549) (lf 10537361549)) (node (lf 12349489300) (lf 8855419032465845207080) (lf 12349489300) (lf 12349489300)) (node (lf 14765555860) (lf 101164465455116) (lf 14765555860) (lf 14765555860))) (node (node (lf 85771370446980) (lf 132507192074449) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953329809) (lf 3375425) (lf 12953329809) (lf 12953329809)) (node (lf 9224227823600260169882) (lf 2064508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 11945787428) (lf 1990887) (lf 1990887)))) (node (node (node (lf 80273610948740) (lf 62129454243881) (lf 114360618450986) (lf 80273610948740)) (node (lf 936836693155233932) (lf 8389615707) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 128105521160359) (lf 3211625) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246156383641610) (lf 6272523563778688778248) (lf 1486246156383641610) (lf 1486246156383641610))) (node (node (lf 9597689991) (lf 1941613) (lf 127557308317776) (lf 9597689991)) (node (lf 172041) (lf 1153060609606910172) (lf 172041) (lf 172041)) (node (lf 131403384971431) (lf 1277980) (lf 131403384971431) (lf 131403384971431)) (node (lf 16107839694) (lf 114358336749576) (lf 16107839694) (lf 16107839694))) (node (node (lf 9597722763) (lf 16040943791) (lf 9597722763) (lf 9597722763)) (node (lf 1319067) (lf 17248952513) (lf 1319067) (lf 1319067)) (node (lf 4362543159) (lf 131953073193006) (lf 4362543159) (lf 4362543159)) (node (lf 1622166) (lf 129751768203276) (lf 1622166) (lf 1622166))) (node (node (lf 9731956871) (lf 1085498367919587536) (lf 9731956871) (lf 9731956871)) (node (lf 819750800968704134) (lf 3522881) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 138551351525532) (lf 12818939916) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315693637) (lf 13556596772) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 2483200005) (lf 16175145189) (lf 129754318340146) (lf 2483200005)) (node (lf 10403094675) (lf 16980599003) (lf 10403094675) (lf 10403094675)) (node (lf 127555698237606) (lf 3539313) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523139655) (lf 7674512142180183867400) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 11208351879) (lf 131957302051044) (lf 15838642284) (lf 11208351879)) (node (lf 6107144219) (lf 2105583) (lf 6107144219) (lf 6107144219)) (node (lf 1071961176664227982) (lf 102265856147496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794259) (lf 7674674271766769500168) (lf 1794259) (lf 1794259))) (node (node (lf 11476787339) (lf 62129722695761) (lf 11476787339) (lf 11476787339)) (node (lf 1269911) (lf 3490077) (lf 1269911) (lf 1269911)) (node (lf 12953526455) (lf 1523770) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 101165002326036) (lf 16980353243) (lf 16980353243))) (node (node (lf 13892706443) (lf 1990771) (lf 13892706443) (lf 13892706443)) (node (lf 1035927981531652230) (lf 3260741) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1581247) (lf 12819152934) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 950308) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 10000343173) (lf 7181262891) (lf 129754720993336) (lf 10000343173)) (node (lf 14161240211) (lf 16846119099) (lf 14161240211) (lf 14161240211)) (node (lf 128655344124075) (lf 3252619) (lf 128655344124075) (lf 128655344124075)) (node (lf 1071971074416623758) (lf 1062924286098178056) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 2751602697) (lf 7584211023) (lf 2751602697) (lf 2751602697)) (node (lf 1279072873654468628) (lf 140754267521214) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1515699) (lf 1376296) (lf 1515699) (lf 1515699)) (node (lf 14832787605) (lf 9395535884) (lf 14832787605) (lf 14832787605))) (node (node (lf 86321394720901) (lf 13577380161132323209296) (lf 86321394720901) (lf 86321394720901)) (node (lf 1564815) (lf 3359023) (lf 1564815) (lf 1564815)) (node (lf 11585104751532957909018) (lf 113262583201856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942181) (lf 765703198936973348) (lf 942181) (lf 942181))) (node (node (lf 114908697059469) (lf 204517485224050) (lf 114908697059469) (lf 114908697059469)) (node (lf 57727112241189) (lf 3211591) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441222253865320504) (lf 13154902084) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663))))) (node (node (node (node (lf 1138823) (lf 16040911015) (lf 107763548586026) (lf 1138823)) (node (lf 114909770817673) (lf 2097336) (lf 114909770817673) (lf 114909770817673)) (node (lf 57727112224777) (lf 3318163) (lf 57727112224777) (lf 57727112224777)) (node (lf 15302434948) (lf 105015709433912) (lf 15302434948) (lf 15302434948))) (node (node (lf 2617319431) (lf 16040943787) (lf 129755928952906) (lf 2617319431)) (node (lf 12282159239) (lf 17249050861) (lf 12282159239) (lf 12282159239)) (node (lf 7315218445) (lf 92368640737296) (lf 7315218445) (lf 7315218445)) (node (lf 7583965201) (lf 97865662087176) (lf 7583965201) (lf 7583965201))) (node (node (lf 92368641532038) (lf 16175194319) (lf 92368641532038) (lf 92368641532038)) (node (lf 121506572230797) (lf 2105597) (lf 121506572230797) (lf 121506572230797)) (node (lf 855785096552530070) (lf 9298239969427482083368) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14161600663) (lf 107761535320076) (lf 14161600663) (lf 14161600663))) (node (node (lf 85771571798148) (lf 141303419347177) (lf 85771571798148) (lf 85771571798148)) (node (lf 1315106069458231300) (lf 3408193) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1532061) (lf 131955220676686) (lf 1532061) (lf 1532061)) (node (lf 133056612319460) (lf 12348489764) (lf 133056612319460) (lf 133056612319460)))) (node (node (node (lf 2483101701) (lf 1621353597059760168) (lf 127554758180906) (lf 2483101701)) (node (lf 936836693155233928) (lf 8389615675) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 128104447402121) (lf 3285391) (lf 128104447402121) (lf 128104447402121)) (node (lf 129206509461643) (lf 76974940848136) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 10134560903) (lf 8389533805) (lf 129756331606096) (lf 10134560903)) (node (lf 466965) (lf 1056879) (lf 466965) (lf 466965)) (node (lf 855780147877691534) (lf 95668786282536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027440272) (lf 127552476479496) (lf 14027440272) (lf 14027440272))) (node (node (lf 10403029131) (lf 16040714415) (lf 10403029131) (lf 10403029131)) (node (lf 1319063) (lf 3187075) (lf 1319063) (lf 1319063)) (node (lf 3825655849) (lf 105565330604086) (lf 3825655849) (lf 3825655849)) (node (lf 1126020867820241050) (lf 9396191244) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 11745239183) (lf 1153054011731837136) (lf 11745239183) (lf 11745239183)) (node (lf 1035927981531660455) (lf 3547567) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 532543) (lf 12819005460) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 13959299108) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 4630683653) (lf 15638241449) (lf 107764488110136) (lf 4630683653)) (node (lf 12013707411) (lf 16980598971) (lf 12013707411) (lf 12013707411)) (node (lf 127555698237576) (lf 3277173) (lf 127555698237576) (lf 127555698237576)) (node (lf 114912858300615) (lf 8707529810309797806088) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 11208417415) (lf 138554573168874) (lf 8707691962986127622194) (lf 11208417415)) (node (lf 6107389979) (lf 2105535) (lf 6107389979) (lf 6107389979)) (node (lf 1466419) (lf 8855274917277769089064) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 8707691939896383438856) (lf 1990867) (lf 1990867))) (node (node (lf 11476885643) (lf 13577380161132323242088) (lf 11476885643) (lf 11476885643)) (node (lf 1269903) (lf 3195173) (lf 1269903) (lf 1269903)) (node (lf 12953526441) (lf 8855419042361449857082) (lf 12953526441) (lf 12953526441)) (node (lf 138553297944732) (lf 114359142055956) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 13892968591) (lf 7852679251) (lf 13892968591) (lf 13892968591)) (node (lf 1384489) (lf 3293509) (lf 1384489) (lf 1384489)) (node (lf 1564859) (lf 12819185706) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 1062950674377408548) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 13221568645) (lf 16040960235) (lf 114362363281476) (lf 13221568645)) (node (lf 1220629) (lf 68727329366109) (lf 1220629) (lf 1220629)) (node (lf 128654538793098) (lf 3219847) (lf 128654538793098) (lf 128654538793098)) (node (lf 1071970524325265550) (lf 91268592222216) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 9740061023700435124228) (lf 7584210991) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1279072873654468620) (lf 1056893) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12416606357) (lf 113260972589096) (lf 12416606357) (lf 12416606357)) (node (lf 14161584277) (lf 91268860657676) (lf 14161584277) (lf 14161584277))) (node (node (lf 702640716170477700) (lf 13577380161132188991568) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855771900466610318) (lf 3359035) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12550824107) (lf 1687630) (lf 12550824107) (lf 12550824107)) (node (lf 1892581) (lf 11140382756) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059465) (lf 204517015437412) (lf 114908697059465) (lf 114908697059465)) (node (lf 31338833174537) (lf 3227975) (lf 31338833174537) (lf 31338833174537)) (node (lf 175930450911294) (lf 13960208464) (lf 175930450911294) (lf 175930450911294)) (node (lf 16040927463) (lf 127554489745446) (lf 16040927463) (lf 16040927463))))))
set_option maxRecDepth 524288 in
private def p9883 : Prog := (q (q (ReplayFast.packedGroup 6 0xffa082c32102120ebc082839a8723041c07e839e85270a4c1d2826501b20e440e64293874a07fc204821b03c205a422e816b05c2125c1d281ff0812086c0b582b505c207dc078833d050e04f40a1829307360eac1d983a707260054237449788ea03cc0a98488881b10bc092840c8723091c192816b05c10e3620483a503fe07d410d415182a20d621c5c38d024a0e2a1bdc39106f60e72244c2b5050d102615a848885bb0fbc09483c8817f0fac092840880d30b7403440b3816602fa0bec2c302f911e60d1835e84b70b0c12d42578586095a0ebc2b103ad0d760ea82ac86b70ae415a82ac833301c40cc40cf819e11e2112c1df0449036606780d884a30d6c0d1835c844b07841284191844a064224ac0710359031e02780c681af089c08f405780ae037a061c0c300c9033606680d6892708940c0448b819e122a248c2270239123e124847c891b07fc10d40d981b2023a245c0d9011906de0db81ca8913056c143415d844e0e2205ec15d016602f2243c21f046902a60db81cb039202a40c5427b84f6079a063c0c700c9121600d8044829304e422140ab81560522241c1ad011500de01b80f286670cec0a683328903059c032447b88f600b223fc01b08f500e61178364804f00e40784011804e004223ec24f03590186000806088f7013c06280648197032c0e2447981b20222228c0e508a111de15a828486df00cc1b7447580de04ba239c12d04a111c6070808e88df09e40f7446d81c2022218ec31d08650bde1ab82f685db01c4176446b849a046a192c20503150426084832480db038403680de88cf054c0ad80ee858b0b1405f416f858a05ba22ec05102410e9616382848093032402442fb85f603d21c4c051023d00ae0ca802a870f088c09041fd80620112015c02b03fa0622095c1f904e501a6034812a85170b24145437b82460e921b7c20103150c8e0af812085a7088c11c4275844608d211dc10708cd05d60f081df032e062c0038190827f006419140bb86da0dc405d81c502ee05d422e40bb8706116411d409786e2025c0f981f10711025e04b836f015e04f41bd409786fa04fc06d8019012e0c6c16d80e701f20dea04bc01901b6025c07c80ba812f04fc04b827504fe0e1a11dc12506ed063611d818c83070324032403f83ea09a411a40118022060c169803e8277077c0f18234812f05dc0bc8097027511a600c80bb8176039a232c21d03190dd60f1819081b70dd423280db0399083e0f5820f0899119e007844c88cb05e40bd8463841200e407a446183ee009222fc1f900490186003806088bb0aac065816c88b707dc1fa445982ee05ec22a445782ee05ec17c445580a2046a21ac2b7050d106e13f830505b10fd600f8186879f09e413f435782f205ec076c03101d90bb60d582ec851f0b1c143406b80d601b4006415d81660a3c0ae415781ca055a198c0e5063d0c9608183f0864707cc0c1431f82b20c7a190c3a90836041c1f3415782ae0c7e1658450863b0f2c09483f0862f0f1409483e6813b0fd41e784348137027404d80de862b06d40e442ef8006001c022428d851e0a341ab42e18002001c03242d782460dc2168c223023d0ac60da81ca80ef093c03b42af8452048205ec2af017901de03b8134855f0b54170404980420122150c1b505f9090603b82ee82ff0ac415040d781ae023a05fc17f017e0b5417540bb855e060a05cc0b901760032095c2410255083e10782d105ad0be6111811c849b04bc09a824d02410abe16d82f884bf080c078425984be0abc12c431380de0bea185c2c502fd076e16281db02fd0b8e17183148613092417d42ef849e0bea080c10107e1038e0718450805b00b401780de85db091c0ce41ef83de0cc216fc3e903de0fd20f4c2df02b905be0b7830882e700440f4412b82e604aa171c2ef05d90b5618582d485b70b8c16d431186260c42187c32306410b7e19282de860b0c3c18b4303863a0c120b8c31f060505760b8815c888b0b140be405f82f6017a098c17b026105260bc814882cb05dc0b2414782f2051a221c179088908de0118236826703b4079820702650d3e124826a866309fc0c182f30631053e0a78151029a0cc20a7c34f029e0ce21e9c17b00de017a122c2450486079a17bc2f7060f00c407942f7840e0af209ac17b026907a60f4818283db0f5405683a8830b07b40c242f3860e0bda15fc20908850a4615f817e81a30a4416382bc81230a0c15e408b8122034404542d385a60bca0bec16f02f90b7619282dc852702b41e880fb07a50a46149829103cd114e037808e80cf0fbc1fe80fb0759018e031800300cd0606029819082ab05d41658155030111460ba8180861305f40edc1db05d60c2c184444f82ee0a6c12182bc804b00940c3444d83d6039a169c31f05a5112e124826e8893032c03244478556029a222c0ab028d0c360018186802f07bc00b818485fb02ac0e542738046061a136c24704dd017e12481348093014402f404780920004023409584da0ad41394093812a024c06f42fb82f604ca167c2cf05f508ee11d830085a30b44186423b85a20bf211bc1f7030d04be0bd812e814f08ec0f082368147029c051800c888700e4079417f82de05fa220c041008600321e0c3c10252104221fc3bd07e6049c1f143cf82520f3a0d3c1a7065110f601a803701bd) (q (ReplayFast.packedGroup 6 0x7400880530322017a008c011000e0c5c00e825300f2017c0ae83eb07da0f8c02e82ae80230074008805300be091c0c84011803a08dc025822306de001c18b80c3004e00ac03c801080bf001c186404b8056017c036804b000e0b240c0801c80970bb4164801d000e097c2088425080209bc0258493084d01b60038317042a030c00e805106b9017e0158007085d00ae003802b059209b410a82c904de090c05481d48057049401582c9003a001c137831702ba0602015c2ed05920074003825300f2097c137831702ba02fc1fc82af0056124c205401188420ec420081f301f6004202ec195035205c41d5402b8056065417f404b843a012c0ca818d0055016e074835080ab054419e4021824e0b3408180ff04ba0e7200ec0070186022c1d98215062e0bbc1ae4007800e00740a9828a803b001c0bc826502aa00741d9806d00b6017406280a306f500760038155059209941c8821502f2030c114829b08ba047402f812101d6000c02280550259001e00380830592030c00e834f04d6081c0b2401d800e021418f8265046e00740698021019601b610a82c9025900861648143050d0076108800700fa030c22c8051003a001c13283890452115405d8021023500761e9835b006e01b4170400787660b2406181b9003a001c06b834f01de0596080833c800f01cc003816481af09940af80c30122015c0a78198803b0b240dc80c3060e0f4c00e826b05de035a00ec3d3010e01fc06182650039057e1b6838302520dc200ec165003a046c177846a823705dc0af80910289007600e8143086a0114177802d02c2046a149c11d0602046a0edc365065a074c0ed835881a70ddc1c1812506e1015606780d308da01bc02a4221800e04720d5c4570549062e15182210471030e0ad80c283030364066808f064e0a4c15781ab04de062c12180bf03020d7c0ca840b084e04941f642a586ee0b5c1b64127880a107409383c485330f0c094841480f7020403d4167815e02c41c9405581c2015207ac0f5022502e614c816c80ab059c02a406d81c2031402e806d017104b6108833f01a205b2049c47f019901ee03d8093088103d610180f4817701442408454813704b4089400d801a02ec04d41e782ee0af422781e682cb08a40b1811c81bb05940b640d381a603740444205854a08121bdc08500fa037a01ac03501e50dd61638390853304f40b241e78532079a154c0b1015e0e5a102c2a90579062e102818a827304e40a242a785460a9c15e408f81a603740474353829a0d4a05cc0f30172028c06f42ff85fe06a216ec2dd085d023606980dd011902fe05f842486bb0b4408f80d703c60c3410d433f82ee0a6c15e425f862e097a193c06d05c106ae0d5826c83470d04193819d03450bee0ad8288807300e41b1413982be04e417d425f8062043c12f43218406086a107c015041d0a1611b828481870864144404f8042013c0614205840a0af214ac40f01fa0fe212ec3bb024e0f72125c23f04b9079614a835c80eb092c03a40a983ca02a2157c40d07dd08f611e825a817b074c05780bc85370a6414d82ae846307d41184313873e0c82166c38b06f50b0e0048134856710141f381230789067e038819e84bb0b0c12e424580120c4a10fc2b3050d06e60ef81e5042209120a4c1530291055607281548347068c19f419b843e088415e418f8372029605281ca80eb01d40c7819a826b01bc09a422380e2091c0d5819a832f088c22e417582ea065c0c3800100060dd40c5400d803a003202bc2cd08a1015608d805500ad0e7e07c80fb07510c8619083fa8733084c10b81e6848b0914135430d859209ba181c269014d0c060f0830c830701440108182833b01c40ce42ff86060bfa0b8c17106010ca61648284813300cc022404d809a014c0cd400d813200320d2c329034a0d7a1c8c17905790abe10a821103cd03d621e80f480e7058c157405f8492017c1c88130800f001c03980f300bd0e46039812086b7080c079403d865200f419e43178592112a071c2cb02b2038a15cc2cb08a10ab616382ac8557032405d429385720acc1374263859209c212bc2010435089e1e58123081d0896113839e8413098c1c840278412009a004c0090911075610281e683330c5c20e4009833209240ea839905260eca002c005001201120eac19904c20e920ccc2250812095c17782ab049e0e64125835b03aa064c1e0819901060eca1e0c033008a006c1d9c43f07660f0409183cc849b07fc0fb821a844b10241268225091a0e92126c40904ae0ae415a816900de0bbc126815305ed0c9601983248557121c0fc82ab077f050c0e2423583ea08d20e7c1f907e9035606a81ce874307cc234438d879603f41df429384ae102400d804501020aec23d425785260e341d282650115081e10380ee82fb095c0be425b84b605f21cfc20708e50e362448293071a0e841cf83b308fa0e620b7c16f06710e861c68143076202b41ec439d87420fdc1f0839c87430ffc1f080f907410ffe1db80fb08050f8608180ff07c10ece21f812507810e660b4849087170e2c09381290731095e1718256875f11e41b1425b85c6096a1d5c04b08c90e7e149808a872307e4243432182060e7a16fc0ff07bd083e07e820e82130b7c0f881f30845040608083af07220e6a080c10902020f7a084c10701f6) (ReplayFast.packedGroup 6 0xbc00d819f062a064a012c2c703c900060d98157042600740388039006a00fc0fb83f5046e010c120806f019e11b400081bb039500060c38003000200940268088808706cc0fb8213007200d401f83f5004a08dc0a2821f008e06ec13d804302ea033c0e6404383ee009402182930455011e1fa81c900aa044a01ac03f03ee08dc141804700da00d413281e705260eca023c15b03ee017c01f8187000608dc126801b00b6047c1d9403f86060b1c054803e8087051404080870381004e22d8012806b010c12480470122084410c8083006a08a404a809a8107054c023c0430432011a021c2c9069e092400382c90086020a044c13902d9008e011808880270864009406b873601141c78065012500e6003800b016e01ac05a8009067a00e420083b101f60fca05dc1a103b502de24781ff08ce122205ac007056a02a411a4047800e011a04dc2210241021e115827a80a7001c0298269011e0a22029c02b00a501be0378135013604ba016c02d010d02c601682a6815700b410240a9805a066a048c02d0121021605a8084814b0ac40da80d4803f007c1d7409b800e093c112809b00160452051c0f7000a040204ec00b011501ae0ad8112805b00b4035408d8056098a044c051089101ee016807a810700ac1454065800e0192040c1630235010e021827080cb01940538081010605a417c4083800a042c161408180ca002c144406580ca029c0458169032d0196032827480eb03dc002407384d2028a029c47704c500b601682b7050900ae0fa80730472014c015407380a6099c0cd40538432036c0bc817b00a5003e0f8800f0206039a032c1f500ca01cc03a81f9088e0efa032c06503ea0a2203bc16b014d01d60fa8289000e023a039c1170025013603982ac803b00740d64043811e09aa020c0050025002e0028043042e061c002815706b2010400581a1000a043c088820b0156013403b808100ea001c1a94081829a0d2203ac24b05c60c2a020c00b000a044410b8040809b022400540418106001c15982750331002e005808d000a03dc006c3ef0742107a005c005022201d4005844109120132005c00500e2010403a80810016016400680a480eb063c002844100ea0e6424581b6808f011c009409982220012047c08f04d2025e0ad80a28127048c1d1408f865206ca046c007075d022600381ac810f03d408b408583a20b1203ec007011612540444079844e0fc201ac309006a04c2035c1ab02bd01a605780b1072901960ad800480c30904049405f821a0c8202dc077026a06c202ac2fd08c5013e1f7842d020e0eb201dc1a706c500c611f825a802f070c0e3801680430ed405683da803f001c0d2401d800e06ba00bc1d70389004e00982c9050d004e01d80170062004c00f821f0912007416580e30722008200ec0170062004c0b38489043e007c1018183003900861ad833100c10076064804f05c200741ba80f2803f0c4c0324013802e00c400f8021002501161d8839b02520e3a009c013028202bc03f4013813a021400981ef04f20f9408183a6804307dc00d821b004a061c101814500060c8c010401f802e016c244801e8063005c08281ed002e0a3c0228055007200c202ac1f7043608040df81c8808b0a3c053403b820a005a018c3b7007600c201bc28103ba09f2018c43b087207bc13c8141086d005e1448031006e006c1478287068608c4165822f0552053c0508149088604dc00b4037843e122421a828f057a0d1c165833306760524150844305220cdc1468345026e0b9405b81e880630a24105834105820a3c143834305960ce422282e906220b9c187822f006205f40ec817e80670afc01b81cc806308bc12c402f83ee095a00fc01b03ea0a9c1194005803e0dc400284850066011c041837f01b60aec0038079005a116c1c080fd034500b61b8837d012e00641bc846f0709007e0238005090a020423f802c802f0cac1a180bd0669004e00c8012800b001400b82b9008d006e0f181e10435005e002803100aa0662002c047000a005c00f806b03fa011400d845b05de0564018808d028600bc0a583b302be11ac0b0807d05ba0ecc08c831d08ee04d40ce825100be111412a82e5069a01a41b34017806204f40a1810900fe0274042801705ea0c141e7829907c9017e21983d907e6021c2004031811a028c14481cf008e02640a982c700620bbc004813505a2002409a8153011e014c1ef4031808e017c01840a383ea086c0f182348027004c1de4099811a029a018c357006203b40378132812b0b2419f4093800e120a047c01107420e340918294811b001c023408783f6083a042c3e9084204a41e3407f87a20f6409483b880af015c0b7407d810e01fc06f406d859206e2032c2df0735017e17782f7052e0e1a02ec023018d016e06d805b01fe03e41b4405b81b60dac07d837280af0d0c0e9832a800f001c1944053867a016c1a5401b803e0262003c00704d2006c047826104ce07d40c582bc80970fbc1fe80f90831006e0258081000e04ac13480c30126006c02c82ef090a0194155802c8097012c0038269011a09840fa80c303160b4c048805700aa0aca025c00704d20234015c21104c207d40684011878e0fa40918406800f001c0088094803b03240a080dc8023001c00e82c9062e004402f824702ba0c940c0401185da))) (q (q (ReplayFast.packedGroup 4 0x91c046400d801a00140038011011500360068007004100461b1802300ca0014030802300ca052c0ac802f00e601e4002806b034208b4013802b041a041c1f58029002600440b982f1059e062411e835880270824009402b845a00aa017c07302b201940a5822d08ea028c1a0802b86720684018832e80470034010c09702760b84053806500420914078402181460cf200dc08f0005006602e802301710056144823708c2116c00082870592006c04e803a801f00ec001400d800e01da001c431001e0f5c00a8075001a003c1eb8003015e1062001c00f07ae000c00ac0ad0759000e1f781f1001e0f5c00180f7002a116c010842c8007003c1eb80ad0005003e00c845f001e0fbc21681eb085e10c40a08413079e0c6c16d812904760f241d682af000a014403d80488033107c1f7800f074203dc002804e801f006421483ef02861064218827703e2003c13f83ad0632116c179813f083d003e0f8841b001d00661f781bd085600ac2178431053e00dc18c82f3003206fc20f401980320612015c3ef03ea00ac01a8099037e017c017841e806b06fc20f802b03ea0fbc1d080f70642012a017c0670741008622682d9060a0f3c09e8412803701a401040138162029a001c005075900060008035002500060fb8187000606cc00e80390002) (ReplayFast.packedGroup 3 0x3c0a3814102cd0046020800b00020044072801a8023003c1ac814d06a1003e00a8417008203dc1d083e6801306cc00740038006000600880090002004c0a180ab0389004e1478011866202ec0088013001602840b34013803a002c1d480c9002500460a180110002032a008c14300160034008401d81c2002c03e400180460084005815b02b2052c00e8071000206842368027074a015a013c00b0046033c01081530002056c05182bf0399008e010815302b6000413981df067a00cc051402180020a2200dc0cd08a600b2005c00500160bea009c0ad07a9004603f80ad008900360ad800d0036007c006803b0342)) (q (ReplayFast.packedGroup 2 0x112002c0c30009000e00180c9019608dc194800180020022003c0010079000e03180018002001c1b140018006007c000800b011601c4005800108e2003c0ac8359058201640078159001a052c001844505d60b540ec832d01660d5404280c106c2027c14e8025062a029400c8016801f002c00080d90022) (ReplayFast.packedGroup 0 0x1000a014c0618003000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9883 : (runProg 5 (evenMask 217) (s9883,get4 s9883 0) p9883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have u48 := (R (R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102) u112 112)
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u43 := (R u48 (R u44 (R u12 Z2249 12) 44) 48)
  have u42 := (R u48 (R u44 (R u12 Z2255 12) 44) 48)
  have u60 := (R u48 (R u44 (R u12 Z2261 12) 44) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u106 := (R (R (R (R (R Z5754 u36 36) u38 38) u42 42) u100 100) u102 102)
  have u107 := (R (R (R (R (R Z5755 u36 36) u38 38) u43 43) u100 100) u102 102)
  have u124 := (R (R (R (R (R Z5759 u36 36) u38 38) u60 60) u100 100) u102 102)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have u122 := (R u124 (R u106 (R u90 Z3007 90) 106) 124)
  have u123 := (R u127 (R u124 (R u107 Z3050 107) 124) 127)
  have good : Claims4 f s9883 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2623 113),(R (R Z7318 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z390,(R (R (R Z2991 u26 26) u42 42) u60 60),Z390,Z390⟩,⟨Z980,Z3663,Z980,Z980⟩,⟨(R Z1657 u88 88),(R (R Z6390 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u113 Z2731 113),(R (R Z7529 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u106 (R u90 Z504 90) 106),(R Z3201 u30 30),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3874,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2030,Z6777,Z2030,Z2030⟩⟩,⟨⟨Z173,(R u63 Z2826 63),Z173,Z173⟩,⟨(R (R Z697 u16 16) u30 30),(R u63 (R u48 Z3272 48) 63),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5274 u36 36) u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R Z6932 u24 24) u88 88),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z2886,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u79 Z786 79),Z3595,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u94 Z1481 94),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2526 113),(R Z7186 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u113 Z2636 113),(R (R Z7402 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z400 u88 88),(R u124 (R (R (R Z3121 u108 108) u122 122) u123 123) 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z990,Z3762,Z990,Z990⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6566 u122 122),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z92 1),(R u113 Z2744 113),(R (R Z7546 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u107 (R u79 Z556 79) 107),(R u94 Z3219 94),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u22 Z1095 22),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6794 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u127 Z2841 127),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u94 Z714 94),(R u127 (R u124 Z3295 124) 127),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1392 u123 123),(R (R Z5434 u38 38) u102 102),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123),(R (R Z6952 u24 24) u88 88),(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123)⟩⟩,⟨⟨(R u15 Z320 15),Z2897,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z922,Z3617,Z922,Z922⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5962 u82 82),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2544 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z2678 124),(R (R Z7409 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z405 u88 88),(R u127 Z3151 127),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1016,Z3829,Z1016,Z1016⟩,⟨(R (R Z1920 u97 97) u102 102),Z6729,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩⟩,⟨⟨(R u65 Z117 65),(R Z2800 u102 102),(R (R (R Z7551 u24 24) u88 88) u122 122),(R u65 Z117 65)⟩,⟨(R u44 (R u12 Z585 12) 44),(R u63 Z3238 63),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1177 u88 88),(R (R Z5237 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6804 u24 24) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z2855,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u79 Z744 79),Z3320,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u12 Z1411 12),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u48 Z2352 48),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u79 Z335 79),(R Z2910 u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z966 u81 81),Z3632,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z2691 124),(R (R Z7505 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u65 Z441 65),(R u127 Z3163 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1023,Z3848,Z1023,Z1023⟩,⟨(R Z2025 u111 111),(R Z6749 u82 82),(R Z2025 u111 111),(R Z2025 u111 111)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2804 u86 86) u102 102),Z7650,(R u65 Z130 65)⟩,⟨(R u79 Z645 79),(R u127 Z3254 127),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1262 90),(R (R Z5258 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u107 (R u106 Z2113 106) 107),(R (R Z6887 u24 24) u88 88),(R u107 (R u106 Z2113 106) 107),(R u107 (R u106 Z2113 106) 107)⟩⟩,⟨⟨Z247,(R Z2882 u24 24),Z247,Z247⟩,⟨(R u79 Z751 79),Z3493,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u124 (R u90 Z1433 90) 124),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R (R Z7093 u24 24) u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩⟩,⟨⟨Z353,(R u49 Z2921 49),Z353,Z353⟩,⟨Z972,Z3641,Z972,Z972⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6350 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2624 113),Z7341,(R u65 Z20 65)⟩,⟨Z392,(R u124 Z3115 124),Z392,Z392⟩,⟨Z984,Z3690,Z984,Z984⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R Z6394 u24 24) u88 88),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩⟩,⟨⟨(R u65 Z68 65),(R u113 Z2733 113),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u65 Z68 65)⟩,⟨(R u79 Z550 79),(R u94 Z3212 94),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1082 22),Z3875,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u48 Z2038 48),(R (R Z6779 u24 24) u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩⟩,⟨⟨Z179,(R u127 Z2834 127),Z179,Z179⟩,⟨Z702,(R u63 Z3273 63),Z702,Z702⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5276 u36 36) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R Z6946 u24 24) u88 88),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z2888,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u79 Z787 79),Z3613,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u94 Z1482 94),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2530 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2647,(R (R Z7403 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R Z402 u88 88),(R u124 (R (R Z3122 u108 108) u123 123) 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1004,Z3763,Z1004,Z1004⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6714 u82 82),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩,⟨⟨(R u1 Z104 1),Z2750,(R (R Z7548 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u107 (R u79 Z557 79) 107),(R u94 Z3223 94),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R Z1153 u24 24),(R (R Z5063 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2066,(R (R Z6796 u24 24) u88 88),Z2066,Z2066⟩⟩,⟨⟨(R u1 Z213 1),(R u127 Z2846 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z717 94),(R u127 (R u124 Z3297 124) 127),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1394,(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),Z1394,Z1394⟩,⟨(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123),(R (R Z6956 u24 24) u88 88),(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),(R Z2907 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z960,Z3618,Z960,Z960⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5982,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2545 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z2682 124),(R (R Z7494 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u65 Z434 65),(R u127 Z3152 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z3830,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z6734 u24 24) u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2801 u86 86),(R (R Z7564 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u15 Z621 15),(R u127 Z3248 127),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1179 u88 88),Z5244,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z6805 u24 24) u88 88) u122 122),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z2859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u79 Z745 79),Z3352,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R Z5622 u38 38) u102 102),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u48 Z2364 48),(R (R Z7054 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u79 Z340 79),(R Z2911 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z967 u81 81),Z3633,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2696 u100 100),(R (R Z7509 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u65 Z447 65),(R u127 Z3165 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z3849,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2027 u111 111),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z2805 u86 86) u102 102),(R Z7687 u122 122),(R u12 Z155 12)⟩,⟨(R u79 Z646 79),(R u127 Z3261 127),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1287 u81 81),Z5265,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2167 106),(R Z6901 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩⟩,⟨⟨Z275,(R Z2883 u24 24),Z275,Z275⟩,⟨(R u79 Z752 79),Z3496,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R (R Z5714 u36 36) u100 100),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u48 (R (R Z2478 u16 16) u47 47) 48),Z7111,(R u48 (R (R Z2478 u16 16) u47 47) 48),(R u48 (R (R Z2478 u16 16) u47 47) 48)⟩⟩,⟨⟨Z380,(R u113 Z2958 113),Z380,Z380⟩,⟨Z973,Z3642,Z973,Z973⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6354 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2632 113),(R (R Z7399 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z394,(R u124 (R (R (R Z3118 u108 108) u122 122) u123 123) 124),Z394,Z394⟩,⟨Z985,Z3691,Z985,Z985⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z6398 u24 24) u88 88) u122 122),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩⟩,⟨⟨(R u65 Z70 65),(R u113 Z2738 113),(R (R Z7537 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u94 Z3213 94),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u22 Z1083 22),Z3881,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u48 Z2039 48),Z6791,(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u127 Z2837 127),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u94 Z705 94),(R u63 (R u48 Z3274 48) 63),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5304,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R Z6947 u24 24) u88 88),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z2891,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u79 Z792 79),Z3614,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1499,(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z2654,(R (R Z7404 u24 24) u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z403 u88 88),(R u63 Z3127 63),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1005,Z3794,Z1005,Z1005⟩,⟨(R (R Z1894 u33 33) u38 38),Z6716,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩⟩,⟨⟨(R u65 Z115 65),Z2753,(R (R Z7549 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u44 (R u12 Z580 12) 44),(R Z3224 u122 122),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1168,(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),Z1168,Z1168⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6799 u24 24) u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R u127 Z2847 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u79 Z742 79),(R u127 Z3299 127),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u12 Z1400 12),(R (R Z5470 u36 36) u100 100),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123),(R (R Z6957 u24 24) u88 88),(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123)⟩⟩,⟨⟨(R u79 Z331 79),(R Z2908 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z964 u81 81),Z3619,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z6046 u24 24) u88 88),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2547 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z2684 124),(R (R Z7499 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u65 Z437 65),(R u127 Z3153 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z3832,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1978,Z6741,Z1978,Z1978⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2802 u86 86) u102 102),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u65 Z126 65)⟩,⟨(R u15 Z622 15),(R u127 Z3250 127),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1180 u88 88),(R (R Z5248 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u107 (R u106 Z2110 106) 107),Z6822,(R u107 (R u106 Z2110 106) 107),(R u107 (R u106 Z2110 106) 107)⟩⟩,⟨⟨(R u65 Z232 65),Z2871,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u79 Z747 79),Z3456,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u124 Z1427 124),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u106 Z2380 106),(R (R Z7083 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u79 Z341 79),Z2912,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z969 u81 81),Z3637,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6238 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2719 49),(R (R Z7510 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u65 Z450 65),(R u127 Z3166 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z3854,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2028 u111 111),(R Z6762 u82 82),(R Z2028 u111 111),(R Z2028 u111 111)⟩⟩,⟨⟨(R u12 Z158 12),(R u63 Z2814 63),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z694 u16 16) u30 30),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u106 Z2169 106),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩⟩,⟨⟨Z284,(R Z2884 u24 24),Z284,Z284⟩,⟨(R u79 Z754 79),Z3536,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1470 u30 30),(R (R Z5717 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2511 49),(R Z7173 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z383,(R (R (R Z2988 u26 26) u42 42) u60 60),Z383,Z383⟩,⟨Z974,Z3644,Z974,Z974⟩,⟨(R (R Z1629 u16 16) u30 30),(R (R Z6362 u24 24) u88 88),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u49 Z2610 49),(R (R Z7313 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2633 113),(R (R Z7401 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z397,(R u124 (R (R (R Z3120 u108 108) u122 122) u123 123) 124),Z397,Z397⟩,⟨Z986,Z3756,Z986,Z986⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6490 u122 122),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩⟩,⟨⟨(R u1 Z91 1),(R u113 Z2739 113),(R (R Z7544 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u79 Z555 79),(R u94 Z3218 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1086 22),(R (R Z4774 u36 36) u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u48 Z2050 48),(R (R Z6793 u24 24) u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u127 Z2840 127),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z706,(R u127 (R u124 Z3291 124) 127),Z706,Z706⟩,⟨(R Z1390 u123 123),Z5311,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u107 Z2230 107),(R (R Z6949 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z2896,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z888 u17 17) u26 26),Z3615,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5765 u36 36) u100 100),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2671 u36 36) u60 60),(R (R Z7408 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z404 u88 88),(R u63 Z3128 63),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1006,Z3823,Z1006,Z1006⟩,⟨Z1913,(R (R Z6717 u24 24) u88 88),Z1913,Z1913⟩⟩,⟨⟨(R u65 Z116 65),(R u22 Z2768 22),(R (R Z7550 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u44 (R u12 Z581 12) 44),(R u63 Z3234 63),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1176 u88 88),(R (R Z5212 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z6803 u24 24) u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u127 Z2852 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u79 Z743 79),Z3318,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u12 Z1402 12),(R (R Z5598 u36 36) u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2344 u111 111),(R (R (R Z6958 u24 24) u88 88) u122 122),(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨(R u79 Z334 79),(R Z2909 u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z965 u81 81),Z3620,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6114 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z2688 124),(R (R Z7502 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u65 Z440 65),(R u127 Z3154 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z3847,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2004,Z6746,Z2004,Z2004⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z2803 u86 86) u102 102),Z7576,(R u65 Z128 65)⟩,⟨(R u15 Z634 15),(R u127 Z3252 127),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1235,Z5255,Z1235,Z1235⟩,⟨(R u107 (R u106 Z2112 106) 107),Z6827,(R u107 (R u106 Z2112 106) 107),(R u107 (R u106 Z2112 106) 107)⟩⟩,⟨⟨(R u65 Z237 65),(R Z2881 u24 24),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u79 Z748 79),Z3489,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u90 Z1431 90),Z5699,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7088 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨(R u79 Z346 79),(R u49 Z2920 49),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z970,Z3639,Z970,Z970⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6294 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z7236 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2727 113),(R (R Z7524 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z459,Z3194,Z459,Z459⟩,⟨(R (R Z1072 u81 81) u86 86),Z3868,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2029 u111 111),(R (R Z6765 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩⟩,⟨⟨(R Z164 u36 36),(R u63 Z2815 63),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z695 u16 16) u30 30),(R u63 (R u48 Z3267 48) 63),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u90 Z1317 90),(R (R Z5269 u36 36) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u106 Z2171 106),(R (R Z6918 u24 24) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z2885 u24 24),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u79 Z757 79) u111 111),Z3589,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u94 Z1478 94),(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2525 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z386,(R (R (R Z2989 u26 26) u42 42) u60 60),Z386,Z386⟩,⟨Z978,Z3645,Z978,Z978⟩,⟨(R (R (R Z1630 u16 16) u24 24) u30 30),(R (R Z6374 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u30 30),(R (R (R Z1630 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9883 ok9883)
