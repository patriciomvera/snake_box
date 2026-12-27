import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 11745452199) (lf 765693306889125908) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 765686708812726280) (lf 65426780905495) (lf 65426780905495)) (lf 16712130803)) (node (node (lf 10537279621) (lf 112160655638556) (lf 10537279621) (lf 10537279621)) (node (lf 1499191) (lf 1098983323445657636) (lf 1499191) (lf 1499191)) (node (lf 123709890977997) (lf 9002956945263654748180) (lf 123709890977997) (lf 123709890977997)) (lf 139104664527069)) (node (node (lf 14429642899) (lf 2064508) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 105015709040696) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 91266445082662) (lf 16443547813) (lf 16443547813)) (lf 3490065)) (node (node (lf 1237135) (lf 131955220676686) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212746) (lf 1004423676739420234) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194343) (lf 108857020432452) (lf 16175194343) (lf 16175194343)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 16107700368) (lf 1004421474092253204) (lf 16107700368) (lf 16107700368)) (node (lf 1777753) (lf 1062924286098538504) (lf 1777753) (lf 1777753)) (lf 66527500640313)) (node (node (lf 9731956875) (lf 100067638165556) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 91265841102886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 6789203550022498926628) (lf 794719) (lf 794719)) (lf 2105535)) (node (node (lf 3959660571) (lf 105564793733166) (lf 3959660571) (lf 3959660571)) (node (lf 2105537) (lf 1062972119954849848) (lf 2105537) (lf 2105537)) (node (lf 66528037642341) (lf 1098971775352045610) (lf 66528037642341) (lf 66528037642341)) (lf 3473695)) (node (node (lf 15100813469) (lf 131956025983066) (lf 15100813469) (lf 15100813469)) (node (lf 15906611405) (lf 129749620613200) (lf 15906611405) (lf 15906611405)) (node (lf 13577380161132323242088) (lf 1098997064119550032) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162451))) (node (node (node (lf 4764852231) (lf 138548129792016) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 860285396368900132) (lf 1482805) (lf 1482805)) (node (lf 67626072694859) (lf 747678907372978196) (lf 67626072694859) (lf 67626072694859)) (lf 2056315)) (node (node (lf 10805715081) (lf 131953610063926) (lf 10805715081) (lf 10805715081)) (node (lf 1116998273120780468) (lf 1004403883382341674) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709890961569) (lf 9002839860469435924516) (lf 123709890961569) (lf 123709890961569)) (lf 8658034801)) (node (node (lf 51129237069845) (lf 138550545711156) (lf 51129237069845) (lf 51129237069845)) (node (lf 14430101703) (lf 120959097602116) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 1098976173398753330) (lf 15906726059) (lf 15906726059)) (lf 3408175)) (node (node (lf 1324114368627269638) (lf 12818645087) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 53331750412365) (lf 1062972122102333528) (lf 53331750412365) (lf 53331750412365)) (lf 16577880275) (lf 3490139))) (node (node (node (lf 2885804043) (lf 123154966773776) (lf 2885804043) (lf 2885804043)) (node (lf 12148170901) (lf 122606553006116) (lf 12148170901) (lf 12148170901)) (node (lf 1810525) (lf 7748461254658811691028) (lf 1810525) (lf 1810525)) (lf 70926889558125)) (node (node (lf 14161436819) (lf 1671244) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 105015306387506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 6789167522324991524902) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 778273) (lf 119859653066816) (lf 778273) (lf 778273)) (node (lf 12175256455500821782538) (lf 1004418178912763974) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 139104127639757) (lf 990893079265935416) (lf 139104127639757) (lf 139104127639757)) (lf 3408193)) (node (node (lf 58827831894059) (lf 74773166686216) (lf 58827831894059) (lf 58827831894059)) (node (lf 1522279352254513235) (lf 6567707497755597504520) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 139104933028083) (lf 3260777)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 860288693830090772) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 828737102790721544) (lf 135804250415315) (lf 135804250415315)) (lf 16577880279)) (node (node (lf 85771571773572) (lf 117658213859356) (lf 85771571773572) (lf 85771571773572)) (node (lf 101717107957927) (lf 1004396186532397094) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733389981) (lf 9003001981259928535060) (lf 121510733389981) (lf 121510733389981)) (lf 9445872513900345131228)) (node (node (lf 963870385950048390) (lf 131956428636256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 1004411580903374904) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 9002812842170206535722) (lf 7986815079) (lf 7986815079)) (lf 3293461)) (node (node (lf 270365) (lf 8265105228598277226574) (lf 270365) (lf 270365)) (node (lf 59928820162635) (lf 1062960569982378058) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943791) (lf 120952453726276) (lf 16040943791) (lf 16040943791)) (lf 3244363))) (node (node (node (lf 1122437) (lf 7600761199080276983824) (lf 1122437) (lf 1122437)) (node (lf 11289920813158069854226) (lf 122605479460884) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8120967257) (lf 1098953083654569992) (lf 8120967257) (lf 8120967257)) (lf 136905775554745)) (node (node (lf 11745222795) (lf 1474612) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 972868785353195558) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 7748434241857140441124) (lf 1843423) (lf 1843423)) (lf 2056383)) (node (node (lf 6107389979) (lf 9150593962542034059310) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259950268420) (lf 108858027065412) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1621361843598311524) (lf 8117396152626348228658) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195173)) (node (node (lf 1008911880453062800) (lf 138553498501216) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 61028331806791) (lf 990907373118521426) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248952557) (lf 1099008059235991632) (lf 17248952557) (lf 17248952557)) (lf 3293523))) (node (node (node (lf 10134560903) (lf 8855247882485865283600) (lf 10134560903) (lf 10134560903)) (node (lf 29140480991253) (lf 1004403882979688484) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 765693305882492948) (lf 121510733439179) (lf 121510733439179)) (lf 8255135803)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 136352328261812) (lf 1004411579963850794) (lf 136352328261812) (lf 136352328261812)) (node (lf 1153045214564941984) (lf 1098968476817063972) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8657969217)) (node (node (lf 10537361557) (lf 105565330604086) (lf 10537361557) (lf 10537361557)) (node (lf 14430036103) (lf 6980100164) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 972878680487919672) (lf 16846250155) (lf 16846250155)) (lf 3227955)) (node (node (lf 127005875364007) (lf 860277697908342792) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 1062970465587028060) (lf 53331750412305) (lf 53331750412305)) (lf 16309182643) (lf 3318163))) (node (node (node (lf 5033517067) (lf 9150593946049359642640) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 972882533879054372) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605901) (lf 8707691946493453205524) (lf 68725718605901) (lf 68725718605901)) (lf 14020102025499227553884)) (node (node (lf 3557007381) (lf 136353133035596) (lf 3557007381) (lf 3557007381)) (node (lf 12550840477) (lf 909832140035276850) (lf 12550840477) (lf 12550840477)) (node (lf 7315726437) (lf 9002812839971183280166) (lf 7315726437) (lf 7315726437)) (lf 3293443)) (node (node (lf 516111) (lf 7896134317226884448332) (lf 516111) (lf 516111)) (node (lf 120410416455883) (lf 108858631249990) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127590605) (lf 7969939296925250109496) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)) (node (node (lf 102266259726474) (lf 74773770788872) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512453668972421138) (lf 8117233999950018412552) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 139104933028021) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 16174817455) (lf 1004411578487455764) (lf 16174817455) (lf 16174817455)) (node (lf 135804116164807) (lf 828737105206640648) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871)) (node (node (lf 112160656146564) (lf 138548935098396) (lf 112160656146564) (lf 112160656146564)) (node (lf 135802102669479) (lf 860288695038050342) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 6567788577942053109796) (lf 139103322218653) (lf 139103322218653)) (lf 974959)) (node (node (lf 3825475605) (lf 138554572243056) (lf 3825475605) (lf 3825475605)) (node (lf 1564847) (lf 972882535221231672) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 7969822195638356869162) (lf 6912794663) (lf 6912794663)) (lf 3490073)) (node (node (lf 270353) (lf 9150593980134220103758) (lf 270353) (lf 270353)) (node (lf 51132727140421) (lf 115455096930384) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855513644349823500462) (lf 129749620686916) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391821))) (node (node (node (lf 1351813) (lf 100065222246416) (lf 1351813) (lf 1351813)) (node (lf 133602945179827) (lf 1098983322371915796) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711950553) (lf 6789140490831622602772) (lf 16711950553) (lf 16711950553)) (lf 136905641107641)) (node (node (lf 13892968591) (lf 136351522422836) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 105014501376038) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 8707664933691781955620) (lf 1843297) (lf 1843297)) (lf 1958111)) (node (node (lf 14698127515) (lf 102266661453876) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 122609103093828) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449976939) (lf 97861904138290) (lf 7449976939) (lf 7449976939)) (lf 3162407)) (node (node (lf 15302295717) (lf 8855419057754612645974) (lf 15302295717) (lf 15302295717)) (node (lf 100949364644899552838074382) (lf 122609640210514) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 1099008059235991656) (lf 7852679219) (lf 7852679219)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 7896125277042280857616) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 891817740586237988) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 801722102096216084) (lf 138003407855819) (lf 138003407855819)) (lf 16980598971)) (node (node (lf 10134659219) (lf 113262583201856) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1004418177033715754) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 90166933454884) (lf 876647) (lf 876647)) (lf 17249050849)) (node (node (lf 10805813397) (lf 105565599039546) (lf 10805813397) (lf 10805813397)) (node (lf 1769670) (lf 129757338239044) (lf 1769670) (lf 1769670)) (node (lf 8389501035) (lf 1098979471933341752) (lf 8389501035) (lf 8389501035)) (lf 3506487)) (node (node (lf 126456052375686) (lf 860288693024784392) (lf 126456052375686) (lf 126456052375686)) (node (lf 62127843418129) (lf 129749620686943) (lf 62127843418129) (lf 62127843418129)) (lf 68727597867109) (lf 3514795))) (node (node (node (lf 1400971) (lf 100066027552796) (lf 1400971) (lf 1400971)) (node (lf 101716973625493) (lf 990882084351082532) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555702301) (lf 1098959680724041748) (lf 53332555702301) (lf 53332555702301)) (lf 16980599021)) (node (node (lf 98966516703378) (lf 123159127523406) (lf 98966516703378) (lf 98966516703378)) (node (lf 16980123829) (lf 1004418177570586674) (lf 16980123829) (lf 16980123829)) (node (lf 7852630117) (lf 8117396146029278461990) (lf 7852630117) (lf 7852630117)) (lf 3178761)) (node (node (lf 1319063) (lf 123158993305676) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 1098987168514957382) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063399416012) (lf 8707836081472738623544) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3227973)) (node (node (lf 1053944579064422538) (lf 1098953083654496264) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133055538446547) (lf 738665110243147784) (lf 133055538446547) (lf 133055538446547)) (lf 9298276040563618513076) (lf 3408241)))) (node (node (node (node (lf 80273610948740) (lf 3416479) (lf 80273610948740) (lf 80273610948740)) (node (lf 16107700398) (lf 81370236452884) (lf 16107700398) (lf 16107700398)) (node (lf 8191327264458147414166) (lf 74773770567688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528306077785)) (node (node (lf 5301739535) (lf 113261375242286) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 891803992060379174) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 9002758795676143108132) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105595)) (node (node (lf 5973155849) (lf 100067235512366) (lf 5973155849) (lf 5973155849)) (node (lf 11806492703664705568800) (lf 101162049855544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 93463857627178) (lf 16577781927) (lf 16577781927)) (lf 3522845)) (node (node (lf 6509830161) (lf 131955757547606) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285802504266) (lf 120952655151184) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 70926084186217) (lf 990902974870585418) (lf 70926084186217) (lf 70926084186217)) (lf 3211601))) (node (node (node (lf 1543577607) (lf 119856431841296) (lf 1543577607) (lf 1543577607)) (node (lf 1089973376620331187) (lf 1004393987374891044) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 67626206978131) (lf 738671709728833556) (lf 67626206978131) (lf 67626206978131)) (lf 9445854497302812229816)) (node (node (lf 1224996691971784712) (lf 112162400469046) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136901614297269) (lf 1062972118746890278) (lf 136901614297269) (lf 136901614297269)) (node (lf 106390194929471084095537184) (lf 7969822192339821985828) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658067577)) (node (node (lf 14698111115) (lf 8855364995867386429492) (lf 14698111115) (lf 14698111115)) (node (lf 1468220762757849094) (lf 115455096930372) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7181262891) (lf 97863514849330) (lf 7181262891) (lf 7181262891)) (lf 3162411)) (node (node (lf 1368103) (lf 105014367084580) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 1099000918718709842) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577896691) (lf 3277145))) (node (node (node (lf 1122313) (lf 8265069165716397735952) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 909817291058266148) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191345281055680184474) (lf 828743699860488212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846250171)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (node (lf 12550758555) (lf 122606955855914) (lf 12550758555) (lf 12550758555)) (node (lf 1892581) (lf 9003001990056021557284) (lf 1892581) (lf 1892581)) (lf 17249018049)) (node (node (lf 1286293) (lf 123157785346106) (lf 1286293) (lf 1286293)) (node (lf 1663051) (lf 909835982755938374) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 8117477220718175928376) (lf 8389501005) (lf 8389501005)) (lf 3506491)) (node (node (lf 7181033515) (lf 122604673859592) (lf 7181033515) (lf 7181033515)) (node (lf 12396716465226540220432) (lf 134155384815720) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 13724936103172250681396) (lf 3309923))) (node (node (node (lf 13624500363) (lf 136349911810076) (lf 13624500363) (lf 13624500363)) (node (lf 16443154597) (lf 122606553202724) (lf 16443154597) (lf 16443154597)) (node (lf 12839366271999406604316) (lf 990873288056635412) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 17249050869)) (node (node (lf 450583) (lf 1785946) (lf 450583) (lf 450583)) (node (lf 138551351525556) (lf 122607492726834) (lf 138551351525556) (lf 138551351525556)) (node (lf 7852564517) (lf 91264834371622) (lf 7852564517) (lf 7852564517)) (lf 3457291)) (node (node (lf 1269911) (lf 8265123241897275113548) (lf 1269911) (lf 1269911)) (node (lf 1053962173398221003) (lf 945866978798223434) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584210991) (lf 9003002001051137835064) (lf 7584210991) (lf 7584210991)) (lf 3162439)) (node (node (lf 1433647) (lf 1004392886789505044) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113170) (lf 747672309497905160) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1135043461982748852) (lf 3539313))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 1004396185324437524) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 6789203534629336137736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130791)) (node (node (lf 13758505093) (lf 113260167282716) (lf 13758505093) (lf 13758505093)) (node (lf 31339772796967) (lf 1098968476817285156) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 9002983966861419020308) (lf 139103322218715) (lf 139103322218715)) (lf 16980549869)) (node (node (lf 12282159239) (lf 119861129461846) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 101161445654584) (lf 532543) (lf 532543)) (node (lf 134156258156708) (lf 1062940778772955174) (lf 134156258156708) (lf 134156258156708)) (lf 3522833)) (node (node (lf 1826967) (lf 136353267253326) (lf 1826967) (lf 1826967)) (node (lf 1679437) (lf 111057654505546) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 111056043720772) (lf 16175194319) (lf 16175194319)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 990873288258060308) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1098953083654373384) (lf 66526963769431) (lf 66526963769431)) (lf 113643749955258445950812216)) (node (node (lf 9731956871) (lf 105565196386356) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 122606687223846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 801730898189238308) (lf 778331) (lf 778331)) (lf 2056439)) (node (node (lf 6107144219) (lf 9150449847353957941294) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 1098983324787834936) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860044900) (lf 828760192534904882) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490079)) (node (node (lf 12953329809) (lf 136354072559706) (lf 12953329809) (lf 12953329809)) (node (lf 129757137707210) (lf 129757338239056) (lf 129757137707210) (lf 129757137707210)) (node (lf 13577380161132323242064) (lf 1062970465587003472) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3195219))) (node (node (node (lf 4764917767) (lf 7600869285471334072336) (lf 4764917767) (lf 4764917767)) (node (lf 31339638579237) (lf 1004400584444756004) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033349713947) (lf 8117315071340380995604) (lf 50033349713947) (lf 50033349713947)) (lf 8389615707)) (node (node (lf 1187977) (lf 136351656640566) (lf 1187977) (lf 1187977)) (node (lf 1116998273120780468) (lf 105014769516586) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1153045214564942040) (lf 90165322743844) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 8658034785)) (node (node (lf 1279039888305635348) (lf 8265105214304626065460) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15503843527) (lf 120952655151172) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 9003074055346641010738) (lf 16040943819) (lf 16040943819)) (lf 3522863)) (node (node (lf 1324114369164140550) (lf 129755190755423) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 62127843434573) (lf 1099000919121363032) (lf 62127843434573) (lf 62127843434573)) (lf 16577880243) (lf 3539291))) (node (node (node (lf 5033287691) (lf 136349106503696) (lf 5033287691) (lf 5033287691)) (node (lf 16443154611) (lf 945860936114782244) (lf 16443154611) (lf 16443154611)) (node (lf 53332555817037) (lf 7969822183543728963604) (lf 53332555817037) (lf 53332555817037)) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 117661435084876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953542837) (lf 97862910771250) (lf 12953542837) (lf 12953542837)) (node (lf 1990891) (lf 765703201487142950) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 221199) (lf 123158187999296) (lf 221199) (lf 221199)) (node (lf 12175328513094859710474) (lf 1004421477447696454) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 139104396091621) (lf 101162049732664) (lf 139104396091621) (lf 139104396091621)) (lf 3440961)) (node (node (lf 58827026554891) (lf 1004421473286946824) (lf 58827026554891) (lf 58827026554891)) (node (lf 1522266157846519826) (lf 6789068426640514777096) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 136905641320629) (lf 3309929)))) (node (node (node (node (lf 1161938600137375748) (lf 3449251) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16040452239) (lf 105013293121556) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 828737103596027912) (lf 135804250415303) (lf 135804250415303)) (lf 16577880247)) (node (node (lf 918820095555354756) (lf 119857237147676) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 101717107957911) (lf 860285396503117862) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 1062930883168501780) (lf 139103053766813) (lf 139103053766813)) (lf 1056863)) (node (node (lf 1543675913) (lf 136354475212896) (lf 1543675913) (lf 1543675913)) (node (lf 1581247) (lf 909828286174543928) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 828755794488393770) (lf 7047274567) (lf 7047274567)) (lf 3326229)) (node (node (lf 2214830097) (lf 8265123242996786741326) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 1062972121162809418) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 6979977284) (lf 16040911055) (lf 16040911055)) (lf 3260747))) (node (node (node (lf 10000343173) (lf 8264843985735028801552) (lf 10000343173) (lf 10000343173)) (node (lf 11289920815357093109778) (lf 1062954525352886292) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1549304248956297302) (lf 9003074032256896827400) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 136905775325369)) (node (node (lf 13892706443) (lf 119858847760436) (lf 13892706443) (lf 13892706443)) (node (lf 4362543159) (lf 1004421475300212774) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 7969795170742057713700) (lf 1827035) (lf 1827035)) (lf 2023663)) (node (node (lf 10537361555) (lf 6863008549512073887796) (lf 10537361555) (lf 10537361555)) (node (lf 178127595151364) (lf 122608834625604) (lf 178127595151364) (lf 178127595151364)) (node (lf 1621361844068098150) (lf 828760194950823986) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3260709)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (node (lf 44535523106831) (lf 1004423677276291154) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663541484) (lf 990910672257384536) (lf 140753663541484) (lf 140753663541484)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 102264245534736) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 105014366863396) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439131) (lf 8117333085738890510356) (lf 121510733439131) (lf 121510733439131)) (lf 16980599027)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1004413778987139114) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 891802891542118436) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 8657838145)) (node (node (lf 1286299) (lf 8043699250522946633782) (lf 1286299) (lf 1286299)) (node (lf 127008023109831) (lf 14966128708) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 990893079265837112) (lf 15772246187) (lf 15772246187)) (lf 3277107)) (node (node (lf 100067236438150) (lf 738665112055087112) (lf 100067236438150) (lf 100067236438150)) (node (lf 62127843434513) (lf 1062972122370768988) (lf 62127843434513) (lf 62127843434513)) (lf 9224480056519836713138) (lf 3408225))) (node (node (node (lf 9814001136677396004875) (lf 9150666003643397701648) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 12416622757) (lf 972867685841567780) (lf 12416622757) (lf 12416622757)) (node (lf 51133398229021) (lf 9002839851673342902292) (lf 51133398229021) (lf 51133398229021)) (lf 139105067245805)) (node (node (lf 10182836931262867980292) (lf 138552156323916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980074677) (lf 1004413779524010034) (lf 16980074677) (lf 16980074677)) (node (lf 7852597349) (lf 828753595465138214) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 778255) (lf 8265069198701746569292) (lf 778255) (lf 778255)) (node (lf 129206509478091) (lf 122608834904134) (lf 129206509478091) (lf 129206509478091)) (node (lf 9298240007368016167116) (lf 945857083797553208) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3547567)) (node (node (lf 128655344124075) (lf 122604674154504) (lf 128655344124075) (lf 128655344124075)) (node (lf 133605361377491) (lf 9002677715489687502856) (lf 133605361377491) (lf 133605361377491)) (lf 136905641205941) (lf 3211631)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 16174669969) (lf 909832138022010900) (lf 16174669969) (lf 16174669969)) (node (lf 135804116164759) (lf 8707691939896383438856) (lf 135804116164759) (lf 135804116164759)) (lf 9150697582724241866934)) (node (node (lf 112160656195716) (lf 8855446047466539712540) (lf 112160656195716) (lf 112160656195716)) (node (lf 100617327796375) (lf 1004403883113906214) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053652125) (lf 6789149506826970382372) (lf 139103053652125) (lf 139103053652125)) (lf 974943)) (node (node (lf 3825377289) (lf 138555109113976) (lf 3825377289) (lf 3825377289)) (node (lf 1581121) (lf 1004421476508172344) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 8117396148228301717546) (lf 16040911047) (lf 16040911047)) (lf 3375389)) (node (node (lf 532513) (lf 9150666037728258162766) (lf 532513) (lf 532513)) (node (lf 59928820162629) (lf 122609640030288) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 134148204068932) (lf 1974385) (lf 1974385)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 112159850332176) (lf 11074183301) (lf 11074183301)) (node (lf 133602810945683) (lf 1098959680724262932) (lf 133602810945683) (lf 133602810945683)) (node (lf 136354476007638) (lf 738671707312914452) (lf 136354476007638) (lf 136354476007638)) (lf 141303956054201)) (node (node (lf 7600842263877932630150) (lf 138550545711156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639541) (lf 91266445205542) (lf 8120639541) (lf 8120639541)) (node (lf 53332555800657) (lf 9002812838871671652388) (lf 53332555800657) (lf 53332555800657)) (lf 1958079)) (node (node (lf 12550627475) (lf 8043699249423435006004) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 6375997508) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1098976173398458418) (lf 7315742795) (lf 7315742795)) (lf 3211559)) (node (node (lf 15302172804) (lf 9150566962934502342742) (lf 15302172804) (lf 15302172804)) (node (lf 131405532717255) (lf 1062964968028889170) (lf 131405532717255) (lf 131405532717255)) (lf 8255332435) (lf 3178841))) (node (node (node (lf 11208417415) (lf 113259361976336) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 891802892548751396) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 801722102901522452) (lf 120410684874907) (lf 120410684874907)) (lf 16846315739)) (node (node (lf 10403094675) (lf 1572928) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 972870984376451114) (lf 12550824107) (lf 12550824107)) (node (lf 942183) (lf 1062939679261327396) (lf 942183) (lf 942183)) (lf 17249050817)) (node (node (lf 10805813397) (lf 9150449853951027707962) (lf 10805813397) (lf 10805813397)) (node (lf 1622152) (lf 134153237332036) (lf 1622152) (lf 1622152)) (node (lf 68727060930637) (lf 7969885253729721565240) (lf 68727060930637) (lf 68727060930637)) (lf 3359035)) (node (node (lf 1035927981531652230) (lf 1004403881100640264) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192721) (lf 129757338239080) (lf 62128917192721) (lf 62128917192721)) (lf 68727597867061) (lf 3539297))) (node (node (node (lf 1663115) (lf 102265050841116) (lf 1663115) (lf 1663115)) (node (lf 134702591025317) (lf 1004423674189283364) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057693) (lf 891794095449096212) (lf 68725987057693) (lf 68725987057693)) (lf 16980599005)) (node (node (lf 98966046916740) (lf 131955220676686) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980123805) (lf 1004421476105519154) (lf 16980123805) (lf 16980123805)) (node (lf 7315693637) (lf 828753597881057318) (lf 7315693637) (lf 7315693637)) (lf 3211529)) (node (node (lf 1319055) (lf 138552156323916) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 1099000917913403462) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930598604) (lf 9002983986652628320312) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3260741)) (node (node (lf 7315218469) (lf 1099000913752653832) (lf 7315218469) (lf 7315218469)) (node (lf 119861130453138) (lf 738665111048454152) (lf 119861130453138) (lf 119861130453138)) (lf 1135043461982863540) (lf 3457393)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 16107552912) (lf 122605479264276) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571222) (lf 1098953083654275080) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528306077753)) (node (node (lf 5301723147) (lf 1425454) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 1004411579695415334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763637916) (lf 6567806592340562624548) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 2105591)) (node (node (lf 10330573028833030750228) (lf 8043600166933097791534) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1441222253865320480) (lf 122607895380024) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15503777959) (lf 891806190077001770) (lf 15503777959) (lf 15503777959)) (lf 3359007)) (node (node (lf 6510092321) (lf 136353804124246) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629963) (lf 122610311200848) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722695761) (lf 1062960569982255178) (lf 62129722695761) (lf 62129722695761)) (lf 3244369))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177462849682) (lf 860280998322323492) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51133398278171) (lf 8707601874500905631764) (lf 51133398278171) (lf 51133398278171)) (lf 1121531563521802424)) (node (node (lf 1225023081257508878) (lf 113261912113206) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 136902151184567) (lf 1098983323579875366) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095471648) (lf 8117396144929766834212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658067569)) (node (node (lf 14698373275) (lf 117659824472116) (lf 14698373275) (lf 14698373275)) (node (lf 1468229558850871302) (lf 122609640030276) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040960235) (lf 1062947375842721842) (lf 16040960235) (lf 16040960235)) (lf 3391789)) (node (node (lf 30239724199943) (lf 14965833791) (lf 30239724199943) (lf 30239724199943)) (node (lf 999912930287337614) (lf 990910671653404760) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846332147) (lf 3342681))) (node (node (node (lf 1188959098322862084) (lf 9150512881256066826256) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101716973740181) (lf 1004413778584485924) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675162) (lf 7305739396888977145876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (node (lf 16845856939) (lf 1098983323848310826) (lf 16845856939) (lf 16845856939)) (node (lf 1925349) (lf 1062939679261524004) (lf 1925349) (lf 1925349)) (lf 17248952545)) (node (node (lf 14832345237) (lf 138550948364346) (lf 14832345237) (lf 14832345237)) (node (lf 58829979639883) (lf 1004413780866187334) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 8707773031077955321912) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3522875)) (node (node (lf 3959775243) (lf 1004411577682149384) (lf 3959775243) (lf 3959775243)) (node (lf 12396716473473078771728) (lf 1099008059235991647) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 13724918087124272316468) (lf 3342691))) (node (node (node (lf 10537279627) (lf 6715398554930970476572) (lf 10537279627) (lf 10537279627)) (node (lf 16443154581) (lf 1062954526426628132) (lf 16443154581) (lf 16443154581)) (node (lf 12839492374438441861148) (lf 81370840432660) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653533)) (node (node (lf 712727) (lf 1835104) (lf 712727) (lf 712727)) (node (lf 138551351525532) (lf 1062954527366152242) (lf 138551351525532) (lf 138551351525532)) (node (lf 6778560549) (lf 891803991053746214) (lf 6778560549) (lf 6778560549)) (lf 3375377)) (node (node (lf 1269903) (lf 117661569302606) (lf 1269903) (lf 1269903)) (node (lf 981897982156300426) (lf 972888576562495562) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449731119) (lf 1062950674377801784) (lf 7449731119) (lf 7449731119)) (lf 3211591)) (node (node (lf 61026049777679) (lf 860278798225293332) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 747672310303211528) (lf 1761367) (lf 1761367)) (lf 8121147479) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 860285395295158292) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 801715505831755784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16712130775)) (node (node (lf 13758603409) (lf 8265069172313467502620) (lf 13758603409) (lf 13758603409)) (node (lf 93696104730989123407855638) (lf 1099000915631702052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 990873288862040084) (lf 123709890977949) (lf 123709890977949)) (lf 16980549853)) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 122607895085112) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 8707836071577133973542) (lf 1892455) (lf 1892455)) (lf 3178773)) (node (node (lf 1826959) (lf 138552290541646) (lf 1826959) (lf 1826959)) (node (lf 44535388921925) (lf 122609103339594) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 115454224498756) (lf 16175194287) (lf 16175194287)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 63225878470707) (lf 1004423673115541524) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288983) (lf 8707836055084459556872) (lf 6510288983) (lf 6510288983)) (lf 113643749955258445145505848)) (node (node (lf 11745239183) (lf 112162266251316) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 945847187588923430) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 7453286336677250744356) (lf 778327) (lf 778327)) (lf 2056431)) (node (node (lf 3959644171) (lf 119858445107246) (lf 3959644171) (lf 3959644171)) (node (lf 178127595208773) (lf 1098979471933562936) (lf 178127595208773) (lf 178127595208773)) (node (lf 13282196226605860044900) (lf 828760193340211250) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522847)) (node (node (lf 15100813457) (lf 138553095848026) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 134148203995216) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 129749620686928) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3227987))) (node (node (node (lf 4765048839) (lf 98965710602256) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579221) (lf 860288694903832612) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 9002758786880050085908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389615675)) (node (node (lf 1319057) (lf 138550679928886) (lf 1319057) (lf 1319057)) (node (lf 136351858475188) (lf 93464864260138) (lf 136351858475188) (lf 136351858475188)) (node (lf 1013431976714764448) (lf 90166933356580) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 8658034753)) (node (node (lf 1279072873855819802) (lf 8855446060660679245876) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 13893165191) (lf 122610311200836) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 909828284765208632) (lf 16040943787) (lf 16040943787)) (lf 3162419)) (node (node (lf 10847144912193109417990) (lf 860268901815189512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535523155985) (lf 120953259155548) (lf 44535523155985) (lf 44535523155985)) (lf 16846315731) (lf 3244381))) (node (node (node (lf 2885902347) (lf 138548129792016) (lf 2885902347) (lf 2885902347)) (node (lf 99517816152213) (lf 945846088077295652) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057755) (lf 8117396136133673811988) (lf 68725987057755) (lf 68725987057755)) (lf 14020102025499227619436)) (node (node (lf 1220629) (lf 123158993305676) (lf 1220629) (lf 1220629)) (node (lf 12953542813) (lf 122607492431922) (lf 12953542813) (lf 12953542813)) (node (lf 133056612319460) (lf 6789203551122010554406) (lf 133056612319460) (lf 133056612319460)) (lf 3219847)) (node (node (lf 778267) (lf 138551351017536) (lf 778267) (lf 778267)) (node (lf 12175328519691929477130) (lf 990900776048754758) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 132507057823949) (lf 1062950674377605176) (lf 132507057823949) (lf 132507057823949)) (lf 3473729)) (node (node (lf 10994736881380318601226) (lf 1004423672310235144) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1522279351986053138) (lf 666607516205088776) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 139104664576181) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 81370236354580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 7969822176946659196936) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 112159850840196) (lf 123155772080156) (lf 112159850840196) (lf 112159850840196)) (node (lf 135802102669491) (lf 1004400584578973734) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218701) (lf 1098959680724336660) (lf 139103322218701) (lf 139103322218701)) (lf 1007735)) (node (node (lf 3825393685) (lf 138553498501216) (lf 3825393685) (lf 3825393685)) (node (lf 1564859) (lf 1004413779926663224) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 7453313361573549899818) (lf 7047274535) (lf 7047274535)) (lf 3408153)) (node (node (lf 4362346525) (lf 8855419053356566134862) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 1098989367538212938) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 129749620490308) (lf 16040911023) (lf 16040911023)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 8855139796094808195088) (lf 11074084997) (lf 11074084997)) (node (lf 102816619602099) (lf 1062930883168428052) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101272279) (lf 6125057704176870785044) (lf 15101272279) (lf 15101272279)) (lf 141303956283609)) (node (node (lf 11745222791) (lf 123157382692916) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 990896932522786854) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 8117369123332002562084) (lf 1827031) (lf 1827031)) (lf 2023647)) (node (node (lf 10537361547) (lf 7084369478396991160372) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259950268420) (lf 111063492804676) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1621361844068098148) (lf 8707691962986127622194) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3309861)) (node (node (lf 1315106070263537668) (lf 138555109113976) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 100949364644900102929465358) (lf 115461539561554) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 9003002018643323879512) (lf 1990771) (lf 1990771)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 90166329376804) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 9002776801278559600660) (lf 121510733373595) (lf 121510733373595)) (lf 16980599019)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 93464864358442) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 909817290051633188) (lf 843877) (lf 843877)) (lf 17249050873)) (node (node (lf 14832345243) (lf 113261912113206) (lf 14832345243) (lf 14832345243)) (node (lf 1035945575865442438) (lf 129755190755396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1941613) (lf 101162049634360) (lf 1941613) (lf 1941613)) (lf 3326259)) (node (node (lf 126456052433063) (lf 1004392885984198664) (lf 126456052433063) (lf 126456052433063)) (node (lf 62128917192781) (lf 1098999263142862940) (lf 62128917192781) (lf 62128917192781)) (lf 2007157) (lf 3473761))) (node (node (node (lf 1171595) (lf 95667980976156) (lf 1171595) (lf 1171595)) (node (lf 12416622741) (lf 1004421475165995044) (lf 12416622741) (lf 12416622741)) (node (lf 68725718605853) (lf 81369229721620) (lf 68725718605853) (lf 68725718605853)) (lf 16980599029)) (node (node (lf 810733704834072708) (lf 1687630) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980074653) (lf 97862910869554) (lf 16980074653) (lf 16980074653)) (node (lf 7047258181) (lf 828753596270444582) (lf 7047258181) (lf 7047258181)) (lf 3326211)) (node (node (lf 86441664369572614215221262) (lf 117661435084876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 1062958370959122502) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135039063399416036) (lf 8117540271112959230008) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178821)) (node (node (lf 128654538793098) (lf 1062954524547579912) (lf 128654538793098) (lf 128654538793098)) (node (lf 120410953375891) (lf 6567779555349635563528) (lf 120410953375891) (lf 120410953375891)) (lf 139104664461493) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 16174817425) (lf 909808494965243924) (lf 16174817425) (lf 16174817425)) (node (lf 135804116066455) (lf 9002839845076273135624) (lf 135804116066455) (lf 135804116066455)) (lf 2039929)) (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 105014501081126) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520908) (lf 747687702660694052) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 909407)) (node (node (lf 5972860937) (lf 6715425586424339398702) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047669792) (lf 990896933730746424) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911015) (lf 828755796904312874) (lf 16040911015) (lf 16040911015)) (lf 3391773)) (node (node (lf 794657) (lf 119861129461846) (lf 794657) (lf 794657)) (node (lf 59929625501773) (lf 118753631862864) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129856946281) (lf 1099008059235991620) (lf 62129856946281) (lf 62129856946281)) (lf 3457359))) (node (node (node (lf 1105927) (lf 113259361976336) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 1099000914557960212) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 738671708118220820) (lf 1794139) (lf 1794139)) (lf 1153058410315284696)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (node (lf 8120705081) (lf 122606687420454) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 828752495953510436) (lf 70925010313297) (lf 70925010313297)) (lf 1827007)) (node (node (lf 14698111123) (lf 113261777895476) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883271) (lf 14965932100) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742763) (lf 9002902918560800620594) (lf 7315742763) (lf 7315742763)) (lf 3309863)) (node (node (lf 125356406513796) (lf 9150666047623862812768) (lf 125356406513796) (lf 125356406513796)) (node (lf 113813078204559) (lf 1062972121699680338) (lf 113813078204559) (lf 113813078204559)) (lf 8255332403) (lf 3211609))) (node (node (node (lf 13355901063) (lf 7896134284241535614992) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 1004411579561197604) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 8707664924895688933396) (lf 138003407855771) (lf 138003407855771)) (lf 16846315707)) (node (node (lf 12013707411) (lf 119859653066816) (lf 12013707411) (lf 12013707411)) (node (lf 12550824091) (lf 990885382885965866) (lf 12550824091) (lf 12550824091)) (node (lf 942187) (lf 1098968476817162276) (lf 942187) (lf 942187)) (lf 17249018097)) (node (node (lf 1319069) (lf 113262180548666) (lf 1319069) (lf 1319069)) (node (lf 14497136776) (lf 134148203995204) (lf 14497136776) (lf 14497136776)) (node (lf 8389533805) (lf 909828285167910968) (lf 8389533805) (lf 8389533805)) (lf 3391803)) (node (node (lf 3959808043) (lf 105012487815176) (lf 3959808043) (lf 3959808043)) (node (lf 12396716473473078771788) (lf 134153237332072) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 13724936103172250681444) (lf 3162467))) (node (node (node (lf 11476787339) (lf 112160655638556) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 105014367158308) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 9002902902068126203924) (lf 68725718491165) (lf 68725718491165)) (lf 141304224719085)) (node (node (lf 810733704834072708) (lf 138552290541646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980025501) (lf 990896933328093234) (lf 16980025501) (lf 16980025501)) (node (lf 7315693605) (lf 8707691956389057855526) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 1564833) (lf 8043744298613848326220) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 111057050402890) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399366860) (lf 990893080071340088) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3293509)) (node (node (lf 20133543978) (lf 860277698713649172) (lf 20133543978) (lf 20133543978)) (node (lf 133055269986450) (lf 9002749773083725561864) (lf 133055269986450) (lf 133055269986450)) (lf 1117027414004498612) (lf 3482023)))) (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660560) (lf 945837291984273428) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061472918) (lf 990866690986868744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66528305946681)) (node (node (lf 5301723143) (lf 123156980039726) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 1004413778718703654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232406172) (lf 6789167521225479897124) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 2105583)) (node (node (lf 10330573028833030750216) (lf 8264961095818015064110) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1581241) (lf 1062954527768805432) (lf 1581241) (lf 1581241)) (node (lf 1108016365720617126) (lf 990885382684540970) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408159)) (node (node (lf 10805813393) (lf 138552827412566) (lf 10805813393) (lf 10805813393)) (node (lf 14832738507) (lf 6980100176) (lf 14832738507) (lf 14832738507)) (node (lf 70926084186193) (lf 118754235842640) (lf 70926084186193) (lf 70926084186193)) (lf 3260753))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376486105234) (lf 765702102982148132) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 67626206978123) (lf 9002749779680795328532) (lf 67626206978123) (lf 67626206978123)) (lf 1153058410315055288)) (node (node (lf 10035389081661512728584) (lf 1490998) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 136902151184565) (lf 1099000915765919782) (lf 136902151184565) (lf 136902151184565)) (node (lf 106390194929471083827036192) (lf 828752498369429540) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658067553)) (node (node (lf 8043618171440365453450) (lf 123157382692916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229559387742214) (lf 118753631862852) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16846266603) (lf 1098976173398556722) (lf 16846266603) (lf 16846266603)) (lf 3457325)) (node (node (lf 56628540203047) (lf 12818571332) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998050958) (lf 122610042863704) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16443662547) (lf 3391835))) (node (node (node (lf 79174032212100) (lf 117657408552976) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025331) (lf 105014366961700) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029609626) (lf 7453313349478921994260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2072701)) (node (node (lf 12013756563) (lf 138551351017536) (lf 12013756563) (lf 12013756563)) (node (lf 16845856923) (lf 1099000916034355242) (lf 16845856923) (lf 16845856923)) (node (lf 1990885) (lf 1098968476817358884) (lf 1990885) (lf 1990885)) (lf 17248952513)) (node (node (lf 14832345237) (lf 113262583201856) (lf 14832345237) (lf 14832345237)) (node (lf 50033081278475) (lf 108858027147334) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091627) (lf 945857082321141816) (lf 139104396091627) (lf 139104396091627)) (lf 3350935)) (node (node (lf 7181131819) (lf 909801897895477256) (lf 7181131819) (lf 7181131819)) (node (lf 1728595) (lf 1099008066416705644) (lf 1728595) (lf 1728595)) (lf 13724936101522781798452) (lf 3178857))) (node (node (node (lf 13758505099) (lf 105563585773596) (lf 13758505099) (lf 13758505099)) (node (lf 134702322458773) (lf 1062939679261450276) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492372788972978204) (lf 1062930883168305172) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 17249050861)) (node (node (lf 5838921751) (lf 1966192) (lf 5838921751) (lf 5838921751)) (node (lf 138550948823196) (lf 1098983324385181746) (lf 138550948823196) (lf 138550948823196)) (node (lf 16443613413) (lf 945847186716491814) (lf 16443613413) (lf 16443613413)) (lf 3440913)) (node (node (lf 1564827) (lf 119860592590926) (lf 1564827) (lf 1564827)) (node (lf 1053955576194228362) (lf 1004421477716131914) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 110620845065368920025317422) (lf 1098979471933636664) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3227975)) (node (node (lf 11142328850567594852366) (lf 1004393986301149204) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 9002758780282980319240) (lf 48934106587207) (lf 48934106587207)) (lf 8121147447) (lf 3195253))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 11745419407) (lf 1004400583371014164) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 9002812823478508863496) (lf 119311441748167) (lf 119311441748167)) (lf 16712130743)) (node (node (lf 13758603397) (lf 8855364982673246896156) (lf 13758603397) (lf 13758603397)) (node (lf 93696104730989123407757334) (lf 860280998456541222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766861) (lf 8707854076080038838292) (lf 139103053766861) (lf 139103053766861)) (lf 16980484317)) (node (node (lf 14429905047) (lf 123159932829786) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 891813887665029176) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1062940778773151782) (lf 7449944167) (lf 7449944167)) (lf 3277077)) (node (node (lf 8191210140627507527822) (lf 8043744299713359953998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132727140427) (lf 1062960575552520266) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943823) (lf 118753162035268) (lf 16040943823) (lf 16040943823)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 11289668611578937106450) (lf 105013293416468) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8120901719) (lf 1062924286098735112) (lf 8120901719) (lf 8120901719)) (lf 136905775554777)) (node (node (lf 13892722831) (lf 113261777895476) (lf 13892722831) (lf 13892722831)) (node (lf 3825655861) (lf 1004418176765280294) (lf 3825655861) (lf 3825655861)) (node (lf 778319) (lf 801730898994544676) (lf 778319) (lf 778319)) (lf 2056415)) (node (node (lf 6107127819) (lf 123156980039726) (lf 6107127819) (lf 6107127819)) (node (lf 178125984538628) (lf 1099000916973879352) (lf 178125984538628) (lf 178125984538628)) (node (lf 1621357445551800420) (lf 7969822200036403380274) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178789)) (node (node (lf 15101075617) (lf 136354475212896) (lf 15101075617) (lf 15101075617)) (node (lf 44535523139655) (lf 134155384815696) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194349) (lf 134148204068944) (lf 16175194349) (lf 16175194349)) (lf 3277139))) (node (node (node (lf 9597689991) (lf 8264952072126085890064) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 828752497765449764) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 6789167512429386874900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8255266907)) (node (node (lf 10805715081) (lf 1523770) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 891806191083634730) (lf 136352328261814) (lf 136352328261814)) (node (lf 9445746397716005191840) (lf 1062939679261229092) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 8657969249)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (node (lf 15503909063) (lf 12818645060) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 101160439021624) (lf 16846250187) (lf 16846250187)) (lf 3195187)) (node (node (lf 100617059360903) (lf 1004384089891045384) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 122610311299164) (lf 62128917192783) (lf 62128917192783)) (lf 16846315699) (lf 3277149))) (node (node (node (lf 5033385995) (lf 8265105194513416765456) (lf 5033385995) (lf 5033385995)) (node (lf 134702322573477) (lf 1004418176631062564) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332555816989) (lf 828743702276407316) (lf 53332555816989) (lf 53332555816989)) (lf 14020102025499227619420)) (node (node (lf 3556941843) (lf 131955086458956) (lf 3556941843) (lf 3556941843)) (node (lf 16980123835) (lf 1004411580500721714) (lf 16980123835) (lf 16980123835)) (node (lf 1876069) (lf 801731998506172454) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 778263) (lf 113263388508236) (lf 778263) (lf 778263)) (node (lf 12175328519692063694858) (lf 1004423676470984774) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 139104396091597) (lf 1098979471933440056) (lf 139104396091597) (lf 139104396091597)) (lf 3506497)) (node (node (lf 129205167055019) (lf 105012488110088) (lf 129205167055019) (lf 129205167055019)) (node (lf 1522279352254488594) (lf 666607517010395144) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 139104933028069) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 12953444497) (lf 122605479165972) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415255) (lf 8117396129536604045320) (lf 135804250415255) (lf 135804250415255)) (lf 16577781943)) (node (node (lf 112160656195722) (lf 136349911810076) (lf 112160656195722) (lf 112160656195722)) (node (lf 101717107859607) (lf 828753595129593894) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890863261) (lf 9003074038853966594068) (lf 123709890863261) (lf 123709890863261)) (lf 1007727)) (node (node (lf 2214764553) (lf 136355548954736) (lf 2214764553) (lf 2214764553)) (node (lf 1564855) (lf 101161445752888) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 828755795293700138) (lf 7449927751) (lf 7449927751)) (lf 3424537)) (node (node (lf 6509830173) (lf 8855446074954330406990) (lf 6509830173) (lf 6509830173)) (node (lf 59929625469003) (lf 1099000918181838922) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 134148203872324) (lf 16040714415) (lf 16040714415)) (lf 3342667))) (node (node (node (lf 1220741) (lf 98965710602256) (lf 1220741) (lf 1220741)) (node (lf 100617462112403) (lf 1062972117538930708) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711885015) (lf 6567779561946705330196) (lf 16711885015) (lf 16711885015)) (lf 141303956283577)) (node (node (lf 13892706439) (lf 131953475846196) (lf 13892706439) (lf 13892706439)) (node (lf 4362543157) (lf 1004423674323501094) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 801730900605157412) (lf 1827023) (lf 1827023)) (lf 2023615)) (node (node (lf 12550643867) (lf 100067638165556) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 111057050353732) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 9002839868166017318962) (lf 1925227) (lf 1925227)) (lf 3326245)) (node (node (lf 12080947332) (lf 8265123247394833252438) (lf 12080947332) (lf 12080947332)) (node (lf 100949364644900102929432590) (lf 115455701016658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 1098999263142936668) (lf 7852679251) (lf 7852679251)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 112159850332176) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 122606552907812) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139035) (lf 6789203541226405904404) (lf 138003542139035) (lf 138003542139035)) (lf 16980599003)) (node (node (lf 5570453523) (lf 112163071557696) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957909018) (lf 945849386612178986) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942181) (lf 990882084149657636) (lf 942181) (lf 942181)) (lf 17249050865)) (node (node (lf 14832345243) (lf 123157516910646) (lf 14832345243) (lf 14832345243)) (node (lf 14564253833) (lf 129749620613188) (lf 14564253833) (lf 14564253833)) (node (lf 7584194667) (lf 1062950674377506872) (lf 7584194667) (lf 7584194667)) (lf 3424567)) (node (node (lf 126455515504774) (lf 1004393985495842824) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750395921) (lf 1099000919389798492) (lf 53331750395921) (lf 53331750395921)) (lf 68727597867123) (lf 3490145))) (node (node (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 16443187381) (lf 990896932388569124) (lf 16443187381) (lf 16443187381)) (node (lf 68725987057741) (lf 990873288056537108) (lf 68725987057741) (lf 68725987057741)) (lf 139105067180253)) (node (node (lf 85771907383428) (lf 119860592590926) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953493661) (lf 122607492530226) (lf 12953493661) (lf 12953493661)) (node (lf 7047258149) (lf 7969822193439333613606) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 1319067) (lf 119860458373196) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 1062972120894373958) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080994218402152652) (lf 972878681561825336) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3195205)) (node (node (lf 128655344099466) (lf 1062924286098661384) (lf 128655344099466) (lf 128655344099466)) (node (lf 133605361344659) (lf 6789140484234552836104) (lf 133605361344659) (lf 133605361344659)) (lf 1135043461982863588) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 12886327440) (lf 1004413777510744084) (lf 12886327440) (lf 12886327440)) (node (lf 9076798002144061571270) (lf 74772159954952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 70926621122665)) (node (node (lf 3154255887) (lf 100067235512366) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418967) (lf 122606687125542) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008927827197264028) (lf 747687703466000420) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 115457138689183988937637950)) (node (node (lf 5973155861) (lf 98967723868206) (lf 5973155861) (lf 5973155861)) (node (lf 1441222253865320504) (lf 105015709335608) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577781959) (lf 9002839863767970807850) (lf 16577781959) (lf 16577781959)) (lf 3490077)) (node (node (lf 4362346513) (lf 123159664394326) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 122610042732624) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856913489) (lf 1062958370958999622) (lf 62129856913489) (lf 62129856913489)) (lf 3178833))) (node (node (node (lf 1006706695) (lf 1179664) (lf 1006706695) (lf 1006706695)) (node (lf 837769598330101906) (lf 860278799299035172) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51133398278219) (lf 8117306064141126238228) (lf 51133398278219) (lf 51133398278219)) (lf 1153058410315284664)) (node (node (lf 44532435656713) (lf 105565330604086) (lf 44532435656713) (lf 44532435656713)) (node (lf 106115288719541) (lf 1062954526560845862) (lf 106115288719541) (lf 106115288719541)) (node (lf 106389051217826615441096736) (lf 828752496758816804) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 9445859000902036996286)) (node (node (lf 12550627467) (lf 8265069185507607035956) (lf 12550627467) (lf 12550627467)) (node (lf 1468229559387799623) (lf 115461539381316) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7449960491) (lf 9002920932959310135346) (lf 7449960491) (lf 7449960491)) (lf 3326247)) (node (node (lf 125356406513796) (lf 122606552866852) (lf 125356406513796) (lf 125356406513796)) (node (lf 131405532717199) (lf 1098993765584724050) (lf 131405532717199) (lf 131405532717199)) (lf 7718199347) (lf 3227993))) (node (node (node (lf 13356032135) (lf 8043708236831480463376) (lf 13356032135) (lf 13356032135)) (node (lf 12416622771) (lf 909832139095752740) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675210) (lf 9002812830075578630164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846250203)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (node (lf 16845856947) (lf 1004423674591936554) (lf 16845856947) (lf 16845856947)) (node (lf 1594336947366314084) (lf 8707836070477622345764) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17249018081)) (node (node (lf 14832378013) (lf 119859250413626) (lf 14832378013) (lf 14832378013)) (node (lf 1769608) (lf 134155384815684) (lf 1769608) (lf 1769608)) (node (lf 7584194637) (lf 7969903268128231079992) (lf 7584194637) (lf 7584194637)) (lf 3440955)) (node (node (lf 3154468875) (lf 74773166587912) (lf 3154468875) (lf 3154468875)) (node (lf 12396644407632502292496) (lf 134148204068959) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 112434676557187077582389300) (lf 3260771))) (node (node (node (lf 11476885643) (lf 1277980) (lf 11476885643) (lf 11476885643)) (node (lf 12148056213) (lf 90166933577764) (lf 12148056213) (lf 12148056213)) (node (lf 12839492374438441861196) (lf 9002920916466635718676) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 141304224719069)) (node (node (lf 98966516703364) (lf 1753174) (lf 98966516703364) (lf 98966516703364)) (node (lf 105565599989916) (lf 1004423675128807474) (lf 105565599989916) (lf 105565599989916)) (node (lf 7852564549) (lf 9002839861568947552294) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 1826977) (lf 8265105227498765598796) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 122609103142986) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 8707854095871248138296) (lf 7584211023) (lf 7584211023)) (lf 3342661)) (node (node (lf 20133543972) (lf 738671709124853780) (lf 20133543972) (lf 20133543972)) (node (lf 133055538421906) (lf 6789149491433807593480) (lf 133055538421906) (lf 133055538421906)) (lf 1135041812513980596) (lf 3506545)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 131954281660560) (lf 1004418175557320724) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 74773770665992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926621024313)) (node (node (lf 5301985295) (lf 138550143057966) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 105014501179430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 765702101975515172) (lf 1826911) (lf 1826911)) (lf 2105567)) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (node (lf 1581217) (lf 1062950674377728056) (lf 1581217) (lf 1581217)) (node (lf 66528037642343) (lf 93465468338218) (lf 66528037642343) (lf 66528037642343)) (lf 3440927)) (node (node (lf 12953329821) (lf 123159932829786) (lf 12953329821) (lf 12953329821)) (node (lf 15906480331) (lf 14966128720) (lf 15906480331) (lf 15906480331)) (node (lf 70926084153425) (lf 1062968266563715152) (lf 70926084153425) (lf 70926084153425)) (lf 3342673))) (node (node (node (lf 2617368583) (lf 136349106503696) (lf 2617368583) (lf 2617368583)) (node (lf 1089973376620322962) (lf 1004396186398179364) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398212635) (lf 6789149498030877360148) (lf 51133398212635) (lf 51133398212635)) (lf 1153058410180837560)) (node (node (lf 1187983) (lf 123157516910646) (lf 1187983) (lf 1187983)) (node (lf 105565532897460) (lf 860285396771553322) (lf 105565532897460) (lf 105565532897460)) (node (lf 141302345474265) (lf 8707691955289546227748) (lf 141302345474265) (lf 141302345474265)) (lf 8658067521)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511622) (lf 122610042732612) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726091) (lf 9003001997752602951730) (lf 15906726091) (lf 15906726091)) (lf 3359023)) (node (node (lf 56628540137479) (lf 14966128703) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998018190) (lf 1062968266563772504) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443662515) (lf 3440987))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (node (lf 12148170917) (lf 90166329475108) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956382669815962) (lf 828743700665794580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68727732084845)) (node (node (lf 14161240211) (lf 113263388508236) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1004403883919212594) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 9003074047650059616292) (lf 1925351) (lf 1925351)) (lf 17248821441)) (node (node (lf 1810589) (lf 117660629778496) (lf 1810589) (lf 1810589)) (node (lf 12175328519692063703115) (lf 122608834707526) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 132507057873101) (lf 972878680488017976) (lf 132507057873101) (lf 132507057873101)) (lf 3375425)) (node (node (lf 32438747488267) (lf 1004413776705437704) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026216531) (lf 6051198663690790535176) (lf 63228026216531) (lf 63228026216531)) (lf 13724936103172250566708) (lf 3211625))) (node (node (node (lf 13758603403) (lf 8265006121918684200988) (lf 13758603403) (lf 13758603403)) (node (lf 9002839869819446395028) (lf 1062972118612672548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492374438441746460) (lf 1098959680724140052) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 17249050845)) (node (node (lf 12282159251) (lf 2031736) (lf 12282159251) (lf 12282159251)) (node (lf 138551351476380) (lf 1099000916571226162) (lf 138551351476380) (lf 138551351476380)) (node (lf 15906676901) (lf 972868784883367974) (lf 15906676901) (lf 15906676901)) (lf 3457297)) (node (node (lf 1826971) (lf 123159127523406) (lf 1826971) (lf 1826971)) (node (lf 1053962173263995018) (lf 990902975072010314) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175194347) (lf 9003074058645175894072) (lf 16175194347) (lf 16175194347)) (lf 3260743)) (node (node (lf 11142328850567594819598) (lf 860280997248581652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 6789167505832317108232) (lf 65426781003847) (lf 65426781003847)) (lf 7986667575) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p25583 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae37c806a80171bb400546e98dd2002a370c6e100150b3e18282ce85a30c14168444589461112201c4a50805101625284048763129c1d843af894e0eba25cc4a1097112de25084b69d4312ac7504e9f83363a7a07bc4ab01ed132e25484ca9c6f146c71b4e4b8332392a6d9c6cb1b650fe62e483f89c4b0c147124dbb891636ea138c03304e10836188820c88af12ac22b43bb895e0eea1dcc4af07710efe25783be853b0c3c14e42a1861e0a82151c30f05450b8618682e0883f12b420f441d895a107220dc4ad08350a6e187829a853f0c3c14f4417895a105a20cc4ad0831131e25484c688bf12ac22f445b8956116a22cc4ab08b11176255845c898b12a426244c38952130a264c4a909913ac627f8e2684fb140413e4df7895a37da704c30f1c1139161148e4501d53abe0ae80f08e1f202c3874e3b8a3638ea756c02506551ebe3e887ae8e9f202c3a74eab8bb60cac3ba88009d53080c03a81ec9d4f1c244004ea58a3218da751c55d0ac61392750c13901ed02b602b851b069902a605680a900313a7e25086cb09713a7626c81b28e331dac38c4e8983363a2225ec4a109793a6e2c0857f09c9202640588089d330ad415688b69d2f063474488fa9d2b012c749c02b00b93a4634d86a30d113a362e48e8c9d1f12b4306834708393a3607083f49d1739dc2724e8989421b2c25c8e2906353a1e0178dec9d0b00b4025805c9d07236c15588c29d03035c1fb4e7f805603bc73ec01500b939ee25684a9086539e625584ad07e139de28c85150d6d39d606b83f49c471b3c7114e7389fe06ca738c7e30deb1f2437a4e6f812e07fa736c54b00f207ba735c4ed0a5139a62c6858909c9132e36d84ca9ccf13b41954e65806603b2731c6a30d3218f23bac7c90ee9398628085f08e131f243844e5f806206ba72ec031036d396e27e86830be1396634285f29caf1ddc385c75d0e1517e628d85f89cab1aa435286a303920a8c0c0820c877b12a405383bc9ca71b7c2644e518af20c2404b81fc9c9f15e42aa85a29c9b1afc18c4e4b89421b1c1e984ba84fb09f40da4e498726391e27983289c8b1d143824e43895e12b41a64e418dbe39023a2c8110e8906d601981b49c8312a40d384ca87f303841fc4285860e0a12379c6f30edd36ce1818db29c7f00841944e3d80a202c41a64e3b80ae38e610481ce9c6f0a242fc4e3580e60dea719c4ad0202006409581868e7f208439f4e318f961c5640c87149bb337643c9464b8c9a024e32584e4811f023c00780929c5f01cc1be4e2d82c602ea6edc4af0162376a715c07306fd38a63b387cf8fa21f3a713c031036538963248129059d196618686591c4715fc35b4e2189560c3432d86b69c3f16e427286030be9387612680cb01d5385e27781ac9c2304cc00c4e0f80b61ca4379c8130de51b8e3718d6e9c1b030c02e4e0381aa35a6017815901d91bae39686eb0eea0caa693c76d065518fe0fc80b5043518ee31f869b0c751b8e1ab8d491a4e1b8c7064d538ef21db2371c6e30f0b0e146af46e39a4e380c6b98d530b5e35a426a805f002e139c26e83250eda1b8c3c28365086a0fda6a9cd531a92349c1c1800f00e6030c6ab80930716057c6b64d539a92349c02f80170026139c26c8b13064a1db437187850faa01cc0388d571a2214e426b836506c6143421a83a519de142c6a9834d09ba13640e883f71bed349e7018d731c22385c65c8d271c1e3522693c2550496318c693802b01aa0062707ce1d0e5a1bac3ba8e171972009c7074e1d9c2e32e401384e70359386e01480c3011938663ba86eb0e5a06b270bce11018600b402e4e158ee21f9e40287e69c27055406080889c230124023800d16222c4c061808902aa052c0c34e0f89ce0caa705c4db03d9380e27e8d711c16380c2808cb91a92009c27e8d7109ce136c5888b1303e634440f681ef04060b4c69381ad04820924631802f02b23772701c501197213f47018d709c1b01cc6ab4e0b8e5a1bac3ba85011972352401384e706520e4c6af46e78dce1ffc2ee4e098c22041c14f4e0785a608f2702c78510221db2701c1f300e23442700c15b01dd37fe27b8dfd804a0cb26fdc5c70cb608f26fcc0cd01d537de3088107083537d62d78df3819a0f9a3dec72b0e0f1fb4383471d888e05b43de88190e3937c607d85fb023a18946f7c7110fa2203207bc64f08b503c607b801101e137b603880889bd712a42654de981a603b26f3c54b00f20df26f2c5db09a614a26f1c27904d631aa6f0c27904be315a6efc071040207b26eec0ed002e034c062808881a7034c06881869b9f14346ea85290e63373c3984ddb8b1e0ef26dcc2691b711cde25783bc8ddf1bbc39b47818f921e026ecc8210fdd375e40887848ef31b8c3bc4dd58002374e28681c09ba31de46e7c8110fb9373613d80f48e73204439c4dcb84da372618e82c88f4f1b9c3d34dc780023716285833a8fbf14a4372c6e50fbd370e13b81ae8e971b9c3a5477b8dca1dea138c271035d37063c488050f491cce40987328f1b1bac3c64dbf90221cc237fc7cd0aeb1fd437f41018202041400c45718aea136c2b84dbd820603fc00c4dbb8c9e04c422d45f980ae07420b4c16902c6191416886690ea6208440a431b86060c6a2f9c5f909ba17ca6dcc0d51b6f16fc11d4db585120b0a6d9c19b0631) (q (ReplayFast.packedGroup 6 0x6da7b5cf5d049a2a2a7b4cabb061a0c3c1858f2f1ed62a2c1238a911ed20b027bacab109da2a527b2c30f06160afc7b24f738d060be27b8c30d061e032406582371515087e05a821e9ecb3d941858a911edf0aac4514f6d861e0c2c15f4f6b95760c3c1858ab11ed222c4160861b15213da6350830f0d5e0c2c15f86369ecb3d74545830f06163d9451b8f6784863d8a7b2cf5d15160c3c1858f651576091c7b14f659eba2a2c187830b04fa27ec1228f63857e2a427b0c02d1ebf14040db4f5d861a0c3c11c82371e5e13742df801113f606dc55d8255146d3d6e18783110096072a201c42708053d6618286450fa93d5e36485c7832e3b822e1c5c70b853d5662f8d6704aa32da119c23301c616f413f4f538db63af21d6c19901320eb425e4f51865e0d4a7a7c13b0cb6116a7a6c0a101460062246c6d10919202e405873d8e7a0c627a5c1a70fe512ee35e846509753d260d28dea9e1306641e48f089e8f11cc0a2440381f617ec2014f4588e624027a1c4fb065508be6de8019045e0a7a7a0c46d13513b0e0c7812308ce3b0c25c4287855a03e42fe82869e7f109c4cb4f3d826a006278fc107083d3c563218e4e936b065408e49938bf6188a06fc0df01b6061a4c8c0af0b063c52435c13106de1172434c1ed0b0e3c7a42dc85b136a21ac1e4899290b7216c1e983cb1321216e43483c710b53cee2c780b1077d3ce63aa87609e4f01c47644ef99e4e0ca2764c54103d938b60cd8ec88e2f062c38087171c591bfe04c818b07923be437f80ba9c671b1c0cc8e329e0b3c1405d4f378052022279ac4fd0be13cce01d81c29e63137472e4dfb8a9207ba334c6430cd11e5611e8dfb0b92116a1d6c3ad0f2a1f32797c0d5046d393672686669ca30644719416983aa05a2727c6bd1c9d1d060ea8e510e820b421b8c37102721172796c3691e551c3638681429e571a6434e845d02f61cda38cc71902891d063aa8740903b0484322881d028920462aa83d310213ca601780889e4f14a4792c6e50edd3bd60d08ef49e47012402e4f218e1e1d8c18c4f1f8a961cda78ec5670b553c6e26d84e30be93c6628081b09c1706bc0d8800f1c153c5e01684ff036d3c561a283be891b12342644f138dbe069c788c3a109913bee37f8efa9e1f06842478ef49e1b0c6c785c1450e2e1d9a784c0990175087e2c9821e9c6715dc04c870289231b44248412d810238ca095c12b025a0062783c18705260832782c5750e3d3c0e30486b68b87170c35b41fd8af607f2780c5291dff1b943944efd8ece1f3c25e4eab9d5602ea77dc09701753be623986bd09753bde090864505a13bd636d84c89de715040f54ef18cd23bbe3f587609d83066c7604eb39d66168a776c6d1091a3af237ec11d0e1e1bf2775c09703aa02ec7288ee98e7e1bea773cdbd05413b962398e4a9d6f196c22f4e4b831e0f4c7258eb70f9a058c2ba80ba9dc717fc07e84049dc30c6c39e80ba9dbf1fe42d1481d8cd21c6638c881c9dbb0d0c2724edb86d21162727ce4f097538b671681449db303ec08e4ecf89fe06c2762c13108b93ade0c78ec4902b0da46ed48118d763b3c72547ef8c8a20442bc81d50fde1cfc3a98eb703f905a6322866902d2205439f81fc9daf068424784c89dab04ec32d845c9da70d041df86ab08393b460c68ecc9d9f1f2c3e687eb0fda3b2a766c6c906353b2e334868f0b453aee2c285aa8e7b1c043b3449189223aea0fbc31b03ee1cf43b24ec98d960c6a763c02d036d3b167258ec39c620512760c6cb063638a425d4ebf80e602423fcc7690ff13af60d284c88e1b1c543864eb39d6612f275dc1a109911c4638887669d73057c2644eb782c60b4275ac4bb1d671f3c3fb4eab8f261bea74cc31d05fd3a0e3d387729cdf1fac3ec4e538972393e3348e4d8fd61f2a711c1a11bd538763ba87209c2701d403c87368093011c02481868dd31ba43904df182da1f5a381c0bb0b461c0c3fc4de18b060efa6eec0290112349e009805c904f13dc75548258b0616aa411c3410839208601681ae903f03842e4823c81eb003400a80f4903313dc6934817805e3772409c4271be1204635d8e4e9017062c05c48058042399a326c64d1c451ffe1848e6e8feb3a6474147f38952394a3e8c3031c991f260148e128f83009470e476b84ee37820fec30903f912ee25084ba850f0c1c14341ff861207fa18cc30306310c5e1818316862b0c0c18a44478946111a1d6c4a707591c6e3b5871a8ed31dac3b4475b8ed61d6a3a1c76b0e851c0e3b5870282db1f440b647178fa21c5a3aec7d10f811c063e887008e231f44388400b8eba002a397c75d0e5d1bde3ae86f68e9b1d743a646e98f921ba23d4c7c90f5101ae3fa806a8fdb1fd43f947958fea1e5239ec7f50e791eb640587ac8fd7206440b479190321e423aac8190ea91cee40c873a8fab20843ea46ed90421bb23d5c8210f551e4e41087928ea720843a947db8fda1ffa3e3c7ed0f8d1ee63f687b88f8b20143e2479b900a1e6a3c4c8050f1115f6409857c8f6b204c3da479990261e62392c8110e491b8640886e08f4320443d04697904e1a5a3ecc8230d2d1f5e41286968fab207c34b457d8fd615f226bc7d709ad1c963ea84d68e471f6c26b47218fb2135a0b6c72302d91c7e390816c8e371c940b646f98e3e05b2376c71b02d9) (ReplayFast.packedGroup 6 0x1ae5208915050601ac26784f309ee29ec5408111048a04344fa4111861a0c2c34182f905f609ec09f89f501960094722406b94822454141830f061601ac4fa810d125e252415a827b1482043448a8283005e2a042d885db02b21fec0778745019208a2086c30d061609047b8406b9482091401280cb122a0a0c4dc8111022e04340898a69139229741a78a51008a2454288830106561db43bc8dbf0e8a1b8419d81c5044e04941d383ab03be01ac38f41f18dde1dda0eec1dd124607c435a826315011ad60ee8ab11246204c0f8824114961ad47d589f5061a0c3c11f80110192005c53185af0f523e942ed47a9804a2004384877501d637fc09f838301211ad65588a630b5e09042718a8714761ad453d87a9138a255c2ee87fb0f420f9c21a8e2b14ae14e449249579562298c2d784e3150e28ec4ab89c587060e841cf8a6f14ae01a429c843707ce37041b249578cba2b6a492c9150e4a143453a46b58d6a1ea67dd87a88d6b1ad43d4c26113e91ad62718ab114c616bc12087a91002177432e86b48f5316bc3d446b5861a0c2c3318f7f14dd07c6558830d061e0c4418582370472005c27185bf03e228ec17c8a630d520c3435a86a106220c2c17b815f1b7629bc34489fb14ae10dc4ab81d512491ea63ba87a9070637fa3d4c7a90eea0f9c6ff8435071a38ac52b492384be3dda409c81309d613dc5a3481383ba204c2768bd509da0c3418785bf0472099c53a48138446292c7b5826716a507760d58faf03ba248a406c011002e0232154c0130119078600880170115077615481dd144e07840ee811310191d76343857283c3078415481dd138a2c5c0138ab1102627045d68bd504aa1d724e2c0b5122a030c4e289d580763eda409c30d061e16fc12e8238901b030c4f341e1855207745588223137a2cdc505802303c2248c59689d50ebb06b42d780cd122a0c04393872d0e561e8438487db07ca0f9c6fc85db0bba109c2fd80fb0c8611b409181890d721894409880d00761d740b686e100c6111a596c2231ed62d4c12e8b0113ab044c06189d483c3090412a8f6a837b06f40f0872485530c3c18682a895b713742718572950f0c341888f968dd700bc70041dd861a0c3c0ee82a984c23cba10fc61b0bb5077610f81dd004e2454286830f06161bac4e2803b100a1db43bb876f1b7e1cbc37281c31c2e39ac15482410c2a0b0c50446eb804e2454286832b0ede1b9454341dd843e077401386eb1c2d2a1e7e8852683bb087c01389150a1a0c3418783110482095411b8239002e16b427185bf03e22b6c195876d0e4a07640ee891e843f088c186830f043e09047978f6b04aa282a10fcab1166e2454286830d061e0c4410f82371e5e08e40648017141616b4271802303e2385c56187270f421c941f385350a7210d45a68b2d13f70e7c543421f843e385c01182611415087e10f89d506220c2c4fd4fd18b260c4418580c30439087e39486e50e5a1bd448a850d06220c2c01d801f043d3f3e285803d0a4e016c1e5833a9f8b00f47e24fcd8a163f2e2cd85269f93016c73885269f8f18842944fc5874e0cea7e1c50b0a4d3e9630a8fa49f8316f41fa4fbf82b202427dec0b501153eee06580cd14822ac45314fb984a206b27dbc02106561bcc02d47818f021c827dac76f0dca0ab47354fb389be15ca7d8c00d03653ebe7d784ef09da292a7d7cb4709f629d254ac4fd0bde138c2b54915952a24527d6c4d909be15ba7d5c30d061e035411f4def9bde046a7d4c53f1c5d3e9e27e86810bdd3e96187830b0fea0b1c5224f5b8fb6176a54aca951eb60d4a7b7cf6f11413e8e3ba88049f3b009c7ce81ac9f43186c45845f189c617c27cfc6830bed149677f85249f3b1ca43728f669f37009c7ccc6eb03593dae186830f16a63dac5704f9780e207c27cac6e50a4d087e02d821f0a4d3e4e00f824b1c2d3e4677f85269f1f14d43924f8d8a720d8a7c5c6e11f131c9c0d64a9f89d6093454f4f7d8f4e1dfa780c4ef1e02385a556c4a7013e05b254fc5b11ef92a5618783110a36015c0e94a878a7e38aa48ac915152928de009808a92470c441858216922b2a1c556891507222a7a48ac923146e009c27d89150482386670c832c9f0f1cbc0d64f858e5a1dd419443378a160cda7c1c4491c552ade034853906c92a1e4918a37061a0c2c4a98a8703e62adc7c0c6871eff057c17d4f758e5a1cac38487db01d6177432e8f749efb18642ed4f75827e0c3418582fa957716f42f74ab1861a0c3c07085c9047d2a4629f856a8e871d0c34b4a8b8a0206ca4fdc0c3042d254e18683111e31248e7be8a91122a0c3435086af06220c2c13c8abb13f62ac431b861b12a6248c0ea8a8703d607a426d800f036527ee558891504ee27ec13c8abb04be2a2c7be8a91048213ac7ba4f7d84d624527bdc2191d6216aa7bcc30d06223bca7bac5b101960aac11487450ff60ad42ed4f7182b20bda7b5c5bf04713da630a82c28f7b1ef40d64f678a1639aa7b2c4071ce93d762db80cf07c924ae01580d701e524564958a8b1eba24527b1c5db125b1f6c395492b925a28dc187830b1ece245618783111eca2454186892b03aa2a1c78cc07103d124b678c8f7715163dd47b2830f06162aec7b489fb1ee23dac49685b104521d143fd85db056a3d8a7bbc30d061e08e411b84dd0022))) (q (q (ReplayFast.packedGroup 6 0x2f6401f83831696215427b809d170a2f4c1c58bc7092e125409f815b0cba28a40128bad04ca2ec41fc8e7915f216b475342658b5e37346fc403f807e2d2a031c425134d00fe01f806304e22c6a031c063177a050634f86ad054a2c52031c03f004e29e40128a2917b213dc34f86ad084218d419287730fb609c458d861d00c6056422240638bb622c42d8826515f100fe5ec84f7065a1dcc3ed803f0b5e050403185d50bb6090412a8a790f7e2f645e386631d9e2f4a3dfc65d0eb712a4255815f09311be6221839d170916d678f8ad880c72f6401f85af09ee0cb43b687a1028203346e083e48017018c020800a828312a425681410c2a39ec5de825b88523cfa0a0ca2917b200fc2d7814109ee0cb43b987db0baa176c120825b1d5e2f1a222c241048e094458e425b886e198c5c28bd3073e2a0201fc14117b213dc19687730fb61db43a28777137e12b424f84ab17620fe457c8f2f0b621c2c27b824d0f82032c2ee85db0312048c2da822b045211b422280f90f7e1f0c3a7875b0e360a1c01f8ef682832f6427b832d0ee61f6c3bb870b0eda1d144df84ad0956096c5d883f915f216c47b58bc715ea28a412687c10196176c0c4814104521be423985dc8df312a4256849f095612bc4d7898b01fa100c04d87ad0df13dae5ec87730fb61ddc38584f71ed6197425684ab07f22be42548af5093228a409f87c09ed72f6425684ab07f22be42d884a90baa18544ca84331ed5370630a84271b81096e5ec84f7065a1db43d085af07ce033451480c907c21d3457c869f0d5a12ac4b78f6b1cf618dc12d80f1010e03ca7bbc04d1c851b9e37387729eeb13647d94bad848209545d64ea7849a12a425583a1092a125c5a5865d027e13dc2ee8ea70f813dce25484ab0d020e8424a4f7185062be27b5c4a90956267c34f86ad177a18d421189a29e5f2bd45144b87895a12bc5de891f170d3c7e25584af00f2152c1c04f0d8b7e08f2770c6850931399600980889cbb0e9c5cf409d90aa0e345c2409b813602743704e51895a12ac1fc4e4585a60bda700c0d501e5373675385dc9b8339ec5de4be18792066404c8ee097ab16fc2fb4b1d95f22c7453c4bad9d9e29e25c3c3fd16d52d4e5148e5d16a507f604f81fc96a7093c53c496984fa29e2138c027004a29e41388a2890cf1ed43b74855895612bc71a4851895212b4257896910ce21441e0885492d312b42578b5307920f3c4b44b53895212b42578989078a25da5a3c6c9062d199e7778666966f0c746da4b2d895212b44a1c429084e250a57ac4ad09562bd258ec0d51cc92c5631b8e7a95f716f473c4af581ae0fca574c61508652afe0168e72956309540d64aad8c2a39ea543c76f0dca1ddc37b876d0ef2142c7e789e7007a149c728805a836b13fc13b81b4950312ac2578a7b8a7e0de253ac4a909561a1c24a45b58b6a19141154a6f8daa18f2534cf250a4d298e06f83f494bb0b2c0f74a57808a0702528ca51049609345ef4a5197c209545f64a418d5616aa51dc619085528ae3278456944f149c2c9856e942718342724a0b8a7e0df2504c4df039d28162a5837e93ff143401d81c093eb0bb411e49ed8496314a4f3c50b007a0cea4e4c50b1f89271614481d092af143479949318a1614a2492c6111e3d247e1a6804d06ad245e00b8090902713ec01381ac844b0c341858f8083770c34185826f1ee501ae0dd8a0b00d6077457080cb04922454186881305062c0448b89570b6208945a9826f1261245e0ee8ae1122a204c1418b01019609241868311122e247c1378225124a2d4a4abc95315860c344928b5304de07544984925804613e4492481392a6204c56141bb80d607740dd494784de17ca492cf750359248e1248802837b1bb43af418d831a3c320ddc95309f6009c0dd8abf13fe09247cc41bb89f6009c0dd81bd140a2bf448cc2551f3106f60dd81bd100713ec7cd41bd8496092451841bb861a0c2c0de81bb140a200c12081f305f21a0c5154803922a0c34188881305062824137893103aa245a0ddc06909f6009c48a830d06220c2c0f988030492032c40982830376245c1378b1d0d060bec09f815f01d62c54383838b0ee60cb20ddc4fb004e06ec7c54813861a0c3c188894703aa2462401c4fb004e0c341858afb0d060be417d824102be2bd41c58e18837b06f45748a130492032c40181f3170d200e27d8027061a0c2c3418802837b01cc0f987a914562bec27d80270492204c0d687270e5a06f43ba826f05ea0cb458e8113070627b401480909027032c12484fb004e0c34185880385f604fc3dec7bd01d51ea634187088e9b033c2db83e68e3f2ab43eb471389fa17da0dec915061a0c3c188892f1262245c11281bc8e1313f41cf853f0ae51bbe31885f28d6b1da440743ab873a3e0a180c22b0e9a1c8a113c6c50c46203c3b4831880d70774525806b148a29047b6830d06160904136826f13ea2a0406580250b62089c400870901d604fc18082fa844f13dc012830d0616177432e82fb027e057c0758a6f0e0e1dcc113832c86032a042d884f7004a032c12089b9122a0c0432e85dd12a61fec400880314761d143848775045208ac075832d01f20b340c4803f0dda1c4c0a282278722297201fc061007e002a0efc0d701dd071626d812589c617ba088c27b0be50436017815b1b99) (ReplayFast.packedGroup 6 0x2a324edc4ad095e2a9c0568b60939f12b425789db015a273a501c33301aa09046b449eb863a0afa4d9c4ad095e2c240568a92887700bc0ac8dec84d336fc378409d895a12bc21d4063866625a400584ab15ea027453389fb1ee6296c5278a7309da0e2c192876d0f42018c1348a42934301c40f64269866609a429b494b8a82377a499ce0315ed1d1e3188e7a813b0274399c333048211060ac80f084e31bdc3c1409d8666002c399809d0c2a2bd425589fb1ee62cc459d8b45086e09c42208b3515ea2cec21b8183095a1ab425584af070e0e9c4998b2b04d209d40568ae505462c1454b82831295110625589fb166210dc13384ef070614a43ee87e51bae1e8439781ad000600141b284d507cd09c625584af12f902763998615001612ac4fd802709de06b439687290eea1b941948529070609c4220838b01391cce00584ef1f362684199800b09de2bd40c186ad04ce2cec54b89b305422c146dc8ae50b6e033c14182290e8e1d2c399872b038600040d649b384ea39ec4588b2d167d26861998af513d62cec25784ad015a27ac4d084ab095e27ec5988b05165626cc1d08b45166a10dc1d388ee93672cac25589fb1662002c2208b45086e26cc73d8b3e936712b4255862107fa26ca4f5c00b09de3e6a4d0c00b09de0ccc7cd84ab13f609d459884af095a02b45958b35074e229a1aec0c31d290cce4b4800b13f213bc4f58a2f06ba283c0138a030eee1cbc19989a1035928a60258a2780523832199c00b066625a44fc89eb145e13bc1ae8a0f004e280c3b786e50c2a14a24d0c4ab13f6285c50784ef004e280c3b687a113420e845128a270b7a16fc50f8063140d26862778a0f004e280c3b786e50eee1cbc27e8333134216b473581ad0c2a289e1208e5a940712ac4fd8a1706520e2c7b98a24934312ac4fd8a1709de0ccc3b6876f0e4a1b9429c89a114050d7651a89eb145e002c4b489f914360d7450749a189de0ccc2a08a2686bb268425589fb142e13bc1998027070a0ca43b687770e4a1cbc2978539140601c40f781ad04960d724fec4ab095e01cc1c049eb92d227e40058a0f13d6285c78f81f3140527ae2778333004e0e34194876f0dca3f2c50d49698e3a25a44dfc0310e99268625684ab0b5e16c450f83f9140d25a634f86ad0c6e39ec01884ad095e0d4474e891e929b13a47c7492782b20bfa3e9c2af0f873c8408d47bf971610dc5da474d84d606ba38ec03115151be627683250ee61dbc3ed86e51bc91a5e00b800f01dd16d67928e6a8b6716bc2ed459d806606ba29bc4fd0d062f52079c24101e50d6e1d3835a8a1f3c9419544b589da0ca2223c15d095212ac77044458066370a221c54103dd110625484ab0d02125221dc50d0a1610e651c80ad14a90dee1e48a6086f3066c36583191c523a7a1aec2d3140d0cf618e8220866b1a1424a4333895a12bc286850b13fa02b450843318662186c30c8b1286632f0c3108b2684e312b4257850d0a162a740568b5a84cf12b4257850d0a16096e54b80ad1655076625684af155602b45b14127895a12bc55e80ad16e5027625684af0a1a142c55780ad16cd01962a0856c80c710dc3a640438b7e381a01fc03f095212b4031899a807f12a4256825a80172d2c01f80430016009401389691451010e27384f309f62f4c53c803f008609cc0d84043807e2c6c0218af900ca09e4454406791a60aac45e4065848a06d45144043807e16fc1338f9e801700fc57d8bb10016032406680cf14522be41348d6880170274195876d04e20cc45b5803f095a10843d08afb176212ac257800b12fa26541f3809b066616cc3708043024e0194033835c824f00fc57d8bb1095612b44ca83ff01f612bc4be8195137e127c38d8b9f075212d434b4043895612b44ca80fb095e25f40ca89bf093e2f1c021871b0fa612dc74f83c9078e258442f82151341010e25584af00ce2e14020c39d1c69002e04e832b0eda09c41988b6b007e2bec5d8800b008210ec2218bc7170a1be442a404184e200fc25484ad086618c458d8e5d032a1e843bc803f15f62ec44df849f013601041f284d30b5a16dc19e8af9024e16cc021871c824f00fc256846508ce267444485e70bd20bb449d823d01aa2d4a020c3df03b1002e04e832b0eda09c41988b6b032a00fc25684210ee21f9c3bc877715f62ec44df86b10d3e127c25584af12f603ec1ff8b9f00821b8419d805f024e1344287800b170a3c7c1c0837b15b214fc0308bd30b5605b44c0839d0b3a2f1c21c87d68017049c0ca803f15f62ec44df849f070a110421b800b178e1c6c7b9869717a61b1c35e855a808300fc57d8bb1095e12b44bd83ff07be03ec0ca89bf093e010419a87250a5e0de438d816d0fa61f0c22284370a662f1c25c8bd30d7a1a044c244458c8e26fc24f8b85088e3c7c25a8ad90a6e1f5a1bcc4ab095e10ec2218bc7170a1be41bc435d8b6a2e121adc0450a220cea198c03f095212b421986311636060c35684af015a0d3c55a82a113d62e7c089803b1f6e28a41e48db91ee22532138c4a911f5076625584af06660cc4370872500be0d74297838117090276195876d007e2bec5d886b1030a12a425684ab095e2ef404e899f132e25fc1ef83fd16d602b45c385050e4a0d6c5c28f1f15b208340ec8926813b2ef421284ad11ed00fe25484ad0956)) (q (ReplayFast.packedGroup 6 0x3c9606e8f408e33048c38c866891cf0f044734a51835629445f58249180d2516169827e92733c941924849927221241e489449f3b057c17f483d907a20d47cdc3c71075230646c82ab11813c560378f149f33057c1d14f97954e0b946f64f8f832a37027c5c4870d113e0e23983789f0304ec1704f7f80ae073a77ec0531df93dc62aa855711d53dae01d86f29ecf14344ff87318e62149a7b0ca5117e93d1e18c86b50c493d0616a823c850b1c3c3a78809050a046c12686229e7f149c39881c29be317f407c8df09e5f052c732c00d1cc93cb666a8247194d3c861698aa69e2b052c04440ed805e03b277ec28f03a13a760cd8e9c9df301bc0a580909def00745f84ee185b207ba75cc19308523a72753c0d504753a7e0af808e9d3b1b2c77e8db281db05640768e95802e0222379c0210de5387670e8dfe8de7016c3798e3e9cbb0e747174e4380e2023271ac0d9047538ce010803b13fe09a6134805a9223239c2ac89109bab143429387dd0fc636fc3ba8dd50651381e2d880cb04553806534832883e307c44ff4de581962a6a6e6c4ed1df1298e57d8a629017065c405421f89d6087a57cc02715f1370e2748fca9b83119478a43ad87920eb26ddc4ed1f3936e61e58e3297b3063c7a34bd383423ae2551c18f15452f1e0618f36939f008c4e74bbd89da3ab25d8c4e91f992eb62338f40973f13ec5c2486b891221aa3f9c1a30fe52e1e0538de0956b12ac6dd427384e62ad25c2c02706512df617c82ff025e0b825b5c4ed1c7d2d8e46f83c911c92d8627b832a96b711241bf42858bfa0a125a9c4851de904c6098845a969706842624b2d849e094c5fa4b1d8ca604c41f5848908b52c6e2a1838095e301440c34ae7833a028c0c349ed93da092412a8d3c93db27b463f4add8b8608f2564c51b0c952a8e23384b88847108c55144938a9601e4249848b06fd2ae62c384e4955712041b48f2d099205bc0b9845d0d4a1cda1d7c099079615dc1d744c7834e1b7c2634aa780e207ba0a2c18f02892a8e361899284cb008c12a82648df3186c12886f8953b2e3c78f8adc953716c41144a9784aa09345214a899c6a2df251cc25d047528be06680cb15e11ef601187bc940723b447d83c711f9201e72b80ea81e713f42a080f28f571eac40349db8c621cb24e7c24f035926ce27e8e5b0d06138c2b6485180c609cc1978a2906a51cb61378dc886cb0b4c038820103d109ce0318a9706ca13b4195876f0dca09cc5558e7b0c2a3d9a21cc59306790f7e16982fc86cb009c4b48a3884e7018c197842106a1096e31882c483b30f0c4784127813a14a2031c06312d2038e25684af0871018e0ec833300c62bd44ed406383b2038c4e7801f09de027403181270b5e096c54d82730e4a1c9c0d68f93140628ba139c52f13fa2b245ad425b80c6049c2d784ef01c6273c04e84ad095612bc056827313f62a741b287250a5e14e4544807103de0f7c396877504b50f7e07189cf1f260b4c517436581c6273c3b6825b900a096a139c063024e16bc277809d15720d9439287dd04e50d96297853313fa2a72031c25b03b2038c4e784ef013a12b4257880500c61dbc3728273015a2dbc7e58b5e84e713bc04e8ab91f962a8a12dc4ad095e096a0ecc27303b2038c4e7801f09de0d940d6872b0fb6044c4d98747024e2b9c55685da86cb09cc0ec8255049e049c3a389b284e7038c08a89ce84cf3e440d640e381c6099a079c6830ad9038e25684af015a2a8c0718a39005a03cc2cd8e73157103ce25784ad015a038c51c8a97069e076458d833309da0094195876f0dca03cc55384d9013a148c31089b304e63b1a071c0f315f6030c58d833313b612bc25680ad152e13b4012832b15461db40268aa709be375c276809d13fa2a741c280e3151214e4034872506ca0f7c21b8851155e0e840f98ab881c700a40c1817f00e200640f782d301c52c6e25784ad015a03cc072896900c628e455c81f3151201c40618b1582b23ca2079c69f0d5a049c57380f3069e2af40ec4ae7895a12ac2d785b113b60fe451740f395ce295454d812709d62a9c26f809d01e627f45ad8725159314e46ef8ac881e713ac39380f31563008c5584ae7954e136456cc02d036529763a28725045614bc52e4aa79eee099a546c2731ec1099e0148a9b00963832079ca9b06ba0cca04ec5050a1a142c133824101e6273c7bb8b090a1a142c07989cf04ce09042828a9b151a02747638f6109ba049c129824d13662b645174a8d8492093c5178aa7136503ce286850b01e628bc133824112d202741248b0881e72a3408a80f295b32a6c144823b002a2712079c33301aa00bc0798266951b099c120850b0a1a2b640938a8d12d20ccc04e802f049638045174a8d8a16143456c8127151a099c120850504aa093404e8a2f15ce00340d74ae79c86271454d4a2f895a12bc5174ad98a1614340ec8747151b142c2868267030612b435684af13662b640938b1512d20ccc04e824315ce02b41508db915192c56285850d022626ca573c2670482142c4b48333013a090c7018ae695b3099c1288ad8961311041994287804a0cac3b6874501960a1c1144af9899a3e62496c92d03592b664b4809c957b18d401f4aa780962712133c267099a25a47cd809c95271dc43f3855a950309d47574a7982b6125a517cae7015a) (ReplayFast.packedGroup 6 0x1b3c1f785aa8c9b1b3c32686b70c9e38aa4c8c42106ad0fbe2c185630aba2e1c1a18991014e1cdc272807b010227ec00c83ef1569410636785aaa07b145c35b4b4b9cda08323a1c48f16950c6e0cb831a83ff129c184857b0e8607fa815c73d017508ce1198018824b13f4092856ca04716f41f84edf8aee3b7a810c4d909be15b27abc3cb1ead407e0c58718a03b14f42b650158d4a1a642d5500985923822428c85100153fde36b8dea9dbf1b2476f831684cb13e41324bfd89f62ff27dbc64f1f6d3fae0108b609fcb007c70b4fe18dae3faa6f7c64f1bdd3d063088f409eff146c7bf486b8cae21aa783c3111e0d3f762c78583043138562ad8e1506493afe1c48d448e230e7475f411d823a1c4418a4f8d8096145275ac46b08e2267a70cc4fb11cf009c70c45ad804a009c61a41d991ce16b41e681d88147030c0514ea180e60e7c0484e978d8e3ad42d14e3991fe10a447d4c95997a07cc68a4c2989de00f47074c1b919e0aac45c48e791e6239c4844bf5a0123f82505c0691f1920067508a0a84d300ec13445ad92e20f1c4b340a3814616b405f80c5042a2002574c8e9056a233a400d0410d4a0d4c1ab84210b061a7417a868905d641348078fd10d3a1a94344846105ea3a5a2d6c5a701470d5c2d68685100202142d682f105d60d4c5fa842f15d2028c062904c97eb200480a8e27010a01f404185ad18360bc410c835305e20bac05280c5209a40745fa901e983738ec1a945ad900216b480a86a50d3a1a241d185e50a8630661a9851309c92ff627984ed19b52fc627784f509f63642400d015100217941788e690431145628a81ce95d32fc41a948018b5a0bd434e86a50d121184178835310022ba48234bf58d5640fc5f8d00f15d3163c10c480188423a5a358c5151c7116b61ab9015207a03147f08e27208602fc1d0839f010601f40428eed0a7602d47f281f9041e1a0c1a985130706197412086b1080e403c01a84e50b5a3f745748c9510022fc45ef901917e920065fe84ef10012ff66148c19004e209a400c8010bae306c5fe802717f3143478048018ff620046df8775173e374c5fc4c959fee408464a84ed09d63322810ccdd198a38ce0108826992b32542eb8cc91c66326264ac7fb100236fc3ba89ff1c7e32527fbce0f09de13e427d8d928d630bac1a986a508ae40ac358901d201e3fdc7ee90208d631acc358801500aa408a815c5132056095c7fb84e49fcb14ec7f28590925b24b482250158d3a1a942f690150d120bc410c858f018a02fc175846105ea0d5c1a98421209a403c2168e96a09b1acc3588013002a01546d68187090e04f2825ccf503e6338274bc8771d2e234a810c6ab207e09fc7a09020a09316c42ee503b8726401a48bc011122d405606280bf2076163c17a856906ae0d4c26d8e2f0d661a943588dad201e10342038187200a024400882eb0d0e4052823c491085a36b480750458b5e1772702ce0506c5410e2c7903aa08317b42f28e9aa07f0b1c12b8fcaa07b082481dc2f1043140e601d8e0ea06f00ec27a8e0f803e383c0d65019804a209a2e4c5c920312f960118be4a06b2ffc0f98beea067342c0f98cb490ff064c43f4145831e0512818c46712dd1fe636485570ff2168a311c2ad0c4521fe0ca887e9fef1a943558ff69d671b1c759502f83361b2c25e8e291c5940b636485a0a0571a7435590298bd218da813c6c90b421fe63fc8ecca04b01f40418dbca04704f40c350218a2208fa7cfc5131f3d407e7ee827e9d8b207c4924993890a3b1235ac5d30d72065c15887d10d6a264a6d0cd630c32359a6cecd5f1b42186c6ce501d8a22006280dc1550351406607083f6867f011419f501782de132251bc00d146d405622b813c9cdf1a943558e6e828b04840a245118d661ac406c8510a0271b2418c5011880e0d4a807c513069940361a08432a017029c1dd500989b2402243fc18910fd402626d8590a00f13cc37950058d661ac45b1c06f00da061a1e0cb63106a0f0441945458a8a07b2801c47111c1400603b81869fff097c1704ffd828e02426d6c00d002602425ecc61b1b5912e623984b917b13fee2a281ea9ff300c46f64ff78bca172a142c2ad0852065436182850ec636ca142c0f90bfa0a127fac91f06a13fce0cc83c909793fc627084e30b21188e07c85fd0c453fbe15788b09fdb05c420d4fe9853e0a7408181ce846b1a9435582351fd20a8a7f5c4311e913fa60bc82e09fcf14ec2b64fe58a260d4a7f1c54513413f8629d856e9573162c55c4fdf822630d27eec6b30d62034c07747c3855e064c07487c29e173c2c18c4fdb8166061a0a2c145096d3f661fa845e9cdf117c0bc841e8cd339bc334468d90121fac3464eb9856a3ae2346c5d30d1937be2458ec48c4737bc3114fd785a607aa7eac6c309793f4e00b801501653f4621684ca9f9b08b47044fcb820e0a8a246c1a709192d8e25883cf16c53f163438f4a9ec30aec31b4e31832a064441d44b99c6212e24f6c9ed19aa30d41268ca6828b38c40a2427184e2016a528ca511ec11a36332868d0c453eee17382f1047904d622e8457026a0fd2386c0f901d21c32202c5fb08091c360c4870d02353ede241845c9f67034c0844fab8bfa0ab43124fa58e7207927cfc3410b21144606e8186867f144419f4f41820e0a8252bc51114ad)))) (q (q (ReplayFast.packedGroup 6 0x129c250859b07aa1e743e38a82800700cc26e84e703ea00d400188190722219c192876d0fe21e845c6481989ce2f2405cc3930dd602e23f8c76d0ede1de43cc833701722f245d98b6d07222efc20383f10df3129c25280d107460da44bd40b9894e12841c9859b07a9000e27384ff00060e44538802701161be405c8bba8df3129425086190fe20caa05cc4e7004e2f6c5d484dd1eca2464511408b804e2d9419b87791031000e26d84e7094e128c192876d0ef236fc6eb833701160d641b08003000e017c03480b90df22b1c0f68ddf03f2374c54c46f989ce2f6c43384db13721be456781ed1bbe07e46e98aa493732b4c0f68ddf03f2374c55446f989ba136c7b2840707e23b540f78a0104aa386205cc4a709ce13fc192876d0ef20cdc43384db094612945358a5313de28f420381ef03da3b546ed8986811713fc0458a5316e227c437c80b50b260cf4583408b89ce219c27f80b91396022c4f7839f137127be5328b8d1d060c924dcc4a30942009c5cf8b7117b61dcc05a89b91751272e25184a114d62eec5cf8b71073e1dcc05a89b98f8e11e409f808e8e7720341fa46fd84aa3f92068c4a512d902e652c8b7113e21be405a8593067a2c2a045c40709ba136425283f107ea00541a6836912d900d605c81f50066136c273849f0dfa2f6c5c6801b004200943d187a70ef61dcc19b832507060e4c1c280d109fe28b45b689c313de2e240ad80350115034626d849f1372272c4fb8a5314b201340ad808b80e6397400c80d101151bf601981f50172136c27384a709461bf427f83a114ca0eac52c838510ce29ac39d8a53066e1df43bc87890eda0d8400183288e771294203896c8dfb00cc0fa846109b61bf41c98385176d1bf623084dd09ce129c25284a10e760cdc43386fd1bfe1dbc3cc83d50b362ecc5df8b6d080e0fc44cb848112d9219e25284a10c320c943f8c86708551bf626e84e7094e1284192876f0f321bf239dc4db09ce129c25184a10efa1de43cd87890eda0f54194859b00060d845db46fd87aa166c5d98a2d177e3d945b641678dd60f5205cc1f5006606ac28187f1070a0e0c273802717b6136c34385710b262e0c047815b0e76095401384a702c2059c0b584a106562be43bb876f0e5e1b943cc89cf1fca148c1ed80b90c321bf25c1c59309ce009c25384a1016a0f6c3cc876f06551fc64f8859307421fc250ec42d1c811fc6343857083eb00cc5e681f48e7728541d58a1c8b43056c79441f589ce1a5425384a30d1612844f4907f178a0e4471f8b550eda1dcc3b780b51bae1f1c3cc8a8308f20f545e885a1027e1fc4047873b073e2e0c1b0806903e941fe273802117b62ebc83c907d894e12842248b83070a38fc3b6876f1bae1e645eb83d707aa2f4405a85930742023c2458570979b00cc2738bcd07260c943b687731bae1e843e38bd7171a2a0c5c18baf178a41ee2249079894e128c25284a112fa26544cf9077868210b41a84bcd89ce41dc0138bdb179a2dc483c89f0806b129c2528035009a0ce45b6507980b21a540b0816b0d1616843fb870101712f361c88bcca0ef2f4427f8a76979b0e145e64bdb86563a0c5c64bcd89b62f145c183ab175d2ede5e48b8907562eca5c6c4a3094a16bc1f04b55894e12841eb86eba0ae0c92060c35f0a722b12045c0291c560ed4039844d030e030404543e98b5e128c25283e9019203343758a0c9507128c2508a82964b01cc00c4a33894612942d78a331c8d2a0e331847694673a0c1f04033964a00cc51984a3094a2d54012839107260e145e68bdb171a14fc1d58bb7019a0f8c3d38773065613ec7588a82a0eb1e843d9507380da01cc39b4b25964a2d52835c4a7094a237c1a088e297af129c251853306bd0cde25384a5066d2c960198a33004a41cc5eb8b25094e12843b7879907aa0f5c2c980b506792f5e0198a33004a129c2508bd709da0ca43bb876f0e5e1e644e783d520d62a0a839c32909da2f5a838ce8320df128c25280cd07c500ce0198b54a0db1b6c26150698db62092833c03d067141660ac8ea096e3129c2508b70806700cc54184a7094241645cf876f0f320f5c05a9068a0b30e145c6839107262f345ed802f02b63a825b8cb9f20ae0f5a4f8c4a709424162019d06713e22f5c8368033094e128455f80c317b6166c1ea87970f321de43b78e491b8e2dc4026805ca0cf008483384a7094241b41eb87990ede39247588bdaa0db00cc1c88385179a2e340ad8710a0cf129c25080b520ce2f5c5b5876f0f320f54835ceb10b362f6a834d0671c320904076506787060e44047815b17993ed62db82289e6714343b68fb51b7e3cca709c5831c263b2249bc3d3079624da832c4831e95418e18786070d6d281603c8a04a0c3181431b505f8db6160c2648173077d314682f825504963142306c60d083937ee16d8dfaa0bf30cc1268ca2a0bb170c11c45c58b8a170435b505b8c121adc2e2841ea0b32e7c1ea90578f361dc2589c5bb0b721ada588cb131622061a82ac7630ece1eb43e784051fe63f0c6e88dc4a0a7180c30084e4a0a3150455345a38aee0f2c2d140bd832e02f2827c5fb084e1892411c34110461cf60c083be817b1cf405e440581f6109c202504d843a411e058858f1696376a821c6c720851a461a08f3a8b4b1a442d2504383320f4c25e43ef8b06) (q (ReplayFast.packedGroup 6 0x304326839f0742000c019835f16862cbc25384a309421d7456283670f161e1c3e387990f3d0d7e1d08b43073e2cbc1c184eb094e128c250852f09c614f42a0835f158a1e2c3c387a70f8e1dec3cc8b8d08f20cdc1eb8b39027e2ca405a84071eca0fc4506843906e2293437ec031011119361cf83a108420e0c01984eb0006129c25184a1064a2d543b687770ee61dbc05a87790f421cbc3e38799066e2e341ea85930c9a2dfc5ac8b7908f211dc203813f0cba15b480e84e313ae0d3c1f889dd06e21bf4044803114b1193625384a1006613ac192876f0f320f542c987730f8e1db46eb800309460d7c1b3852f0eba15b456a865d08ed030604580c100650d863dc847a81830e0c27583a1073e0d8443380c1006200bc52687bb14190d8627584a709462cf45bd9079064a3b543b68dd706c20d9c02f844315a5030627584a70942219c23d8b2f16861ecc3db8dd70f361f141b383d701822b1405a864c8f3f0f5423b85930cba15b23aec4a7094612942508aa713423b546ed8987085a262a326c13f1bd90fbe83a8b8c82cf1e6c3be408b8f3e022c01984eb0006059c5ed80271c4e29f20b3c4eb02ce2e241c28867177e12844f74167976613ac0b384610722219c19287f101a2138c1f58e2a82cf2ecc83d8bc8811700cc001816707220e140458b7f0eba0fbc25384a10d0e3a7c2b880b50b260f6a1f7c4eb0f2e1e743cc87790f421ee43b78337171a11ec195802513ad022e275849f0a7e27ec717856f0ae6160c36783ef003600c40178bdb00d6193451189790756171453884e50a2e022a4bcc4a509422ea424189968dd7169c35b4167800600cc25384a102ce1bac1eb83d5016a164c2b7853f011e128c25084911bde25e2375c4eb0dd50fbe75080731c5e0fbc04649d789c614fc5bc8b5916f63d9450a4167806613ac25384a10ae2164c0b3479f969e26f40018033093e28b451d856f0ae61b3c3cf89d70b0628f44fd8073156a386c2e28edd06a528f66f78a3d0771275e25384a3094238bc6f7898a8f3f164c25384a1011e02d41ed87970f3e375c39782131e4e2b141b38b2f1d4200a4018802f13ae293437e8a0c86cf129c25180690a720d9a51dc9bd094e128c24f84a10a5e137c29e853b0a7e15045978ac500d20d9c3c3877b0f320cdc5948a3b011e36b405a83db07ae164c1c385711686030c05f867b06ae1cdc35b840b069928ee51e8b2f1bde28ea51ec4a70946129425089af0682262a51dc4a7094215c42c983d507b60e1c05a8e9f168528b600184a7094628b429784df0a7a14ec29f8541165e2b1403483670f0e1dec3cc8337165228ec4c990789477129c250808f1b5a02d41de83db069a164c21685710da23d22516c4a7094612942b785730db612440478f491ea610b4241898713f6160c1de4a238ade15cc2c186cf0c9e1adc500c60914251eee275802304aa11ec7c387ba843f094c10f49f78da2130a4f8c4a709420e245eb83d50f321e1a4e5c58313731b542d543e98daa181431a40c18946128423c400380062d240198003018226e44e58b4f09b60e2459783ab16720e0c03983e902be1e8c3cc84a70942166c28183db00623ef24e5c4ff149a2d241c184a709421a1c0af8e9f0ae202d42c983db0f3e1cbc061821513ae0bfc1208fe49373030400189b90d0e2d2425384a113962cbc1cd85710b260f543cb8779066e41ac59449cb8d0e136c25384a313960d7c1b0853900be0e8456281ed1d3e084c2b849cb8d0e129c25087870f320f542c983a10ae126e606080030066129c2508b4f13721e5c1ea859b169126e626d8dd70f422f5c59783ab07d22ce23c1cb8d16711cee25f85aa88f712942508a3a88a7003c02e40c1800603045a44451827e02d404740c180062d0c01984e701820e0c1ca8387169e2cbc27f8073149a114459e845316520cdc3c187790dee1f7470d89d7003e00f402d83d11f85114e27f8a4d09ce0d3c4eb801f08a62c0c30d82511e02385c2698f6288a713fc526873b0e4e1e8427f8a4d08f6136c71783b513f626f4273849f0f4a28348378b3908a6101c4dc813f02aa1ef406f818701960154084828b15c526e620384dd122e0fd23d2c02f20b111ee1208255049611ea39dcfe51f26090412a847b95c6380c5064451800600cc06084a50942186421587b30f6e1ed43bc87a10f361f143fe8337171a2ca459c800316860e1c5978395169e27ec22884db070638bc1d984ff149a01cc4de803309ba139c25384a3093e12843d2847b0cba15c42c985a907b61adc05a84110e751e961c1813f08ea02442ef802f04aa2832060cb4309ce129c25184a5094200d45a780c1167a186421587b30f6e1ee46eb879b0f8a1f841ea84770b2619742b884a709460e7c597835f09a214a2060cb43006a2d3c26d84a70946129425089b9167216bc1f087a30f4a1e643c487c507aa11dc2c9865d0ae20e7c4e580c1165d26e65a189b9006a2d3c250839f13df0344216897093732cbc5a18035169e13fc52684db09ce129c25184a1137228344e58ac500d210e41b080b50f0e1e641eb49cb954e3b5483c4439894e128c250806906c21e3c3c3872f0f32273c1ea8439160526e659784dd09b6129c25180d71eca0fdc5948ed5066e2a9c3be8ac50f1201a41b0491980e600bc0464819873e07d6039808c806b) (ReplayFast.packedGroup 6 0x18b405c836907720fac20384328173128406888e50006059431680d107de0dbc34e869b06ea1b3c2f784fd006a0d2c05c43758006059431680d107de0dbc34e869b06ea19dc2f78035069711241a5843286eb0fbc0b280031e5602e427e8675152103461f7816500061b6c3688aab06ea12fc7958373031a02e41ba83ef085a2aac06843d5a0d60d421bac3d507de2aac0b286df0da21b6c36b8003152a0dd21f7c4a30942241c25284a3120610b41eac41902c90dbe1ea836f06bd0f561f781650d321a7400185bd07d60da41ea84e3017219d42d4818c87df0fbc0b286990d3a000c2de83eb06d20f5422d817b077e1294250834112ed0fbe0b286990d3a000c2de83eb06d20f5422d817b077e137436d86d1152202e41a080d087ab0dbc1ea83b687d70ee420b873687ab2aac0b280030cee1b6c36b86df06de138c26e856b00060dd62f984a5133a266c4cc895f12da154c15a826f163d0dbe0b280030b7a1a7434d834b86820dd41df41658942059447d418d89fa15aa0b2c165094a23da0b2c42d1bd605c40b98ed2817302e45a18393179102e61c88395169d00d600184fd006710e45c48385169d000e0b283ef006600d46f5817502e605c405c83d50006127c1a5818d0d562ae41f5841a831b0dc435b87370c120dcc272416587de00cc01a84c308c2388c72084a702ca1a2c4ae818d110500d61ea83ef017200cc00184a70d321b6c2158035098a05bc0b881a508ba116c74783eb1302214c27283d106de259a01ac03301720fbc21586d10db6390401a8695094e0584240895d130a26044b38553204d10e61c48393165d10ae01983d508331a7434d8822869713841a5841887ab0fbc25283d508561b5c4cd442b87de00cc26184611c4639040b2868b094a22240c6895e87ab129c252897b01720fbc55583d5006600d400184a512da10ac36d86d1133226741e8855310ba0ef45488bd088571294720895f02ca058434584c31c46118444482b51e150f561f780b90066129434e84c31e9212044b683d506710fbe1ed84a5094210ac21c83db0066129425083ee88730f6c05c803300061294250843907b61294250842a8873265c1f5841887df0fbc4cb442b8682265a20fc36f090e15841d1441995720ee41df837303021834272441782f60ed422f43ef8832105c0c086ab077d0d867fb86051fd90c66778831881730d7c0198361094e128c05c834112f902e625384a3017205c40b9841d0d560efc4be40b99bd61a6c34e841d0e7a02e21ebc3430b160efa1b5c36b09c90dd60c0841e811704ec75b40338006022c01983d7094e128c250897f133e0d041ba8e6f07d62ae21ebc033076f12942508996806710c4216835f085a129419c8aab006625b20b3c6d1076d00ce045803302ce2cbc1c88b7e82cf0e141c38b42806710b424180330672022c252899d133617440b383b920160f562c1885d07a226620b3c03500660d3c0b38b4920fa27a21dbc483202e3eda1bac3b90e6e101c1a5817b08be0dc6329865709c903062c1873681170dc421680c1011600d42508bc516920e444b843718182022c25284a106e225dc01a8bc507222d221b8c43101163d2c21080350d26058434584a513360dc44af40c1894e1294060836912f603041b4842d07b50dc615a8f46818303041af4361894612844cf421f814e0efa045c0350066022c224821e8673129c252897a843f059c25384a516d22ebc5a484f717b62e340008f7d0671059e1a789e916922ebc01084f717b5022e1af808b0183128c250842d133d02e625384a312f9022e0458449089a087c06083750172130425f8035175e2704001849f02ce04040c383b5076e107c82d8a1282cf00cc27b801b17b502e60608003006a022c10f80b9093e12844b8839302ce288c5e84167844a270a060c08b1c5e02e625384a109020da44bf408b806a14fc05c836f06e603040458166843f00d45a44167894e259a05cc53f0172030601a8bd0817302e425384a306d625f205cc03509462d241c9896e81170e4c5a440358066127c045859b0172087c0b38035137a03041c18389165e01cc1b88b3906c20f5420583d70a8e150c35b84bf06820f6e25384a112fd0f5e1a08e5c87ab2cbc2a683d51cba0ecc25284a1132e129425f85ab13310f5625384a50942137c2a183d506e60d344c48485146d0f5625184a5094226bc39d89b086e3101c2248b5b09c60fc21b0c59b016a129c2508b8d0f461e641ed40c1806a059c10f8033011602e41b08b2f06e21e5c3d08783080e03021b8c59b094e12841ea43618b3627c212cc2011efd00d6019808b01722d0c019808b072a00d20b3c033011602e42cd84a7094209645a18b29072a0cdc0b383d484b300cc04580b91652022c2cd89f1006602e419b877f0f4e1e0c83d8b2e843f00cc04580b9043e12942508b3d167218641f7842a843f00cc045859b094e12841b8821f07aa0d843ce421f8116166c1b889f10066186405c84eb00060e545978b4308920eac271847b1d021ee43da8a0d0fc21ff43dd8523153e29342698ae30062087c0db825916050dc6019808b167a02e627580b88183128c252839d089225d2045c033011603042758b4f0706219c5df84a509420c943b687790f420cdc5c68b6d1766101c1af86f90902265a1afc4a3094a2652060c08b0706))) (q (q (ReplayFast.packedGroup 6 0x2e624dac003154126c60018b0e935f000c52f499b80062e824ccc00316e9262e0018b909313000c5d2498780062d724c0c003172925e61838df08e1b0a9c38649778b7a298a4bac4f30ab525b60538736926713240b882a28f27000c56646ed80062bb2200c78914150ec625387931eb21bb420083b08bef17dc219492d98760914658491d9b46333c0f98d1c92371b3c78e40bd813202f23f8cca7196e091461a419b83361fc248cc0a305ed240e72082208f57413c3d5840491e7080410c48b78c4e18b435b44d189a22a4a45ac6030a39199e35f8667062d222e47d887711a63e0c4804889a06a304a441c6810ae521ee366902890cf098c31b45d18c0e0a822e7c5d10b9e387238fc3090e3d217616582fa88af115c0b78699099118261e781991df618223e2c3c70f89214e35e831b1c523fca38fc57b0e3d20d60bf86b69047181c14e47bb8f76410a25cc6bd0971201e21b8ab68ffb066405d47f1878e3a5a3f0c29103a11f461c68d988f8b15dc75947bb8f9a15d478447b98c82117a0fecf091dd207f2112c22d04491ede786881f01ba03da358c2bb0c0e0c3c14f829d0306040c35886b687d310bc1f4467b999235441278c70829f0044007814f027919be33d866f0d6d1ed682b83d88f67118c238888a8f4f11cc0c78e4e8f3f11bc48043db98a20f6a3cec2af054e22da3cdc53b0a7a1ada3cbcb631fb51e1e15988a28f070f441e188348be3136c2f8477f91e60f24484475d871a355236bc6d71c451cf6355869d0c790dde05583768e772fc45fe8cc709d2331238dc5e10bce139238cc3250a1a29a2384c5170c0a0d3237cc60705451aa61cf8fa88d270f14478468d89da375233bc4ed0a1a38021bbc3770e6d195e70480ac8ca7201c194464d903e3822312c583201d183605380c08c1306647ea40098b62091c00445f78c223f2a2dac5b516d50f6e1ed8cc8843f0d0410f45a58a1a3f1a0f6c0790a9607b21fbc5c507ed162e23687188ad73b14704455389b6138c2fb41bf8e8a16c406587250dc206fc54d4547895a3c0a2a1c5c3047d131610381ce882b10541a644c185aa08fa25fc2011412377a25ac6c10ec61d9440487ed0b4a1892242c30701f21c6a23dc0991ead11e62188e4088b711847a5445393f22a5c542441d83d207ac00b841c889b1c74520863688730e7c48c442b83d201d480042b7856e3d02211c18b1dd5107626f84e3047a3fa220cc8a5056623a220bc2b51fdd0fbe0678fb487db14fc1bf43eb9f66061a1edc1ab18a234cc1248c7087ab13ec2778d4c876f13cc27684f71b610ce631088fe844b181c14f41dd87aa0edc52586a90d4205d40be830f062201ac0ac895303ba2b0c0f981d5169a21ec19c822516821174264891b08ce24721eac3b700d60f540eec915061a0c2c0ee815915c20bdc141826d16010f56187830d11690ede18583110d421acc7bd437584da01aa1a5c50d0a4d0ce63d2806a806b10a43b188090f5a1c3c15a819b006a1b0c20280fb209e108c4da84eb007a4152004c50d050614a43ee8dbf0e8a070c00482288087010c4b48a7281cf004c22940d187a623c2021c34b13ca0dd406883390746010a068c03b10a1010e5a2833917020dd45e5838d1c3209041a589e501ce034480380b501da2034512824900862bda1bac0e71e4e07e419c8b81069627945a284fb04022abc5cd83851c7e1db46df89ff0015039e19c8b81069627945a284fb004e12b42578ad700d214e45cd838506de38fc1d3876d16ce02b4557803b05621bcc3708241016a039c0768a248673034478f8ad703e60ce43848bca86970d2c5b38f7709be0dd44fe8b8086eb03441a58b6700162e6c7bb850509c22d1427d8027070a0ac425a8dcd04821dbc30a86e50a4e166c72d8bca86972d1401380d100162144022837515ae07cc19c8bcb0e120d2a1bac851008a002c5a280271e3e0d2e5c08b9b070a0e9c25a8d531b8903465e780d115ae07cc5e5834b04820954125893314490dbe1c28e05173d0d2e25589fb17022e6c5a282b1870a3862068cbcf0696095406882b109f201c41ba8af7076e0dbc52e43b784aa008c27c8f8886eb01c412a8023056213e416981ef0a5e0dbc3928f8886df0274005436189f224b21a5cbcf0016289478f8b81056213e404e8071005e0564048834b179614cc39287dd1b862e6a1a5c38300e2110c1698b4515ee092c70c433983e61a0c5e540d1819a032c06842b18b6216bc068caf71ca22eaa05cc6bf05621f443b1868d0ec100d68218e29202500ce188858d0d6d000e00180d10172129c252842d12f5000e05c84a7094625f40688003006a05bc0b8803309860dd434d869908ba0ce41f6841d06ae0d240b2403381a202e425384810066259a01ac00301a2131424083d50067136c05c8e5d0069000e0688003006613841a581711d1e0ce605c8338806702e425384a5006625ec00185b90b7a16ec27180b9083605e422f8e5d08b500ce068836106e200cc27243618da2120c2614033894a129c00180b901a20d841a58175093e17bc36b84c3089212044b380330a761adc302897a86c30d2c0b7836f0bde0d844bd437588b61a64261436f890603da1a5cdeb098a3fdc33b85ee827304e479e416580522c92068c3db0173059405c841901a20eda05cc0d107de059434e86990006) (ReplayFast.packedGroup 6 0x904356818310a206e4150823b00223d7a111c7330446002c223824d164e092452480eb008614043428241095212ac72c84950c2a0e0c763809d088e274c2da8b048447088c12081830d5a21440dc82a313d5114e1208e5e888f25a422380eb0086114c23dc6850eb5114e2298a8504a627e2229c24f04a228d2223c2a50d5a1a7c22386371cf60a9435684470d3e114c233c639007d111e07584470085114e5e1825114d910fe1308e02886f37fc3b687450b62379427b8dff0ee60ab47ad43f989f6093c4734129830a060c0bb817f02510ea6179822086f712ac2568a0707f22a4450f431b89f2092c82441bd8b5e16c40de8a66859f14cc29a8a5b1e3e28fa132c52f154d06f67288a42836f13b46fe41299622278c0898a2081d703ac25484ab10ee23ec23388f8824f002c42880fd9e662daa075c855095212bc04280fd059e03ac093893d126a21141e48b76824f0b3c09380eb171e06f442a808704aa094c52d874d161903ae09382cf037a03f442a8087027e0e0c2578f1f0d5227f426d84e3036e39e4094826501d6033456881f31769099607e885508c2021c4fe84db036e049c34f86a7095e1aa4344808514fe29845428663152e0ea2075c02509f62e143bb870b01d6095454e81f317b904a65ab8b3b16a2293c3318264824f1c7416780fd10aa02142548127073e1a0c3898b7714b616fc54b8a171279049e38e8afb059e06f407e8855010a021c257837b07520c6c093870502521efc4fe855317460bcc1f9c84d07630f244ae4129863612bc0f981290aa625944fe8f97159504a617682f312a221344ae864902521c0416841278e3a0b3c0de80fd10aa0e0c52d8a7f13fa136c2718a4f0bea00942798615065a1dbc00586e5024d0ea616781bd01fa2154042813f070612a425584af10c225fc4cf89a908fe0bb417987c712b2258c3f48649025211ec1f98a5b14fe27f42978975149d0dee38e82cf01fa12a432e855313fa296c5c583a903e624f45658f21142d0b3e1d882cf01fa21540428087095a12ac257843707e210fc26e8935108a06dc1bd443787620b3c1ac8855010a12ac2578437152a25f41bd885e886f03f472f43b1859e0d640de80fd08c21a9c34f84a9095624f44cf8437076210fc5488bb91d9e1efc3448663135110fe25684ab07e23cc422943b1859e0d6457d871d15290b3e42a8085095212ac1d882cf0636267a167c3b1037a03f442a8085095212bc21e843f07e61c1446982e505e625044c2886512b6092416787018eb21c0478447058d961c1449a8be110891c1612782491b661d9c3af87010ea638943828f0910ca0bb44254705930a0bb44aa43f390c224f44d4824f04920bb4179895912c60b3c0cb8f3906290ec625488fb075312ac23288f8864f02642bb85550e050c6e25584af12fa217c4d2809907920bcc4b086cb0b8d06f60ac833281fb0bbc42a8085095212b425584af037a03f44cf899512c225f442f842510a506f617782f510aa021425484ad135225944ce8a97084a40ba07ec327030609bc3568263053e0ba41778855010a12a4256849f095e1194430896312b225fc4cb894f03220c0c35f831b0252026407e81bc8663008c780432782b20ccc1938025003a0ea44ec4327864e0cc409f885507060ec4120869f095212b43568dff0eee1c2c07584330e0a095c31b43b1848204fc25684ab07621c1c0758df901920fcc59d43b187522764193872b166a0bbc17a824110aa02142548a9710c2258c4d480b70d7e198c0fb8fe500150ea64dd833105d20bbc17a8855010a12a425684ab095e0d3c59a8b2b152e21844b1895912fe267c4cb89a90d7e065c18d8099074e0ea409483b10ebd0c9e4d187070ee628bc42a8383064e2d5a4d1c9a3048204fc0758a2f804a2d5a4d1c4ad0956032406683f317710cc6198869f0d5a18d2382c4ad095603241f98a2e86630cc412b826b05de09040ac813f095238e45e18a2114da2bcc01180cb01d61c143a282c705022a6a198c2f50d3e12a435684ab0c72002c19889a7134611944d64a97895e2a5c232898515330f244324a97895612bc42f83c912f9285e57581590492285a54aca5b086e299a42ac85511c1114e25684ab15ea3944811845292e725cc232896e95232ee412a8a66940f2a4451a89f90496281a548ca9715fe09245424881a062220253ec4e309ba15ba539c6830ae1215642a8a73070e0e2c59a4a7396620e445bb4063807600f403142a9801a0aa2538c4eb09de2a12535c5af0b622cec7288ae48907120c75e4a6987863b7a375c5a90dd5298e2af856509c9297e0148f228bc717ac2f184e494bb08543fa4a5982aa37b2529c0cd07c9293627b83970cc61b9c7234a4b879e11bc7604a3d84aa313a51dc64f1f1528b636f8ed6944b01545784a2388da407a3fcc5770ff1286605780188f030f2c7cd433b8f020cea296c06f1ff914ae355869d0c6d133629684cd0a55144e289903c942b0e6c53d47f389021fca166c2cd02d90c0606585b1060104760c9811c941b412c6494a098c0a10bc537483582fa20d24f8c43306a912e60c784b88d631b6435849ef89de3ee2112c2b90449105628b84148983037426049e589de273a4f0c3a11d3d161e0388dfa86ef161c1bb49dd800628624ebc0031665270e00189e09383000c5ce49bd8006)) (q (ReplayFast.packedGroup 6 0x3f0a34fc4ed1c0119be01d850d1f9119a612e808c8cb313b41c283a71b8e0ca2324ca6f0c7613f4829463d818a02fc075457b8c961a221d6c57b075918e606c81088bab093c1298cd48b8b13e455845c38a823f5a2dcc1850475168635e871e8b2f115441a45438a86093c1218c528a87317c1248d24826f04dc708452f8dca1332289cd47022e31b225dc0a9041907b610081ec895f014c02780ea895b16bc52944ab89ee3ab2254c24d1bc9127e3e08e5716c1125e0a380ea892b0e2c403447b81623782233c07701d5114e3038f60888f13f438985530b7216ec1fb856c885723bc23288f48017002c512442580163c8a1ffc00b14bd0ff6005851287ef002c37543eb801622da1c4c00b20b90dee005879686c7002c3cd433b80160fda19ac00b0cdd0cce00583ea8663002c21542cf8016150a019c00b006509ce0058adc84bb002c5b14223801617120f1c00b1625075e0059062830f002c57341858016170a06fc00b01bd05de0058f068093002c024415d801639da0a0c00b0cb1034e00580d28253002c40b412780161ada075c00b030d027647d842511ed011600581471bd1010e6ed8868807f002c33586750ac23a2a005c00b007e00a407580430186088c706400b80160cca020c4d50bb9002e0208025008a399c005404582ba1854093876f0dca1db43bc8129008a010401f80eb008612a425584af0016027427685270b3605dc53f8851142a296c1ad8a55069e05020bbc00b007e00b4022859b157e06cc2808bdc82bb1dbc37280410016027473541419c7229b2093c1290ede1b940ae81270082011425484ad001602747358bb10c2a18642198141007d057602084f7008a00fc1a78f770a0a002c29385290b3618640a0cbc1157e29b2093c04109ee1dbc3728129008a00fc52a800b013a149c2cd8abf16dd011602281e3172d01160a0812707fa2e4c0938041008a2bec57a8e51174e2bbc50d85b1084e40620a0cb5f007e3ddc26c81291c4e2982094c041008a200a093c4a91c72049c210869f095212b43568185132e065431a84ad0952265c07585cd0bd2267425d86bd0c863932093c4ad09562652020c0eb008601041d0804101d629d402140e38052030c031cd270119010601f80e3167e0d3c5958b3500822cc40318b5714d62d4427883890a660e9c005809d0e420cec3c6800706c5038e03184210c71018e25684a9007e018c3a38b3f151a293c07580431502283c0118afb16760114005809d09de0cc40d689430e4e109c12e87a11eba2b92031c041166200fc075804303ae2cfc7b98e7b069e2d4430a8b2b00162144274809d166a14a46e8835a807f038c031803f13c5038e0bb812701c60502093c2cf008a049c1c181291c322cfa094c6ad02ee0a9434f80e308cd049e0bb82a501d6010c25484ab092e04a4075815d0085038e19a80e307060b3c0bb800b024e09cc59a433581d6010c1678045095212ac1bd8e1907060cd21bdc1770226283a167c969139a05dc089896913f225a44e6817701c6293c1c1812682ef05dc031c06303c725a4022800b013a2cd45308027155a3c02071c0eb008612a42558a7880c701044b4804501c6277c5988a5b09f6002c04e80631fca3864707872907a23e52020c0eb008612ac257804081c7002c04e8969059e2734527802103c60e1427683290eda1dbc3bc8dbf1bae1b9407183cb0a4d038e4b489cd013a279c50580e3147e27fc0388dc303f23b2453f42cf808a0ac4139c4ef013a01140758043095212bc4ec82731fca1ca43728dc30a4e2d441e983cb07a20e844b5427392d201144ec8a4f00c6383a0f1c4ed070a018c379417782ee2cfc5cb896914da011470c84ab095e0e0c1c28a8882ef05dc01fc03f12d22734022861500160274780802713b1060e2db822a82ef05dc01f81830d3e1ab408a833304ea18d20c2c045095212b449e84251275060e08a8b0882ff007c780417792d229244e98185030612a4256817702fe075c58881e30865088e00985a083c7185400f80450016027478041d78d3e12a435684210c7a38e2094c119025106f67d187e2808b114c022405f84823a62022c24101d6010c757844706f6017c0228a8513f2075c30a800b14e2298404e80cd136e06f45278bbd0eda1dcc3b787a10fb61b946f983e50baa148c1ff86bb0c8603ac24f85970b3619a20ebce7b0a5d011602282550665011622386490016017c51a8bbd0eda1dbc3728dbf0ef20274011837b019a281c735861508f61254139835b008a295c54e81d70dc1017e2978223048212b4257805f0e0202b41a7827300161a9c04e8649100a1db43b78dbf0dca255c735831d05023da202fc44706f614bc54281bd14aa038c4fc834f019a002c4e68a7100c6007402f876d100a293a02fc6e100be02746df87250dc2374c16781e303f229fc7648a3e8e03111c508825516e51a9e22389f304aa271a324c44716ae09545074495892a286a297c24101d6010c75783330a5e111c31cc69f0d5a2af224ac447092914be2238bc304aa29b224acba704aa298223dc22304822cda223c0eb08f6010a111c2230d5a1a7c31b8447095a06140c184a902ee05fc71c84331621088e223822315be0904075804303061ab42df885103720a8411c849514921a141698ac117aa13f40f98b20892b111c1118adf0b7e) (ReplayFast.packedGroup 6 0x77409683a11ea5103e0f185ee825b08540964355881a10ca199c3470865077610a810b06aa2b6c7ba85a70b5204b47a981a51fa2184c0af82fb1c42126a096ca5d058e030c2c980b5025a24544e88b171f5e29b40ee412d81860d541ab812d08650b76296800b066504b608580c306ae0d4c206840b06920fdc05f80c50c7a04b416e82fa86ab085408580c3058e1a0c52e8593016a0d5448a89d1148a2c5c591801f09f219ba1aac0c3021619c43438f53058e169c36785630aba1a0c52e8593016a0fdc2a38e3908660d546068d731ade32e42fc84eb003e19bc677430188660d5a170c4ed0a4504ce18782cd003236f4075812b02660bea050c2131376028208ec0fb0239028608585a90b4e084c7098f7901423b24093840f0f810b3618785a90b4e15744be42618b0a3e3211ac30d01d5042e520810b0daa08d40188a8b137e18da11ac10b0daa16ac2bf882503b603140618a6b042a0984037814b123204ec1c082351fc2254424c83a31b5908d608586d50b5629ac06180c503b62094130814b046909860058950846b042c36a85ab0146084c7f185810afe29045358f7f042a246438d86d50c6e140c4f582351d3508ae0ac826105fd076e35086b30b55042e10a810b05920b1c4348a41042629ac7bf903f12b6015431285ab0d321b3c17041bf8a1a1cc44ab410b90d2030c520821314d63dfc2c980b5124e397c71380311516136427381bf14ba042c54441bf9e820a84773805500e618341a6410b93620c040df86e9048209dc12f8953021600ec337903b003a3162085ca8f19d630fc67b8ce50e4200841c98e3f0196043c08585b10eda38cc143874501361d44166822a837f090468a8d6319e635346be853504ee097c01083931c7e319c695876d019616c40df874503b608aa180cc0b18222fdc1808c090a1a00041c9869e924f21a40618a41042629ac7bf82150b2602d44d18a0d0fea3d0415080550c4a16ac36786db1c72290c493843319ae24e4682492799b6341c01d873b124d290e2198c24941b222465f8a851419268e1098a6b1efe290410a8a430fea3d0415089a300aa156431285ab0d9e237415a89129487030c1098a6b1efe21a405a88891486283401d8a80951333d46bd8c1314da353a4a9cce112a6311a374cd4714da33b2180c24117fe30445fb8c15181214d4286825f04ee300c5f183010b62009406581db0dd12a1649c8d7a950340ec8194953803a19ba49cc4ef127121a606280bf042629ac4a9886900aa0b62434c21312a6030c03889a109be02fc4348a6b069a103406282d894ff09ac1644a798a02178c0d84a418d36290253ac4df069929c60138676924f044c7078c8b0482249a536c0210cdd29ae061835285c305e4170807b0102295a533c28f058d268e8128ae89273007c337426184c2268a09bc13705f5148e49c852294c3136427085ee94bf0e5c7604a5b89f63daa52bcdbd058d295612b85f694a7031431e800b0829293e17f82fb04ae277a524c4f30cc63852521ccb703e6343a51fcc0103e62fca51ac30f09ca20d40c28fe8945f16c466a4a25921a40bc46e4a2191ca40bc4674a1f89b23ec250dc8b111463ae44564a1784be09ac14f464b8aba158c325896a8e0b19c429e85728213181408445d58e0a17541288c7e942b06444154a138d2e2c52418c2ad1061284617d8fff05fd283e03b8ee0940f09b407649fd8f9227624fcc2d311cf08e42718aa6885310a449e42e185fe0b8417d458b8312162a3dac7b505fd20762aa881c8a5b00bc29647b5845a0bea0a0c14111cd0cc6839809085b31ed419840a19d920b647bc80a101d518d66a3861b1b1d113e8298634829f0b74227814e85c3095c170412d80f604b2256cc5f1aba359c6a38dff1d0612b24f9c68309fa278e1b1856c83a73a9431b860703a526ee2a489ba93bf196c7c049d980523c541ff440f882a103c1a849d384ba02424e6c1e31e69271e15388308f83004c3e049bb85b607aa4dbc22307e9268e17082fa86db0db439b467f85ea159c047464d8c9a37da229c6d908a519ce339867e933b04d41f849978b0a0c444cac55d0d9e25f62b1867112d720d4093491992320bea4b4ccc119420934618495192a20d4a4adc2a10546095c16449559cbe3fe471387e985d21fa2403ccbf100e31a24a8c357085e403a43dc607057221ea4a7c6cd03ad250e8298126928305740e8418b831e062c41d493b824e057441a81d087ab0f5470c8c091a9a3d9c67548ef8a7a239e32a84e48a8f151c50948b78d72288a432c0311c85217e42f846510c9220e6d4861b1b49215620483f090a3088c425c0df07e919fe33f8126906b183c30584e488bb04e422e4817881602b2403c2491a591fa626d8aa68c5f18a431781268fc3184c09347c1802e04223dfcf4b08650b6616c807708851ed616c80ea8f37103c08447978ce219f409346338c5618cc09346398c7203aa049c0930ae51e3636a85e30eb7414c31b40098c3613ac004440d86a610341ab475380de02223a6c5190fc11d1e0dc8915030a0a541b184e48e6707440958dbd01d51c8627983930f6a38fa38fc6a30d3218da385c157029a03aa383c40f05320422382c5d518691c0627e88828dd7095440146b793de3bfc26646ad8a161a7a297cfeb0c3214bc3b746a78cea078a0dec4ef037a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6a51cc58f016302c41064a2f917e0ab448546679e82060471e860f054108fe5178185047d07ae100821705c607ac33381e8945f03bc13f4a23824e0ff43094a1f802604f4257423f84fe130411f8011002e036431e8088941b20d414e4a099e76086a4efc4ed09e635ea4e8c021004a2f8a3a8c1590bbf086406940ef82b2034e0178a1301de02fc06280d285bf0b7c09e45d98bbe133c2ec45a38ea202b21d7c5a31bb20eba4ddc5550d76288a4d2c2111efd268e43482fe825302fc094497d875e026475548478566211a4b5cd6f181a32e42668eff1fc9259e53189b883cf079c10b495f83aa23224a9c555120125261f48712928701c42a2c2050a8925066878d6503e632da49fcd67049632da49ccab912d9086618582188db31b6436a82209223151c11e48879ee224423c0c90b07a620fa054c0a904330c4410bc219042d1cb67368dda8ca319444a743e989c61e0208ecd3904923342054c0a90e5a02a4443863106a102a606180a90592047445d86d505a9055e2bf85a08153030c3da80e7023a088410b8585005228a40ab8f3701520ba45a5411d87d20b1c061811d0c221ed407388bb0b4e0fdc10b8dfb126f00a451484ba87d3047406183e904410476443835108420a9402c88d3023a23da133c4ef0a1a099a1d8c84d0762258a493ceb5111924865178ca692330b6c17c491580d615c216ac2171d76088210cc06b04310a2e14582d501d5236e41b890111a6292c47d48c38b1e403a443c8871177030c11048a1940a376a449cfdd201d221e026806b00520172440cddb14e9103e2d48565081d0dae1a1836a90fb376c056415781ce3cdc03181570745018e014806290d305540a580ea909f22c415688a09093126c7a5454781b2151a2cbcc67197a0924695433b89fa0d8c335856c846b165c19d40dd9b6e16fc06e80d9046a08e2423c2a71185210e3668636907b23ec47e83d3106d1e1e424893710860f1c4234553926a0f2c49f418d8aa6063220bc4170f0e236a416c1d712811c26355896d0e111fe6366875a8fd70c3c4b542ab91760aac468444f8d9a113a3c0c4dd0ad91dfe443882d0792224a068c83d0efe20f43c080d08fa72ae41df47b5802239f2383c0530e0d00fe2b4803e886f093421b43c387861fe224fc025093d1ece2df8a3889071b442414415804e3d0a0dcc055082905760dc815c8f0b01ac10b476183261f4a0cdc57703351d466ed8f7e87e73a241f9415782ae1d423aecd490f0a355a3a8c14d07fd147674d851c8e6301b405946bf8d7e0e4c3ae46bf9ab60e146b2457f92e2259c1e4884e872b0e542bf46bd8baa3d5225cc8fb120212e443b44c1898209fa2f1c8a5054e22e21cac5e307220e546a7466789be004c0e7466591fe0ad4469463991ae0ad4485445f9cea117a2f1cd651a8e0e5c6b045a191ca3a744674581871a35622bfcd771a960e4c6b0454781ba03aa20dc6d50c6d0c6635f83188203040420d433b81be0cea296c547024d14460c980b888db144411b41cd805e3efa0e5c1cd143e072a227d053089e19ac093437580f6020400c43178d8a0c5a09bc3f706c613f433585728267157c2b28132825704ac09b435f8afe16042f1852a82bb24540ae4315829618f2170c5ab104a2c6a085c4eb0cdd01ae0358eb102150b7609c8458844b11b410acf4510ed084e839834c83ff158c2ae85a920a61d6c33583f683bb13f42f741bb8a1a0b820c3c65b1fb104b61a788b4824713f4207409f813e07fa035c215025a3f84085812d00d6159c2af81dd0c92108450481bb0daa084c2b290530eb6173404282ff05f6098c3c6830d13be0fdc3208315044a0b7409186391d1238b4777818685bb21fc21082dd024508968128224862b0d0c5c342dd862a1d843f5818706f2199c4d441878a9a11b43658665030e2692151c6bd1ca50776096806b01861b54109810b0aca157c2b385a720a60b7415f81d7204a077427382a285bb04b4137810b1fc20a9436a806b0aca157c2b3844f08420b72091c87f06be252443e895f12c625744b2892112c203e42ff81230b410b76042888a8377084c08585650abe3de44dd905307ed04ce223875a814309bc0dd844680d7042c096837515b61ba405084fd0c4e1c4c382827b00d60fda050c0c30e620dd4096835302661ba421780bf018a1b5431b86af0a5a0b7405047318dd204b42108fe1054a0dd4390c8fb0e421e7c470472191f60de446946e981860d5a31cc8d7055622fa050c12d1412042c1ba8adb0daa18dc38f86af0c0e028431c827f16f918e6260863886eb042c33885630aba1a0c09686d50b4e253c4a186af0c6e0dd415f446d935211b44cf46b392e21a863d988808c1b400c43b452d801a3be400544e79efe0d4a096c215025911b6232846d1119061e5d68890825b030c096818709ce183c812895b0a47146c1a944e7825a061c08585650abe159c187883509ca021417d865507ed077616b808505f5061e061812d030e0694109810b1ea61a1c7ba8fd106a63c9c0af8dad069a183410a8522830f085409680c306a60d5c0ee82131efe04cc52a82c88267042c7ba82131efe3d042738187069a029c3068523033a01ec04081328a470bfc17d822d13be27ea0c3c30f001a040c77c829b030e1ed2273ce131d920b36009834c83bb0b34085412d8216) (q (ReplayFast.packedGroup 6 0x13920a2c5590bb901d603a8466826707cc624409780223a52033c3770599006e033801b00d6025c04789e11de9025e00d86db00ce0e8426184c902ea05cc7a5806b1e1e39941cf842d06a618943c28737041a0d3482882db07f9019e033801b0db601ac16a8e9f1e95019e00d86db0b563c3c035835706a610b473286248037019c04b801b0daa05fa04bc13300ce1a4c099806700361b544c8806b061608440ea854d0b4e07fc0a281fd046618dc300860314c6178c04b846f03b622ca04bc3cf033212dc3e587cd0f2215d41cc80970ffa0d6404a873684670c2c22341fd917e0a9c45641db854e23120bfc8230ba2181c08180ff0c6e3c3416b81d70b06254209bce2b062d04ce03381331d9e006c09986d5089904ce033801b00d6076c10c81ff0266236c00d835704320e0c09b85a70daa1854035838301da2784047880d027e0b94139835506f635346048ceb07b632d4286817e826f1b5431381368267006c10c81ff0daa04cc47041db80d6006c36a82d503ab0c7c108801b0daa01ac2d5882503b63cbc4a84157843207fa033c0670036208c36a860710cd019e10c823300ce006c03586d504220bbc0ab828506ae01ac1af85eb07d614f43c688b506860b8c44d88c703aa07f2119c15700361b542c9899100d60d7c11982fd0c6e18043018a630542085a17ec2410c2a17ac13c896b042e0fac0fc870507060f5465a8c930d1a32f2150c08f101a0ba40ac82cf04fe25542364233803601ac36a82ef06ae055c11982858c6e1804301823f94c6023a119c2e304223bcc17882ef00d60d7c2f5871d07d61c141c187a913c217ba0abc01b06be26e20a2c9c7105d02e664a8d7a803702e4758801a817308cc1c180b900360d4c1ab8219028a105c0ab8216828b08cc05c83570422165c1ab899100d60bbc1d682e3070628bc1fd823f095a0f3c2388145119508ce05c801b046616a42d384190432105c3ce855f0aca084418f88350fd628d414e82a109c20b5c0c08910847f21e4156887084670d5c219801b01720d4c7a083411d6201ac33f85a90b4e08643fa82ef05c61604207823e844b0d1c477852c817301ac05c8383011e052c112901b003627841a983570b52169c2a689910b26086410b8eb1001607e40ab8233050a19c42ae856305da0ff4553852d01620d32142c60908de0cca119cd4b1aea303c3988cf082af01ac0478159101a16a42d3867f05d23dd4828820d0cce38f4167840b026e09fa05cc06b00362784112835306ae26442c9821705fa02e44cb85670cfe22e447488e5119e0a1445240b9842e01ac4f0854d02ae0be41998233073e23a446788eb01722292119cddb1daa08ca199c90b11ae243445680b99c6202e2119c42b04662a64512423388ca20e442988d482af085c2d3806b0466023c0ab82e920e6110c05842339d62085c10c806b2036169c445815902960ba4043807f0016110c106818104660cca353c6a70cd60ff4751473189da3d9a304c841121a23741e78e9c86670ccc53142fd9a9635d4607803519e108961a9835700d608941c1808f033e0bf21bdc3910d7a200c65b43559a9635e4632849f1a51089600d821106a60d5c2d485a7063e089417ec14b201a0c2c1a9800b04220d5c035835506f5089603589e11d623c9c185808f0ace0e7c2f789cd01da0bf476a8225152635e46328255197517be12082e3152618242f786ff913e075446646099a1a342c64e82b11a1d17be2f7847312be22722f7c86d03aa21ca2cbc3ad0f39160646f883311ca21d437f88ea875b3d0421941db86a6076c03583ad001610341bd43fb906220fa18bc31715220e5c2c043f393a219da18bcd4f1aee0e2c6ad4035804219da00dc01b0d361a7436e821706a600d420b87f51e82199c14e895b041a08b42cb403580d6006c36e835313220fcc74f8395106623a44728157119e0c5c1a0803511c50fce1c1806b00361b741a982170d9e1a641ab89910c1205640af807f074610cc1fd8691080e04c41c084db09c617bc1f9460980361b7436789911115165e736810311022a9a2bfc90111a623ec41b885311d9006e1ab801b086512e6432846d806212ea1d6c5ab06a6002c312401b843226440358f4100361fd43ce821105de3994412840d063e0bc41bd811f0971006e03582d51e8208644c8806b0b26084418f857f0cba0bc417382f301e2397c0478e650e760e0c48d8825081a1cc4802837b08da0224008801b027a121c1d18359075a165c40384d1196a31641248d2289a30ca4268869e8aff2644035882506a610341a4837b023e052c25c44ad855a20c445c88bf0c12225a11fc0d3047d07f644d88fb106e07f447643c1878215fa1f9c4ad07e623ea361cd471c3232da1d6c8b1114e2254456882f0d860eb254ad0331a9d2a4e6a58e19197522662798a931c91025e3fe8f09012e2262548cd4b071e3512547c8230d25213e60a825517c5211e47b842711fd1e76423884e8d271e747b743f387e610ac1e4885e87830f04349883a927b0f2449e46bf8d7e353c75f8d46842717e40e48107042636f250fc015143d104e209884a951708640914a898742023a542c21715031b6c75d4a75a0da088249fc93f1a4929b636e882494bb071c10b4a5580f237ea525c555135108d611a80ea948b05640474a43906a0a820dcc29d0372) (ReplayFast.packedGroup 6 0x28840e0902f0c720b7a0e0c06b03810a7e812829e87bf09041ef446d8d7a1b0a20ec607083a0b6c16986b086c301ac47e42d990ee03a445442b18af215540b4423185ea105a10ec2631e19070646c88d711a206543e2412d8d220272094c6a5025a398a03ac7c100e903d6731873d1059014e10084bf042e013c029831f05b1024e340870115b63dd429d8fa709fa0fac29e809281df37fc129846d0ee503b62d787db208a176c35c81130f55034e00e825506c1011e02380d318ad011e0778ce901da301c0238cb31a8213bc28680f50a4e04a43f140f581da301c0778ce91a8200ec0898d2f063a03d42c9821d03f2374c39a81298eea201469940ed808e32cc07680271a6503b607a80ef19d235042868047196613bc69e81291a86166c29387e50e5e385c11880ec825300a40238cb31a7a350407a84ef0462206469b8d3305620e147c280ec81eb34cc05a80ef19d235040238cb309de34f457e80c3180e03d481c8a5b04820e440948d3e81eb011c6598c57004602d40778ce91a821434603803b00b6044c3788d2f1b7e150c0e040ed8482011c6598d2f13ca03b462b40ef9a8228a460380f501de34ba07aca29180e03d41008d090412081c0fc804719662bf40f98d43063a3d4469a851b00ae3bf43a688690f2e0bfc52782fb048227ec1658fe51a6e130c39344258c0e210a07ac37b1a5e28a460380ef95fa044c0778c5681a7056457e80d2808f26fc6978047180e03d40898c56808f011c41040f58b3a011e02389bf1a5e030c07a404784ee315c21289bf1a5e37740234425806226fc13b8f1518ae34bc57e815502261094603464193c218d61d08687122903d63b580478226301a022c0f5008e00340228151009118ce36e82c88c4b049c1f58f1b1c3d15ae7a08f7f0ad5183e17582c88c030e4c44c457b901a08f2213c4df09b63c6c2bd42b5882603aa0ebc2e3027904260eb8108844f064c21385fb056a089a150c6370b5618043018a6282b70ad4150412982b604a2305c15b01a5182646782af1149175e5478416871f36346c1838f1b11156e1cb87d0866b0cd41d644d789e21d243a587450fce135c3fd855b0a3e175a2fbc31d18d50a36093828d071117be1268e0683d708040f58e0a8bd7016c73889308bbb31ec6d3825519a11766216834c8a5b19f433885610a59174636487608b034044219417d85e6085a0bdc17d02f616022e5c72d03f9160606f85808b73015c00c45979a2632ec0f98d768b2334840f98cd48b03212c7f889b68a8707e41bd43b7876e150c6c984f11b21150e27484eb1b29130e03485391f4912de2a187f0895b094c7d043bb89ee1b9a19dc6a30d320cea1d8c62117b10dee18e8216868f08644e942df91e229a4484407780ee0b7a18cccd11b4a07cc68f42c189da0c9215ec3bb0b7105d610c89e28247048c0ba831d057e08844cb8216824708c40ba831d057e048c1ab8f6d0c5610c421082a50442085c1fb85a705f20b5c16d86551caa259c3904235926a24f4422417582460af41108123057a02a40ba812306ae18ac10c85a70f2d05d609182bd0442048c15c82bd01520d5c21884210432169c31982170afe07f452a8dda82470cf42d385a9043205d427e81230aba1a0433586a70a5a0d441a987bf0151048e0ba82190b52048a0bac5a7046a05d410c831d132a0b02148c2190a5908fe10c87b5059d08d62d3821902ea08d44ca82c6846b0bc40bac17504630c7405441759b92278411a8ef5063a0d5c210835308660d1c11f85650462298c71b835706a610cc20382c70c22172c320834702ea0d0421082a50a9a0dec18c423f854a3bd4390423593c20c74163835704ae0a4411a86db095a183c305823e85230c7417d82c706ae0d4c152854d05223dfc2c283b10db6388425b8836876310844454231858e10cc11a83470462298a18cc3b103260de418c89a8876325941d889631f1e258225bc87711fe240445b88f8896b088c511430b86c60c2a019c71b20a600ca20dd053083512b616389330469122e1a98f7f003511be4c18863079626aa187c30f08dd01160be8044864f1aec19341e1946e0782238c06b0add117e1b8845e88df1b3c325404582de0112193c3cb064d061e3578a52827704ec0c3436d872e2922055c58f01560db2236c7db0bb102ae1a280aa8637362470c8cce83ff1dfc0ff83d30efe0c6c0ff44679c1210ca058ca05016111364508a3887db082c10e40b194f60fb42c780b100260742215c691086510a61a88357009a3a4a20ccd9d1b4218743108da6881f18d46c543fb9af235b430c8d7487b7151c11b43d588621b5a1e3ce3d015a0832057cddb1efe02ba1dfcab90e6d054e42f88608293054c0a48048815702ac1df43bb861a08da080c69703be04021b6c01901560db21dcc48b13f507860f08164875b1b4475e4399943e073a1bdc90111f2119447d4377885222c21afc87d06a50d56010802517bd02be1dd83b9015e14521a1c40701590cce2bc87d686170c2c09340ab8156286218dc3c710510c5e4008a7a861705742c842fd8fb60c6a166c5f91c761faa150c4b5168d085610a88fa850b1a8449386b2846b17dc163423391f6234c47e88e1079a3a720ffc77f10560f2c44241fd9e7617e451c41db8bf20d420eac1070c2208d4492417f8ace0b520bac86b163a))) (q (q (ReplayFast.packedGroup 6 0x81410781c100ea031c03b81870c1e39b44b6813a830f3c9c10780770152031c7d681c1040a0aac11983531b5a176203bc0c703823c9c10280a506220aac0cd821f034a08cc2a380c3066a120c1a98077030d087e793820f018e01d410284210a9a10cc10f813a833701d4793820103363d042198f270402066c3128f41018e3eb40e0820504660d34535419b818e01d40e08f27040a0c440cd8a7d1f5a0cd435182c284670ef42418a048337031c03a8f27041e10842a6813b1e4e01d40638a7d1f5a070410283110f2e087c309413b83b20b7a063c1c10ad23bb403a8f27040a15040638a010865031e188879680eb07040798541054601d42b487f880eb0a8c0e08f270402083c155842101e615347d68a7d084a01d4063844d090608cc1758692818f10943668de701864184210843106a6031c1a680150275031e142819a80eb03cc0e082a3084a1b3483088431e4e0c447368443002601d4063870906a50a8e0e08f27040a0c44315879683830aac793820f061e21fc2b884210a9a0de40e08e8911f507060e088dd11ae0a8c40a88d486f30aac10a830f8ae2069481085411e4e0c44061839f1bb60d4c2ec8a0f00150aae187854105da2a9a0cdc1c111f60de4460819b05550c3e042857085871b4421687e085631824574887b18350abe35d82b083af0bbc0eb42838b2236a20dbc38b036d08a600f802317cd070e0e18cd109da330a0e1c4ef09f6362a055c1f31a2d01e627e856c805b00a40618818800300b46418079191e02ac646800118d618ec31082c3121d0006055800117d6030c19e4001800230f403c84b9191d0006016800106ad00b664681c300f2323c6388c7f072610840168beb06a607f46228229187a17e472f85a3081a102c50b422998e201e4647842118fe0e4c6468beb03fa14a462241c3991a01e46478c7118fe0e4c2798283069e2fac71f876f0dca1db43a28421038607f461e8c450bf20a0403980311cbe16e4120876b019208a42698dc2850731d463f8079191e31c41c984f3005a2fac71f876f0dca1ddc37b876d0ef200847e78c8c83fb00ec01084f316d614343b686770de616d46df85990322188c4ab41c380f2323c0e181f303da313203cceb1005a31c463f8c3d00f231ac0fe8283173e38643b682410486375c0238c7101561904644828f073e31dc1578ed505a6313424a85c919010abe6389051103e313424a8c80851f15c453e880d13ea023a141cc7101560e0c1c283910ae231dc64483b9011d07f66468beb187a01e46388c7f1462070c1a98f7f0bf2081c10780c503fa01f404182830a8e16e20fecc6b18e230f40fe8e19055e233a0fec0ab0ae231c41c88687191101e65f58c71015632340e1807906a63dfc2fc8e37041e0a0c0fe857085070d5c1c1839f1c320d7c120842f201101e605582a500f107f651880571c761d343cb40ab88d230f41478c8f18e200b45f580210b26389c0188e5f191a136414182410d3e2dac33b84d30a161db46228c750e8a0c3c02b85f91efe0a943b5825f050238240fe8229069a032405544b98a52070a234c02d051e323c29485f6861f378c72f428f991a00b45f585931d6230f427784690a4e1f943978fe506a60904646802d17d63ac461e81c30b4e28c428d80571efe17e42628211061e0a3c4d14469991a00b45f58eb1187a070c2d485a700d614142858c751efe17e42348565073e048c329835e88d301ac74f8c8903fa31fc1c88c7083fb01ac406858503fa11a425c8c3c88d307f401685f683fb11a461e8207040201ac0478a311d3e05544348643191e16a42648c7f078207f41478e1918e111a61008c4d00d600b45f5808f101a0aa40188e5f1d6231c4646801916d601cc3b68c771bae2adc54084351d3e0bd42348c888c8700b45f5854d0422164c0fc8c8d1d7613a436a8f67188a14a461e8e5f15d2378a2fbcbeb03863232294ca3103e6014c62640798bee0882016cc71018632340008c3d09de00b4647812318d601e41a78c7f18ea142c32185291f86164c10d8f3b0f060acc70c464380f20d3c63a8c7f005a323c0618c8d0fba1f8c3bc87750cb231dc014881880f3000461e80790fc61dd420a4079991a030c0168c8f024631ac31d8c830c4213342c982211c821e0463f402d800230f40f98c4d00e22f1c0af8029018602342a6807907450006646802d1ce6323c00082c38b3631fa000c02d1ce6323c63880c30506000410d81f9191a28a43468c44800300b47398c8f18e20004141c39318fd00064108de3058600040168e73191e3234274859310421dac3218a29188a0a0c79f4643805a39cc646864310410b0e0168e73191a208416186438a16143463a8c45009a3dfc71d85f90426290450b42c398e232342c9869e80f328c40f98c4d00f227f20fac02903e9070e6228c7f18e2143401d864303860a0432a8e1901fa16d41208c6b0c2a17dc161465587220e4c6448641191d190e01d84ef003e1cd46df86f50eea1f7402d8e3f07a20d2a147c28f052631ac232c243008d0a8e32184650545194e70487471e8114762b2851d14c5192e3528131163518e6056829c8c4b040c14d45db89b2073a2cec8c5055a244a2a1c69b0d461aac312453d8442085c2c2820c8a77009432944698a76243423488e48a77118c4b944c3999e200c6c442df80d6) (ReplayFast.packedGroup 6 0x136c27e8501133627044d783370efa1de43c4876d04e22e7c4cc8397075626f2049c9d71ea2270427683370ef21db40498383173e37f40b04093800606dc0f089bd0126266c0af81d283c3030c1c581f5133106de5cf8e27135d00164eb80050eda1de40db4005894612940f083e307c20014267832a83c31e8c3bd81b7866e27020d2c33b02d73f9c1f58124828b1a0c4a44061866e0c0c4f4404380862ef2001c9d702d62624001899b09e2128c0f089af004e05144c58061065a1db46eb827113320e740db4061828a262c1c1838d133201840f98792828b009c2518b8d146605140d289dd049610fc37641e182d6000c4cd8989067e270c01084f102be0784196876d1bae09c4151899883c300c41c681e0867f05ac4c48003133611144ee815f0062074c6ff876d1bae09c40f0c7111331074e1c1838d1332030c0f0416b9312000c4cd89bd13ae0e5c54187c70ee605aa0dbc44912dd065e25384a5067d064e27b8b61104e1dbc26987de8087354c19b400380860e7c001853f0ade13fc4c489d7135e1e9437589dc808726644eb80430f260d9c3c587c71312000c0c9865d032e19044de4197894612841c58476832715c41c1839f0f2626644eb83671bae1db46ff8b9f13ba06d44d7416b973e37fc0b0c9af088a2772001c0031d6226ba001c9d71382010c3c9806b1312009c00180bb13320d9c3c78dd70e5e1db44f789b113c2281c4de81b713b902ee03589fb073e2d4c047400380d6128443089d70b52164c001816102d602ec37d873f0326085c18e89b1004e26244e084eb0d2a128415282510c36065c6dd850d130e26d43ff805703a624a20c9c00302d61a2c10885c70942235a021c989000605ac34584a100ea3c9c1e180430b26275c4a5821109ee27044da8eb10a1a26bc01381971076064c46b40439312153403a83c307ce01c42a089d71d52010c21c881913ba00c437589ae87cf000c34a84a702c205ac34584a110b21c0c4c743c39e4e01d42a680030d2a129c251816102d61a2c20283e7073e376c1e188570e062632202cf270422164c0fc89d7129613dc4e089b51d6214344d78027032e26c40548f6713850f9e19984910ae10f0e828865b00ea3b544c98a888607129c252906684e30e345eb4227874e09c20cbc61b0a4a27ba0c9c197205504b60fc811b8a86226c08d88fb032601ac47e86c91d9a1d9c3e7822711c20f341e184bd025a23b2113c06b11fa23ec0c98ecd0ece1f3c06186c9044e280c4c884bc844f021443b88fb0d22205404e8aa311f1046e2a1819300d623f4364830306263f8447f866520261d8c3af87650e1e1eb440487ed0236413c47b853b0a6215dc36889532059046e7f0866511fe01ac47e80b50a3e14842ad88f7044e211c25280fb080a100c2fd85af1db2046c01e80cd003a016c13886f10aee1e8439287d50c8e0f9a2adc0c3085a0d5a2a3c5551d2d150e469820f113514ee47b907711d909c64f3803d04e114c62168f48844f23dc11388d2829325a40a480010492011a0a4c24b147900ae0158e7f02920172296c68315150b4624685f28433086416845298432150a0a4c21902910ad610c82b48127086404940f5843203d2283c2190a590a3610c828c85170864145430b84320c2a1edc21907b512d610c84b489f708644ca439984320e620eac21903a9139610c866880ef086403b44d1843226da262c219122112e610c8a1e895f08642a344ab84321c2a19dc2190675127e10c8868892f08644164489843227ca242c2190f2d113e10c844e862b086418a4469843219ca226c2191399112e10c89d8888f08643174443843212ba209c2190e650ffe10c863c87fb0864223403f843200fa005c21900150fde10c83fe87eb08641fe43f184320fda1f5c21907d50e2610c838886c708641b142cf84320b3a139c21904e5097610c825c8447086411141e38432078a0c2c2190309037e10c80de8093086402441278432049a075c21901d50efe1048f8c877b086442843bb843224ea166cac905990ee6128800082831a8c0a043798bca17b427240cb8196091429d436b8432101c4bb433586d60efa199c075011d061e0c38d9b0716368a188c3930b3629c2186c05906ad014e10c805286130c2419943078b7a3d92168c4fd0c923a6c1f54287880e3f020fdcb9f065213b465e416d81863a4a04dc6d51d7500de27885b1003a0c3425590190cc2197c3b680370edd01862248a04806f127c0c487450bde048425485b10196009408a809b05a214d439280370622141c4bc4037806e0184370409b8bfa0c1c07c80cb004a1d5c3ac87550e9e20240b687d9050e3eac04d85070b2a14c40fd857c8637166c7b340db880e389c10c84dd07e20fd4244844b01b618f404b404180821802188c485101e3eaa187c0c301cd0c361dd8b60858713b438c42ab807a17aa151c0310e210a2601d80210cde155c37942858aaa22ca099cc7d026630d2114c229186a00745f94233842a0c6a112c901118e226c3f788fc843f0a243d941a589ea1e843fd81a483830a0425441a58ab241120a2c25509e216bc6fa87a10ff60512022c2190089066e10c860a830f0e4c2ad407782e201da027c04f098901d60358074811300bc04481510432125a09dc30d0449031e27484d080ef0604209407581860d5c2a684211e4e)) (q (ReplayFast.packedGroup 6 0x31a409289d1186201a4633859f09da2f8c5cf8a8718b6164c7bf81fa844f0524085828e83f730c45cf876d1b7e319c5f18c3f14b618fc4ff40d7824a2f8c793894b03f227fc61f40af80d2166c633406980d2311c057826318cd02be0348c47024a252c00d80af07060e141c883330ae231742498c64815f04940348c47129630fc1f98c6680d302bc618802703e631a4092864118ca0e4463381fb0eda1dcc3b78e190f8e1b943cc84cd0c2a035c00080690292174c62e810b0d5227ec1d2843507b2114423e40af815e2f8c0928c6918ce030c7428274815f09f4018802118ce19dc61f871d1d62397c0008c690a6a0db4632825f02be1c4462e80af044e316c32b85f884fb00c41c9838518d2317427f805084eb316461f83111862166c2a6826315b2311c280853500020db463280c304e3057c6ee426398d2098c62c83930b3601c40f58c3f07e6030c7138f370fd22082131cc5918620c4461f81f300a6311a0fec675024d049662c8abf024a28a461f412598ce30c462f80270a1a07f45cf869f1c3237343b685930ef2098c631834f18b60d6c09242638c2a090430c89b3000107f61c28125805a3172085cc651bae31641cf8c5d156e125421a85c918c103ce1698148813f173402c8c590216311c0298357187e006c21080f318d2027c0fe410b8e3a30c402c81f318d20d5c07fc0d70c5a189c002848881af1a0c09285a70b5214b204fc39318bd00461698aa700e227e427180d7047a3c94262801101fe0ffc52c4069835608c400084f902920904085806918d2166c0f98c4705a627e478c8281040206fc61f406980d209d462340698c8231941318359000201a429c822718b6027c62c8ddb05820dbc3b683cb1bae29c42978495187e318c1a18c60844f27241d384010ef9027e29c80690c823194131800109f23164160836f11361db43b783cb1bae1b945388527099a2adc2848617087a027a085c1ab04620d640a4810b18d2089c1d28ddb0b86311c034853906de3162085c01f03560524000859b03e6042c6238365187d089e0d58231003e089c62d826303560524138827585a64142138c1ab0c8231941188c4718b20b0452d876d187e375c056849506ae101c6304263870e1904632423184620574427423197de2cb45ef42198a36015c20941e99c120d3428b863883c3109434940b183c20a94058842505e60bd434941e185e608c20efc00d00262974773419983321f120e9c86f105e22bc45989bb115502260448919088d073e348821a836f057461b825319b1065e4528557115d061e1cb8393199d05b600f8be482c312ac388414185f205045be415d849e0ee208cc187071d02860508273002e035c257410380e23cda059c0b3023216fc1318f2501860ffc08380d902060a5c7dd808911260d4a0a8c101003502ce34180b2823316fc1318e351e4a1a0c1ff80b2820b16fc13185f4816702cc173867905a902ce2df82630166025c11e410182ba073a059c5bf01620bcc33682f50cf21a1417687b7047a08e400b801501fe040424f80b301120a3414a8119209a04120a3cc7d0253044c6104119944e006a082c427070102ce10580b307d9040617685bf05ea08f440686850745035e10181e88167160c05940bb852a14640e88015059d02c634185e10bce02c40448a4101760bcc45d8356817719b42f085e707d602c6734817c814308147fd400380060c2201bc003006d024e0018f04811319e4336812680c3110c0e8405d80d607d4022c35306ae001435480bb2019010e2d380430ac614fc24290530ce20a44343804500ba417c219405d8ac614fc33882910d0e0df418b801709a101161a8804380d614fc33884fb0bf20fd402180b106fe0dec007801300ba006a021c6870ce2158c035853f090a414c14884fb096a04c40474005800a010c02285e10aba19ac10c40458086011453786490e7a180c302855f1fea41cc70d8356809b0844245404580861b54002862706c6011410c84fd0ae6298c0268a290251013600284fd0daa189c1b18573008a010c53185230035011600286270b760fc2021c00500861b5431483630c6213f42f08e9b089d010e05080058daa01ac2d3800502460a82002c00500d6048a002c06b0552169c36a871f092e038c00d4003800a261c4eb80450112010c4c089af1382000c4ee804d1316101c74689230dd9000e02289c1011226bc021898100060c1c0304045808a270a044c71d0005014629f8819073e11c2026d0711009010e0228043022a270a022c045009a289a021c04313ad011600289868087010c4ee802f00a201140a881de80a3035c017800500da00640288986808b000c2de8e75008a024c0bc806f0111024e00185bd1cea00bc21082b502b20402022c0d7005e077c0a3815106ea3d3408280ea808727744e0800304f6010c022816c8087270c276800300420cac3b687a10232018413e8003094612945328a4707c609d4021406189da0084195876d0f42128c25288030482262c1f18043819235a2002c00500c21de43b689d7138220144e140059382275c0498043000a000c27683370ef21f744c589dd02c226c42d2835d1369058613a892a8127024c4c04043812626044eb80030086058453b8a8d022e2c620b0c9d7008610543b68779032e28a45594093800a000c4eb898b0126) (ReplayFast.packedGroup 6 0x85a0e8c5450b5505fe0ac8a12827b00a40068e0c815702ac6bf4049871208dc02483da824700b4091405994723fd2016c02d0742016409e802d0a9a05fc061802d03a20d4c1ab813d0d323af421983490b020e7c04182dc83a3030c035805907d200b41a9863503a20e7c0418135069211720e8c02d00b204f42a6817f80d602140bf88fe827b0164061806b06ae04f427e82b48343232448682af113904f601681730a560a840358059073e02144b6890111f623f4501818f10ed01660b98059005a15842b486830ff1016606183570d0e0eb4219802d00b21a1c1d6802d0ac2030c03581db06a500b6016806b14e50346217863a805b030c1ab817300d615c406886cd20c214ac7d680c306a604f4016896c827b01d41e3813d042d034603585710d0e0eb421980d1084201ac0ec854d027a0b7a0bfc8fd10ee240447c86c10b1505ce18e812c82df38e4028416788ea1c5a0a4c3350fa5047e49f811f1e5903de03b8350812b05241228251048d01de01583528003000430d8c270226322a000c001022630aa026c2ed0099010e02180f705e6010c07b849111f6118c47c849111f604b441b83cf156a193c46986cb0442085c3678585024e01dc2e38095093d03de0b3804303f603dc2308ef50441059e22d81fa81ef0e0c11384611e9604b2021c04310ee11d4480404382fe23ec43b846b08c223e4241864f0da20e0c4fb8421085a10c447b88ff01f606844768f4b02ce1324469837302de05cc36287c301ee0f5c45483dd06f2100c02187b111fa1da476841a193ee10c441b9065078a026447f88d30d8a171a0bfc3830c1902a619180a880cf137c0334155883223fa036c06b00620554046806d00e6390c1548e5f02fe0bbc71382170a7a13640e880e706be041c0d041df83be08ba0aace5f02fe0554018806b1e2a01fc13582ef1c4e085c26c830305f2006a181c2070886104a0bfce5f04d601ac732817f0422389c2ed82bd802e006a0bfc03100d61d4c6f6817f14221a6475882d482ff01ac04786cf02fd084e1b684d51499069630d8cd480671b34019403f8cea00fa09ec06b027902ee34d80ba802f030c6ee400f801e005a0b6c02702d90126035804880ef170403b41098576107202ac055042503ce0848126817b0a942eb40598ad2141a015c02b14520d3c15e8303034a2afc10b847b0b52169c06180a900b2039c3da80bd005212ea05ec4210a8207bc05e843102ae15fa05ec94511fe105c07988a7105e228c04c86c5017a202c11a83c510de3b5c47042bd81860c0c1104295857a0a541314303863e0be6061844a84e70c8417982ef05ca09cc11e85a709ba3f9a123c24704a630ba015c0c300550bb606181a7089509160008047048a05220d2c4fd05da1a0c0d242ed85da018e035806285db28a427e85670abe16a42d3834f03c61474531905314c10b6e7c889e480871b3c0218688831f063c23985550a8e1a3c3d342a1886202ba00bc01700e212ea092c25304a230ea019c5e70065047e092893e808b01ac74f402d805a01140168353005a0e7c1ab8a7d0ae20a843d287a90d5227ec1da83b30682121408f880d011e0bb424f82f30e0e413208fc485084219c433e8641018a120c21983bd0c56253c07b81310982047c45488770e1a22f2150c4ff05410ad6313862d02e904b609682168547006c28a85aa84c3181c77340498b0a160c7e9400d802600343e480c31e2a0122126c02109e61cd46df87750fba0ca42ab834a806f093401b41fd84220b942b5417b8c36064a09ec0c3063a1a0c343820f0da60d5c09e85610ad21d6c0bd8ff1183105ee2b485070f7d04f60d1831d05e636b41078bf5090a29f41ab82e70d0e1b4c48b86a9017e3eec09e81e906a504f63cd80eb04ba04f4515840902f500fe0f1803e83eb19ac0fe41db886604b47cf40d181860d041a9409181221f041a34051861a30343718d5f1ade35240288d7101a233bc18882da81a301446b8830d181a1b8c0258ad905f232e2028c30d181a28a402882b51abe1b8c110821b1c82034451c8ddb00ca0b9c7364051861a303437182db0dc60c34606802900a2164c6a481f51ade2e7c538876d19de375c15183510a3602b413081db0b52194a17cc1f3097e344216dcad9197107d615a830d181a0e0c0fa875c856b0c340618c0c8547355c1d28ddb14163c9c68842a18062014214bc02706a9008e01280231ded0a4606183f6851f115c22c41e183c2105a146c07b1b7a127a13ec28b098909d663c8d6102263072131c12705ae09ca113c8e103f71e7c47d41a1862a0554272414588d2127209dc099012504961288464815f02bc3438e41024a15c426581a105f601740b980c10b4e1b6c7ba83511fea126c04584111c41049605786870dd239043a1839b05f60d44092856509961b6c2d3855f02e604ec06080ad123e0fd416d853c824b1ba448140af8dd202ba085c3cb1309035e6258c3703e6321a057c4c714e9027e04b8ded097501a625c81d08073317c62c80af18d23ac403480af18d2164c01c8383072215c43438c64807302bc634806918ce30c40928be309da2e7c70c876d1b7e035c623864103f6051405a86e9041e1bcc210809f007217440a4810b119d05160348593015e31a46338c31173e1db46df80d7188e386412081450c82090411341fb815e)))) (q (q (ReplayFast.packedGroup 6 0x5160238d970a16334c01380c900d6164c16d86ad18fa0e0c5224129808e01ac0a1834f025205fc63e4129808e04a20a1c0470283276c6b2411d8a1a011c00e859305b6099c0df82451aca0904140825b1b51032627780c8822f011c04d4105808e2a0207cd041128d0306023857080c7171470c872b0ab20bf202ec683031a011e02380f680a303e465b404780c6011c091805d00a23dd41a7801b00ae1764210806b134a15fa028c05d0056048c00d89a500a2076a031c1230ac61b3c2ae80630b06030400d805715920eea060c02b00b9018e02e812300c600ac00d406380ba158c40b8ac907e10176023806306ad014602e80478b52169c2b3856501ee03040238259134a146c2fc87470281011e06085a90b4e03dc0918047030a298c28b801b00d61ed4131404781ee048c00d834f015e157c2b2806b0182011c2d485a70ace11340d88a0d08521e7404a837700a1030607b85a90b4e159403581230182006c1a78ad9020a06140f1842904fd041603585650abe169c2d480c10246006c07b834f0c92041456c856714c60fd40ee842904fe0b5c11f410581ee0d3c0578123106a290c14e8181030a052408280ef02a9030607b85a90b4e1594091851b00ae17e4027874703d20e7c06040ef91f623b41e4883681a3082418540b7886605ba023c12302ae0ff420d4021995e328c01086830246008432e80b71942011c30d80ef185e02c42ef40219946045c01083e9005a048c08e80b7073e0e846528cad05821db43b98dd70fb6050c0688ca9092a10ec64d40d1994e048c65080470c36008401681231cea073c068846e8287011c2758ca10c3630bc13f8095095a16cc068871f133a32a208bc117185e008413d8948822f048c650811702262fb208bc02b0246328408b8caa823b238405bc021194e0e0c651857107220472010cca7004201ac2c98123194215343208cad19460e440a1802b17da2dac419876f091602dc3728211099a233c30f81f6828700843208cad19460e44655906d096625c2010c5a90b4e0e0c2c98123073e0e846518ca5195a0b043b68dd702862fb400d802112961a7c64d8505092a298c1118ca88287328c1c18593058628a4648411d8d0e32b208cc11d18f5040e44382f1032d03ce27984ed1b49034e43d86cd0bd23a9417a82eb00d1033e0678182819313a46694075822a30d2032c21700671b740e84005844e34640798cc3000a09040088d310492090c63682471a8d00161138d191286362c0798cc300ca305c7f287271b7e00cc00280c90d0a01d2064c2271a3201940798cc31b16305c7f287271b7e00cc2a5800502be138c26d84df12860324069819b18d9034e6c78c1701ca034c1138d1902060c740f382fa8207050c6a340d381e6330c08a8d8709c6197420f846901a621546c240c982be089c68c80711286362c0798cc31d3e07346d680b5127231b461481151b02361c1a685d908160512002c2271a3201940798cc31b16305c7f287271b7e00cc2a580050746046447040758a9207141f583568067089c68c89a11bbe00ca032c2271a32030c21d8c6d020604fc038802901e6070c661800d003203243de403383f208ba002cd8b0246351c00286211b0e00ac01982271a3201943938dbf00ea07e4100822e80eb01d40918ec9042e086c00986dd02a1001600288fe80cb03cc66181231a8e089c68c80750386273c21d8c6c80670014091824f0d4a1a64351800503ea2a2a002c123044e34644a180330e3e001419d4033844e346479382271a32150409182511b1e13f401983eb00c909460918d4701e6330c12882271a32080467c86151b162fe41138d19040233e40fc80f30386373c6c54227844e36340918d470ea20a9c136863b0056050a153c2271b1a1a0c153827b07f90a9e63682271b1a048c6a38d8b01e6330c4f287290dca1a0c27e826d0c2a0a9c19d8fe707d6144c6c342a78b261332136c8ff044e36340918d4701e6330c13684fd020a34c412186831b162aec6c2811118da27943938745055a0fba136c2271b1a048c127c40f11fd091e1368440844f03cc0f98cc281e726fc036871d044e397c110832105de0c7c37e8e65012e097420788ff0e3e14ac0794227818626fc6a384450285055631d815482d70cec27e816a844b24b465f41ff849e090c62a41958d060ff20c8c63b0832047c45840658a82192403240e990b61e1c0ff80e9056600e20b1c0730df9008e0118c328287305c0898c6c81f33f7c5f940998442024e04980f91135024e23c81910132223404988fd02c626a40a181210c8a091a0b1c2f10125050e171895881f311e40c88099111a024c41b819511fa0bc44d489bb133e023c193809d902a25fa04cc19110ee20dc47e8e4b0126064423c82f10429024e0c8887708f206440ca8837012623ec16c88fd013a0f4c82187cb0f9a1c542ba87fd02c6050a049c47911f623f423c8191106e065404982e701320854725409991220854408409381e221dc04982bb085e1932049c8c711fa024c45e80e9054e27ac01c409382420c141e9892f01f2108c049889b01321a4449a4191906e11e415a819105ca0bcc47e83d3120208942aa88111b82089c47c88151b7223b215ac47911f5091e3a08860848b0954133422f9b1633e44ff8c16832b062c0ca8a1483f71a4410b41db9bb6) (q (ReplayFast.packedGroup 6 0x1bba02fc24919ce013e2df827d01b900462208c41003e02d461481f30492338c0088ce6807b007c27a80b500bd007e0038123007a007c681403d800e048c01e8241088231f412a8da9049234ec2df8f25043e03641ff401f800e048c01e8241088231f41248d3b04aa36a46d280c31842007c05a8065017e0a0406280dc807b200c0024007800e05642ef8007807a0e0c061812d041e001c002804f016a00b4044873b02263dac2738c40807b04b4003804f00d600b405e888705e2031c0cb4007809e01ac0038445007a111402780691d6202f2034c04f00d2001c158855706c101a60658445000e013c035803d8ae2221c05e4007805a01a41c18005009e02d40798089022638fc3b68739088a02f43798f6b000e00f46208c7303d63dfc62481f9041e14d4042885d03c901a6065804f0e3a078412f80a3005a01a2051c69b0d9a0a7c3fa4069809e032c06183570e3a078412f82eb0146085c0528eed016228ec0628e2709b2136c553820d00d2034c23340cb85e2397a063c5d5016612da05ec0c3028d02a6812829a809f030c6058361016a00b46b2804f196e155c4a0805319da296c002404f805a35946b184e90186302c05a804f000a2754676405f85120012027c0c30142026c027820901860d4c0188e5f00aa285a027c1eb0142013c016850100bd028606184e6809f028414c86110a32013c061820f038e00b41af803107fe0584748812a8143030c04dc5f906a5022604480c3000a0d840168c21017a302c04d86930aae02a204dc0c301422fcc107802d184200141b085570152382c04d40a1818602f4605802d184200141b085571c32090405040bd863a0224061802d184200141b082bf048209ac5f985571c3102260618089000a0d840548557005a3082054c2411c322fcc135827904ee097c6058c2317ce10dc60240a183563864031824300223012044c0c3014200b4610809b0152004410b820500d623cc05e8c0b08820b244df8a510c0e0222054c06b11e60d840cb8285204a02147768e450df2286a050c06b03460c8418e802d18420284081809b204a00a4029829a814300b4107809b063a0c840d180290212382c4d08f1b023d026e72f806280cb09a44ab4063947e308202fce271281015e040828c8093166c0dd40458dba0b94024403587d617c2019c033033e0be2019c03302f205c4148403380d61ed401282170d3a24dc101849e805f277c6fe402985a60282013c04715090036006806d004e011c6d28cd1048e0c644a185ab137200a42ee8da7000a31ec319825700c634e2014c26f0c65009e013806d001a011c52083191ac6250c03889b90066006c03580290151009e036800d008e014c18c402580d6011c16a400d800a009402f807104060804022800d004e015c023858520822a041088593093e00bc2ac8034805f00bc02380251502026c108800d0b262e7c538877718821cbc4f28ced14ae021c0148bfb022a168202fc04500ae00340f9802f008e009404d806d0422164c099815f123a0e5c5cf8a710eee338c397820713ca127c5338940808b003402380250b0a4104108806b011e0e0c5cf87770e5e0bfc1208812805f011c01285852082084480a8159005e01ac7438753045500d6063890d14be2372012c045004a003402b806d008e01ac0f98065011e025c1c180351a3a017c086813280bf011c0368685001a00141fc8e1900be250201ac06b008e01b402b800d004a01940478383012e39940f980050b2611841d18165180200d40de8ce31efe346a032c00502b2057c099891d072e2e7c3bb872f13ca0dec4a04045804a0114002800d004e015c2c981f31a4234741cb8663018d01160cd8025001a01b4023813305061bac0024025808e01c4032400d80da003461a804700d62c54522807303360e8a006c057008e01b40648593001a0094002804507060e746fe8ccd0ee214cc3f389750cba03845f980e5019633542d580370dba329c12b8f9c81c301ac138404580d63a7c0064025800a0094036800d008e03242c98045070637f43b786e514520382012c06d196e01b4071400d80da003465b802501c7044c5f940258b2601b402380c9000a0094195876f0dca038480a80e30096084436e810081c701b4014800d008e290403582d50daa32dc054c4170fea039c0ef400d80da00346678005008e015c0c3811d202a01ac0728bf3061e038c6ee83a3026202a417040e5808e01b480a8593006a325c06585ab208226e436e8217040209bc6da8b7c819716141bd400d80da0014012804701920cac3b786e501ca00342c2837b008e01b4064859301960efc070c34b192d032e0368050801b01b400280470192015c0c3806b0b5626e436d80f9196e23841d1800d0b020d5a006c0731e6e003409f81650196038465340f9808e01b4667811d137203e208ec05700da164c0028cd501ca00941b682130a6a09044f68011193d015e036804719a600140238a4100ae0a9408e8a6f0672367a08ec1ab00ae051401380470b2604a46d488830d6d015e0d580471aca050c02b81411b521bac08e4143804e13bc02385930286340c287834a828728a41ab411d848e31f202bc0471aca334c064811d00ae146c0a189c51b5234ec1258802823b011c68180270b2629c413383830482038c2208c21023a31f20a0c0470282) (ReplayFast.packedGroup 6 0x40840918009003203c406383e905fe0c7c02d8f2501ee002e00585d880b7011c02883e90e26048c00c80f101ba016a00cc047001200641ea8a0280330144023805b0ae20024014842100ba011c2a68a030152001c51685110031017602d8051008e15c400480290842280c05488fd085a28b41e5897b12ba1ad44c2405b808e00242a9805a80a301447e280de80a30024015c047140500260158047017e002402880e7070614dc76781230bbe00142d68e1908da33540bd8cd08057002429b8ecf02460014028802b0b5a03041c18e1919aa034c0c98cd080573b3c0158051000a002426e853702463a9c060838301be114c4588e1901a5014600485371d9e048c35e80d5008e019413985de8057002429b8ecf024600ac22086bc8057011c00483e901be0c840ba8f250ada14fc810802b1d4e0564308845f016900ae76780c10052048c002802b07063864028403f84120a52010cf4b01bd00260048029004210b405680770051008600480210052108402381230a9a3b3c08f809111f9008602e8047067613f401480e30a5219d4068803e801300a407f808f1e2e00241c180e680130014091811f0d8638640108cd5192e00246684091914e016c0cc88ac811f0d4c1978ecf0246011c2a6811f00ca229c47e805b075e1aec36388b31f8a22b2014c357157e06540148123032202bc023809080b3011c1f440298052016411d8237008e0fa4173806480b3023c1ab4029808e037c02f812301e63d0401484e101de163c7fa402986ae023c11e82e7008e408409180f31e820c7c190802900b103ce1ab808f077e0c8414a40ef808e0fa4369818481cf039c06040e987f60ec46d7861d1b55039e03482f301bd03960238a7281c7011c0b540e182ba19ec1298c3281bf011c03240dd9d9e0252012c02500c9036679d8a0281a733440d28cb6819f033c2c18357006641cc5e340cf808e29b483489cb03f610ca065c49100d1008e14b816d0045007e24f810706010006000801e8193000407740c7800203a2062c00102c5024e0008092818700040e740998002026205fc0010751027e000809e817b000450440b58002074a059c0010db102c6000857a8157000411a40a9800211ba053c00102a5025e0008096814b000415440a380020f02050c0011cc90246000883c811f00043da408d8002062a044c0010df9021600087528107000472140818002203203ec0011e2901ee0008e9e80eb000419e406b80020232034c001011d0196000822080bf000410d405b800220ba02bc001106d00b60008862803300044264011800220ea003c841000305cc000400381563302000c001000e000c43b400780b623ea001c06b11fa1b1c061812d041e001c053835706a63dfc1a28341065e068c008807d0106108402d811b086623dc1308019117a037c7618ee30bfe23e43d7800306d204e43dc400780d6016c50180068023238403588fd00b6001c1e688fa8003030c0ce80110002020403d821906a50046003806b00b6029c04281d88003067403588fd0186016c003808503b200b41a9834502b20dd402b84af00021cec02f83cd0022306c17785e280bf23942ab8043009e22b417482f50b96068202bc0bf00ad00460168007018602d4008859b182233cc7b58d4c80b7016c096806b11fa3d2c0af805f1dda1fcc48088f910ee1aec2aa858a80bf01ac47e805f0aae238202fc06b11fa3f8447f811b0cca1b0415985791e9622a423082f105c624040b488c680b7016c08d81f9042e066c7a5405b8072046c0fc806b11fa085c7a586df17a6118443b82d903120bc41718901118e1aec40e404f900e07fc112403d812a22a201dc01706ad00de36780471d76011c367806b202a05f401b8e6502020af201bc6cf008e3aec1bd401f80fe06a412e40018002032c0964001825a00b438e84451cbe097c17780010186389c26c89bf0062083c00f8fe90d560d4c05081b901520cc200fc0c3034626fc1db8031041e001c03581cb003e0e0c008803911fa166c6088d2b1afa00dc6a6401f868e103404840018002397c17182ef00d623f410a811b118e0abc48040018186068c0168e2709b2397c17182ef04be11144df871d041e01ac7a5801f09020e640548fe10b3a23f447f85550001007e0188e5f05de3d2c3888e2709ba136412f89bf041e36b477c89170bb6007c15b8fe90d463f64424401f8346287404840119a9e030c05a8c131ed633d2003c007063a030c02780070022091c1144011809e085c0fc8011003e00ec64b401f8022030c0278bf3003e18540038123016a334406482ab199617e415c803c807700440618bf3016a00ec02d86f11b7e27fc668404f937e001a00fc007063a234c1898011000e048c1b080c314fe23fc16382c917e6334c14082410aae15542a7826f1b96095c66a8c35194e248403a84a909ae056a008c361003e004412085571c320012008c011007b02fc003831d06f627ac02b8dc904120bfc32882f6802311040d58007017e031400888a913da0c744f5828b00ae0bda008c0111a02030c60f8441003e001c05a80bf018a40dc0d5804f0231004604481ab0186001c00f80c5017e0d84220822909ea00f4620801119f6017c0d687270e5e1d1408a8cff0c620dac4588cfd0a3e019467385b7019e253439182cb04ca338a032c0070166))) (q (q (ReplayFast.packedGroup 6 0x3b41f2401583f226fc010800500121afc222803900160024017800d004207e43b68dbf13fe005467a400b801200346a68ceb1a9e010418d4005801200340028d6519da002c6b1401b827a0d4a007c025137e00c409e8353001e1aac34e858f0b1a162400d801d080e00640148ed70b01007600489bf072a23841d180730c96031200dca790c6d003e09e8353065e00c4004800d001e027c03583a3008a006c0368e6c803726fc00684450072008400e8a39008e004c2aa801b000e2614087897c805300340408083014a230c25d4019801a017a009c02103f200240068d4f19ea35ec27681f10655002e12689fe801300640328051018200a409e801f034e3d2c24080130012002c1a9401380320194060801f00260172012c13d06ad0036012802b0ea2007c0168321063e0c7401b800d010201a410e82f3009d0036015801f06420c7c01b831d005a00347cc8097014204f410e80271bb6016c1a9403780323c44072402b804a003400f802700a601240168209040e00cc190831f0056015409384af007e0b3c14981770392097401b81d706e21154281828f003100de0a7807c805709fc01e4025803e0c7c09e8eb1004e007c72f8031001a0094015814d010900ae103820901d600ac1a9402587460bbc034400d80b2009401b8a29001a009400f8027073a3d2c10381ed00c60d5c190831f0412026c01d80c906820752006c00d03da00940268027003e0e747a5804b06ad01360198940801b1d440f6800d022604ca006c357004e007c012839d1e9600340648341003e3d2c01d404b819201342154017854a0bbc00b40378026007a012c025004e082400f806101ce0c7419081e3010201a401682ef008a087401b8074804b007c0598025063a0d5c02580f4804b01e400f80610c620094073808100d20124016821d009f0bbc4548037009d01e638e806080df01cc018806a80c300cc00f806905de000a02cc0c5003e0bbc72f401780060bcc02685f28007397c0af814b05e622a4024802d012a207c001805900de018403c801680df3b6c51680c90d79018602488a905e6397c0af800300b206dc02382f3145a1af405383d3149501660608037002d000e0af8049005a22a472f809502960bcc0018081018202c4470879509c604da001c32100fe021c016819f05e6397c4548049012a00e40018dbd093e0164103802680b322a40248e5f012a00b40cf82f30072000c0268f411dae02da001c047115208e447383db00b2000c1908255030a327465f820b0aaa1bfa024c44105de177a016c02d05ca177a016c02d05c6397a01dc04d086500b601d82e5027a00b4019806907060b8c04b82e70092018401c807b00de11e4168407b86a60a1c045839d1e9d01be10a849918de32145f480fd1886014c06b406185ca0b8c16c402d85c622a4019802705ca0b9c01680970642025401f8a39001207e40348383046201840378a95000637fc12a876d192636fc4ff8cbc80df05740708253193203f466e4061846200e40ae80e1185a03f4030403b807604bc0378bc706ad00ee1ab803b033e0a4203ccf13003101de1e886bb08ea059c3fb881b1d9501d64548e610222013a036c2e5003d019e140861501e21e7416282d90071008609e802080cb032c246801e80c330e41298cdc802b166c023401380320e6c7a5400b8bb2002c009801503ad0126341804880bf0284461809e8037006c023405d9bb6009a006c00d01b101360068092808f003447e4045801a02fa01bc00d110d00ce0068074804f003402f401f801a019200dc10b000d005e0ae812519bd00360068033002d0036006801b020a0dea006c00d019e032200dc01b022e122a00dc037042e041401b82170036081c013801f00c100de006802700da00dc02682ef033e056418081fd008a17cc04a80cf0155009e01b80a1008e009c02e806186a617e400d405d85f60bfc0678fcd045a07a44f840478142011c36e82110545016e0f485f88093038c014404189d23532010c041182600841d080411826008434380c080430104609802100310106020844500910106604804107060e5c03d8c0e8083010402480310072302402d8c151bfe1db43a2807d00da06cc0328e5f09b20c7c12f80610382300a02dc71d00931534444805300832fdc608850d181213cc60583930b360c44024832517de1dcc2228e5f0fb600e44e8871d0482305402085510b9d009602d86cd0049016e01b809280ab1aac05d4051808e4082020c4f7008100b61ef8094805701547bf4029815e006600c8047018600ac07383a100b6014401680290482085409180f7069e09d40da84c280b700ec016c04700520bbc03240198052037c0238019012610ca00cc05b0246037c0288019008e0bbc24c88fd0c760854074888f135a00b477289a680b7014402380df00f20bbc1ab835100ce2f1a028c04700ca0144073867d0ad2158402382e720a2017c79d82cd14710146004804705e2019200cc0e7008e017c0328019102a0bc40044019808e017c07380510032016c27f805c80b7011c1f4901d00b615b202ec04701ce006402f881500ca0bbc1208383140608ca02dc53f0269014640a80088033039c24380472042006402f88151fe900a60148009008e02f41a080198866011c04c40098012011c00c82a1140500660148051008e) (ReplayFast.packedGroup 3 0x140c788bd12020bc40334007801a0c747a04003885a23ea000c045027e10840048049005a009c000800b027a008c1778033002e057c0018047001e2a542cb80b900860b0400987730aaa1f1c23f88f50f76001a007c20500e2161c01a81ee8017003482340058d220322000c031000a01a4044802500b204f400483530746002c00c840d00020c7c12e4005800a005c00f4005801e00141ce806e800b00c4012800f00360014005c42d0032123c0144005804a003c00d8ddb03f226fc01080050146002435f84450072002c01789df002a1db43d08773065e26fc2228039006206bc38e80db048235f46b585af019a)) (q (ReplayFast.packedGroup 2 0x12c4001803a8003011c0008005004e000c0088905011a001c48680fb05ce002c46480c911e20c14090813a800f1554013801100ee26ec19388e5013a241a002c02703120014023855500ae01dc4dd832711da23e440a88e0800b01944804001800221da001c00110ee10b421780010006009c00388ff008e) (ReplayFast.packedGroup 0 0x12801f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25583 : (runProg 6 (evenMask 217) (s25583,get4 s25583 0) p25583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h42 h70 h76 h84 h86 h88 h94 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4930 u20 20) u42 42) u76 76) u84 84) u106 106)
  have u22 := (R (R (R (R (R Z5201 u20 20) u42 42) u84 84) u86 86) u106 106)
  have u100 := (R (R (R (R (R Z5270 u20 20) u36 36) u42 42) u84 84) u106 106)
  have good : Claims4 f s25583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1156 88),Z6111,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2209,(R Z6786 u104 104),Z2209,Z2209⟩,(R u127 Z3045 127)⟩,⟨⟨(R u70 Z284 70),(R (R Z5158 u42 42) u106 106),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1341,Z6230,Z1341,Z1341⟩,⟨Z2376,Z7162,Z2376,Z2376⟩,Z3220⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1553,(R Z6454 u98 98),Z1553,Z1553⟩,⟨(R u113 Z2576 113),(R (R Z7380 u104 104) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3397⟩,⟨⟨(R u79 Z751 79),(R (R Z5820 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1923 u97 97),Z6616,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2837 127),(R (R Z7734 u98 98) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6152,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2242,(R Z6867 u104 104),Z2242,Z2242⟩,Z3091⟩,⟨⟨(R u79 Z328 79),(R (R Z5222 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,(R Z6267 u104 104),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7215,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5457 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6488,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2658,(R Z7473 u104 104),Z2658,Z2658⟩,Z3464⟩,⟨⟨(R u79 Z788 79),(R (R Z5844 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u70 Z1970 70),(R Z6647 u104 104),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R Z2881 u24 24),(R Z7826 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4783 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1288,Z6182,Z1288,Z1288⟩,⟨Z2312,(R Z7061 u104 104),Z2312,Z2312⟩,Z3124⟩,⟨⟨(R u70 Z390 70),(R (R Z5244 u20 20) u84 84),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1442 u84 84),Z6304,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2493,Z7237,Z2493,Z2493⟩,(R u63 Z3269 63)⟩,⟨⟨Z678,(R (R Z5571 u42 42) u106 106),Z678,Z678⟩,⟨(R u100 Z1796 100),(R Z6554 u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),(R Z7631 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3538⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z5943 u116 116),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2032,Z6684,Z2032,Z2032⟩,(R u113 Z2952 113),Z3739⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4885 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1320 94),(R Z6208 u104 104),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2348,Z7112,Z2348,Z2348⟩,Z3188⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5278 u20 20) u42 42) u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R Z6410 u98 98),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z7295,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3317⟩,⟨⟨(R u15 Z730 15),(R (R Z5733 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u33 33),Z6580,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2787,(R Z7669 u104 104),Z2787,Z2787⟩,Z3615⟩,⟨⟨Z1038,(R Z6003 u104 104),Z1038,Z1038⟩,⟨(R (R Z2104 u33 33) u42 42),Z6735,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,Z2992,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1162 88),Z6122,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2218,(R Z6819 u98 98),Z2218,Z2218⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z5172 u42 42) u106 106),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1369,Z6236,Z1369,Z1369⟩,⟨Z2383,Z7169,Z2383,Z2383⟩,Z3224⟩,⟨⟨(R Z562 u76 76),(R (R Z5307 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6460,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z7422,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3418⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5824,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1927,Z6623,Z1927,Z1927⟩,⟨(R u127 Z2847 127),(R (R Z7750 u98 98) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4760,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1259 u17 17),(R Z6160 u116 116),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u12 Z2261 12),(R Z6882 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3101⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5228 u20 20) u42 42) u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1398,Z6275,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7221,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z634 15),Z5504,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z6535 u98 98),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7574,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3489⟩,⟨⟨(R Z810 u76 76),(R (R Z5849 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1983,Z6659,Z1983,Z1983⟩,⟨(R u88 Z2900 88),(R Z7832 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1296,Z6188,Z1296,Z1296⟩,⟨Z2326,(R Z7075 u104 104),Z2326,Z2326⟩,(R u63 Z3140 63)⟩,⟨⟨Z406,(R (R Z5254 u20 20) u84 84),Z406,Z406⟩,⟨(R (R Z1446 u76 76) u84 84),Z6316,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2504 u104 104),(R Z7256 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u94 Z703 94),(R (R Z5601 u42 42) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1800 100),(R (R Z6559 u98 98) u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R Z7647 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3557⟩,⟨⟨Z961,Z5962,Z961,Z961⟩,⟨Z2039,Z6695,Z2039,Z2039⟩,(R u113 Z2958 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4899,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,Z6214,Z1324,Z1324⟩,⟨Z2356,Z7116,Z2356,Z2356⟩,(R Z3201 u30 30)⟩,⟨⟨(R u12 Z471 12),(R (R Z5283 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u94 Z1532 94),Z6418,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2542 49),Z7331,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3325⟩,⟨⟨(R u15 Z738 15),Z5790,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1899,(R Z6591 u116 116),Z1899,Z1899⟩,⟨Z2796,Z7673,Z2796,Z2796⟩,Z3619⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6019 u116 116),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2109 u33 33),Z6744,(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3004,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1217 88),Z6136,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2229,(R Z6826 u116 116),Z2229,Z2229⟩,(R u127 Z3063 127)⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z5177 u42 42) u106 106),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1376,Z6246,Z1376,Z1376⟩,⟨Z2390,Z7175,Z2390,Z2390⟩,(R u63 Z3241 63)⟩,⟨⟨(R u12 Z577 12),(R (R Z5311 u20 20) u84 84),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6474,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z7429,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3437⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5833,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1935,(R Z6631 u104 104),Z1935,Z1935⟩,⟨Z2855,(R (R Z7766 u98 98) u116 116),Z2855,Z2855⟩,Z3672⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4771 u20 20) u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1265,Z6166,Z1265,Z1265⟩,⟨(R u100 Z2285 100),Z7041,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3113⟩,⟨⟨(R u79 Z346 79),(R (R Z5233 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,(R Z6282 u116 116),Z1407,Z1407⟩,⟨Z2454,Z7225,Z2454,Z2454⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5525 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R Z6540 u98 98),Z1782,Z1782⟩,⟨(R u49 Z2701 49),(R (R Z7590 u98 98) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3498⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),Z5854,(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z2003,(R Z6664 u116 116),Z2003,Z2003⟩,⟨(R u49 Z2921 49),(R Z7852 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4870,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1303,Z6198,Z1303,Z1303⟩,⟨Z2338,(R Z7097 u98 98),Z2338,Z2338⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5260 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1471 u30 30),Z6328,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2514 49),(R (R Z7275 u104 104) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u70 Z708 70),(R (R Z5656 u42 42) u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R Z6564 u98 98),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R u22 Z2762 22),(R Z7651 u98 98),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3578⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5982,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2046,(R Z6703 u116 116),Z2046,Z2046⟩,Z2976,Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5060 u20 20) u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1328,Z6219,Z1328,Z1328⟩,⟨Z2363,(R Z7136 u98 98),Z2363,Z2363⟩,(R u94 Z3212 94)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5288 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1539 94),Z6428,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2546 49),Z7339,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3351⟩,⟨⟨(R u79 Z743 79),(R (R Z5798 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,Z6599,Z1906,Z1906⟩,⟨(R Z2803 u86 86),Z7680,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3635⟩,⟨⟨(R Z1075 u81 81),Z6027,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6754 u98 98),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3013,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3875,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6143 u104 104),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2237,(R (R Z6845 u98 98) u116 116),Z2237,Z2237⟩,Z3085⟩,⟨⟨(R u15 Z309 15),(R (R Z5214 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,Z6259,Z1387,Z1387⟩,⟨(R Z2397 u106 106),Z7187,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u12 Z585 12),(R (R Z5436 u42 42) u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1629 u30 30),(R Z6483 u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2635 113),(R (R Z7446 u98 98) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3458⟩,⟨⟨(R u15 Z767 15),(R (R Z5840 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1948 u6 6),(R Z6639 u104 104),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2870,(R Z7799 u104 104),Z2870,Z2870⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4779 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1283 u81 81),Z6172,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2301,(R Z7050 u116 116),Z2301,Z2301⟩,Z3120⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z5238 u20 20) u84 84),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1424,Z6288,Z1424,Z1424⟩,⟨Z2477,Z7233,Z2477,Z2477⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z659 79),Z5563,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6547 u98 98),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z7615 u104 104) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3517⟩,⟨⟨Z917,Z5887,Z917,Z917⟩,⟨(R Z2024 u104 104),Z6672,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u113 Z2940 113),Z3729⟩⟩,⟨⟨⟨Z141,Z4879,Z141,Z141⟩,⟨Z1316,Z6203,Z1316,Z1316⟩,⟨Z2343,(R Z7108 u98 98),Z2343,Z2343⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5265 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1481 94),(R Z6340 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2525 113),Z7289,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R (R Z5689 u42 42) u106 106),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨Z1871,Z6571,Z1871,Z1871⟩,⟨(R u22 Z2773 22),Z7663,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3595⟩,⟨⟨(R u22 Z1027 22),(R Z5992 u98 98),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2053 u36 36),(R Z6708 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R Z2988 u42 42),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5071 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1332 94),(R Z6224 u116 116),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R Z2370 u42 42),(R Z7154 u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u94 Z3216 94)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z6440 u116 116),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2550 49),(R (R Z7355 u98 98) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3366⟩,⟨⟨(R u79 Z747 79),Z5807,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u97 97),Z6607,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u63 Z2815 63),Z7684,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3642⟩,⟨⟨Z1129,Z6104,Z1129,Z1129⟩,⟨(R Z2135 u97 97),(R Z6769 u98 98),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3017 u106 106),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1158 88),Z6112,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,Z6806,Z2212,Z2212⟩,(R u127 Z3049 127)⟩,⟨⟨(R u70 Z286 70),(R (R Z5165 u42 42) u106 106),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1343,Z6231,Z1343,Z1343⟩,⟨Z2377,Z7166,Z2377,Z2377⟩,(R u94 Z3221 94)⟩,⟨⟨(R u79 Z555 79),(R (R Z5298 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6455 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7381 u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3399⟩,⟨⟨(R u79 Z753 79),(R (R Z5821 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1924,(R Z6619 u116 116),Z1924,Z1924⟩,⟨(R u127 Z2840 127),(R (R Z7741 u98 98) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,Z6155,Z1235,Z1235⟩,⟨Z2248,(R Z6868 u104 104),Z2248,Z2248⟩,Z3094⟩,⟨⟨(R u79 Z331 79),(R (R Z5224 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R Z6268 u104 104),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7217 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z622 15),Z5462,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),Z6490,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2668 u36 36),(R Z7568 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3465⟩,⟨⟨(R u79 Z792 79),(R (R Z5845 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6648 u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2883 u24 24),(R Z7828 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1290,Z6184,Z1290,Z1290⟩,⟨Z2313,Z7064,Z2313,Z2313⟩,(R u63 Z3127 63)⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z5245 u20 20) u84 84),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1443 u76 76),(R Z6310 u98 98),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2501 u104 104),(R (R Z7250 u98 98) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z5573,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u100 Z1797 100),(R Z6555 u98 98),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),Z7632,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3543⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z5947,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2033,Z6688,Z2033,Z2033⟩,(R u113 Z2953 113),Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4887 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 Z1321 94),Z6210,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2350,Z7113,Z2350,Z2350⟩,Z3194⟩,⟨⟨Z455,(R (R Z5279 u20 20) u84 84),Z455,Z455⟩,⟨(R u94 Z1527 94),(R Z6411 u98 98),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2534 113),(R Z7300 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3318⟩,⟨⟨(R u15 Z732 15),(R (R Z5734 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u33 33),Z6584,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2790,(R (R Z7670 u104 104) u116 116),Z2790,Z2790⟩,Z3616⟩,⟨⟨Z1039,Z6012,Z1039,Z1039⟩,⟨(R (R Z2105 u33 33) u42 42),Z6736,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z2995,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3861,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1165 88),(R Z6130 u98 98),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2223,(R Z6822 u104 104),Z2223,Z2223⟩,(R u127 Z3057 127)⟩,⟨⟨(R u70 Z295 70),(R (R Z5173 u42 42) u106 106),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1370,Z6242,Z1370,Z1370⟩,⟨Z2384,(R Z7170 u116 116),Z2384,Z2384⟩,(R u63 Z3235 63)⟩,⟨⟨(R u12 Z567 12),(R (R Z5308 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6463,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7424 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3420⟩,⟨⟨(R u15 Z760 15),Z5828,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,Z6624,Z1929,Z1929⟩,⟨(R u127 Z2849 127),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1260 u17 17),Z6162,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6883,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3107⟩,⟨⟨(R u79 Z341 79),(R (R Z5230 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1400 12),Z6276,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7222,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z645 79),Z5509,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z6536 u98 98),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7575 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3493⟩,⟨⟨Z864,(R (R Z5850 u42 42) u106 106),Z864,Z864⟩,⟨Z1984,Z6660,Z1984,Z1984⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7843 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4842 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1297,(R Z6194 u98 98),Z1297,Z1297⟩,⟨Z2328,Z7078,Z2328,Z2328⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5256 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z6320,Z1447,Z1447⟩,⟨(R Z2505 u104 104),(R Z7258 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z5620,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨Z1808,(R (R Z6560 u98 98) u116 116),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z7648 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3559⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5963,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2040,Z6696,Z2040,Z2040⟩,Z2961,Z3759⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4901,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u94 Z1325 94),Z6215,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2357,Z7117,Z2357,Z2357⟩,Z3208⟩,⟨⟨(R Z484 u42 42),(R (R Z5284 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 Z1533 94),Z6420,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2543 49),(R Z7333 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3326⟩,⟨⟨(R u15 Z739 15),Z5792,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1900,(R Z6592 u116 116),Z1900,Z1900⟩,⟨Z2800,(R Z7675 u116 116),Z2800,Z2800⟩,Z3620⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6020 u116 116),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2121,Z6747,Z2121,Z2121⟩,Z3006,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1218 88),Z6138,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2231,Z6827,Z2231,Z2231⟩,Z3068⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z5187,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1381,Z6248,Z1381,Z1381⟩,⟨Z2394,Z7176,Z2394,Z2394⟩,(R u63 Z3242 63)⟩,⟨⟨(R u12 Z579 12),(R (R Z5312 u20 20) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1606,Z6476,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z7430,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3451⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5835,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1936,(R Z6632 u104 104),Z1936,Z1936⟩,⟨Z2859,(R (R Z7767 u98 98) u116 116),Z2859,Z2859⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4775 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1271,Z6167,Z1271,Z1271⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z7043 u98 98),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3116⟩,⟨⟨Z349,(R (R Z5234 u20 20) u84 84),Z349,Z349⟩,⟨(R u12 Z1410 12),(R Z6283 u116 116),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2465,Z7226,Z2465,Z2465⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z656 79),Z5554,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R (R Z6543 u98 98) u104 104),Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R Z7596 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3500⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z5855,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z2015,Z6667,Z2015,Z2015⟩,(R u49 Z2929 49),Z3725⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4876 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z6199,Z1304,Z1304⟩,⟨Z2339,(R Z7100 u104 104),Z2339,Z2339⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1478 94),Z6331,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2515 49),(R Z7276 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u94 Z709 94),Z5661,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R Z6566 u98 98),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨Z2767,Z7655,Z2767,Z2767⟩,Z3589⟩,⟨⟨(R Z969 u81 81),Z5984,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2050,(R Z6704 u116 116),Z2050,Z2050⟩,Z2978,Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5061 u20 20) u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1329,Z6220,Z1329,Z1329⟩,⟨Z2364,(R Z7138 u104 104),Z2364,Z2364⟩,(R u94 Z3213 94)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5289 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1542 94),Z6432,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2547 49),(R Z7340 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3352⟩,⟨⟨(R u79 Z744 79),(R (R Z5801 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z6600,Z1911,Z1911⟩,⟨(R Z2804 u86 86),Z7681,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3637⟩,⟨⟨(R u22 Z1083 22),Z6028,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6757 u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R Z3014 u106 106),Z3829⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6144 u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2238,(R Z6847 u98 98),Z2238,Z2238⟩,Z3086⟩,⟨⟨(R u15 Z315 15),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,Z6260,Z1388,Z1388⟩,⟨(R Z2399 u106 106),Z7189,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u12 Z588 12),Z5438,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6484 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),(R Z7454 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3460⟩,⟨⟨(R u15 Z768 15),(R (R Z5841 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1958,(R Z6640 u104 104),Z1958,Z1958⟩,⟨Z2871,(R Z7801 u104 104),Z2871,Z2871⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4780 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1285 u81 81),Z6174,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2302,Z7051,Z2302,Z2302⟩,(R Z3121 u116 116)⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R (R Z5239 u20 20) u84 84),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1427,Z6290,Z1427,Z1427⟩,⟨Z2478,Z7234,Z2478,Z2478⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5566 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6548 u98 98),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2727 113),(R Z7616 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3528⟩,⟨⟨Z934,(R Z5914 u98 98),Z934,Z934⟩,⟨(R Z2025 u104 104),Z6675,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2943 113),Z3732⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4881,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1317,Z6204,Z1317,Z1317⟩,⟨Z2344,Z7109,Z2344,Z2344⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5266 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1482 94),Z6346,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2526 113),(R Z7290 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u70 Z715 70),(R (R Z5692 u42 42) u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1885,Z6572,Z1885,Z1885⟩,⟨Z2774,Z7665,Z2774,Z2774⟩,Z3596⟩,⟨⟨(R u22 Z1031 22),Z5996,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2055 u36 36),Z6711,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z2989 u42 42),Z3774⟩⟩,⟨⟨⟨(R u70 Z275 70),Z5089,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u94 Z1333 94),Z6226,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2371 u42 42),(R (R Z7155 u104 104) u116 116),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3217⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6442,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2551 49),(R Z7363 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3392⟩,⟨⟨(R u79 Z748 79),(R (R Z5817 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u97 97),Z6611,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u63 Z2826 63),(R Z7685 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3644⟩,⟨⟨Z1148,Z6106,Z1148,Z1148⟩,⟨Z2189,(R Z6772 u104 104),Z2189,Z2189⟩,(R u63 Z3024 63),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),Z6118,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,(R Z6811 u104 104),Z2214,Z2214⟩,(R u127 Z3050 127)⟩,⟨⟨(R u70 Z288 70),Z5168,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1364,Z6232,Z1364,Z1364⟩,⟨Z2378,(R Z7167 u116 116),Z2378,Z2378⟩,(R u94 Z3222 94)⟩,⟨⟨(R u79 Z556 79),(R (R Z5299 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6456 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z7390,Z2594,Z2594⟩,Z3412⟩,⟨⟨(R u79 Z755 79),(R (R Z5822 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1925,(R Z6620 u116 116),Z1925,Z1925⟩,⟨(R u127 Z2841 127),(R (R Z7748 u98 98) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1248,Z6156,Z1248,Z1248⟩,⟨(R u12 Z2249 12),Z6876,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3096⟩,⟨⟨(R u79 Z334 79),(R (R Z5226 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,Z6271,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7219,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z632 15),(R (R Z5489 u42 42) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u42 42),Z6491,(R (R (R Z1733 u33 33) u36 36) u42 42),(R (R (R Z1733 u33 33) u36 36) u42 42)⟩,⟨(R Z2669 u20 20),(R Z7571 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3467⟩,⟨⟨(R u79 Z793 79),(R (R Z5846 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R Z6651 u104 104),Z1977,Z1977⟩,⟨(R Z2884 u24 24),(R (R Z7830 u104 104) u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4819 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1291,Z6186,Z1291,Z1291⟩,⟨Z2318,Z7067,Z2318,Z2318⟩,(R u63 Z3128 63)⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z5246 u20 20) u84 84),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6311 u98 98),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2502 u104 104),(R (R Z7254 u98 98) u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z5581,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u100 Z1798 100),(R Z6556 u98 98),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),(R Z7644 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3553⟩,⟨⟨(R Z943 u17 17),Z5958,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2034,(R Z6691 u116 116),Z2034,Z2034⟩,(R u113 Z2955 113),Z3745⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4888 u42 42) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1322,Z6211,Z1322,Z1322⟩,⟨Z2351,Z7114,Z2351,Z2351⟩,(R Z3199 u30 30)⟩,⟨⟨Z459,(R (R Z5281 u20 20) u84 84),Z459,Z459⟩,⟨(R u94 Z1529 94),(R Z6412 u98 98),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7320,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3320⟩,⟨⟨(R u15 Z734 15),(R (R Z5737 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u33 33),Z6587,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2791,(R Z7671 u104 104),Z2791,Z2791⟩,Z3617⟩,⟨⟨(R Z1049 u17 17),Z6016,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6738 u98 98),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z2998,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,(R Z6131 u98 98),Z1181,Z1181⟩,⟨Z2224,Z6824,Z2224,Z2224⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z5174 u42 42) u106 106),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1371,Z6244,Z1371,Z1371⟩,⟨Z2388,(R Z7171 u116 116),Z2388,Z2388⟩,(R u63 Z3237 63)⟩,⟨⟨(R u12 Z568 12),(R (R Z5309 u20 20) u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6464,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z7426,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3433⟩,⟨⟨(R u15 Z761 15),Z5829,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,Z6627,Z1930,Z1930⟩,⟨(R u127 Z2850 127),(R (R Z7752 u98 98) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1262,Z6163,Z1262,Z1262⟩,⟨(R u100 Z2273 100),Z7037,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3109⟩,⟨⟨(R u79 Z343 79),(R (R Z5231 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1404 12),Z6278,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7223,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z646 79),Z5510,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z6538 u98 98),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7576,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3495⟩,⟨⟨(R (R Z888 u17 17) u20 20),(R (R Z5852 u42 42) u106 106),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z2001,(R Z6662 u116 116),Z2001,Z2001⟩,⟨Z2912,Z7845,Z2912,Z2912⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4852 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1298,(R Z6195 u98 98),Z1298,Z1298⟩,⟨Z2330,Z7081,Z2330,Z2330⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5257 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R Z6323 u104 104),Z1464,Z1464⟩,⟨(R u49 Z2509 49),(R Z7265 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u70 Z706 70),(R (R Z5625 u42 42) u106 106),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1817 u97 97),(R Z6562 u98 98),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2753,(R (R Z7649 u98 98) u116 116),Z2753,Z2753⟩,Z3561⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5964,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2044,Z6699,Z2044,Z2044⟩,Z2965,Z3761⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5058 u20 20) u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u94 Z1326 94),Z6216,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2358,(R (R Z7130 u98 98) u104 104),Z2358,Z2358⟩,(R u94 Z3210 94)⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1536 94),(R Z6423 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2544 49),(R Z7336 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3327⟩,⟨⟨(R u15 Z741 15),(R (R Z5796 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,Z6595,Z1901,Z1901⟩,⟨(R Z2801 u86 86),Z7678,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3632⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6022,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2122,Z6751,Z2122,Z2122⟩,Z3009,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1228 88),Z6139,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2235,Z6828,Z2235,Z2235⟩,Z3071⟩,⟨⟨Z300,(R (R Z5208 u20 20) u84 84),Z300,Z300⟩,⟨Z1382,(R Z6254 u98 98),Z1382,Z1382⟩,⟨(R Z2395 u106 106),(R Z7178 u98 98),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u12 Z580 12),Z5418,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6478,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),(R Z7431 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3452⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5838 u42 42) u106 106),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1938,(R Z6635 u104 104),Z1938,Z1938⟩,⟨Z2860,(R Z7768 u98 98),Z2860,Z2860⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R (R Z4776 u20 20) u84 84),Z88,Z88⟩,⟨Z1274,Z6168,Z1274,Z1274⟩,⟨Z2295,(R Z7046 u104 104),Z2295,Z2295⟩,(R Z3118 u116 116)⟩,⟨⟨Z353,(R (R Z5235 u20 20) u84 84),Z353,Z353⟩,⟨(R u12 Z1413 12),(R Z6284 u116 116),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2468,(R Z7228 u98 98),Z2468,Z2468⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5559 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1785,(R (R Z6544 u98 98) u104 104),Z1785,Z1785⟩,⟨(R u49 Z2707 49),Z7604,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3505⟩,⟨⟨(R (R Z914 u81 81) u84 84),Z5869,(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z2016,Z6668,Z2016,Z2016⟩,(R u49 Z2930 49),Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1308,Z6200,Z1308,Z1308⟩,⟨Z2340,Z7105,Z2340,Z2340⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5263 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1479 94),Z6335,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2518 49),(R Z7277 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R (R Z5680 u42 42) u106 106),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6567 u98 98),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u22 Z2768 22),(R Z7660 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3591⟩,⟨⟨(R u22 Z1025 22),(R Z5990 u98 98),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2051 u36 36),(R Z6706 u116 116),(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R Z2986 u42 42),Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5064 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R Z6222 u116 116),Z1330,Z1330⟩,⟨Z2368,Z7144,Z2368,Z2368⟩,Z3214⟩,⟨⟨(R Z510 u106 106),(R (R Z5291 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1545 94),Z6434,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2548 49),Z7341,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3357⟩,⟨⟨(R u79 Z745 79),Z5802,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R Z6603 u104 104),Z1912,Z1912⟩,⟨(R Z2805 u86 86),(R Z7682 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3639⟩,⟨⟨(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),Z6102,(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6763,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R Z3015 u106 106),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6147,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2240,(R Z6865 u104 104),Z2240,Z2240⟩,Z3087⟩,⟨⟨(R u15 Z318 15),(R (R Z5218 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1389,Z6264,Z1389,Z1389⟩,⟨(R Z2400 u106 106),Z7190,(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u12 Z590 12),Z5439,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6486,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2645 u116 116),(R Z7470 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3462⟩,⟨⟨(R u79 Z786 79),(R (R Z5842 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u70 Z1959 70),(R (R Z6643 u104 104) u116 116),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2873,(R (R Z7824 u104 104) u116 116),Z2873,Z2873⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4781 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1286 u81 81),Z6175,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2303,Z7052,Z2303,Z2303⟩,(R Z3122 u116 116)⟩,⟨⟨(R Z378 u24 24),(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1433,Z6292,Z1433,Z1433⟩,⟨Z2479,(R Z7235 u116 116),Z2479,Z2479⟩,(R u63 Z3267 63)⟩,⟨⟨Z669,(R (R Z5568 u42 42) u106 106),Z669,Z669⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6551 u98 98),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2731 113),(R Z7617 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3531⟩,⟨⟨Z935,(R Z5915 u98 98),Z935,Z935⟩,⟨(R Z2027 u104 104),(R Z6680 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2946 113),Z3735⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4883 u42 42) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1318,(R Z6206 u104 104),Z1318,Z1318⟩,⟨Z2345,Z7110,Z2345,Z2345⟩,Z3177⟩,⟨⟨(R u65 Z449 65),(R (R Z5267 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1483 94),Z6348,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2527 113),(R Z7291 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u94 Z716 94),(R (R Z5725 u42 42) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1886,(R Z6575 u104 104),Z1886,Z1886⟩,⟨Z2781,(R Z7667 u104 104),Z2781,Z2781⟩,Z3613⟩,⟨⟨(R u22 Z1032 22),Z5999,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2083,Z6712,Z2083,Z2083⟩,(R Z2990 u42 42),Z3793⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z5141 u42 42) u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1334,Z6227,Z1334,Z1334⟩,⟨(R Z2373 u42 42),(R Z7156 u104 104),(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u94 Z3218 94)⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6446,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2572 113),(R Z7377 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3394⟩,⟨⟨(R u79 Z749 79),(R (R Z5818 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u97 97),Z6612,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2829,(R Z7686 u116 116),Z2829,Z2829⟩,Z3645⟩,⟨⟨(R Z1153 u24 24),Z6108,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z6778,Z2191,Z2191⟩,(R u63 Z3025 63),Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1161 88),Z6120,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,Z6817,Z2217,Z2217⟩,(R u127 Z3051 127)⟩,⟨⟨(R u70 Z291 70),Z5169,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1366,Z6234,Z1366,Z1366⟩,⟨Z2382,Z7168,Z2382,Z2382⟩,(R u94 Z3223 94)⟩,⟨⟨(R u79 Z557 79),(R (R Z5303 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6459,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z7395 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3417⟩,⟨⟨(R u79 Z757 79),Z5823,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1926,Z6622,Z1926,Z1926⟩,⟨(R u127 Z2846 127),(R (R Z7749 u98 98) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1256 u17 17),(R Z6158 u116 116),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u12 Z2252 12),(R Z6881 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3100⟩,⟨⟨(R u79 Z335 79),(R (R Z5227 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u12 Z1397 12),Z6272,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7220 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z633 15),(R (R Z5490 u42 42) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),Z6492,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7573,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3488⟩,⟨⟨(R u79 Z794 79),(R (R Z5848 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1978,(R Z6652 u104 104),Z1978,Z1978⟩,⟨(R u88 Z2889 88),(R (R Z7831 u104 104) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4822,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1292,Z6187,Z1292,Z1292⟩,⟨Z2319,Z7070,Z2319,Z2319⟩,(R u63 Z3138 63)⟩,⟨⟨(R u88 Z396 88),(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6315,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2503,(R Z7255 u98 98),Z2503,Z2503⟩,(R u63 Z3272 63)⟩,⟨⟨(R u70 Z702 70),(R (R Z5591 u42 42) u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u100 Z1799 100),(R (R Z6558 u98 98) u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R (R Z7645 u98 98) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3555⟩,⟨⟨Z960,Z5960,Z960,Z960⟩,⟨Z2038,(R Z6692 u116 116),Z2038,Z2038⟩,(R u113 Z2956 113),Z3746⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4890,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1323,Z6212,Z1323,Z1323⟩,⟨Z2352,(R Z7115 u116 116),Z2352,Z2352⟩,(R Z3200 u30 30)⟩,⟨⟨(R u12 Z462 12),(R (R Z5282 u20 20) u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u94 Z1530 94),Z6416,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2541,(R Z7325 u104 104),Z2541,Z2541⟩,Z3324⟩,⟨⟨(R u15 Z737 15),(R (R Z5789 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1897 u33 33),Z6588,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2793,(R Z7672 u104 104),Z2793,Z2793⟩,Z3618⟩,⟨⟨Z1064,(R Z6018 u116 116),Z1064,Z1064⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6741 u104 104),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3002,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1216 88),(R Z6132 u98 98),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2225,Z6825,Z2225,Z2225⟩,(R u127 Z3062 127)⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z5176 u42 42) u106 106),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1375,Z6245,Z1375,Z1375⟩,⟨Z2389,Z7172,Z2389,Z2389⟩,(R u63 Z3238 63)⟩,⟨⟨(R u12 Z576 12),(R (R Z5310 u20 20) u84 84),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6467 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),(R Z7427 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3434⟩,⟨⟨(R u15 Z762 15),Z5832,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1932,Z6628,Z1932,Z1932⟩,⟨(R u127 Z2852 127),(R (R Z7753 u98 98) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4770 u20 20) u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1264,Z6164,Z1264,Z1264⟩,⟨(R u100 Z2276 100),Z7040,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3110⟩,⟨⟨(R u79 Z344 79),(R (R Z5232 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u12 Z1406 12),Z6280,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7224 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5514 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R Z6539 u98 98),Z1765,Z1765⟩,⟨Z2700,Z7577,Z2700,Z2700⟩,Z3496⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),Z5853,(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z2002,(R Z6663 u116 116),Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R Z7850 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4869 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1302,(R Z6196 u98 98),Z1302,Z1302⟩,⟨Z2331,Z7095,Z2331,Z2331⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5259 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1470 u30 30),Z6327,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2511 49),(R Z7274 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u94 Z707 94),(R (R Z5634 u42 42) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1853 100),(R Z6563 u98 98),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u22 Z2757 22),(R Z7650 u98 98),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3575⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5968,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2045,Z6700,Z2045,Z2045⟩,Z2966,Z3762⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5059 u20 20) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u94 Z1327 94),Z6218,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2362,(R Z7133 u98 98),Z2362,Z2362⟩,Z3211⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5287 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1538 94),(R Z6424 u104 104),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2545 49),Z7338,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3328⟩,⟨⟨(R u79 Z742 79),(R (R Z5797 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,Z6596,Z1905,Z1905⟩,⟨(R Z2802 u86 86),(R Z7679 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3633⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6023,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2128,Z6752,Z2128,Z2128⟩,(R Z3012 u106 106),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6140,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2236,(R (R Z6841 u98 98) u104 104),Z2236,Z2236⟩,Z3082⟩,⟨⟨(R u15 Z308 15),(R (R Z5209 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1383,(R Z6256 u98 98),Z1383,Z1383⟩,⟨(R Z2396 u106 106),(R Z7181 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u12 Z581 12),(R (R Z5424 u42 42) u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6482 u116 116),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2634 113),Z7433,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3456⟩,⟨⟨(R u15 Z766 15),(R (R Z5839 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,(R Z6636 u104 104),Z1941,Z1941⟩,⟨Z2865,(R Z7780 u104 104),Z2865,Z2865⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1282 u81 81),Z6170,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2300,Z7049,Z2300,Z2300⟩,(R Z3119 u116 116)⟩,⟨⟨Z371,(R (R Z5236 u20 20) u84 84),Z371,Z371⟩,⟨Z1421,Z6286,Z1421,Z1421⟩,⟨Z2476,(R Z7231 u104 104),Z2476,Z2476⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z658 79),Z5562,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6546 u98 98),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2713 49),Z7611,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3506⟩,⟨⟨(R (R Z915 u81 81) u86 86),Z5886,(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z2019,Z6671,Z2019,Z2019⟩,(R u49 Z2932 49),Z3727⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1315 94),Z6202,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2342,Z7106,Z2342,Z2342⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5264 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1480 94),Z6336,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7285,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u70 Z712 70),(R (R Z5688 u42 42) u106 106),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R Z6568 u98 98),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R u22 Z2769 22),Z7662,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3593⟩,⟨⟨(R u22 Z1026 22),(R Z5991 u98 98),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2052 u36 36),(R Z6707 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2987,Z3771⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1331 94),(R Z6223 u116 116),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2369 u42 42),Z7151,(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3215⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6436,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2549 49),Z7342,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨(R u79 Z746 79),Z5803,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,(R Z6604 u104 104),Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z7683,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3641⟩,⟨⟨(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),Z6103,(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6767,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R Z3016 u106 106),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6148,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2241,(R (R Z6866 u104 104) u116 116),Z2241,Z2241⟩,Z3089⟩,⟨⟨(R u15 Z320 15),(R (R Z5221 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R Z6266 u104 104),Z1390,Z1390⟩,⟨Z2401,(R Z7195 u104 104),Z2401,Z2401⟩,(R u127 Z3251 127)⟩,⟨⟨Z618,(R (R Z5447 u42 42) u106 106),Z618,Z618⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6487,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2652,(R (R Z7471 u104 104) u116 116),Z2652,Z2652⟩,Z3463⟩,⟨⟨(R u79 Z787 79),(R (R Z5843 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u70 Z1960 70),(R (R Z6644 u104 104) u116 116),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2876,(R Z7825 u104 104),Z2876,Z2876⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4782 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1287 u81 81),Z6176,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2304,Z7056,Z2304,Z2304⟩,(R Z3123 u116 116)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z5243 u20 20) u84 84),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6298,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2492,Z7236,Z2492,Z2492⟩,(R u63 Z3268 63)⟩,⟨⟨Z671,(R (R Z5569 u42 42) u106 106),Z671,Z671⟩,⟨(R Z1791 u33 33),(R Z6552 u98 98),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2732 113),Z7629,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3536⟩,⟨⟨Z937,(R Z5942 u116 116),Z937,Z937⟩,⟨(R Z2028 u104 104),Z6683,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2947 113),Z3737⟩⟩,⟨⟨⟨Z194,(R (R Z4884 u42 42) u106 106),Z194,Z194⟩,⟨(R u94 Z1319 94),(R Z6207 u104 104),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2347,(R Z7111 u104 104),Z2347,Z2347⟩,Z3182⟩,⟨⟨(R u65 Z450 65),(R (R Z5277 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,Z6404,Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z7292,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u94 (R u70 Z717 70) 94),(R (R Z5732 u42 42) u106 106),(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R Z1892 u33 33),(R Z6576 u104 104),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2782,(R Z7668 u104 104),Z2782,Z2782⟩,Z3614⟩,⟨⟨Z1037,Z6000,Z1037,Z1037⟩,⟨Z2095,Z6731,Z2095,Z2095⟩,(R Z2991 u42 42),Z3794⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5144,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1338,Z6228,Z1338,Z1338⟩,⟨(R Z2374 u42 42),(R Z7157 u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,(R u94 Z3219 94)⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5296 u20 20) u42 42) u84 84) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6448,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2574 113),(R Z7378 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3395⟩,⟨⟨(R u79 Z750 79),(R (R Z5819 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u97 97),Z6615,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z2834 127),Z7687,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3647⟩,⟨⟨(R Z1154 u24 24),Z6110,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,Z6781,Z2203,Z2203⟩,(R u63 Z3037 63),Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25583 ok25583)
