import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s36618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 8117414159328276348964) (lf 57349)) (node (lf 30239724216359) (lf 113262784905294) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 13422460972) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1004413779524010034) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3506545) (lf 9003056034351061729318) (lf 13624254603)) (node (lf 63225878454323) (lf 927853678659469328) (lf 63225878454323) (lf 63225878454323)) (node (lf 12396716465226540220432) (lf 7896134304032744914996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7718199347) (lf 1099000919389798492) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 10939105320) (lf 107757508788280) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 864776898684125212) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 1117005970708299854) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 1044912086343876620) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506840682637) (lf 878301994975412276) (lf 1044942872669454404) (lf 121506840682637)) (node (lf 516151) (lf 1080966172666970152) (lf 516151) (lf 516151)) (node (lf 942181) (lf 122604942196748) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 882786896194338836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3260743) (lf 972867685371740196) (lf 1335431)) (node (lf 57728185999399) (lf 85764591550480) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043708269824413548682) (lf 113258019799084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925323) (lf 122610042732600) (lf 1925323) (lf 1925323))) (node (node (lf 112710479093899) (lf 3473789) (lf 1044928579018293290) (lf 112710479093899)) (node (lf 1482805) (lf 1117010363385823248) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 9150449851752004452406) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867109) (lf 738667310071709708) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1761431) (lf 136350381572136) (lf 120952453726264) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 7896134290838605381660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 927853679062138956) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 6936714443421567451156) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 927841589735833654) (lf 1044943972181082182) (lf 221199)) (node (lf 581699) (lf 981896874993221672) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1004406080929234964) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 8117513229723985657876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3359063) (lf 8117333095634495160358) (lf 1220741)) (node (lf 1053944579064422562) (lf 131948911853584) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849541) (lf 837765193840148526) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 1004418178778546244) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 98966985670672) (lf 1098976173398360114) (lf 11745222791)) (node (lf 64325255864341) (lf 810733698323677212) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 109963645714490) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 7305712370893166362636) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6107144219) (lf 13086916652) (lf 7969876248729490063420) (lf 6107144219)) (node (lf 1548349) (lf 105557411594280) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 1117005965339295822) (lf 6241869853) (lf 6241869853)) (node (lf 14093889000144529899582) (lf 765693304271880212) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1826959) (lf 1116999922454822970) (lf 9003002010946742485066) (lf 1826959)) (node (lf 1026930679425286276) (lf 1080983764853276712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007269) (lf 1004411579561197604) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 8117315080136474017828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3514795) (lf 7748515307749944885286) (lf 1630343)) (node (lf 11745452199) (lf 963869282075574288) (lf 11745452199) (lf 11745452199)) (node (lf 12322920481182758518798) (lf 864790090139303988) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8855513644349823500462) (lf 1004423676739420234) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 89620666974236) (lf 990889780731052082) (lf 10134659219)) (node (lf 1098981675319574676) (lf 900818891990007836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 8043708263219759530048) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 8560136003903971360780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 918841538044854318) (lf 9003002003250161090620) (lf 51131384569877)) (node (lf 68723839311901) (lf 109963242799144) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510666272924) (lf 131949717749844) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067569) (lf 945837291111645204) (lf 8658067569) (lf 8658067569))) (node (node (lf 1351843) (lf 112155823800355) (lf 9003002018643323879512) (lf 1351843)) (node (lf 127008023044231) (lf 98964368425004) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 7969795170742057713700) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 882795692287361060) (lf 548869)) (node (lf 88859811120685952419553314) (lf 136352529055828) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385855918146) (lf 13422788652) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1080992019110461640) (lf 1004423675128807474) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624369291) (lf 3277173) (lf 882798990016839722) (lf 13624369291)) (node (lf 102816619602099) (lf 1117004865827602448) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026200147) (lf 963869282075836468) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662515) (lf 6936642381429482881036) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 107214463729704) (lf 1044942872669356088) (lf 99516339626131)) (node (lf 66524279136297) (lf 981894680399265820) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 131954818023508) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 8560235083095773691916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730837) (lf 109964250480692) (lf 8560235113882099269700) (lf 121508719730837)) (node (lf 1564855) (lf 1080969471201902632) (lf 1564855) (lf 1564855)) (node (lf 942147) (lf 1004413776973873164) (lf 942147) (lf 942147)) (node (lf 3244301) (lf 8560172037099036901396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3293515) (lf 7969939285930133831716) (lf 1597579)) (node (lf 1400875) (lf 927827290380009488) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 136347495596076) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 1004410481660166204) (lf 16846250187) (lf 16846250187))) (node (node (lf 112159649513604) (lf 3383707) (lf 8117540263416377835562) (lf 112159649513604)) (node (lf 64325255864371) (lf 136347764326416) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 1080973873946427446) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 9002749775282748817420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 107214061027372) (lf 990907372917112888) (lf 14429642887)) (node (lf 138001394393267) (lf 981870486714220572) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 9150512914241415659596) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 7969732111551181389844) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319067) (lf 981891933365026870) (lf 8117540278809540624454) (lf 1319067)) (node (lf 1630403) (lf 113255335444520) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 122605479264276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 9002983966861419020308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 7748434242956652068902) (lf 11074117765)) (node (lf 33538124898341) (lf 13422133264) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849485) (lf 918829987132964910) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 1099000917779185732) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361898509) (lf 107214866432016) (lf 7305793456577180106802) (lf 44531361898509)) (node (lf 64324987297813) (lf 109961632120860) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 927843783457488954) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 846753699786588172) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 131954482479148) (lf 7969885255928744820796) (lf 10537361555)) (node (lf 68723839311931) (lf 5637505064) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 963883578277150798) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 801722101290909716) (lf 2105567) (lf 2105567))) (node (node (lf 270365) (lf 927847087293972544) (lf 1098993765584617552) (lf 270365)) (node (lf 47834057990151) (lf 131949717749800) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 1004421475165995044) (lf 16443547813) (lf 16443547813)) (node (lf 3162411) (lf 765702100364902436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 891803991053746214) (lf 13355901063)) (node (lf 16040452263) (lf 102260219002896) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 927851486481334324) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662138960) (lf 122610042732624) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 8117540267814424346674) (lf 12013723795)) (node (lf 31339772796967) (lf 810733703155580956) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1116998268757901376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122665) (lf 7969876222341210996748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736280076) (lf 107214061338670) (lf 7969885260326791331908) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 981883680853491752) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832730268) (lf 1080983765658763354) (lf 14832730268) (lf 14832730268)) (node (lf 1056889) (lf 1098959680723943444) (lf 1056889) (lf 1056889))) (node (node (lf 1351717) (lf 981896882039767116) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 864793387331960876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 1004400584847409194) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 846766893926121508) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1117010368419266646) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 981896874993221676) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 1099000916571226162) (lf 1925227) (lf 1925227))) (node (node (lf 24740152582149) (lf 3424633) (lf 990885382684344362) (lf 24740152582149)) (node (lf 133602810945683) (lf 1117005965339246608) (lf 133602810945683) (lf 133602810945683)) (node (lf 102158438020455122562727954) (lf 98964368687156) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 9002677717688710758412) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626117) (lf 105564055535656) (lf 990900775847247928) (lf 99516339626117)) (node (lf 66524816023593) (lf 7600977378459460927516) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626072694859) (lf 1080981571735781462) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410180968664) (lf 9002983962463372509196) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 8117414157133615939732) (lf 981891933230809140) (lf 9002983993249698086980) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 113263120072744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 1004423672578670604) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 909808493958610964) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8117540260117842952228) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 98959536488464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458688581) (lf 1117010363385823276) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175112397) (lf 1004421476776607804) (lf 16175112397) (lf 16175112397))) (node (node (lf 1171471) (lf 13086588963) (lf 9003056036550084984874) (lf 1171471)) (node (lf 29140480991253) (lf 109961632088092) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 981884780365381686) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 8560036924712169029644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1777815) (lf 102265520603180) (lf 1044953867785797688) (lf 1777815)) (node (lf 138001260109995) (lf 9150548916650155622428) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 1117004865827668044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020088513050675216444) (lf 6567788569145960087572) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269911) (lf 878307492936286266) (lf 972888576092667978) (lf 1269911)) (node (lf 11953940565911115702338) (lf 113258019799080) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258149) (lf 1044957719029415956) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 6567788577942053109796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 91264834273318) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 117653515894800) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758931085) (lf 95665833803822) (lf 13758931085) (lf 13758931085)) (node (lf 16175194343) (lf 1004421477447696454) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728588) (lf 10939432976) (lf 8560172053591711318066) (lf 10035389081661512728588)) (node (lf 134702322573477) (lf 963856087935975452) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419557713788998) (lf 918844288031883328) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130791) (lf 945832893065134092) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 13087244332) (lf 1044938474622943292) (lf 12550627475)) (node (lf 33539064438813) (lf 136347495268392) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369933) (lf 981902372551442516) (lf 8389369933) (lf 8389369933)) (node (lf 2056415) (lf 801722102901522452) (lf 2056415) (lf 2056415))) (node (node (lf 1319069) (lf 981891934036115520) (lf 1098999263142838352) (lf 1319069)) (node (lf 118211393167559) (lf 1116988373152940076) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274535) (lf 1004396186532397094) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 8560054952304818077732) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13422870660) (lf 3211625) (lf 1044926379995037734) (lf 13422870660)) (node (lf 16174817455) (lf 105558753935376) (lf 16174817455) (lf 16174817455)) (node (lf 5436465229) (lf 1080973873812209716) (lf 5436465229) (lf 5436465229)) (node (lf 1974511) (lf 1004421478253002834) (lf 1974511) (lf 1974511))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 882808885621522488) (lf 14161436819)) (node (lf 100617327796375) (lf 900822190524940316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 112163608494156) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 891789697402585100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386186389) (lf 981891932828155950) (lf 7748542345840383574084) (lf 103914386186389)) (node (lf 106115557138589) (lf 864791188308672552) (lf 106115557138589) (lf 106115557138589)) (node (lf 6241853521) (lf 122606552866852) (lf 6241853521) (lf 6241853521)) (node (lf 1056833) (lf 846758099175309332) (lf 1056833) (lf 1056833))) (node (node (lf 88255274414891845003001860) (lf 113262784577614) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1116994970222805036) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004648) (lf 1004411579963850794) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522871) (lf 90165322645540) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8560181053094384680996) (lf 1335429)) (node (lf 1035927981061849222) (lf 119859854671962) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 963883575726948396) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 122609103093816) (lf 8255266859) (lf 8255266859))) (node (node (lf 42334217805837) (lf 3375485) (lf 7969840210036866383914) (lf 42334217805837)) (node (lf 8929061901273753084066) (lf 131948912214032) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 981883683135504436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 738667308461096972) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 13086916648) (lf 990902974870536248) (lf 5838921751)) (node (lf 1531963) (lf 8855355975473992138780) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 119860190216282) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8255135803) (lf 6125057704176870785044) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 837769597188259894) (lf 909835981749305414) (lf 270363)) (node (lf 17248559293) (lf 13422788648) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 1004393986301149204) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 990873288056635412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3293523) (lf 9003001990056021557284) (lf 2483200005)) (node (lf 102816082649227) (lf 112155286634512) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388872717) (lf 131949717749804) (lf 44535388872717) (lf 44535388872717)) (node (lf 16108044492) (lf 1004411581708681284) (lf 16108044492) (lf 16108044492))) (node (node (lf 5301723143) (lf 10939072528) (lf 945853783786061874) (lf 5301723143)) (node (lf 33538930286613) (lf 1080949679992406044) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 864793388674187322) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 7969759128750899150860) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1777825) (lf 112163272884268) (lf 1099005860212703288) (lf 1777825)) (node (lf 9224227824150620029098) (lf 1116978477817331740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1117004866096398412) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 7748380189865518874644) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 107214866645050) (lf 8117513259410799607882) (lf 1237135)) (node (lf 97926681115943859833552900) (lf 136347495596072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908965) (lf 1004400584444756004) (lf 1908965) (lf 1908965)) (node (lf 3260709) (lf 7305658340891777351716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 1098969576328593446) (lf 4765048839)) (node (lf 1433647) (lf 95663149137936) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 7084387492795500675124) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1099000917913403462) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 119859854393360) (lf 9002902918560800620594) (lf 1543675923)) (node (lf 134702859460757) (lf 85770228826140) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 1117002671636545600) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 1098955282677432332) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 878301994572759086) (lf 8117540273311982485564) (lf 14698373275)) (node (lf 35738221977629) (lf 1080959575597105192) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 1080983764853276756) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 882786895388934164) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 113263121031246) (lf 8560280157574954451026) (lf 303139)) (node (lf 118210990497927) (lf 109963242799148) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1004410480183771174) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 7305712384087305895972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033517067) (lf 3285391) (lf 8117540261217354580006) (lf 5033517067)) (node (lf 16107700398) (lf 117661166649360) (lf 16107700398) (lf 16107700398)) (node (lf 62127843434513) (lf 8043699249423435006004) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248952553) (lf 1004423677678944344) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931262867980292) (lf 963877533110681628) (lf 990895278289027128) (lf 10182836931262867980292)) (node (lf 1107989974220161174) (lf 837755300919853084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901717) (lf 113263120121934) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 8560199054298754662412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 9002920942854914785348) (lf 121508719730843)) (node (lf 103916332548252) (lf 1080963973643681832) (lf 103916332548252) (lf 103916332548252)) (node (lf 1585337443753328672) (lf 1004392886252634124) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3162371) (lf 8560136008302017871892) (lf 3162371) (lf 3162371))) (node (node (lf 125355399856260) (lf 1080977173353726030) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270277) (lf 1116998268757737516) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 122607492333618) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326265) (lf 1044925280483213348) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 8560136017098110894116) (lf 90117)) (node (lf 25841275035655) (lf 117660831105108) (lf 25841275035655) (lf 25841275035655)) (node (lf 50033081294923) (lf 117661166649388) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 122607492530226) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3539313) (lf 801734195918815274) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 112155823800336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 8043708256622689763380) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1099005867393450088) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645553156100) (lf 95668450738216) (lf 945863679390810168) (lf 10182981059645553156100)) (node (lf 66524279136309) (lf 918844285615964188) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 113263120449614) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 1098955282677628940) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121508719763613) (lf 837768497676632116) (lf 1098986069003206724) (lf 121508719763613)) (node (lf 516143) (lf 1116994970222805032) (lf 516143) (lf 516143)) (node (lf 876647) (lf 1004406080392364044) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 7748515297854340235284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3293511) (lf 990882084149657636) (lf 1597575)) (node (lf 57728185999397) (lf 85764859985936) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 117653516222508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925291) (lf 122610311200824) (lf 1925291) (lf 1925291))) (node (node (lf 112710479093893) (lf 3506557) (lf 1098971775352045610) (lf 112710479093893)) (node (lf 33538930286643) (lf 119855089664016) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610195) (lf 918844287360794678) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 7969732107153134878732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 10939760680) (lf 127550328799288) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 8043708243428550230044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 7896134317226884448332) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 7231862348601457147924) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 107214598209590) (lf 1098987168514834502) (lf 188431)) (node (lf 614467) (lf 1080976068271767592) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1004410478975811604) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 8560235087493820203028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1351813) (lf 3408215) (lf 8560054953404329705510) (lf 1351813)) (node (lf 1053937981793255562) (lf 136347495235600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758980293) (lf 864786791604420654) (lf 13758980293) (lf 13758980293)) (node (lf 7584210991) (lf 1004421477313478724) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 100066497314832) (lf 7231970451485188653106) (lf 13892706439)) (node (lf 33538661720085) (lf 819740897712635932) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045589) (lf 1080973874214862906) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706416615604) (lf 801717704855011340) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3959644179) (lf 117658683621420) (lf 8117450201319434911804) (lf 3959644179)) (node (lf 35738222026805) (lf 13422133288) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294605) (lf 113258019848270) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105595) (lf 6936741465019331723284) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 107214866972730) (lf 972892974139195472) (lf 8191210140627507527822)) (node (lf 1026932878448541828) (lf 1117012562409111592) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876165) (lf 1004413778584485924) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 8560036937906308562980) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 7969876236634862157862) (lf 11208351879)) (node (lf 11745452175) (lf 1080962874132037648) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 9150449850652492824628) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1044957722653294666) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 89620667007004) (lf 1044932977064804402) (lf 10403094675)) (node (lf 1098977826827436180) (lf 7527082315773431414812) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 927847084676726848) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 927837191689322542) (lf 9003056046445689634876) (lf 51131384569869)) (node (lf 33538661785629) (lf 918833285130780712) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832844956) (lf 136347764326484) (lf 14832844956) (lf 14832844956)) (node (lf 1056893) (lf 972858889278521364) (lf 1056893) (lf 1056893))) (node (node (lf 1368227) (lf 112161125466188) (lf 9003056061838852423768) (lf 1368227)) (node (lf 8486466157489772093634) (lf 864791188308672556) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 1004421475300212774) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 8117369123332002562084) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3506497) (lf 7748515306650433257508) (lf 90119)) (node (lf 88859811084653856798556166) (lf 13087244372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 927853678659469356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 1044957721042681906) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624500363) (lf 3309941) (lf 93463857528874) (lf 13624500363)) (node (lf 100617462112403) (lf 113255335444496) (lf 100617462112403) (lf 100617462112403)) (node (lf 63228026216531) (lf 981883680853753908) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 7231790286609372577804) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 100066497314856) (lf 1098986069003108408) (lf 10537312389)) (node (lf 35737953542185) (lf 1080973872201596956) (lf 35737953542185) (lf 35737953542185)) (node (lf 67626206978123) (lf 136352864600148) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315284696) (lf 9002956940865608237068) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121508719730829) (lf 918841538447507508) (lf 9002956971651933814852) (lf 121508719730829)) (node (lf 1564847) (lf 1116998268757737512) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 122604942393356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 9002893894868871446548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3391821) (lf 8117513238520078680100) (lf 1335443)) (node (lf 32438747504683) (lf 85767544340496) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 8322187308) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 1004411581171810364) (lf 16846250155) (lf 16846250155))) (node (node (lf 112160656171146) (lf 3408255) (lf 9002983978956046925866) (lf 112160656171146)) (node (lf 33538661834789) (lf 85764860084252) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995624981) (lf 918834385179476022) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 6272640659568023879692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 98966985670700) (lf 1044950569250865208) (lf 14429905047)) (node (lf 103916399583387) (lf 1080949679992766492) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 963882476215369804) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619388) (lf 8117306064141126238228) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1319063) (lf 1116992774085738550) (lf 9002983994349209714758) (lf 1319063)) (node (lf 1663171) (lf 981897974504865832) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 9002812839971183280166) (lf 13221601413)) (node (lf 24741897609229) (lf 112155286667280) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 927837186387722286) (lf 13758980237) (lf 13758980237)) (node (lf 7449927727) (lf 1004413780866187334) (lf 7449927727) (lf 7449927727))) (node (node (lf 44532435656717) (lf 105564055535632) (lf 882803388868755506) (lf 44532435656717)) (node (lf 103915996995733) (lf 918820090991181852) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 981886979388637242) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 882782497342423052) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 136350381572140) (lf 7969903270327254335548) (lf 10537361547)) (node (lf 33539064504365) (lf 117653515894824) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241820749) (lf 981897976786665550) (lf 6241820749) (lf 6241820749)) (node (lf 2105535) (lf 6936777493816350752788) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 927848738507571264) (lf 990910671452045392) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 136347764326440) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15369543845) (lf 1004423674189283364) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 765702101975515172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 945847186716491814) (lf 13356032135)) (node (lf 16040452239) (lf 109964048203792) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998050958) (lf 109963243061300) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723024) (lf 122610311200848) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 9002983983354093436978) (lf 14161207443)) (node (lf 31339772796951) (lf 7527091322972686172188) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 105561438453824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 8117450174931155845132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663780156267462668) (lf 963865988708352046) (lf 8117459212916736180292) (lf 85837127663780156267462668)) (node (lf 106115557187765) (lf 1080962874132037672) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827035) (lf 1117012562677792858) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 7231970434992514236436) (lf 8658034753) (lf 8658034753))) (node (node (lf 29140078370853) (lf 1117004870861127756) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 109963645501484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 122606955462698) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 882795691481956388) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 9002893903664964468772) (lf 1106053)) (node (lf 819750800901554310) (lf 117660831416406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 1080976068271767596) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 122608163455032) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957921293) (lf 3449251) (lf 1044928579018096682) (lf 24740957921293)) (node (lf 102816619585683) (lf 113258019799056) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 8855401024664405458996) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 6125057699778824273932) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 13423108136) (lf 1044943972181000248) (lf 810733704834072708)) (node (lf 11511308769138242404404) (lf 918820091528314908) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12765696388745191374922) (lf 1117010368754810966) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2056315) (lf 8560280119092047478796) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 1116991674574110772) (lf 8560280149878373056580) (lf 8117414157133615939724)) (node (lf 11806492703664705601568) (lf 13422460968) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 1044957718492545036) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 7748542319452104507412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 8560262117887677497380) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 100059182333968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1080983764853276716) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957100675276) (lf 1004423675799896124) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 3154255887) (lf 100066497421366) (lf 846774590507515954) (lf 3154255887)) (node (lf 64324987412517) (lf 918820090991149084) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076869) (lf 1080963973643927606) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 6567806579146423091212) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1319061) (lf 107215269134380) (lf 1098997064119550008) (lf 1319061)) (node (lf 138001260109979) (lf 8855419025868775440412) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 112158508220492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025498824769596) (lf 747678905762365460) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1269903) (lf 918841538850160698) (lf 990902974870585418) (lf 1269903)) (node (lf 11953868503918561476612) (lf 117653516222504) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 747687701855387684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3490139) (lf 972868784883171366) (lf 1105927)) (node (lf 1351112876580225060) (lf 131948911886352) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 14832738445) (lf 7084369478396991160372) (lf 14832738445) (lf 14832738445)) (node (lf 16175194319) (lf 1004423676470984774) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023081257508878) (lf 13086916624) (lf 9002893911361545863218) (lf 1225023081257508878)) (node (lf 134702322573461) (lf 981870486713892892) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419557713788950) (lf 927851487286640704) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130775) (lf 972854491232010252) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 810743601377476654) (lf 1098981670956695612) (lf 14698111123)) (node (lf 68723570860077) (lf 8321859624) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241755165) (lf 1080981565829988436) (lf 6241755165) (lf 6241755165)) (node (lf 2056383) (lf 7748434233061047418900) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 1080971125838446656) (lf 1099005860212703312) (lf 12953329821)) (node (lf 127007486189767) (lf 819754091852234796) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 801730897383931940) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3260777) (lf 1098969576328790054) (lf 1138699)) (node (lf 1573038) (lf 112163608428560) (lf 1573038) (lf 1573038)) (node (lf 44535523155985) (lf 1117002670831239220) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194345) (lf 1004423677276291154) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 103359462211640) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 7527109337371195686940) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 1080976074177642572) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943320) (lf 909804095912099852) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506572230805) (lf 1080959579020197934) (lf 7969903274725300846660) (lf 121506572230805)) (node (lf 864795044787683484) (lf 109963377033256) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8657772625) (lf 122608700391487) (lf 8657772625) (lf 8657772625)) (node (lf 17249018097) (lf 7748479269057321205780) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274414894044026257412) (lf 963883583041880142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564270279) (lf 102262903357484) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605860044840) (lf 1004418177033715754) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178809) (lf 945846087204667428) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 909817290051633188) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1117024662070427760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 981897974504865836) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 14965932088) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 8117414162626811232298) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 136347495596048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 9150666023434607001652) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 6936714439023520940044) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237139) (lf 117660831105064) (lf 1044946171204288568) (lf 1237139)) (node (lf 33539064487979) (lf 9150503880653881835548) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1117024662405972080) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 6272631656766815633428) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 878304194132918326) (lf 945864778902536262) (lf 270359)) (node (lf 1153027620231151776) (lf 927853678659469352) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 1004396185324437524) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 1044916484390387732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 9003056033251550101540) (lf 4630683653)) (node (lf 129205167055019) (lf 113254932480016) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140365) (lf 136347764326444) (lf 51132727140365) (lf 51132727140365)) (node (lf 15705342156) (lf 1004413780731969604) (lf 15705342156) (lf 15705342156))) (node (node (lf 5301985295) (lf 10939105296) (lf 972875381952938034) (lf 5301985295)) (node (lf 64325524332597) (lf 1116978477548240924) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972254741) (lf 9150449853951027707962) (lf 48933972254741) (lf 48933972254741)) (node (lf 136355885498596) (lf 8117333081340843999244) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 118757994446996) (lf 113260637044780) (lf 7305793462074738245692) (lf 118757994446996)) (node (lf 9224227824150620029082) (lf 98959536521256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869909) (lf 963883575726997582) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 8560036929110215540756) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 963877535123947578) (lf 9002956974950468698186) (lf 1564823)) (node (lf 125907840344261) (lf 8322187304) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 122606552809508) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 747687703466000420) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171591) (lf 3440993) (lf 7969840207837843128358) (lf 1171591)) (node (lf 11142112669538808283150) (lf 109963242799120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028331806795) (lf 9150422829054728552500) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 122609103142986) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 136352529055760) (lf 9002920932959310135346) (lf 3422724115)) (node (lf 134702322458773) (lf 7527055294175667142684) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 7600977398250670227520) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 846753701128798220) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 837765199141748782) (lf 8560262131081817030716) (lf 1286173)) (node (lf 68723839311925) (lf 1116988373152940072) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718491165) (lf 1117012562409111636) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 891794094777892884) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 13423370324) (lf 9003002015344788996178) (lf 319523)) (node (lf 127008023109831) (lf 98961684070444) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 1004411579695415334) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 7453286336677250744356) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 8560262118987189125158) (lf 9597722763)) (node (lf 1966272) (lf 131954818023440) (lf 1966272) (lf 1966272)) (node (lf 7583965261) (lf 9150503893848021368884) (lf 7583965261) (lf 7583965261)) (node (lf 1990771) (lf 1044957723592818776) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 981891931620196380) (lf 1044938474622779448) (lf 10182981046450943836164)) (node (lf 1107989974220062870) (lf 7527136358968959959068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549304248486510676) (lf 963883583377424462) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775554777) (lf 945832893065330700) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 88521223348365) (lf 95668451377198) (lf 945863679390908484) (lf 88521223348365)) (node (lf 105565801316508) (lf 1116992771199516712) (lf 105565801316508) (lf 105565801316508)) (node (lf 1585337443753263136) (lf 1004393985764278284) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3187075) (lf 9002857866071852417044) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 1117005968225271886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 105561438289964) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 1004406082942500914) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 1098968476816965668) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 9002857874867945439268) (lf 155653)) (node (lf 56628003282983) (lf 119859854393428) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979639883) (lf 131954818023468) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063176) (lf 1004418177570586674) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 3178869) (lf 7748434245155675324458) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 963882476215304208) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 8855364995867386429492) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 6567707499954620760076) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 107214061027368) (lf 972885277557686328) (lf 10537312403)) (node (lf 35737953558569) (lf 109961632448540) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354006221000) (lf 117661166649428) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956185305) (lf 7969939272735994298380) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914386137229) (lf 878304193998700596) (lf 7969939303522319876164) (lf 103914386137229)) (node (lf 1581247) (lf 109964048203816) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 1004410478438940684) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3162443) (lf 1044925280483409956) (lf 1204363)) (node (lf 1333096278779019300) (lf 109961631989776) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8634058123378647646346) (lf 119852807913516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 127558314950712) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771370446980) (lf 3539325) (lf 8117513241818613563434) (lf 85771370446980)) (node (lf 31339638579237) (lf 1117024657037197328) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 927851486615552054) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 8117306059743079727116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 13087244328) (lf 134148203872312) (lf 14429642899)) (node (lf 103916399648939) (lf 8855364982673246896156) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 8043708269816829296716) (lf 138003542139035) (lf 138003542139035)) (node (lf 1130536563082215610) (lf 738671708118220820) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 516111) (lf 963877534855512118) (lf 7969939304621831503942) (lf 516111)) (node (lf 680003) (lf 1117004865827602472) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1004411578487455764) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 9002956945263654748180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1613957) (lf 3424599) (lf 801731996895559718) (lf 1613957)) (node (lf 1053944578863022218) (lf 8321826832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 918844286823923758) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 1004423676336767044) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892968591) (lf 107214597963792) (lf 7748479285549995622450) (lf 13892968591)) (node (lf 64325524299813) (lf 837755296490553372) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 109963646042170) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885383860) (lf 7748434228663000907788) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 3959644171) (lf 117660831105068) (lf 9002893916859104002108) (lf 3959644171)) (node (lf 35738222026797) (lf 112155286667304) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605909) (lf 8855401038958056620110) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 8560054943508725055508) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 109964250579008) (lf 990907372917112912) (lf 2214830097)) (node (lf 1630279) (lf 119855089664040) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 122606553006116) (lf 1876133) (lf 1876133)) (node (lf 3375401) (lf 9002758795676143108132) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8560172046994641551398) (lf 13355835527)) (node (lf 16040452267) (lf 1116991671687872528) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717199) (lf 864790092823658548) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084153425) (lf 1099000918181838922) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12013707411) (lf 107212853051420) (lf 1098976173398556722) (lf 12013707411)) (node (lf 1098981675319459988) (lf 810733700471226396) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116066455) (lf 981890277923520576) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 882782498147827724) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85835946946058649289785356) (lf 927848737299611694) (lf 891820483728162884) (lf 85835946946058649289785356)) (node (lf 68723570810925) (lf 927840484519739432) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510666272924) (lf 9150566962934502342742) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067521) (lf 990873288056438804) (lf 8658067521) (lf 8658067521))) (node (node (lf 1400995) (lf 112163272949836) (lf 9003056064037875679324) (lf 1400995)) (node (lf 7896134315035445444742) (lf 109963377033260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 8560090981101837107236) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 7969876235535350530084) (lf 155655)) (node (lf 88859811120682653817520134) (lf 981902379597906006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 112155823800364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465800) (lf 1098976173398417458) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 945849385739550762) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 963883575726948368) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033618214931) (lf 1080962874132299828) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 666609716033650700) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 102265520603176) (lf 108857020432440) (lf 12147990677)) (node (lf 66524816023605) (lf 1117002669220626460) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398212635) (lf 13422788692) (lf 51133398212635) (lf 51133398212635)) (node (lf 1121531563521933528) (lf 8117540246923703418892) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6936696433977169445004) (lf 107214463991860) (lf 8117540277710028996676) (lf 6936696433977169445004)) (node (lf 1581121) (lf 105561438289960) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1004418175020449804) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 7748524305053594992660) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3359055) (lf 8560235096289913225252) (lf 1597587)) (node (lf 58827026571307) (lf 1080949679992307728) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132727140427) (lf 981902372551442476) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 122608163618876) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095354028164) (lf 3506559) (lf 8560280135584721895466) (lf 918820095354028164)) (node (lf 33538661834773) (lf 810733698323644444) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 8043699250522946633782) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 747674507715854348) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237141) (lf 107214463729708) (lf 1098993765584617528) (lf 1237141)) (node (lf 138001394393259) (lf 1116978477548601372) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407790235) (lf 981896874993287244) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 8560027921910960783380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 100066497888310) (lf 9003002008747719229510) (lf 1319055)) (node (lf 1728707) (lf 1080977167783411752) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1004421474092253204) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 846767993437749286) (lf 11074183301)) (node (lf 33538124898317) (lf 113254932512784) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738501) (lf 963865983540953134) (lf 14832738501) (lf 14832738501)) (node (lf 7449731119) (lf 122608834707526) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971784716) (lf 107215269134352) (lf 7748515314347014651954) (lf 1224996691971784716)) (node (lf 134702859460787) (lf 927827290380140572) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426915254343) (lf 1080966172667183162) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 909804095509299212) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 136352529055788) (lf 972880879511273532) (lf 12550643867)) (node (lf 33539064504349) (lf 119852807585832) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369941) (lf 9150666037728258162766) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 270353) (lf 107215269298240) (lf 1044953867785797712) (lf 270353)) (node (lf 12027736546106338197510) (lf 95663149137964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 1044957720103157796) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 7969759141945038684196) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1646727) (lf 3342691) (lf 972868784883367974) (lf 1646727)) (node (lf 131403384971407) (lf 918839882200645648) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 963880283500363828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 127558314950736) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013756563) (lf 819744752848519196) (lf 9003001997752602951730) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 819740899725983772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 981890280205271104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 8560172032700990390284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736230924) (lf 963877534318641198) (lf 9002902928456405270596) (lf 85837127663781805736230924)) (node (lf 106115557187741) (lf 1116991671687872552) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 1117024657305698416) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 7305757411287486660628) (lf 1056881) (lf 1056881))) (node (node (lf 88255274414894044227608610) (lf 112163273277516) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 119310502125765) (lf 102260219002924) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205487820840) (lf 1004406082405629994) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473719) (lf 891802890870915108) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 891802891542118436) (lf 1138821)) (node (lf 1035927981531652258) (lf 1080983770423492698) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 1117004865827602476) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960491) (lf 122608700391480) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143965709) (lf 3187075) (lf 1098971775351849002) (lf 42333143965709)) (node (lf 133603213598867) (lf 117653516222480) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970954113218) (lf 9150548929844295155764) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 6272631652368769122316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 113260637044776) (lf 111056043720760) (lf 1237015)) (node (lf 11511308765289750364200) (lf 7896125283639350624284) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765561280206010400794) (lf 117661166960726) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8389615707) (lf 9003001976861882023948) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414155484147122316) (lf 1116999922052169780) (lf 9003002007648207601732) (lf 8117414155484147122316)) (node (lf 11806492703664705568800) (lf 131954818023464) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 1099000914021089292) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 9002920916466635718676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 9002983975657512042532) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 102258474024976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688525) (lf 119855089664044) (lf 51132458688525) (lf 51132458688525)) (node (lf 16108044516) (lf 1044957721713770556) (lf 16108044516) (lf 16108044516))) (node (node (lf 5301739535) (lf 13086916643) (lf 882803388063350834) (lf 5301739535)) (node (lf 64324987412501) (lf 85767544438812) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 1116992771199762486) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187076642734132) (lf 765688906225369100) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14563942549) (lf 13423108140) (lf 1044956066809086008) (lf 14563942549)) (node (lf 138001260044443) (lf 981870488995971100) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029609626) (lf 9150548943038434689100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 6936723450620822208532) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 927843788759089210) (lf 1044946171204337738) (lf 1564827)) (node (lf 11953940561512599404548) (lf 119852807913512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 1004393987374891044) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 6936723459416915230756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 990883183661088806) (lf 4764852231)) (node (lf 1351112876580225036) (lf 136347495268368) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 990904631520952460) (lf 819754093865517108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 1044957722384859206) (lf 16175194287) (lf 16175194287))) (node (node (lf 1225023081257508876) (lf 117660831105040) (lf 7453376416366379712562) (lf 1225023081257508876)) (node (lf 103915996881045) (lf 1080949679992438812) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713690646) (lf 109964048367680) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130743) (lf 990868890009927692) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 878300895061114926) (lf 8117513251714218213436) (lf 12550627467)) (node (lf 68723570860061) (lf 810743593928343592) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 1117010363385823316) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 1116999922857476160) (lf 8117540285406610391122) (lf 1581217)) (node (lf 113812943986823) (lf 837768490630152236) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577798375) (lf 122606687027238) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 6936777502612443775012) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2885787659) (lf 3309929) (lf 8560235097389424853030) (lf 2885787659)) (node (lf 1966254) (lf 113263120072720) (lf 1966254) (lf 1966254)) (node (lf 7583965263) (lf 109963243388980) (lf 7583965263) (lf 7583965263)) (node (lf 1974505) (lf 1044957723190165586) (lf 1974505) (lf 1974505))) (node (node (lf 1220629) (lf 918823944650850332) (lf 945859281344233528) (lf 1220629)) (node (lf 855784546461073558) (lf 837755298235498524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 1117004871196672076) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 7969903243938975268876) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386186381) (lf 1080971124630487086) (lf 8117477227315245695044) (lf 103914386186381)) (node (lf 105565801365684) (lf 918834384642424872) (lf 105565801365684) (lf 105565801365684)) (node (lf 1585337443753328720) (lf 122610311200831) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 17249018049) (lf 7969840197942238478356) (lf 17249018049) (lf 17249018049))) (node (node (lf 98967120789636) (lf 981897979403911246) (lf 98967120789636) (lf 98967120789636)) (node (lf 15638012103) (lf 105558753935404) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860028456) (lf 1004423674591936554) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211577) (lf 972867685371543588) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 7969903257133114802212) (lf 1138823)) (node (lf 31338833174565) (lf 131954482577520) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509461643) (lf 1080977167783411756) (lf 129206509461643) (lf 129206509461643)) (node (lf 1958123) (lf 122609640030264) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 882798990822244394) (lf 81000834017446539126980612)) (node (lf 8929061900174174208146) (lf 8322187280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 1116991671956865076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 7231862344203410636812) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237127) (lf 119857706909736) (lf 115454224498744) (lf 1237127)) (node (lf 67624059232299) (lf 918820094212669468) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139091) (lf 131954818121840) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 6567779561946705330196) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 878307492667850806) (lf 972886377069412422) (lf 270351)) (node (lf 1597507) (lf 112155823800360) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1004400583371014164) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1098959680724140052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 765703199876530214) (lf 4630814725)) (node (lf 129204361715851) (lf 5637472272) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458639373) (lf 810743596075876398) (lf 51132458639373) (lf 51132458639373)) (node (lf 16107995340) (lf 107757508788287) (lf 16107995340) (lf 16107995340))) (node (node (lf 11745222795) (lf 13086588944) (lf 990889780730855474) (lf 11745222795)) (node (lf 31339638464533) (lf 85770228793372) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 864793391358541882) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498612) (lf 801717703244398604) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1269787) (lf 113262784528428) (lf 882808886426894396) (lf 1269787)) (node (lf 9224227824150619963546) (lf 100059182366760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869901) (lf 981897974504915022) (lf 6241869901) (lf 6241869901)) (node (lf 1007727) (lf 9002758786880050085908) (lf 1007727) (lf 1007727))) (node (node (lf 1826967) (lf 981891933633462330) (lf 8117540281008563880010) (lf 1826967)) (node (lf 112713432342661) (lf 1080981565829988392) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1004406082002976804) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7748380198661611896868) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1237127) (lf 3473761) (lf 8560136018197622521894) (lf 1237127)) (node (lf 11142328850567594852366) (lf 927840484519739408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028197556295) (lf 837768495059386420) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 1004418179181199434) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 10939760656) (lf 945853783786258482) (lf 5570207763)) (node (lf 846776247694688404) (lf 783712102706954268) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441748119) (lf 918839882737614912) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 7969840193544191967244) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 878307492130979886) (lf 9002983988851651575868) (lf 33537050976269)) (node (lf 35738221912093) (lf 819754091852234792) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733389981) (lf 119855089664084) (lf 121510733389981) (lf 121510733389981)) (node (lf 9445859000902036996286) (lf 909808493555810324) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 117661167542358) (lf 9003056058540317540434) (lf 352291)) (node (lf 118211393151111) (lf 1080962874132037676) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 1004413778718703654) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 801730898994544676) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 9002983976757023670310) (lf 10403029131)) (node (lf 1466419) (lf 136352864600080) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 918833288352202804) (lf 5436448785) (lf 5436448785)) (node (lf 7852679251) (lf 1099000919121363032) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156114) (lf 1116999920441557020) (lf 1098981670956531768) (lf 10182981059645553156114)) (node (lf 9076653868811560468630) (lf 864776895999770652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043081) (lf 981897981886939214) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 972854491232206860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506840682645) (lf 107214061666350) (lf 972885277557784644) (lf 121506840682645)) (node (lf 532543) (lf 109963645501480) (lf 532543) (lf 532543)) (node (lf 1585337443484827680) (lf 1004396184787566604) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3219847) (lf 7305793440084505690132) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 1117005970372755534) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143177) (lf 112163608428588) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803301) (lf 1004410480989077554) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 846766895268331556) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7453367401470543560740) (lf 286725)) (node (lf 56628540137479) (lf 131954482479188) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033081278475) (lf 136352864600108) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465828) (lf 1004421476105519154) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476885643) (lf 3195253) (lf 9002812842170206535722) (lf 11476885643)) (node (lf 92487031319406406267060242) (lf 1080976068271767568) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 63227757764691) (lf 9150512901047276126260) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662547) (lf 666609714423037964) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925139) (lf 98966985670696) (lf 990899676335603768) (lf 12147925139)) (node (lf 66524816023607) (lf 963880281889751068) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 119860189937748) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 8117513225325939146764) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572181645) (lf 878307492533633076) (lf 8117513256112264724548) (lf 121506572181645)) (node (lf 1564859) (lf 105558753935400) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 1004411577950584844) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 8117450179329202356244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1098968476817162276) (lf 1335435)) (node (lf 1333122668064743462) (lf 918820090991050768) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8634058124478159274122) (lf 131948912214060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 134155384815672) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 3359103) (lf 8560235099588448108586) (lf 918820095354028164)) (node (lf 31339638579221) (lf 131949717749776) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 109963377279030) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306045013) (lf 8560027917512914272268) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 95668450738220) (lf 972892974139195448) (lf 12282159239)) (node (lf 103916399648923) (lf 963856087936303132) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 8855365009061525962828) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 7748371182666264117268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10551816850932691550222) (lf 981884785264377910) (lf 9002956972751445442630) (lf 10551816850932691550222)) (node (lf 1614019) (lf 112158508154920) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 8117540251321749930004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 801731998506172454) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 98959536521232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832738507) (lf 109962840408110) (lf 14832738507) (lf 14832738507)) (node (lf 7449960495) (lf 1044957722250641476) (lf 7449960495) (lf 7449960495))) (node (node (lf 927837190347636870) (lf 102265520603152) (lf 9002857882564526833714) (lf 927837190347636870)) (node (lf 64325524299797) (lf 864776894657429532) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 918836584202731578) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 9002812825677532119052) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 119859854393388) (lf 891816085681651772) (lf 6107389979)) (node (lf 35738222026781) (lf 113254932512808) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 9150548944137946316878) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 9002776801278559600660) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 918841539252813888) (lf 1044950569250865232) (lf 4362346525)) (node (lf 56630687948871) (lf 1117024657037197352) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 1004418176631062564) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 6567806592340562624548) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 9002893904764476096550) (lf 11208417415)) (node (lf 11745419407) (lf 109963377033232) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 918844287226576948) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323209296) (lf 122609640030288) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 9002956961756329164850) (lf 14161191059)) (node (lf 1499191) (lf 9150395794262824747036) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1080969471202066496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 7748515293456293724172) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736280084) (lf 95668451049518) (lf 7748524331441874059332) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 98961684070440) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510666272924) (lf 981902374833176662) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034801) (lf 1044916484390191124) (lf 8658034801) (lf 8658034801))) (node (node (lf 1466531) (lf 963882483530252364) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 1080963973643681836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 9002812838871671652388) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8117450188125295378468) (lf 155659)) (node (lf 127005875364007) (lf 1080981571400237142) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 963882476215304236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621449416) (lf 1098983324385181746) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1155085) (lf 3252619) (lf 972870983906426922) (lf 1155085)) (node (lf 102816485367955) (lf 1080977167783411728) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438002440724053245970) (lf 1116991671688134708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 8559955859918876213260) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147925125) (lf 107214866432040) (lf 972886377069330488) (lf 12147925125)) (node (lf 66524279119913) (lf 109961632776220) (lf 66524279119913) (lf 66524279119913)) (node (lf 67626206978075) (lf 981902379933450326) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153058410315186392) (lf 8560262104693537964044) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8117288054694580748428) (lf 963877534721294388) (lf 8560262135479863541828) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 112163608428584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 1004421473555382284) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 9002902902068126203924) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 9002956954059747770404) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 2953117712) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 1080981565829988396) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175161549) (lf 1004418178241675324) (lf 16175161549) (lf 16175161549))) (node (node (lf 112160656171140) (lf 3539327) (lf 9003001993354556440618) (lf 112160656171140)) (node (lf 64325524299827) (lf 864776894657396764) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 8043708257722201391158) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 747674509326467084) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14563860629) (lf 100066497314860) (lf 990910671452045368) (lf 14563860629)) (node (lf 138001394393243) (lf 85770229153820) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675210) (lf 1080976068271833164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 9002749779680795328532) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1826977) (lf 107214598537270) (lf 945866977925791818) (lf 1826977)) (node (lf 1613893) (lf 1117005965339246632) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 6272640672762163413028) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 882796790993584166) (lf 13221666949)) (node (lf 33538124849165) (lf 5637505040) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1116988373153251374) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023080250851340) (lf 113262784528400) (lf 7969876243231931924530) (lf 1225023080250851340)) (node (lf 99517816152213) (lf 85767544471580) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 102262903570490) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 76971183112204) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 10939760684) (lf 990895278289190972) (lf 14698127515)) (node (lf 68723570860085) (lf 131948911886376) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241820701) (lf 1080977168588996686) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 7305712375291212873748) (lf 2056431) (lf 2056431))) (node (node (lf 532513) (lf 963877535526600768) (lf 1098997064119550032) (lf 532513)) (node (lf 12027736550504384708614) (lf 1080959575597105196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1099000915631702052) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 8117333094534983532580) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1646725) (lf 3178857) (lf 990883183661285414) (lf 1646725)) (node (lf 8781505959233624260750) (lf 927847081589604368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 981894682009878580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200673872) (lf 134155384815696) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 9003056040948131495986) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 7084387479601361141788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 927853686846767180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 9002893890470824935436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86322065875085) (lf 981880387217866798) (lf 909834882237677636) (lf 86322065875085)) (node (lf 103916399665309) (lf 98964368425000) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827023) (lf 122605479125012) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 7453331363877431509012) (lf 8657969217) (lf 8657969217))) (node (node (lf 88255274378863047984037892) (lf 113260637093966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 1080966172666970156) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040680) (lf 1004410480452206634) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 909817289648832548) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7969885242734605287460) (lf 1204357)) (node (lf 1035923583015338118) (lf 1117012567442522202) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221707) (lf 113255335444524) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 122608834625592) (lf 8255266891) (lf 8255266891))) (node (node (lf 42334217707533) (lf 3219847) (lf 846770193803214890) (lf 42334217707533)) (node (lf 6863008549520194945170) (lf 119852807913488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 9150566944242804670516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 6567779557548658819084) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 10939433000) (lf 972888576092618808) (lf 5838659603)) (node (lf 11511308769138242388008) (lf 8043699236229295472668) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12765696388745191374874) (lf 1080983770759037018) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615675) (lf 9003056020057410568204) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615890572) (lf 107214464319540) (lf 9003056050843736145988) (lf 8117414157133615890572)) (node (lf 12953559201) (lf 136352864600104) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 1004392886789505044) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 945837291111841812) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 8560280132286187012132) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 13422100496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140421) (lf 1117024657037197356) (lf 51132727140421) (lf 51132727140421)) (node (lf 131957100675276) (lf 1099000917242314812) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 5301723147) (lf 13087244323) (lf 97861904039986) (lf 5301723147)) (node (lf 33538930286629) (lf 963856087935942684) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 100063880314934) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320629) (lf 765688907835981836) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1777813) (lf 13423370284) (lf 1098999263142838328) (lf 1777813)) (node (lf 7010609527555859234970) (lf 1080949680798302236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 981896877275037772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 7231871355800711905300) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 927848738104918074) (lf 1098989367538090058) (lf 1826971)) (node (lf 11953940565910645915652) (lf 131948912214056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 1004396186398179364) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 7231871364596804927524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 1044926379994841126) (lf 4764917767)) (node (lf 1351112876580175884) (lf 8321859600) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1695823) (lf 9150404814656219037748) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1098987168514752575) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 119857706909712) (lf 891810588123512882) (lf 1204243)) (node (lf 134702859460773) (lf 1116978477548273692) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419007622332438) (lf 1080973874617516096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577880279) (lf 1044912086343680012) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 819750800632234030) (lf 9002956967253887303740) (lf 14698111115)) (node (lf 35738221977645) (lf 95663149137960) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556749) (lf 117656066375764) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023647) (lf 846758097833099284) (lf 2023647) (lf 2023647))) (node (node (lf 1335331) (lf 107215269625920) (lf 9002984000946279481426) (lf 1335331)) (node (lf 127008023060679) (lf 864790088797028396) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1004406082137194534) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 7231925407792333471780) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3342697) (lf 9002956955159259398182) (lf 5033271307)) (node (lf 16107700398) (lf 13422460944) (lf 16107700398) (lf 16107700398)) (node (lf 5436465169) (lf 918833285667848244) (lf 5436465169) (lf 5436465169)) (node (lf 2105585) (lf 1099000918718709842) (lf 2105585) (lf 2105585))) (node (node (lf 46732801187861) (lf 107212853379100) (lf 972880879511109688) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 9150422815860589019164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901719) (lf 112163608821836) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 8117477196528920117260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230797) (lf 1116988376039227438) (lf 8560199085085080240196) (lf 121506572230797)) (node (lf 105565801365660) (lf 100061195714600) (lf 105565801365660) (lf 105565801365660)) (node (lf 1585317652275527712) (lf 1004384090159480844) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 17248952513) (lf 8117414150532183326740) (lf 17248952513) (lf 17248952513))) (node (node (lf 125356406513826) (lf 981897981551394894) (lf 125356406513826) (lf 125356406513826)) (node (lf 128107668906181) (lf 1080969471201902636) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 1099000916034355242) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 990882084149461028) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 945846087204864036) (lf 1204359)) (node (lf 57727112241189) (lf 136352529088632) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478226456770) (lf 1117005965339246636) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2056427) (lf 118760074313784) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 990885382684540970) (lf 81000834017453136196747268)) (node (lf 8929061901273685835922) (lf 1080981565829988368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076883) (lf 864791189650931766) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329415253) (lf 7453223273088327909388) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1499287) (lf 119859854393384) (lf 118753162035256) (lf 1499287)) (node (lf 94905178124558541550665770) (lf 927827290783072284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 136352864632952) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 738671706507608084) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 918841538581725238) (lf 990900775847329862) (lf 221207)) (node (lf 565315) (lf 963882476215304232) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 122605479067668) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 7969939277134040809492) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3424597) (lf 765703201487142950) (lf 1155205)) (node (lf 837765199679471754) (lf 117653515862032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249052440094493458444) (lf 9150395804158429397038) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1957999) (lf 122608700489796) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 95668450738192) (lf 1044932977064607794) (lf 13892706443)) (node (lf 64325255864357) (lf 783712100156801052) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 918844287629230138) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498548) (lf 7231925394598193938444) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 3959660571) (lf 10939433004) (lf 7748515319844572790844) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 102258474057768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 1080977167783460942) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 6567806583544469602324) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 1080971125435793466) (lf 9002983996548232970314) (lf 1564815)) (node (lf 1026932878649893058) (lf 1117010363385823272) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 1004410480049553444) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3490145) (lf 882796791798988838) (lf 1368199)) (node (lf 11142328850567594819598) (lf 98961684070416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182758551566) (lf 900825490670485556) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040714415) (lf 1004421477716131914) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 13087244304) (lf 972875381953134642) (lf 5570453523)) (node (lf 1098981675319574692) (lf 7084360458003596869660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804250415303) (lf 927847081992372288) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8117414146134136815628) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 918829992434565166) (lf 8560280145480326545468) (lf 51129237020685)) (node (lf 68723839311917) (lf 864790088797028392) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832845004) (lf 1117024657037197396) (lf 14832845004) (lf 14832845004)) (node (lf 8658067577) (lf 81369229623316) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 13423370364) (lf 8560280160873489334360) (lf 417827)) (node (lf 127007486173319) (lf 1116991671687872556) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781959) (lf 122606687223846) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 7748434241857140441124) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 8560280133385698639910) (lf 11476770955)) (node (lf 32439284441139) (lf 13422788624) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 927840484922605620) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 1044957723861254236) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645083369476) (lf 107212853706780) (lf 909834881834975288) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 9150449837458353291292) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384969) (lf 1080977173689270350) (lf 14564384969) (lf 14564384969)) (node (lf 141303956283625) (lf 990868890010124300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914654638221) (lf 819754099167117364) (lf 990899676335702084) (lf 103914654638221)) (node (lf 516155) (lf 918836583665713192) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1004400582834143244) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 7453367392674450538516) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 113260637421646) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 113263120072748) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388489) (lf 1004411580500721714) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473723) (lf 7969840206738331500580) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p36618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49de321820104bd11ae2b780c508d549d60408424a4e716e4938c6210c6d49be0e7925b24d715ec932c80b10bf218442f52638b7e498602481f8a4bb0e04182925b839e0e5292bc3810402190c12f81a305dd491e38c8147064120961c387210c9e1d720cbc69301e20a6a0cac1950352065a40dc2b5098a1f2606d81008f0716c40f847118ba601641e7417b82f64982386c0e50b13011c0c2811283df1c443a2870c82f749ac0bd8589222e0204769911f087207ba3bfd227102116262c4877b8856447a2c4c17b0b8244cc3bf867d224e16242c38073004a16ac2c98591248e20443bd8825081e141c24d477f82f6170c882877f0f06423c03f808b24e11e0e3bf84290b8a3fd40ec85c3220a206c0bd8073004a00542e091330b5616542c8878321ee092493987b30ef61f2492b8ed30102445c05784310c3644bc11a818706320c6c172925aa4af1dfc2e1925722091e0e3c18ed324af10e488f4783885200540409117015e10c40c5912e8eff170c882839f0b8a3fd40ec817b00e6009400e85c1226616ac2c9858d1c42491c408877b104a21940f78ed3010201fc88b908f0c36162c207840d0ba2141c22b90530b9e443c1f585950b2616442c682190936492a0f7c5ab0b8244cc0bd85c3220a491c40b87830f7617147fa81d91036009400e85950b22495c88b81ef211e49748f781f1049e0a8415990f724ca42ea0f7c8170f061eec408877b0f9217147fa81d90b864414039801d0b2a16340f7824b0c36087c119877f20a5495e0ec8e1f1c42022c0448085211e092c92692551ec5491e1cf83b5006e3b4c03e92568eff096410b417b8b8244cc0bd85c51fea491c3bf926aa48f16542c982c905663d8c85d804101ca00ba3bfc77f0852170489985930b1e498c3d9877b106a49bc01f80411da63d8c219843d098a445c8979247084949be93187bb0f06205c2e28ff5007a0e7c0bd85c1226616ac2ca8593005e49bc7b184c5076d49c67698433222d49be3dd8783102e0e7c2e091330b56039c89384ad076d498e3bf84290b8a3fd401e81d902f616ac0f881f324ba423c1258ed30f3700fc054477f8b8a3fd401e839f03b205ec2e091330b561dfc01f80411da63d8c1649253102e1e0c3dd924d03e2092c92e908e8eff17147fa803d03b205ec2e091330b5616542c9802f24de205440b877f0f061e6c3dd9263211e49740f882c924e1498e01e927501ae49cc87b824b1da6498c7b180a5059213140ad8100a4eb07640f9924d24e30acc9388f62a4e70764162824903e549c607290baa4df0e7c92983b91ec612b40739126a4d3074409d5263830a029240dc5c524c505ee40d817b24c73fd401e926a82f7206c02e805b0026387c71085cb220a00dc01d8ed31ec602940b7817b0385206e40d926924c549b60bf80a4a4d3017c82981db00ba016c00f85c1226616ac2ca85911c3e388410f81f105420b2416282b31ec643dc85d829d064e49a240dc01f00a60184887881b24d7170c882481b8f761e0c40b87b30ef6206c2e783a10b8244cc2d585930b220f3c1db84c9095a1264893437383a207541b9525d8b2a163410f925ca4d304cc0e152678dbe04ac17c5265864a0a72931c5c51fe949862dc9130a4bf209444a8810a4bb414c1308216a4b70a7485d5259803a005403841ef806e077412585b703dd495e1cf92531ec6387c71083b5006e3b4c03d9255826604b40e152538b6600ec26283b8889f113c1e152518d221c8c14e524f89620374080524d8b6a0b240f9524b8dbe04ac27552498392069c2bc87ab1152215a923c5070a36449c922c3a50cfa03742485243820249063dc923f90f21e6a91ec6f90dfe1d7291dc5bf03ed48e603f80a4a46f0eac316808b084548ce1d383f7078148963908338800f001c0029232a44701fc130824281c3038c07081c28f7f174491285f124461efa235c65f08d548d62b7865f08dd47de0f382d323ed48ce33f8282a46315bc235522f8f86208e42a8822a45b22a443d522b912a2092914c3a70785489e3bd881aa44b001c00085d10415488e44a886ea4230e9c9085221912a1f2290fc81d104d1fe609081c28f0b1e143fc521d8fe60c5241bc77f106d002600480012437173c1e64871889a0f0a3bec77d10e11f8e3bf87e2903b1df440e52198b7e07e290bc3a707811f063e088970fbd485620688290f9d484e44b87c0a423171c1e1520f83c207d2906c0e5022520a63c1882883f307840fc47e1912a1efa3e5c7e1111e1f2a905c1e103f948262e885f0a40f039c089520581aa480e42e879390fe1e4a31ec125025200ba31cc63d0b1e18e2900c127024600ba08ec11d023600ba21fc097087d47fe0358218a3fb15ac208846a834b06940d0871706461cbc650c7fb115222625bdc37d07251e1e42e878710fa19aa362c09301991afe36285910d7d2dc65b8830d05fe0c2c5bd4b7196e232841808b8a96e30c0c1878b70a3f712d4251902aa3f32a6c27b8a94a3ef0394344829aa3eb1d243a383a9075611ba8f8c1ad0366064a8f7c1d903dd42ce8f790b323e2401415290c6a3df47bc15d82a3056e3f9a8f9c74b0e86053419d51f185520afc7ea50b3a16647be8f782af058a3f4a8f7cffb05564302859cfe921660acc87e51ed88fe29ca8f5c47d14f547a625084b31f41479e1cf84bb0765) (ReplayFast.packedGroup 6 0x4642a80108f1721543c5483990aa20e243ec87f10f920be43f882e8fb321fc3ec47d390fe1f4a3e3c87f0f8d20fe449883e908b224c4224889913a226a428c89d10a120f644e883c9057227441547fd913a1ff2434c8a910d11e064548780909f22a4427484191522102416c8a910591fee45487fa8fd322a43f4487990f22222426c87910991fde43c87f69067223c4194789911e1e22425c897109520c644b88308feb225c3fa4865912a21923bcc8950ef120d644a88348e8322bc3a0486d91561d02435c8ad0e8121a645387408b1721a42c5486790ce162a432c8650b151ec6436858a8f5f21ac2c541a78f62069a3d5c7af034d1e063d581a680231e0400847798ef2004298ac04f24510c861bf832086470dfc191440b8746102a207c3a3081d10261d1840889230e9424851e9897647a2969c1e5262921c61d38870a0c3073c83043c1874e0f02964c1e32591113e1d3844ea59f0e9c96952ab8ada4aaa65dc1e519754a9e1d692ce83eb07840fa528f839a4a3a92dc77124b5084630d92a681830304108528587564a12943c693250d49d61d59274a4a70e7c929525183ce4942923c37f248d48ee0f0923aa4fb0eac93e471187421c42919c5bd246548961c3922484df0e2c13741f783c207da237c56f08dd08fe0f2823e84870794121424183ca0902297c56b0a5d0efe1d383be884f0eac21344218756108220fc3ab083d11a62b7846888cf15bc233446d8ade11b217bc38905ed0bee1c482fa85fb0e2417e4495875a125219fc387067d0ce61c38338866f0e1c19b421983c6086210ac1e30429086e0f1821a848b0794122429783ce0a5a14dc1e7053512761d6849c892f0eb424b421383c6084a1f4c3a907d113be2b684ee89db15b427644eb8ada13aa17ac38905e90be61c482f8853f079c14f429983ce0a6214ec1e70539091e0f2824687d70ea41f543e787520f9a1f1c3a907c50f961d483e488470eac21144258756109224dc3ad0935139e2b684e689d315b4274439b870a0e6a995c65323f914de2b585368a6715ac29945318ad614c229ac56b0a694c3e1d4930ea5bf13fc96f53298b8a4982963c3ad258d4aee0f292ba83f717240fd524b8ada492a0cbc1e7032d499e1c49266a64f013c90842178bc6085a3d6c7ad034d4c962788c8f0a9a4b5a991c10126434a841db531f81ba2bfa3cec8550f3a03fa98ec5bb0c0e166435e484790c2211a3f5c8930fd54c6e1af8bdea6331ac41db881711154c5e06d8afea0cf3cdc833531584c6020c1215313a54a222a988c5e10bb21c22438c5c310e14c3e03585e307d54c2e060930aa61b04b403681c3261702f401743b7873e0eda984c01b0b2607e2983c59b004649fa982c3890daa047c17c50618ee215e2540c47b15013ce679c84a3097a12e47c14f399e7212c42568f849e733e7c262918489330eb424c4f379e6e3ce426290609e6f12c42568f36a6070d742a792d6a5bf048496f530183c2010c964858d03f14bfe09f8166a5fb12c48c352fb898a12c48c452f98ed24bcc242884f10a222a444e885710864a5c0cd84d2a5ef16e430552f58392218c0b387a9901e1ea296bc1cf25ad4bce0a3871925e3121428b43c1808a0f02977c56d0a09193e328864f0b514bb61c4811f05e94bae0a4802ea5d3216c448c89311214b9e0e4854f0af14b962ec8606a5c70984120529f8b964a7a970cf8b232212948c54bf19f56465425791da95ff0e7c01d80ff25420eda24cc69309312bde5f88aff15ee0d1456b52df8ada1b6c1eb84eca5bb15b48ff92c90db613b2833cf3d20ee12bc83352db9b6639dc2578e48a5b33dec8ab84af228912660788498a5af1dc42bc926516f532ee1d5862d0b512fc665d8bf9068e2fc296ac0472471113e025844e86770e1c19d43c388820f0a969c05107854b460e881b103214b3e073849aa59b4b1496452cba596129c24f900ca59740a4259900aa593017c10c52c78ad615b424a52c58bc217743ae428383be0a0a65dc35106ba32ea961c3ad01ce1262960c3ad093149de2e281f8a45b047c17d516da2da45e422c91828faf02cc1c086430eda11fc93b866d245a1f5a95fc0b304bd0cf61c3833ca57b05340c952bb8c5a022c12252b98ebe1a9439652b78b5e17c2118c1dd00ea08c232ec65d0cb216a295ac4cb09f50ece1cf83b2a567077403a8234a56329cc581809317f94abe21d8439085e45d2956c74d0e861c3a955c12109d54aa61c386850d120cfa90ac3a30c364854953c1dd00f208d20fec1e103f9205e42a8816a54b21543ce41f5809207d20fec04903f94a8e2e086bc90370e7c21e815f24a6206c950c8190f3f20143cf529f80a207e294ec5970b321c9294dc58f0b221c928ffc5e323fd4a663a7875107a2119a108c7530e9e0844137529789f215e294ac6430f0d4a4e3218383016609721c9c76306fa073c1af8392a523190c33543918eca0e42947c76d08fe15ea0fdc1e105b607ea946d2210f654a2e1d4856f0ada0faa944c07904651f7644a87dc83f701340fd528781e21272176c38105d9496e1be925a842f078c0358269042d4a160408420950311fc23a8a80a50722a43eb528190b21e8e44e87a2a4af1b2c92b40afa45a20b2055c0ab002a02ba93fc1e3042d49f60408422a3ff078c8ff527b8342034293cc1410a31)) (q (ReplayFast.packedGroup 6 0x4f0636b875ca77f1a343ae53bd8c9a09729ddc1d325794ee6026920aa6e30d7c9b853b78be24ed63be87b4a7671d3427552cd8f2214e429f92cd03254ec6059864325c14dee1b0937aa71f0d549c753af816603429d6c5550ec615ea9cac36127294eae09f871706454ea63118240a74f171c90b47f98ada1fe29d2c1cb012e4e129d1c10b207d4e861158322a6e7053c9b95359839e4d629a6d34d0cd54e7e3b69331251d4e763de8818a737480c2be5399a5061e3a9cbc55526b94e560e3855527194e4e3918536a6bb072423f8093251e4d7442e81a10f2603429c8c6cd023213529c7c7170aaa1d8c998538d88fe4d629c5c11f05f14d5e3209356a71302cc9c2cb7b26c2034214ac71d02a20a5419f537f832e0cfa9b6c1590a694d3e39792f98f52229262bc1470e320c8a3c8c341193a1e4463181cf26e232749448a6508ee321c62b8c7b06821e4463181cf26be201c444880b100a32743b192d7208249be2358272a08310042088c970e2a144c39684a3191d14660a38518a07f04140174c5788fa29925b6cc7b190e194c5b6846707a24be25b6c401082249bc64b4791993a4db45b6834118ae1e44820836d17be316c38b827114ca30fc0e6822b26fe31ec9c2908b04460874850903f25c717649c350418f223274573934f14c91e469b68c57193a0d0453282710f220db49448bdf187e316c1158c7308fa31ec0e68b6d25c64e148488223043a42b482085f9270f017c93f53858c5e0902971c7170ec6157464b8c8f028e0c8c40087fb10be201444c85790a2e128c3964791a6da2f7c5328ae7012632742aa8271187e02cc1cb8477190e11f463d81cd0ec60d0436292e30f221e4c07a87a310ba05a42bc814109e2325c9959383837204ea9c0c7170a721574223872f192e323c23388a307a220149798c94a6ff1d8c2a89348a69f07343b183410aaa15ec42c885d0f461e4c9a7927ba4f605a2911cb7b2446201a9bec5c3077d4dee3b28b7aa6f3053c29a53778bc60fa29bac7150a314dce2088534a6bb07249ae5371a5124d629b7c41501194db664d8c9d06824dac5329289268d4d8e208846aa68f1d849b1928e914f1c5c4538643045621ec94187fb268e09720d2c7170e5e069444c928304b94dae23f8a64a6d310449b3c1590e4614d29b2c3d108da19be3aa84ec8cd319bc39c8668a6c7216442e888910fa1cbc39e866aa6c31e54405535f8ee22dea9aed28f26b74a040b453598ee249ac5bd5357816a117a9aac5bb0c154d4e09f8168815b0204056535182d24a042bd534f81262f7a9a6c8810af94d2e38a872ea6934cc42bd534783420c8a9a2d32f00e14d0e0a0871525e14d062bd888190be220299fc64d04bd4cf62ec92c88f2f034c3cb866c8f4b03543c987a4a6771c5428b53398c82199a99bc43320114c9642284d2a523222442c500fa51e480c0694c5798e632748078c63266e4a245b69291193a1d940e7834116f6202c42f857b20c20744992899513264ce41828c570712047c036806f02762994082818902e211dc0178dcb190e02fc0e153399fee1afc64781891ff612f478f5337a01e0dea3d7c8170f5d16fe02685bf24154be697c8c94a01f4974807533590d2215a966c14f192d403e6398c9d259a4a2464e876306da316c38b834114ca073480784f1266715e4998c8592447222439751fb8106022c918500f993a1d8c5ef81d3070a2db44ca89930d7e323c036806f240a31ec9988ff72062372c81c84f3097212f48fd8c95201e3cac07392df07f605c4911927f206e08847e05331991e06242ae813b192e048408d8c95092e13cc2429028a40b073423e8097240a15ea997c05b00ba070a996c0110f5d4c362dc8606a59b32741a08ae70aaa4c342788c8f0ec60724973885910ba1e8c3c992cd14c94c360ea8c9d18e62b9c2aa8b6d039201b453292e301ea04ec08f812118ae32545ef809325ca326c1388c3f042608047df92f989e6323a972c47f240a4a3a0d3c1a710d54b8e0e4834117be024c0b687a50f461e4c42c86c5251e02cc64d8271187d4b86068866b0f2f1e5c44152dd8ca611b2966cbdf01261b140d08168a57f16cc98c52978b724b92948c06f241d4a262a68c8ea4f30f44276526f8e2a49e2936c0b501a54976021920ea4af1d8c2aa8578a49b03c4349829ca45b004c00f8112a44704cc986521b8d924be290ac3892459479e0f192cc915f0c2492b48ad83c64b72455cf3925c122a63b49296914f1d84948489d86fa49ba362c1c50d89226e03c9214912f078c97143c387560f0a44ac383257d0e461be8390903700ec40d48938c364a22447c3a1243521fe01c924c8f0707643c148618ee2497242ac03f24d9214e0f29222872b0df41ca425d8706097211ac1dd046908de0ee82368467077411943cb87420f2a1e7c3a1079d0bbe1c082ee841b076c106420983b60822105c1db0415097e1c1825e84b70e0c12d440d8746103218fc37f063d07c60ec81f083db07640f641f383b207ca143c1df050d0a160ef8284871f0df41c743b5873e0ed2407c03b23cd0ec61cf83b087730e7c1dc448f874a123a1e6c3a107992036407880c9007203c40147f1901e1fc23edc80f0fb51e5e4078796834f21840d347a790c21e9a402c86110a51e5643087948f7b20143de478d900a1e323f3c8050fcd) (q (ReplayFast.packedGroup 6 0x86aa49c62124e952462e19228a91f0fc41e040ad808e061c056548d809e21c2a45c5b7007a07cca44c7bb102e0ed29edd3db02cd521e28d9274a90b1364a41c06107d1520603c861b081d51fe1a38361199d51f637584bd0d61113e2e3844ea8f70d545f4547987160e14139547788a248a2a3ac6870d7551ce01c80fea8e30a8407f546f81e21a4c14f546d87f60efa919c04f246551ae3c4809ca8d317240fc521980864862a33c305155551961c3838b27511e7633f80db0f3a0c24989c0ff26261ac23dbc075013d1e263c487b6a8c71bac26b54618b8611341df545f8b8e0f02a2ec03928b703fc92081f0a8b3173c95b54578d02037c24754558b8e514e1fc83c0a8a301042e383f9242d1e76141879d0fc9513e00b920aa8930feca24544d8cfe1ac2a25cb67060a3182a24c5bd0781511e34392a6a88b0e241c5944380be084a1c8c35b072151061bf871710d150fe0e5938499ff33fc53ac47f08ea29d267fca7b08ee33faa1ed39d23dd50ee0e781cd14dd4efe34893bea8731c5c39754379ebe44941648ff085230a44079868705c550d60d69230a8671e6407f54318a7e1c543b181c9275a0d9c95e445f839a02d422f857ca85f05643918532a5d71d8c97546c58d8a50b69b08394a85704fc38b8320a8531d8c29f857aa84f14f42018471236549ee0e6847724f50bbe366811905dd4eae1b4822b275550962aa8168a84715545dd54218b6e0edaa0fd2910e65318e1aa8c628e7f1cfc333541da40200bc14582f8a6b74d6c2bc541b8e2e50660e485552081505ea0b8c350a822b62a0bc53f0aaa2b4aa0ac12b09dd504e38a9040a8231b2437a540f82920632a06c0ef01d6070aa05d38b023e0b2c09d54098aa2154c2a58b2ea80f05341b7818c952311f42388a90a80b0e1c0a681c2987f030c3298c3ea807053419e54019a8211dc54d53e785623d026a6c2430cae4f9a552d401154a11dc6a6540188fe11d454853ff8cbe0314236536f829602fc9b7535f859e4ee23fec1cf04560d1438c814726be0c8c3fe8806a7fb01fc9fd499393260ed29fdc62304854fe60e7935e8a331c6428c53f794fa11dc68053f588e211f453a53cd8d121b02307c86927991836306858d0c1d4fce05a81c508ee4f929f8d20301a14fbe3b681cd27ad1e9601f80a482cb1e940b2536d83720bf29b5c59103f94d3e315824498e731cc0b353498aaa154458d52518e9a494417c445f88be20be417885ca48f09fc9235347825613b298dc12109d94be62a68c5aa5d715e495ed2910e59069611581a4a0831d8c9a4503f875a0eac2984c9d8d124a8a64dc14d0321325e20b81570a69321e29a81b3246131ee97c816898e71e9c4004c63827e1c5c9a7816898b711fc9a34bdf808e0292573c12124f129960d98534932b1e3440c49938be21e463be881289af29946398ae7193a135c0e9931a89af135c573936d193611dc643856f08fa31ec6398791132a264c64b8c5b070e053495e8191014602845ef835f18c609c408e81c3018600bc072833b066e1c841214c9798e60d4c5ef4c73993a29945738c73035a074c64b8c6298e7135c573936d14ca11dc643847d18f61e444ca899326d6028c0508c7318c640fc64bc4d7193607349af88071112202c402885f0ec611dc643865308fa31ec9959231192e14fc820906098e7135c573936d1936299423e8c7b26d602840518477190e194c6398791132a264c1c2811d25d640fe0d980c3207e0642975c56f08da070c1ea92eaa6d7326c26b8ae726da11dc643865318e61e444ca8993032a47c40c9846d0292052c1ea8041005d326e9b58c9aa6db29949b68c7b08fa135a9c0c04b10e14db69c08c9d26da4c6e98d8c62a7db0104997802e991f074c647538195ce32749b58c9b09ae1e445328477190e194c6398763132a264c3178631088e4e04918846718b606cc96983d3067a1c742d4536ba6d6135a9f5d2910af14fa605d822927794f9e316923096db177c1f44ae7993a2994573936d18c6071c9bd880b100a217c26b847f08ee11f42aa906119362db463953e387aa11a29e5c7a302d14db69b68a64a6e3114c055536d83aa4db464d8791191d4db623f84d6a5cb047c09d52cd8b9207da94ac243047e18b49b6528983a2064264ac84510b530fe1ea846c89af2f7c64e84d718c629940e5937089af135c0478c9d14ca325464d8271187e4a249e54c95993a299426b808f2512156e0e692e489af32742ad81d30f22135c64d8c8f8eee0e6a26bc76314ca07342ad81d3259a15ec42e887d10b220ac42d8845070a2f7c94a866b187e1cfc39e863f0c824e7c64383530ade11ac062846d18b610041e28c73029a10fc1e881c318f6325408a841109ae325c2428c8e8ab732745ef8a6515ce024c0e2855b18c64f8c64d8271187e02cc9f2c0d10f2621749d653e397be29949cbc369272d4f8690193aea7bf214442c4513890a144a9eecb7b02d24f6e3d3880aa4f702d4068455b94ca07149bd880b0f4e1e541b093af01a249ec61f80b50ab615246438c7b26c6325a9ecd39d076d4f5e32080b525c14f5642088570af94f4e09084eea7a305240a5802ea79f1a1c96153cd90f619aa9e5c1cd016603443c9885d0af61d8c64e53c98b8e1b029e3c3c508c14a563b6929525124a3a9e2c76506be4e929e1c82d08bd) (ReplayFast.packedGroup 6 0x5466ab38e63085e39b23cec79d006600dc6d895191c8d1e76741879d2a3255c4ab055738b320a6aab8d5671cc63a0c72384bf0a72023c3a884552a195466ab38e830b86013c98b8e75242e12a472ace630a1215ac2b78d3d1cda15c422c8e7b07da39523ced5671cc615b42b58db102be130cab88e47074e4a7c6e685b5059254640818e75247e4a1c3dc8e0b03e21e7471255718986057cab38e63086a206c9298e0b103255543cf8e7501ba03eaab7c3b9273a53a2ab3c56d0ad6559c73a856f2ade109c0128496aadf559c73a859f258d559e2b595672926364a6a4c56d0ade39eca758d48aad715ac59785411ab9559eab3956b1b6155b62b5856f011618b4213556baa76111c7368e7f026e15c473d55699c6a54fc6e6556781ba00cca9d84430852111c7238e7f095e057c07d9565a47e20541d95563803a0292ab0d3171ce9557e1818208884315ac2b78421083e00542c7922881731ce42bd40b7816e02e43bc555d83ea063aaadc5c903f955562b6856b2a9d5546a1e83b8a77b10f41dc538588ee073405a93849aaf1a243614d498996395254fc0bb27792a365468e7f152b355c54a4a8d951a54dc2268e471b0636c4214856d0ad615bc7368a9f0c62114c22385631b26398caa88c191a9206240868e3506ca3202aa8c077006e056c0de856d035e15bc23b8459013639543c68819076a16dc6e695330276551e1f99534aa6704349dc48738ada15bc43954718b864c526b3c4472a752a365468e6c9aaf15b42b5853f0a9a354254ac56d0ad6355c29d8d669097212c4094a8d8ada15bc69d8477152929e62b7856d14f211dc67d4a858ada15bca388a8508e22a32a38c56d0ade11dc23e8d229b0713142578e832aae39d26a2c76d08fe4a3c336c8810cd92a7e2b6856f1cda21ce4398d4508ee2a7a439c56d0ade11d423f8a8c85b7364c16d8d8f10e61bc46c0487385b6363c6c1954d10e6551c6c985af2a6621d440b9471076d553625093171b19551eaa68d92a8e300f40fd8d7890e7360c16d8d8f1b2616bc6ca84b90dd651c41509547263200f44398d78aa8f15b42b5867b0cfa3634a98c0e7093921ce15085af059e36046bf95470cfe54cc358887910e551c62d7954d2a6621d440b83b7007a55426c1c2db1b1e364c2d78d77007612ec1db88130efa360c6ca86eb2a9a54ca6c1cd9305b61d243ab870f1aee00ec2d78d8f09760edc40c879f2ab651c46bb955b01fe4a8c3448d7f0562554216dcd930b5e54c46c1954d05b604dc6bb803b2ab20edc409877d2a661b8caaa555b8ada15ac06b80dd01b636346bf869309395556aac86bf1b2a0b1c5b353178ada15acaa942db85b600ec09b8d7685b70a846c9954d2a6216bc6c09555076e206440987bd0efa07c4a998d790dda365416d82d11aee4c5c6bf5555aab235dc2b6856b2aaa35e416d81071b2a125c2568d8caab313142578d951b1a555e34392c6aaab15b40f481371aee0b7425784991b19554e0738496aaa349746bc554f875a4a1aa98d5312a9b551c6c0554b8312158aaa3c2231af255060219276aa6354c4aa085af076a206440987bd0efa54ccaa38d80aa930b240f855478dc61bb46ca86bf05420b5c0f88d78aa8b361c9878d7aaa8717149dc5541807a00ec6bc8d772a7f1714a9ec2d5277154c6214953b2a6254dc6c8553b8ad615bca9cc621083d54de2b5855eaa6b01841f255338b5e15b42b794591b0e4c3c9048d7aaa6310c421e8d88aa5f1d8c399552d965e54ae29f8b28aa531c8c0ac833ca4471d9438a9222a6ef01ac9bb55278a9a1a8c45492e9a5d21bd2a92c7730e1d548e1d895218f2217baa8fc5af2a3b1bc411085f0a8fb16b4a3e551b86320912105c0590415546603b80dd02be10d428481010f3248ac41a840f0b0e1242a87c6232a1d545e2eb83e6a9ff093ca7f551590721f921e7c48f001a0f3aa89c21f0bdd543624185392a195446162824f03e5543e1928244aa1b14bc28484351a59542e2848d2caa13188c31d55078c4618daa82c5070abd540e13093faaa0317bc3318636a9ff0b0c0ae924303e553f63108422a9f71bac2f554f98c5a1092a7bc26124fd53d62af814f0ad153ce2af94f18ad253be0a78536a99b0acc7a8483ba99a20eaa76c12109d1505636f9414a9d701841f554e9807a07ca3e6c0390636036c11a87cd24421f8c3d982850b0207ca9e6c2d32799539e90987b4a7bb071c9ee54e581be1a0424854e385d20c52a70c5c10896537e310863aa9bb1704361548786922f5a3f3c449290d1ec614287e70f61536e3b58394a9b30d845f954d790321e7c07d54d58b1e534e2cf86ba8acf061c2b354d1854e2bfa65cc3551971533e40c94cd8f3e03faa65c017004a02a2a64c01d0151182e2cc85910c15531e2c8859f0c75531625686ed0d61530e25783b6a927112ca4954c1a44e0f32a5fc0790c36116420654bd8b9e17ba90fd21f081952ee34392c0a973037407f54b7a91207c2a5ac2bf03e152ce2c685970c7552c62c685990d7552be2c685970c6d52b6072829ea9570c1465a527d8c4249f2a54c5c10d75529e2629316a94b1bb426b54a3a7b207c2a50c817076d527e03a809ca93b18b40458246a9374ed42f754978c36103241bc5ad056a525a410c837104152662d893b70f05525e33f947ca92b0e241c585e300d6)))) (q (q (ReplayFast.packedGroup 6 0xf346d8840d001a014c6cc85870c22186c6cd8261112e4fec1098319002a0b9c93b82871b2e36741928da11b3e093c607c223168d2c866d4842f08b211342b6856f1a4633bc1fc8dad09e6348204dcda501362a346d1409b8dca369c6d280770f3a10cc01b85af076a204c3be88190f1a15bc2b6930f1b3254c42b589e10bde158c0ad809b08fe36a24f0c21f0dd355046cb46e5811e1e740d781b713c2303c6d78da7031e373472f86e52a8e3692372cdb31b5e368c25f85ad006e4ef4408922b086a01dc04781af036e063c27886e5081611646d446e5aa6212fc2d68037277a205443c8811244e0e8c6b7856d0ad614242858dab075a4a1c6ce81df0cfe4d7c37286e910ca184c202886b108e2c8426884d300ae0f32590c56d0ade150459055318ada15bc2e885cf1b324c3c6d2535f8cfe1ac41548d9e9cbf36cc6d78da3097e1e743a487570ad636b438386eb1cbe356a6e6cdb30f3a1d243ab8dcd1b5a1c1c37584b52afa397e2a08b2c9b9b37346d585091b520fe467e8a8d1b4933f62b5856f08b233f26e6d2c70b22514a607c9e1181e373472f953126be0fe43a487572ac31c24977535fa62e1d243ab856b0e0e4d7cabf8509093e356a9afc56b1cfa39c4254935eaa63303c4f08dcd1cbe4c5c09b856d0ad6558473e8e77093e54c2ab0c79d0dd639c425495689cbf558409b8e5eab1f15b42b785d10b9e37749878e4a879f161c2c183ce891b12341e48778aa8f15b42b795469b9b04dc6e6539b88ee02d40e6939b01a5563622c8dc4ab171bb470a55898ada15bc2e885cf1bb24c3c71c4dcd981e27843ce87490eae1c1c6e68e3b1c92390c37584b52afa1424ac3d3171c8155f62b58d5a9b9b1d5c4f087490e0e303c3ce957d1b9a1bb43758e20ab0715b42b78de3261e3942abec79d1cfa1d5c3a487071b9a1bc471355318a1213dc6a8550d8ada15bc6f3930f1cb137366e68e651cfa12cc98b856b1cee4d7e2848d5a9ceb15b42b595309b9b15ac25f8d479ab614fc6b14d2d81ca0a72607c9e11d02398498b8e73181e00dc01a8e451b96172c6e64c0f9d024c5c739867d0f3a16b473080771cea351ca388e45095a10cc2b6856b0ade34ac6968d21077212342028c0f102139d674093171ce6398473a8e450b8637366e694531cf137362518dcc9ceb023c1d784549a8f07640ef8dcb1c1230462e2935e965315b42b785d10b9e37949878e5293c3023c3ce8b291a8e560ca868e4508aa2782607d22b0746304420649e1886600dc3ce85af2aae39cc03b83a30ada15ac2b78c0f1a5634b469089e10772122c2468405102230463bc886500a60f2473a4c0f8866555c739957d0ada15ac6088485181d55f60fd8dcb049637d4a84c5c12a115436ac180772aae1d4421a95872b1216bc01b950d2afa0ed440c878d0b82153c04f81fb1b8e092ca848df2aafb10d4abe550d894e5432ac4c4352aae1d442b58e410a1254342a68d36ab0f023c22a55858c4618d2ac1d557011e39747308e3b087a129c22a957d8ad6559e696853f1a65351eaab94552ace55f473c8e731b9a39ac73c84f309f2351cac0ca8d1ca5351e3a4856d0eae15bc22c870f1a8d3736735856d0ade2a346e68e52aafb555cabe8e712aff15c4733557d8ad615bc2849569093e39a45468e5108b255ee2a68d4aaad314242b5856f1a7a55a42b88459151a3942ab4c56b0ada354473484cb151a3932ab3ce5f2ac339842b88e5aaa67140c35f55198a9a2a8a594d557011e06bc0db856b1b5e369c0c78dab0a12546459484a7093e368ca2a8dacaa33369c6d795571b5614242b594e98a9e15546ae528b8b6200d40f94e838a12539273fc77d0bd539ee2e482d7241539d62e6928b1ca539b618d82109cc71a2407282d30539391e0fd8dc29c4b16dca744e0b8ad6159622985649b9b132c22c8d3a9b6301642e983cc9b27012c2e19476964715ac2b784590a122c8a6c1c06125152a362b6856f1b051e763ce8d930ada15ac5468e75075a4a1c98b8497258e555c7058db1002e035c2c88e83056a38d473f84c31c4a11446e64e25898648a46e6ce470b662bfa546c79d1b2615ac5468e251cfd2a366e68e832ace398c28484a91519395623a8d589b9b1e746c98e351b9a39fa71ac56b1c4b114c2af4dcd8f3a364cab38e630a122a3425584a71b62391c6a4c451264d2a362b5856f1a7a39b423b8a968f3b559c731856b011e1e745468e7f086a352472395571cea142425384551a59360e03083f107c935265468e7f0b82559c73195571cea35246d8804f242e395424f81371cf5352604781af036e15ac07a815f031e14242558b28951b15ac5468e47089a157a546ca8d1b62352415094dd0d12382c1538e249a932a346d89519006615ac2b18d8302b655940814a8d951a15ac98b85631cea0434a6e8599026e35223cece830f3a39fcab08dcd2ad238926e6d3171cea523472384ad2ace398ca998dcd0b6a00d471a957188660ee271ac0350b6a15ac40c87bd03e6093caa58e34aa6715ac2e295330ac555a615f82bb2ad1558674195191b6200ccab88e752ac248fc40a92531c8e55e62269536aac30374ab080330ad655de07d957582b6158aab8d5610ada15ac1d69287092e382c00b80d7056a21c407f8e47247e205492955618ada15ac26284b11c8e39d44388017092d) (ReplayFast.packedGroup 6 0x36844f09317013632bca808d651c8132be4f093170b82026c0de87570ad615bca469327088635246c88d8b279a36246bd8d871b1a11646bf82fd0a1236041748cae9647278498b809b2b4e2c8c6c68d491c812c8e2b7856d261e569c6d089e1013606bc0db856b1aca565c6c38d851b224c9c2218db71b16362416c84590a12064c69e854f164535962b5856f2926352471d8e151c7235942298e451c7e142422c8baa9acb352471c856b292638ec3ce95371c8a14246b281371c8535962b6856b0de2132c6b255a79b421e742d889e1262e026c2b5803d05b607c4a4987bb102e0ed41db84292a6e567425384a1026e39e2acece7308623972a80c2db1b0936de4f0809b0ad615bc98b948d264e110c6a48d8d1b22362c6c48d870a1211646414da193c2026c3ce8223043e36046ea8d49008e15b42b7930f00be01c409b83fe93c31e2404d879d1aee365c2d88da11b26368c01e95a710321ef4a8089e11b6e07c2a80c79d2a621e246cb809b1aee16c46c98da3007a569c409877d0dc617c46dbc2231b3d27862b594931b4e364c6d185b1007a569c408883513c2114c6d795a90d0e1a246d58db71b3927862d88d931b4600f4ad388130efa20643de8811245617042b594931b4e54c42b6856f2b3a161c33d95011b3601e46d4842b081a11646d2930f1b32278495b81f12b571b8cad4c2a12545569e2b594931b4e0ed42188e351b5d56962e195a0ab3b15aca498da7074616c40ec95311022204c432877d0c3654046cd4da19b66026c6bb879d0f12365c6d48da11b26368aa80c5b12a62188cad295009b4356742b594931b4e0e8c2d881d92a6200f421583b51022206443287bd0c22186c6cd807f048a56940f882b3058a36846ce55a5843e214c6cc55a38ad615bc0408426ab43012c90b559f8ad615bc22292849b430c946d0559d8ada15ac33e867f1b56553c6ce45658ad6061c2b2559785b652346c254c585360cfa59bd4c5166d51a602494688f13026c3c493291aed539606f86810f61397e02681f89b6f142425394e4813715ac2b7809b2ada37dca9d86210886109c00a95971cbe567493b8db6ab3b15ac2b78621084e01cca9d84430852359c3ce959d1b8a39ac71f953f164238b440c878d2b3156762b5856f0c42109c00a92771ace372c09b85711b91566e23b8c20ab3309340b1809eab2f49dc6cb55958f220ed2ac8c6a91ac1544e33e86b0a98b15046b44df7806a1e742d8809b2ada54ec2148443298a092c1278d9b1bde0ed440c87bd0b6237acac8822303e20afc1528df71a4637a2a62c09b2a76110c21480350f3a16c4a898819076a531471f55138ad6026c2b78621084e009403980152a7610a401a879d0b621e343de809f23de4a2c0ad82230542044c6cf54c58ad6026c2b78621084e01cca9d8443006a1e742d894c50f161eec8f782231c295316ac48429006a16c404e847f1c2a088ca4d91eea77311646d84e7f877226564ca809e9c8f39fc4094d6f8b6247ba590c5af07691b9608685628d5b0b542e593b8891b2cb40498a9a8137026c372948d091a1ab43a8c0351cbd1ab63c4856b2a9653146b78dc308664c5c6e3879d291a391c6de824d1b6e1d445908dcf102a12b433e88792a261ac41b286acaa271bb46dd47518c4652347238751036e17046d686350676198c44b83b51b6a204c2e8877d0bde375e1108dba9adf53143ce948d1c8e1d440db856b0496093c6b785c11b5a54dc2b1842903120ed46f6833b1026188c44b877d0c6a375c33185d12a2535be12794c50f3a523472393170ad62c846b7954b1c6d35be40a88790f3a523472393172b2638bc6b78e12ab2715acaa55591837a1d5c15087830446087c6f58e131baa0b2c02f82612aff0be410954c5a91a15ac3c48dbf049e552c7144e478b625312246c6e5013652343ce848d1cbe391ca62c5af0b5a36fc0fd8e489cbf00c401b92771b7d391e372809b091a531440c879d0f121e34723948d262e397aabec6230489391e2b595370ac610a40ad809f00ee391aa62c48d291a54dc21494c4aaa30ba46ec54c5876a36fc3c4c04d24ed1236246948d0f3a15ac2d880350abe158c214815b0312531440c83b51c7637f471480770556027c3c4928aa98b00d42d8878d0f7a027c8f7807726bf088c70c4b21a6be2c8472e84ad1cc94d7eab883b90872396a608c5d10b9e36d49878dc0891b36b4aaa948d0f3a12346088e5f8ade36fc6e78dc71b8616bc01b84ad00ee10ccab88c1710321e3404e8dcd88ee37126d6c68905a653726b7c67d057e5312590c433076912363ce948d091a2c82691c68929b92d360e78771072a49948304b21806a1e742d89555037a1d243ab82fb23ee1c245908e151c3a38646ea8e270866087c256955096431d240d78223167a2d44181830716762d04165839a891b00d42d881d901ca55540f3948d011e07042b681b70ad615bc9878b21011a2d341118e151c3a386470b839f086601dc020805f076a00bc4088947127a12344a24b4d806a16c42b6856b23de2d345a587bb102e348c72e8e3b090a0eda691c5b1006a47bc3dd88170f1615ac5a6856f168e01dc201809d08ee0ed471f4b218e9206bc3118261112e0c94143c39b04e5026e372879d0ade369ca98807701362c846d185af006e10cc1da8811244e1f749158da908b2)) (q (ReplayFast.packedGroup 6 0x33f2210c443084133f667e95571b6e3a0425e8e789b6f130c25b8e7c99fb33f425b84ab1ce133f673984a51cf11f360c68562890f543473a844f0bce565c2438e2b091237042d88cfd05420b644f08db700721f3267ece7528a230b62cc858d0d851f36111949b03e1122616b92cc890f5434a28858d090e33f424481f91b811226a2885990bce16c46fb4487aa1a39d4a2885990b2e163422785e724c237042d895a31c960e8c0ec8ddb0ada15ac0018853007255841618df10492186c03c81f30f9a1ecc3dd954510ca4a94aaa80ff2a62121c2448c2cab2f514433195a69bef37dcab09596ab4f1634acec5970c69565e1618039049e0574ac7c1f32b071eec95280f8aac315b42b580d701ba1274a98550d8bce54344f0856f0ada4c3c2278a8d1bb2551cac184bb0b5e00ec1db88130efa51442cb858d0c6a198c2f586f11b6d543673a85e701ea000aa61c18517bd39d6a28859b0e9215b43ab856f0bce5434a618e75261e551c54695830e0e376437584b91bbe546e2b79400a98715b42b5867d0cfe54c494395449ceb530c6e081d91bb654342d694510b32165c22785e72a36558404d89e119fa39d4ad195311c960e94432861b10a637c2ab0d4c31b8254342d687490eae179c07a8039059236dc38486ed0446135c0f882e30f72555443c957b2a61546e43785ad089e546c6db86ed0be1546e1118db6a98751442c681f9808607e2a28c5e71b06546caa295552a6236dca288dc10f12542ca8682c10dda530c94f8e38a98719f406e85af007612bc9895451aa3655146db8d830bce51441509561056e026c4f08e2b0e1a33f2a28d51b2a8a36dc11185b103b25554a9883a51b06113c3a487570bce530c6f895971c72567467e959f1c96186cac789e128a2543438486ed0cfa135c43282cb0f6638ac12481eca8a31d243ab94510b8e1c3c9e6559d9b06565c71c951b2a8a36dc11185b12aaa54c42f38df7006a07c43dd92a52b125144ac15597aa3655146db82230b625554a988d830bce00f40f887bb102e565c67e8df7095e55a49de8e4b1ace394aacbc03d1b0615ac2b78b2108524a14acb54c3aa3655146db82230b62360c6ed805f03c6179ca61809b13c233f402080e500fe00bc1d38e39007a07c43dd8817164255b4acbce4b08563932a61cd832a3655146db82230b625554a98803903e21eec40b958f298638e2ac7d51b2a8a5554a988db70072088c2d881f10f764a94ac495830bce5142ac4c0dd094a03faabdc4b10d6155a62579570aa37360c6ed805f037a1d5c13e82f9043130463ee81df10ca0a14308951a965300fc038444f8b9a17442e78d83089e2ca46db444f8ba2173c22782a12ac23044966950d058236daab0c2bd1b6d55162b6856f2ac1385e8fb8dd29653113c15085cf0ba2179c04d878913c233f460882a5056e37fc3868e2a889f173c2e885e71c2e560caa2809b19fa55a4a98957b093e12842518b292b12113ca86557b8ba2173c6db85e72a8a1e2460882231c2e560c37887570e921c3c5dc55698bce551498b89e0aac337fc9878dd2aa8b06f40d78e1701ea04eaa98c56d0ade37849878e4e9d07179c0014e51844607c270bce172aaa173caa38e4f026e54c47418e5101ba15fc2f380ff247e2054a2883b72b11542e2e482d103ed51461fc87490eae5154ab04e838b9e174425784b12b125154a864e519ca200e46084e518bce1e2401d929f2b11385e0de875705f2173c2e885cd2a8e4b246ed4db78ada15bc70b930f1ba936b698b8de099fb15b42b79544995b00f4a514c118ada15bc608400393c21e2404d879d0ad64c5c0018dc71af2524c6a48e351b8636fc6e585af0862129c1d88811106a3a0c6dc8dad13c10b6e31188528007278400182a105b6327471a8e23054a0adc704870d1c6532764f0809b2b2e364216dc0030f3a16c44f0809b0ad60b6ca80949319fa32b471d803d094e0edc409877d1c32563c15085b104460a942f88e010dc63272687c259041133f615093171c3a0a9415b8e050e1a38ba656c50905b6000c2b6856b195a36dc68794510a1233f426585711c9933f67348cfd1ca151462b6856f2a6936de150856d0ade0ffca7585990e921d5c38792a29b4306f43ab82fb23ed32b6001856b195a341c68cc54d1a3132b62818c7885fb0bf415282b71bf531e615086be85fb384c1558df885b7278498b809b264e110c6a48d891b1a51446db400393c24c5c2e0809b0f3a0b6cad380032b2e36146c68d91009e4c9c2218d8b242e36242848da108b255a46c340038dc64c5c2b594931a9238d471d8e411c8a14246d080031c7e4c5c7208509037a15b43ab856b0ade10b422c8c791c720b4c9878dfd05fa38546ec82e91959000e2b594931c761424ac485b10ada15bc2148e3f08b238e49878dd9043e17c44378877245620d43de81f10006001420785872a8e124424f8e429b4315ac2b78d65aaf634f2591c4a70862542a16dc79d0b62278498b809b0ad63684591803d05b607c4a4987bb102e0ed41db84292a6e56742538caf9cc210ac7354b23964636844f093170b82026c3ce8caf1aca013ca469327088635246c892171b123634ab4c3ed1b6f363c24f95689acb16c498b81bd0eae56247208dd905f638548fb8dfd0d02037c17482830fbe1f8c90987b9041a00040f84caf9646) (q (ReplayFast.packedGroup 6 0x109273ac03d2add392e03f82449c57074c1cd4e1d8c8235123e4c4a5097a12ec3e48e489c2f05046fd41678392059a703c1cd08ee50a26fdc1c902d137de3b494109be3218c406925a9bd7172c9674de38cfe0a0a6eac2c9056a36e21e7c5711b15000e2f38003079e374607a81bd035e04ea67ec0dd01b638125d9c4f7176531e62b6856b0d0e12723e4d5571c810f3e2f383cf0005102601c924303e10f3e1e78ddb28aa36fc01c95571c8203742c585b1081233f4a2d46bd857a2cea244c18525a910266ed83cf28aa385411194551b7d0f3e2f385af08121f241e784890d7a088c63c8dbd1af2026c019815d0b16037415c93229b5b4a840804c798b5e179c3c4858b007603741db88190f3e3754966950b054237ec6d68d7e8d7b376c24483cf0f92102474185af0b1600ec06e83b710321e7c3de8ddd1b7a35e415c8dac8913179c35e8dd109120f3c3e484090b5e162c01d80dd076e20643cf87bd1bba31e26e8c4890b5e113c2f3878905ae162c01d83b710261df46e8448989120f3c11187c9081216bc2f38d79013600cc2c580dd076e20643cf8c7981f615ac0ad856318f1375606e94d098f335e40af8dca879f1f2420485af0bce360404d80330b1603741db88190f3e37542f384091b02026c01985af0b160edc409877d10321ef440892210f9203741e794ff1c26017c2f3809b0066113c0de87570b82378c31a86630bd61b8c63c8deb04c2225c109832505f131e61258c7903e5378e0ec85970c42188c93f8e191bd6096412588929bbf1704ac24dd59b764b3424482a11c2636b60ae81008f931024aab8d8d1c3a179c04d80330b5e162c1db88190f7a1e7c6d682230f9136b60198ddd0f93371c96684892a160a847178e0502ba1f22204c5af2aae10246d6858b00760edc40c87bd1baa51a46e382231bbb0af40f84dd58812555c70e4dad8bce1af609b89e08813179c001803b090e16bc2c583b7102220d491580dd28d21af42048e351b9510262b594931b86142421884910b0e563420446bd9b5a37542d7858b01ba2bfc15882230b820f3c01f805f1bf21a2403885030d79375601d85af0b160edc409877d089e37462f885ef0dc6198c6dac5c12546167c31a4dad8bce000c15085af0b164c7a6d0cd3f08ee2a62245c261047d0f3e2f383cf013627846bd93171bc2122c0018de7095a12a47258dd88917179c1e789e10f1236d424585b11baa088c6d08dd91cea528a6d0c5e7079e026c715448b8916379c15f8dd4891706f43ab8dd505f60a9470b43cf8b164a346d68dd90b5e37446f38ddd0cf62bfc15083cf0dc61b042e48db5057a37521e7d28d1b5a37642d7858b090e2bfc6ee85e71cea0edc409877d1b4237841e78de30ada15aca2c8ddf1aaa122c6ad4ddf837a1d5c6ea82fb0602140c6534c55a89631526eec58b1b5a37642f38e750b5e0edc4088835251a36846f0849110321e7c2b580fb02b615042b18de49ba3162c6d68dd90b5e4a3457f8da11bc236b46ec85af0cfa162c2f38e75076e204441a928d092220643cf856b05420b246da8dd11bba1424abb8de49ba3162c2438dad1bb2179c73a85af076e20441d0844f0ad615bcab68dd103ba219430885c5084e00549054dad8b160f3c6f184870ade377c2108ddd08b20fe467c4da1879e378c6d08dad07f237626d6c56d0ad60eb49438dd3251a162c2d795571bce0ad457f4da18b160f3c6f185e7106e37642d78e75106e37642b6856b075a4a1c6e985052aae4b1c3718de70cf60ad498c48378ada15ac96384970b22005c90b43cf890e179c6fb83cf1bb237c42b6856f013627846bd93172b3e37846ee84cb1c0e33ea1e7c487089e179c2d78e75106e1e244f08db503b236b41d084cb09420edc4089227106a0f3c432867d0d02379c6d08dd2906f179c73a85af1bee121c2b6858b076e205443c88371bc2132c68248378ada15ac41b528d8ada15ac06e80db1bc2553c6e94e75807600f43c48db4906f0eb494395571ba620dc6f34df79bee121c1e285e709e20ffa725d3811bc938ae6c98d7a9bef55e46fb4e0788b2377a6fbcdf71bc937c6022858b09e21d243ab85e7274e1c1c6f88d0a9bef15c46ef487f83b221fc94688929be3379c3758de299fb0b2415e8e27057a33f4a2a8e1499fb0af467e8e15008a21c42e382b10542355c70485711c0533f615882a11c86381c34485c70d85162e67e8df10b1637dc15e8e152aae12bc70e4df78b16555c6f880390b62113c2b78df7095e387411181f10f761ed440b877d076a17bc2148a811ccd37de2c58df1007216c467e81bd0eae376470a822303e238ac3718df705f21a24a544e2b8f6a1df42d8844f0be137de02f87e3a96208622c5cdf10b62076467e84870742113c2b6856b0ade37dc6ec8e49059212c472083ad250e125c9638dfd01ae009400f85990cf6167c2138e3b25920b9c93f82830fc6162c130861b1bdd37de6f880390b6233f407a856d0ad6131426092db1d02379c1d69287092e4b1c70880d7003e166433d82b11bee0a0c17382189bef1f9440b83b5085254da6f8ccfd1be237dc0de856d0eae15ac7258dd91c563902725c0f5037a15b43ab856b098a4b6c6f38e2b875a4a1c96382f90b324b226fbcdf12aae376c6e34df199fa12bc2588dbf1c92376e2e481f899fb170ca29804510e2) (ReplayFast.packedGroup 6 0x28542428a06ad473bf48d8843322f95a861e89346ad3f22ac79c84bb09423e92b4ec4b50966460ab4dc04510e15a662e183c0ad2f017cb40569588623bca84bc24b212d52de2db803d296d3a7e750842b1d3d5a4e8ee84af1f595a464a0835d139959de79396771e5d3c9e25684c51e4d5a3e01d803d1e4921fe125887ead1b0c1c5bb55cd8eda1e1cae645dd8bba08529a0c76d268219aab30c5e92cc15a2e25f83b8a92f01e4a4b5689894a12dc8ed5099897a12d42518fa09dbb3b747ff824b21314f6671285b7007a4f6298fc5b3263d5a1e2d9903a9ec33d647b484ad1ec15a1606e84af15fd5a0e79684af20595a062ee927eacff1774134927eacfb1744b3dc21f293159e6b3c84c5095e44b2b3cd10b0962440ab3bc4af205d59d633e86b2a4bf497c2065673a0163c8c2589012ace3342423a8cf8acdf16e4304566da7a61412b35ccf506223342ae0d5c1178d59a601d84c5257d590e3499642accf13e45895665a81a125ab31cfa1095a3e1a1cac76f072950f62db943cacc35734440c8810cd14d363b6934cacbf073c3b8857d24ca4fe2b2ec24b2061134636484d0acb71c540a085490a2d44562199114acb31aac97552e98ed24ba2b2bc5510af559560d881b9011a04723f8c37f0d960c0c13f87410fe2200c176c2ed033e0c829a8c1cd26a1594e35184f90a9a4baa9a8c0950aa64d42669c47719a5594602c820cac9f0d341a78b00814f00fc053564d85863e72b25d1230dd64492b24d11f239e1bb48e65647839e15f2b22c8890e512b9e27f8ae6ac8703c424d5641a7ea29cab14c2892c520ceab1fc763105d58f635286a915394ed69da81eca7d715549f5563b8d120a6ab1cc5410a9e341ab1bc5db07c55826b079608964746c48be91c31646472a312c625084558d603e807b038551a6a348a3b08e228e2b19c0ed064e0a5ab18c06507cd58be1bb82dcac5b021c0e1562b89fe4c6a992c85b09064c92b14c1b105f1589e37691e0a5731a943b492b8ac4b15040a09248a6ff0eb4a178a18a52b50bc94a937eabc31554af09424ac47189c1205621a9d60ffab0fc1cd08ee15f2330c5990b3e1982b0ec2f905ee049c93f56178ebe0724b0b54e583be5392b0dc61d0c6958660f181e705ed585e1b385550d4a4ae695c8578ac2b510438b835511321cb2639d42b06aa04fc63952c78cb64b1ab09cad506c230e2b08c75f0d461bd2b07c3ad0752139ab06c94b129a16a2146c28d05f11bde18386f6ac170a349c556098c7a13b2b03c14f093557fe3b195feac0b053c0c75603818e070aa78d4f12ba5580635580f7098d57fe2a88574abfb1aa43528bbaa573216c42c889111121bd439d92b8abf7020c12155f99a3e34343548c7498fb34e43548c7cabef1aac26b55f583d63feaaf9c6a50d462d9a9f5d3eb287157c624291c8abdf1da42be55ed812a2b22af5c025003e031aaf4c28924cd51a623e9468abcf4faca9755e58232134aa0fc555275a0d9ca0f52f5a5ea15eaaf1c47f08ea2932af0d2810af1577e3b48bc6a5ab4b548138f25056a3f72aeec36b053e0b8aaedcf010dda3c0aaecc06108d1575ead6820aabab1d8c2a68578a6a707241a89352aba714d42978153258149ae3b8926b071d574636484d4ab9f1db42be55cd8eda15d2ae5c5cf2931572601e83b8851f0b8c1478376ab8f05640a8849a825704ac17d54e7a9ce082aae2c03d03e150f601e943cab3356643d9420b8ba6082aad9c0ed2b6550f6a1e94cc98f7050463d934aab8756d429a416d864a0b8a0b5c0f702d606640b64c858592131473a4a63990a11dc53155c197120c1c5bc55bf948211d451d55bd80ce0862ad7c07d2b5d56ee0ac833eab7301ac93f4a8f951e11c454352e98d4a4ba42be55918d4a5642adbc6cb270156d60ac814f06f156ce193829caac7004cab155b1a04e0aa47ee55af82ea0292ad6c7c310461c42ad4c32b0489567e072829aab3348844495597831602aaac6d06124ca0e3aabbcbdb18561a946145571804a0292ab7d40d09391bde36586f6aa2f0fd4030951697e711dc60e4be997d20d6c1a18bf297d32fa41a78bfaaad301fc05455618d561aa461d554581d20a6aa98c06107cd549e33f80db05092e36a9083b4955f2e341b48aaeaa3f2d4c55583611681543600e8242a9cb0e94a7249938b5e264a362c1cb0d89542e03a9598a88b00ecab453818ebe4e02a09c53f2825117e23b845ea7df11e49f7542583925092453c353114d4e260e59388a43713dc90d51e7a88a479a73ac5b71ce9385e2a08e169bbb00e46ee54ff8b8218d2a7bc0372ae1538e2e8951ea77b00dc9de538d839a4e329a1c547268553362db94cca8570d54a15537b838e4dea9d6c1c927594dce2ae937291270774449438f8ee20e3aa68c0f50f11533601e83b4a0d3173c2e89068a947079c0f2946d86ea0dec0a6833ea8d311dc5cd545b8a361092a2cc0e10225514620a80bf08d1512e02085c707e2485a728c5af007a39429a3c6df268d504610e82a529c54e9e2ec94f68b7b16f4a36538189f2549a176c6cb05d920be2bd882f08c14c8e03483e4a63306c40d5818ea5b701940e152d5a5aa0ac416490e4a5ab53347ce52cfa77e0a726fbc4f71bed4b1e32b85a8913b1dc444e528d8ec219aa943c0b508f2190423052438d121aea741c0890a46))))) (q (q (q (ReplayFast.packedGroup 6 0x37d4386c6232ec1122e1f795571ce60e940ec8d931b2200d41258df52ada188ca7f86751cc2198c3ce8003013601dc2d8844f043e17bcaf3886f10a61de21f7ce8107de37d4124824b1c66364424582a105920acc6d7870d1c11122e6fa856b2926398430d80791cd615b42b7848b1bca4c3c7298459007e017c0388e2318223912711c42b24be5332245c56b29263984735848b112e3914ad28c1188a23a043a487570ade0fc41fd83f91ca61e7473c870708b21bac5488d28912f10aca5b448b843a388a1f7ce812eba16d4ab68e612ec65d94af3803905920fbc6c880770c46304472284c529ee204440c87dd0f7a122c0f888971bca5d8410f879c9823188c16480392bce5d742da81d9037a1d5c60887b303e25db46f2889704c2540c192801d2afd3046ab68e6107461f743bc848b112e3794429c0592b01122e18c8325050a38221f7ce812eca0b24af397632ada39841d1975d0b6a01fca5097691c12214c3ee8c11050a17341f7831909163792429c2c9007216d43d981f12ede5db44298de4aedf16d416480390f6607c4bb481bd0eae165cbb68de504c20be410a576d843e5daea24879caed301fc16480392ada39841d1975d0b6a0764aaa83251ce6091411f86110b2e09846f283ef10ca1e64927815b0f490fbe2b6856f089e174c3ce8e5307de0f8aa50c07f2ec63914a50950f1c115286bb28e812bce5d7426282c9007216d4abe8319050a52843f25767a62e39cabb2d7630c465d94bb0879caecb36bc2f3809b09123642bb1ce810b6a38cc12782c51b2201fc9fe86232a0609646f297610f3a113c10f8e230dda1efca4c57618b7219d431a55e781ba036caf3575f8f3a088c711575d8cfe19f4af3ce092aaa39ca8d5c7632bcd46968d584ad2349124633e8490aeb700f401d8f1caeb35d647aa84ad1ea55d6626284af21cd21462e1927085db0c0c13f87170ebe1a9417688990e550bb63f487fb05d9210e2aa81c925d50e56b6b926507291cde2a292f28e6b1cdc39a848509a6145c4288842aeaf0b6409d535b83924d6abaac2cd24cd5d4e27f92aa82a7055c0a95715807e5c52ba7c15927261264ba7575182b25d3e391833aae9b07541cd574b914a5d264068b7aa4f31b4c27e9278ae8f5c841ff57458b82586aba1c68710655d062ca85a70d755cfe2e0863aae7b16ec35d573b8cb60f6c23648338756170441956dd8e8e1d14b6e57398e8e1d54385573787a22b9c3aa846682a7054c01757358366118c29b573389d2139c0dc875508d95cc632992dd08ce0214b97c62108495cb623384690eaa06e4277572b836614da532c46708d21d3c532539382b24e4ab94c71b0e3e16a2b93c653246159d62da84a90e4e0b14b3a5725809e485a2eac5d50dae16a2b91c2610f615c860229228906718842d4481f9066207ab8fc6710eb920e641c888aa90b0fcca42571d83120b2c08948319062209ab8dc7730da61c1aa5ac22329695c662258081810202a2b8bc25904e94e9e02f93a6ae2b02040174849906a2122b89c07b010248c2b88c3f12d955c3e1118ddcae1b1144055570b81ce00bab84c04f0b865c1e2219228ae0b1a0414145cb8b96482ab81c5012da95c063b6857aa3f7194c8fd93faa4d7073c935564180864fd602f807099df59049fa847719dd5276b11949d24615bfe1c486d50eb953e604594f8adf701acb7d45f78bfa17dc2d456fd8da61c22b7bd6f705920acc7a655ed812e57b2b7dc5e307cd5be636d84eca69f0cb49a756f79e460ad47eb56f5a77e0a62afcd5f92bee31ac3528d0aade75bcc5058a1f0d52265ab79d5f714121a944c655f78d4657da345c68f0d161d72b78c6d70eba1a3c27756ef9a6631dc3528d309943328419156ed99421cb2b75c6850d061d72b74c1c506d2024c0b455158cfe037c6f19515091d4cfe38a85450e514af60e5835f16f538863b1854d0d561c5c95e8574817702ec99f4c838ada15ac2b78c811906121463f4e1f9c42387c0e156e78c9a080444a56e58da21b3c2d44e4b8c46392ab71c7752d655b861e284d4adbf190423c866aa85b072ca1656dd87a249e40dc846cadb7180ca92542da85a034ab6bc76d2dad5b661e893fe8e7f1d9c23f96d710b62174448887d0e7e1bcab6bc1cd08fe15f212bc1eb04ad5b5636984ec85af0b5caad56d386de500ab68c621084d5b3e2ef875cad8757f4b6156cd88aa5b2e2e19216ad93172c90b56c7894e12fc8ee56c5821604141c5930b0386052c9d156c389ae2ee43558bcaad83078c137406580ca0f92b5fc1cb16f5560e01c958303e1534e2e094d30c695af62d085930c695a4e3438494926f5a4c8cb4935926a24dc017548797aa521c5f056bb80c201c2b5cc1c506d2024c63d56b78c52107ab5ac61f0c695ace1b88e2a8007000c3ce56a780be0fec081c04500e103f6081800501f956762dc86752b3a1822b05c5d707ea1822adcc0dd01b6433290dc53b24350a3636c828c9a271b64b05412b8dbe04aa3d8c5e32b71077e0ef87b09a0b3414b5384f31a2541ee8988ff5043e414a7dfd07b044608847df507ba066087483d5123a246414410f8ff0ad631da42bc508b9d9e422c1258ff0ad5f41c410e90249f8308841118fc0ad5b416410f8ffaad5710f421b8ecead53415489a821f1fed5a9e27c8d059a1613dc68256a5941e) (ReplayFast.packedGroup 6 0x26e41d483ab11a64b84138894112d208ac9cc89f12f13194c2335399a4f64e6454f52e183fa06cc4698919039a023c1d483ab140e1db423f846913e21904970491987520eac05980b5123107f60fe9785131948d60629234af0f0cf43a196b2af0b07440868190af07268ca0a8a02923327c491a896883fb07f40e8819283fb282c0fe8365128107f61508593141640fc502853f03fa250480081eb123159fe7b78f770a123dca093c6d507120be417b81bd024e59fc3ae561d8daa0bdc988961cae37180c27e971aaf03074c1b8819082db05b4172577f83a25012b02c1d12c095df60a39374aef70d24b2957798242140409d5777a026442c15e8f8aaeeb5dd4162945eaeeb5dd479782af1e395dd615682c71fcd5dce3ae852729c144ae7b39109095e44aabb8c2fb2edf177c36f9482aedb49540c7576b96fa39ac5cc52f58392150497a55d1869250e208ac1152ba15da62ef86d329055d9e28e8724adef15442a58bba995f5bdc65757658c3a187c3ae57638a9a2e9ab01d6352c055d7e2a691aa8c2f11ac30b4bf397e6294abaec47717595c2e078924aae0b49340aa9254addf403481484af1e515b2615e84bb19595b0e3aa87470e1d107605f841ca06740cc37690349c8b1dd472256c183a25b1409d4bbf89f213cc5df56a7a206128c88556879f1612d47c34f0598223c142568f10acf30ec42e89520ac5b062408955ef8bbe1b4c1f555ed887200dc1da527d889649f204ec0770139490e92182dcabcf00ec1da51b18b5e17445c6514d9ff21bac7fd514ba29a10ac8a54ef59dea10ac2198efc9deb46c421c8ef4883b10749185271888e49c2656c5b7195956ae09086d30a0213aa629c30918a5568e0e695eeab03047cade41a78cfe0aa40d35321a64203f2657ccaf202555fe390833eaa3b1744a8e46178c2e4c3aa88d5ed1491543637d8504a9ef18a429084248c5b022c3168242a9c31a2c24d54a18d0e146c24d549d85660b141648f4aa8bf517c15882c3218d517e7bd82ab1ea94f7615096c2a7831b5490a53bd827e0d540b44c7b8a9231ea9a8c7752e994cde11f80bf29394c4e2c7859f0d85317662e8c65068a2f82947c4bf2779081e3ee81db0cfe036c4328779040e378a942c03b299d497e00196eaa46715b49e051a5a77e0a7a8a4d0b309ad445633e80dd262543fe21983b2a14b099c93f502b89ca0faa193c327053d401e2da9510833b0104b8540d587e2517a067c0cf033a03527b0c1b1067520f641e88589e371d940a0854927b93c1e23e93509d9b569c9864e818ec250e26eacd971baa373a128c08f030a07d40508251047e1f447e48f1b0ff60a9c18f4e79842a084c2cb950c9ce70d9462d488188fe22049474e6b869e0bb2730c23f010658b2729c31124b5391636a870e8cdb190c3b696d708fe19b2719c51d09293826b3c8f6098fb5bbcafb8c7c9beb0fe49be4de59e0e4294125902a844f17a41134dcb81be5c120f6c5b103d936be6d79337203536be2178439200d36463aa969705f535d66ba8ecb1d9e10ac7664d759aea440421790fe9aeb10e488a4d25ada2115267dd643288e0b7a657c1e92dee434c1588f8a98f316bcb434c11894212e47854a8da34a45a2542d149229a11648a54a7988b2388a429c1e52d81185e92591fe8c274d1c3d8812a8ae70a2c17a44cf8066057404f44cd8ba217ba245c04128b205cc92a44219626155469941a78ba20ba411085f110de1f843ee820d001a0a0a064c0c92a82372a028c0512d9103260d38e451b2603221f7c4591721069e2db803d01920fbc2b5856f034e5d7c8f787bb102e0ed42149285195d069e064856b034e524c73041a79cd615bca8b8c111ca503261f78d750ad615bc6c8803509165d7ca8b8e53084239142db885314f20ff41db8e6b1cf2206421c878d151a032c0648c791cc2115403b8459150a027c7118d25099a133c3098617028215cc0d34c799b220fbc245975f14f239ac2108e4510a60ff473c93d90ade545c729856b2da2009463c8e73099619d44394c7998f2555474082b31c112a3604e949f00ee37d4ab68e6094f3122cbaf8a791cd510862b783ef09165d7ca8b8e5307f610847358e610ade11645ff4a798ade19d467f448b8916391453c84211cc129e62458e45151a394c2b6856f14f216d42d88e810f3a555ca2a83fb1cd639cc73c8459099633ea53ccd9100ee122c7228a8d1ca60e8401a83ef03b247bc3dd8a792bce004402c8daf1bca38cc7404daf8b165daa53cca8d1ca636bc04d9233262e0fec73c8e73099629e47354e33abce0b24a2e4de58f762a3472983a11c66579c008805900065a9c6f24e33a892026a245cd91006a0fbc2db91ef0f76205c42994f709163982429c7570ade214c74095571ce612bc250809b1cf2545c1fe87032cd9214e26284ad2ece36ba245c3b9085254ea1f7c8531ca6360c2cb83ef1cc2568cab68d91049637d21f7c3ef0ade214c729951700061e7410f8e6b1b0617342cc848b1c8a00f421588972b56264a429c48b1c8a00f41f788530f3a000c02c925f1bea092c6c894e11c65497e1f78853000601643ce848b1c8a00f4ab68e339cc239ac215845916421dfc4474853891639142b588531b2239aca498e61182310ac22c94cd1022489c9158db11bca176402f927f292e09846fa48538496)) (q (ReplayFast.packedGroup 6 0x1d724c0c981282a263a4aecf051dd1252616c89cc927b16dc57f493587fe276a494c5b72b8922f636a82f68fbf0ba43ef8dca91634b844b447df8fbe484c4ce47cf81be0c6c14287cb0421077698481dc8cdb053419b43c981ba560a0eec3a707560f2445881dd0cda22f48c6466d8aae14f44a341dd8cda24b449488b1030e077433685a50f9e537449a47cf925222c40c587cf079124a61e483a707563bd4b519173085e3ba2458c9290cda22c249ac2c505863ea2494c66d13951f3e1d383ab229645021e4c3c903ba19b42d285930d861f3c4cb898d12ba15344e689189163006c016811312ba25023e7c5a5005a0e9c1d587cf057e0a9487591bf23220a74a668319064a20444e890aa8f9f169401683a7075620a4882829d299a0c64192881124421f3a414d0bb056644ca3e7d1170422423a1e4c1dd0cda0e9c1e49141299a20643de89cb074e4504712915d057e43da203c7632c490f26336892d0792527447243c983ba0e9c1d58407079245cca6688190f7a389415b9116880f0e9c1d69185299a20643de8e25056e449a1e4c1dd0cda0f242038989131615744c68991090a5e444c74407856e0b142d285930d8644ca1e4c557079214244a343c9874e4634a6688190f7a389415b912e83bb19b401485a103ba3f341e48fff125a090c970835b12a10f261d3900d005224d433687cf03ba3f3449483a9202e0eb481483ab203a0e9c80680290b420e744588243048a40fc9c98325127a251c7f08407080a0f223e7c02d074e006c1d692cb2dde044c0c4903083bb24a41d49017075a40a41d5901d074e403433685a5005a0e740ee80790c3620a43e7821106320a747f0831b1ffe25241e492cb20622734b7743c981be0ecc408922b106a1de420683c928ad25261d3900d005224d601b803b1d46530c79448298756407430d80790752405c414840d08b24082494c3ab203a0e9c806842b204122f68e5842b237919b679b82a107520eac49a85e71ec2407480b902108b224f481f97a3125222f433689489ec300a400d83ab1c4a1eec40b94cd085202a477a4935805200b4011801b126a0e9c1d483fe9e6f0e9c1d59173075245a48be8459127a275e81f97a304e9275630183fe93a71d8caf049d1a44208424e7c28905ee0bd43a68f60939b00b400d962c939716942c986c2938f190c32089fd207e25e24e2c74d0e861c2a4d8c509290126762e99650930f0e3413d495d874e0eb479c919111e73ea425791d6919b26bca0a8a12834b06944eb451789e25a7a10dc1cd01a106964e6821b11e606942ab89d10a7e2334bcc87631e6e4b844ae8383130e21ac434885f100a22642bd85750e5206642518516930f086c47981a50aae274429f88cd2f5a274c3b18f370d8e5e5c4e389d50aea215c42c884f11121ca434b86ab130e27144ce971b139d06960d297992f5a274c3b1821b11e63cdc970895d07060eb429c855d13a227344e597950e52275434b86ab130e4fc442b884f10d24f7c4cec77325c21b3439b899d13620a24b0e53f18a723cdc3b189cb0e52273446683a7075a15d425c84a322f5272e4e68539119a5e643b18f3725c225741c188a31132217c43485750d8e271e27884f32c1e273a466d7ad13a65e8c4e58477119906964e397ad13a6086c47981a50aae27441d597a3284e272a0d2d505034924ce0e693f10af506964e892e112ba086c47983ab075a53bc3a783a908ce272c326939313624b844e385510ec62574499835303495eb6bd785392f595ebe10d88f30aae274429f97ada5c2257432188cd2733073423f93409e6f0eac1d687172731086ebcc821b13aa1d7cbcb92e112ba0e0c1d583ad0392155479b857910ae217c435944127315e66970895d07520eac31f864d08ce272a79bc4f7138a5e444e7421b8aaa07243b192e100460e9c2cd83ab075a2734bd69393136204fc1aa87172f32273c279857925d6215c42c87fb0f4650ac0b3827d01ea12c426293052206086c4ce82e91e6d5eb64e683ad13a24d0c9efd5ab139d4d0e2aa81c90ec613cc9a193df0af15e8e1d483ab2f115e7ebcf97a311fd52761b3836312a1517ea4e945e8f2f1d9c05a84790c8217a43cb57ab839a4d02462c8c5282a2352bd3c1a907354b86bd392e0af531da43b68a1aaf4f09c4b5e57a588ee11fc4fc57a38a822862bd0d0391fc60aa47fb579f8aaa14fc47d579d8aaa153447b579b8b26168431d5799875a56aabcbc3a9075a1b2c364899d282a273a970d799119a40fc4e58477039a0e9c1d6893313ae1d8c970885911125e5c479855713a214fc38a872922fe471425689ccaf2f1554bcb52e1a75a50a49705799a07e272c4668477039a02d429c89d70ec615ec42e879301a62332bcbc1cd0ec615ec42c87a307560eb41b496e92d72506409e89d10e2614dabcac55d13a22734bc9c6a3267d5e461d483ad2f1f048427f84e8af1b0d54a1c578b8aba155a81fc65f207d4e664d8871527262742970c9d10aae23ca81fc3a9075603142374919874e0eb43fed1d5231a12b48f04557829e40fa2a1c5570a8628620fec8f70ffa07f40a78a0511a60e9c1d584551282279429e809708fa3bfa3fec1fd029e28140a689b903664b844e688d30ee2023c48c87fd13e211dc4a08345287d1ff61d483ab08de197c4b487fd12814b8604781fd029a) (q (ReplayFast.packedGroup 6 0x3bd425884af22d93bd650483a71f3a12b47c04ee9874e0ea47c784ad1ef938761d483ab075a3e4c7cb84591f1937c66f89646919b0ea41d686c9119937de1b6866c9937423c1258ed298e74c1c90a499186b60c341c7498587560eb438b8715130a4e4c4c8498187520eb436486cb13012bfe3b192bd24ca587a508d7a3140127e63bb96b293cf0dbc64d49dd88525e6a4e8c35525fd23161d483ad1189265e9c989c292db1da405c83a9075a1bd46fb88cd8d9623324a4c3a9075a2564a0a896c926b02cc066491b866e0ce40d488f98e860e6a2add64510b102e62788949017213cc27b8a09017213cc4ed89352d7902e6501855b11f202e401683a700360eb44f3854f1236044c4cb91870972476c16c89d122a9265e00d855b005a23e42a7891b0226279c05c83a70942128c8ca82d913a2450a48dc0b9074e0eb44ee455b81720e9c1d685570ab6265c5068a030a76246c4eed1e91f0e12962529186923713c42ad80b9132e27742ab8a0d140614ec4fc89a5123604344c7830101720e9c1d691290942441a4fcc91b03a21b549e092e52db64c1c086903f25c223544c797a5061622724cbc4f30172276c0ad81fd0682155c5028f4d0a7e1c5449a8a07273e234a49ac4f11e7d156e49a89e68317127c7c140b9932e02e4508818a817327e44cb818b09e6281c4cb818b09e602e404785390ab6234a4fcc4f1074e0ea44ea8997126a062a4e6c3611e35062e0c580b90052006c052418b8172062c4e681a526a2279a4e6c0b909e2023c29c8a13139a23e40c3818125ca269479889f8939b0d844e689f327e62352507d6a70972128489647cf8d021f3a4a0c1d1031a21260d8813a891f4ad426580df0d022124247493589e63d3a05cd3090171212e42583b28f330e9c1d48798817313c41d383a9126a1e6450880b8926b283c4a08934942313cc4ed4935817213cc27883a7075224d2507c0b909e6281a4a0c5e7017214e444084f311a502e6278894901711e6633a83fe8173280c3cc827d0a7213c427c8a1113ba4c144d2894111f207244e889f925c225b429c83a70752235405c847f18e502e605980d312361e3c3c982012506217405c825e93f327344f988d5123611dc182926a93a30d047744941940613e450885930b4a1e6413e894106823ca450986c31dea0b724a0ca0309f228443cc827d260a26944ee853909e20eac1d68941272653bc4dd874d04fe263cb7181a5255a5b6c4e685e7141e235470e89f29283280c4ee84f9142214e427883a7075228344fc8a128f331e644cb8aff128223e450985a50b26280c4e889e71e521b0cb7181a51e630d7c4a24f2994260e9c1d685171deb4d4408681a506b6263a4f3ca0309f228424e8ca03142616942c983a7075a274450886bb0d46455c250914493a34d440d28a130a7213c41d383a913a2279c2ae8a0d13ba27e638a83ff0c06283c9cf88d493a310a4509853907560eb42af81cf139a53bc4f9871308e241024a0c7990a7216942c983ad1e9a25044e88f291dea27e425c84a11e62455c08686c29e5313dc794494189e625047a7c4f714113d362798a0a928313cc4a04f3f874e0ea44ea4f37821a57da4a0d351034a0d7c4a04aff95fe13dc57f899709f2280a774cee926a2069277ac02d074e006c1d689f91dea44fc8618f6b0946044c16991449e630ea41d68f6d09963dca77ac02d00360eb47984aff82b6265c3cc8539005a006c1d68aff1dea27447948f3193f2128425c90c51ee6455c16981129e5313c41d383a91412276c9a881a507fe180c503938d11a53bd62798a0926a25a4257fc539140628444ee9351034a2bfc774c35d12892bfe9a881a50ee213c41d383a9139a27cc4fc8aff141a050497a847518e70ffc3018a0e95ff07241d583ad272626ec6398a1293f30e9c1d684a5097644fa4e8c3a707520eb489f84cb2275273646a938d2f46283a4e5d3db2d7d265e2788948927b190c4fc479989e225243cc82a1132e0d042d2802d0b26273450186c3139624f414d49cb939627441648afe9d8b3fec84a824b1db13b061c68ebfa5c24c1c9764e858e2a1d94396423580ee092c30d823495ff0ea41d690e7099643624e8c3a9075a3f7c2658fd893970ea41d68f5309963d3a3ccc9970f32062427883a9075a263447b82cb1292280c4e588d315fe132c7ef89d11d892bfe7ec8ec113a3024c9ec49cb874e0ea41d690cd099643224a4c3a9075a53b23ccc799132e263417189970682169401683ab075a24f414f939306de158a49ec53909e20ea41d583ad282a047c501813b035207540e888d3034a158c9c684f70a6e276c5038a090c064ab23ccc9971292263416685a1074e0eb44e589d1099624f47eb8ebf1e9a42d401a95b92b121e6491f88350f72123c2c0970f2ec2434249ec9cb00525d6c49e8f491e3a3a149ec8cad0496087479f95031e6124f61d580dd127a3a5c7ed9589254243fa4e8c3a707520eac86a90c91fb23d3c760975b0b6e51149509588939700a41d383ad219a3f7c7628f5321725b249ec821d04964124a819084932f16942c983ad132e128425d89cb0d860b641668f529397265c25c84a1005a0e9c00d83ad0a2e5c748734997805a0e9c00d83ad132e145cb8e83a7075a433425190d2932f16942c983a7075a1b0c16c82cd1e9a12948664989836e) (ReplayFast.packedGroup 6 0x150e2d285930d7603642bb83a707520eac1d6939314ca270c4db86a322d9091e2d285930d7603641d383a907560eb4123916d09ab158c9c989b705db5e8c464847f137d091e06c857707560eb435189c32726158a117c5a50b261aec06c8577074e0eac1d6824722e245e435184a92de612c44e1822f1efe4e4c372425f8aba4e4c4d942478b4a164c35d83ab048e0eb48dd84af1f2a02e409b91be848f091c1d583ad2de612b4262810d1f25091e2d285930d76091c17684bf04bd0bb612385a50b261aec1d583ad2376129c12fc563045d091e2d285930d7603642bb80b907560eb49c989c30d4646ec8df84af026e3e52117c3a707560eb48ba91b9095a47020fec7690ae9066e1d383ab075a45bc25691ae82d30eac8db40d993ba066c06c857702d223dc351979d0ebe1c5c0fe88e506a6594c3968199194107f606c857702d223dc26a92e111d208ac472419b8336155c0b480d90aee02e412f824703fa281429f82ed134639ac117898d06e20692123c5570aee05a42d285930d760c6401680290b420e9c1d583ad0d46153426a8bf105da4b8414f824721da42bc18d9161030a115212fc55702d216942c986bb063215dc01485a113ca27a446d86a309aa4b841238961215e08ac49c419b87560eb40cd855f29de1d0c2bb816913ca13540d2802d04be047cb59925084bf0eac1d6819b0abe53bc3a1857702d2279426a81a5133e39acb59898a833714e42ae819b04be5e444ed425f8a7215740cd857702d20ea41d6825f0d8e4f4a12fc4d525c2157429c854304be25c4326864313ee5e8c50a45438d461d7c38b837f10d22264394425f89aa4b841d483ab075a097cb96859b127a259212fc14709aa14e438b97a304be150c1a783531259150e351875f0172594c39681cd1146217c402857526ea116c46744d58e2e073cbbd425f93f20692117c349060e56320cdc1690aee0bb40cd86a30e2e16942c986bb074e0eb412f8945134a0d4c7359653131e073c08681a506e24b620cdc57702d21d7c38b837f01721a7c5028a0313460c740a389f10336202c435864d12d24b841a4822e85db15dc0b4875f0e2e0dfc05c83a9075a5054176869f140a280c0a3831d13e2066c435864d12d24b841a492d68337217c42388050af215d49ba819b08b2135218ec0b9207e5e8c4b488d3140e5b5c321933485db05a42bb86a307520eb4a0a82e70ebe1c5c12f8a0d028e25141a996530e5a073c44c92e10ff64e844a4425f82d215dc90d825f06a6251a12fd21b0e2e594c0e688d882d303642bb83a9075a282c47f825f282a284c0b489ed24365e2c50c416987520eb412f9415142615dc5058169243628620b4ca0b01b223fc18e81690aee23341bf80b905da28043b484710aea215c4318869101a19344be92e11ca6249218ec5390aae150a12fc57714160c7412f8a18863b15dc3b489af01b223fc0b488cd141622dc1bf80b9073a155c17685390aba28044f684710aea216c42b8863112221a4406864d0c821914324897d25c20c1c37b896d0d4e1a6c433877d1ca617ba176c0d911fe0eac1d694ef0e9e0ea4233425fa436081e1038a12845f0c1c1c74207af22277a0b4c3ab075a1c4c38c94ef1431036606c822f25c225f40d28577039202e43b48a0b0a9e15e442b8863101a081c38983ab075a1c6450c8537036606a4941816906820c741cd91f5153e28020b4c0d90aee282c2a781c901721da42bc88590f4604fc0b488df01262542117c57701b2072405c87691416153c2bc8863101a0d1c1c783111249081e0e48769119a0dfc434820712fa4b841a38b7a840f19343218a012f46287206cc15b2f3a0d542bb875f0e2e0c6405c85a5005a25d434f80d92de60a744c6872d05da227c4d188910dea0c3475f40d98542072406c897513e21a7c1aa85770ebe081c4b492e12e9215dc3af88a52f19081e38b837f0c9a21b4444978c81b325d434f83550aee1d7c38b813f06fe0e7481f97a312d2234c50381c50166190c4bc87412c2a1ea43ed88030d4205a44e8929304be50ac03a803301b208bc103943292f302e492449758e2e15dc1aa86a30172210a4a6d72d14011a7e2bb83a9075a1a7a47ec47d039a568c04b93e091b714ec29e89e48f0f1214af2469f8d921b2cbc1459b8c8219344ba457791b6166c34f89eb08fa28242a580b9039a15dc42e8793012e4ebc4bc903f24f627f234fc8fd0d3e5ea450d89c7129a1e1a2cdc5a50b2616842cd960c929b1a7c50d847f11b523f634f8a1b01725b5c46d466b88fe19aa34fc0b907560eb434f93931382287c3b1894d0aba23f24a6c69f143e1d8c1d683ab2726270405c855711fb23f40e4835527d51a7ebd189fd141202e401483a7142e14ec34f8a1f0ec61c5478d92e1034a34949fe894d1e62228c42f961f11b53cc63b18a090e5e1ca41a0836906a657dc47e89c1029a5e1a78dca1f1412285c29d80b91e362532774c4591dd11a7e50b85a50b261aec50f869f0ac53ca60868e1c9e371d8c1af906125224d2a77ac3a7075a45ec26291c88d3f0eb4504853b2f4627f446d84771c0e216c41f8ef51e364724bd189fd11b611dc504869f0d560e9c1d68f972cd245ea78dca09017203d479b84c69deb5e8c4fe8e0710b2222423b87150ec6282429d8ef51e6e1ca277ad7a313fa28241d383a90756)))) (q (q (ReplayFast.packedGroup 6 0x3ce4455851711e50bb600d871d0e4217da12fc4b90946461a123c4b50966127c8c541fd9db6453c0af8f7083bf079c0f28723067d07762aa872e834b15a4298419b803606e405f80c3033a04ea0b4c1cd08fe4ec2014c7711be1008e36687868037008c00d807100525af42818798822f1fd43da40f98eea1dcc13b40d986c24b5a05cc7630af100b61b68e2a805300b497083ad017215dc01480f9033615340fe88591112045c3b485a50b261aec1d3873306be07748c191c9095e04dc7ce402d83be00b405c8577005203e40cd854d03fa215c3b48169034a0df412380d9130a2554326886881b315dc0ef825f034a0c4406c9307121e0a24976425f834a02e407c819b0a9a2d320d2c1df005a02e42bb802901f2066c2a681fd10b622440d282472c2106960d281df005a02e42bb802901f2066c2a681fd10b6224408b87690b4a164c35d80d9048e1bcc983825f044241ca12fc90f12120dac4e7424787520eb4a0a80d90aee1b1c3648981137608be144938a83bf02e42bb802901f2066c2a681fd10b6224406c81df13361b2cb088309121d077e05c8577005203e40cd854d03fa216c448885f0ed205a41d583ad2726077c1c086cb2c220c1c18492e1045e21ac38a891e845f193448241df875a0eac9c989a9022e15dc3b4819b01f202e4014854d048e07f2016c0b90aee00a407c819b0a9a07f4431880d10ae4a0c42d8891022e05a406c85a5005a0eac1d682a113224b840d281df053608bc4ac899b272626a4a1888ef27d237da117c6cb060658420efc0b90aee00a407c819b0a9a07f4431880d1322069415085a5005a0eac1d681df27260a7476041df817215dc01480f9033615340fe8863101a26440d292e110b2222442d8891022e1da40ef873b0e2a5844187891e83bf0754396834107361d14639419b822e15dc05c802901f20eb41d580d913864e4c50c853b03fa216c448896d0b4a164c35d83a9033626bca0a95f11425066e1848924822f15dc3b4816901f200a406c80b9074e0ea41d583ad0d461aa4353869b2de6270c4669393143214ec0fe885b10be21140cd8405022e26bc1c081df095a14448b2845d10d5077e1d683ab01b2270c9c9816901f200a42d285930d76471477a8f290ac5045e1d683ab13864e4c50c80b9073a0ea4a0a8289142612148cd84d321ba0f1c08b81de840f134c0cf933a82d303e401485a50b261aec06c857701720e9c1d583ad02d2460c8e484a7040e1d7c11789b7272607f44fb824790b2222499f422f805202e41d483ab075a5e8c23484672e5a06cc31f874f0a6e5734b52420787520eac1d689c314024e4cb968a19090a284a0b4c0f9005203642bb83a907560eb435189c314024e4cbd184671432237c50e863f0a765eaa07cc0d90aee0eac1d6869f1372282c9c9875f140a1c5407c8169063a27c20b4c3ab00520e9c103916f040e00a405c857714160eb41d580d913724e4c502853f03fa215c38a875f0d3e03e443486490c8a22d44ee839d045e00a42d285930d7605a2103c0b90aee00a450583ad075603644dc9393140a14fc0fe875f10ae1c5434f80f910d2192432285a50b261aec1d4845d040e468c2bb89dd116a0e74117c6a10d32219440883b0840f0e9c1d4916481f30df41c188b0805303642bb83ab075a00a434f89b914164e4c3af8a050e2a081c07c89f0840f40fc18e838312d103e623b88d28053091c12f84af040e00a407c822f0b4a164c35d80d901720e9c1d483ab075a158c9c982ed136e116454681371f1d097e103802901f208bc2d285930d7603641d483ab075a469c22c84d4840f03e42bb86a3075a0eac06c89c32726158c014c0f9048e27742bb8029074e0eac1d6825f040e1a8c25684c513da3e845ef8454840f03e42d285930d76097c1d6820723b5097e06c83ab075a5e7cbce8996840f091c2d285930d76129c1d383ad17e202e409b891881f303e412f82070aae08bc2d285930d760ea41d6854d235a476c22c89d70dea12144fb425f91be5af423b8a10840f03e406c85770d46150c4e140f9848e15dc07c86a32de612b4262810d1c3a1ca207cc25f0abe091c11785a50b261aec4ee82070a8a03d41d483ad234e056c1d38e0908a63c2c03b80f92a8240ba07cc03b08b2533471182bd102220642c192270f3e0f3400680f88a8b16942c986bb075a081c05c91d7026e3e92103c25f045e16942c986bb0aee166c1d484591cae081c23b88d8840f116c2888485040e1d7c99f889910d21b2c23b88c484bf277406c83ab075a097a123c9dd01b20eac1d682470a8a097c123822f0b4a164c35d8577074e0ea41d685a10d465bcc50c86f722ce1164394ca012f46237c23f8a1c8def1a8c1d483ab075a12c42428a132e5a04347748a008b4316942c986bb074e0eb48c583ab075245b42cdc5a1090a166cbd186f48b37166c37ac9f32f2227622cdc3a907560eb4b96859b11a916861d483ab075a27dcbd1972d11b2166e23f96a48a8b091c11785a50b261aec1d383a907560eb42ab85450a8646548b6918b0a12275c4fb4543829a5bcc1b79784848f08bc2d285930d7615dc1d383a907560eb412385430a8a166c35188ff26fe151c8c3916b090a11644a68a128b370e9c1d691952316142447d855926fd15162d285930d7603642bb83a7138626f435185452329) (ReplayFast.packedGroup 6 0x5b3a00dc01b2d81067600d819c8f5f006cb8a47ab80365ca22eac01b0ba9054e00d81528deb006c9e8465d80365b92327c01b2d8917de00d85f68c97006cb2a463d80364b1a312c01b283916a600d93a28b47006c32e459580364fb21c1c01b0c9d077600d9200823b006c08e41d7803618f2017c01b005d024600d85a88057111ca9c4021804200ac0eb894a8057008445d802b0d3e059c12c827306e2238c0e2894f01220c24adb893e83af008445d802b0d3e059c12c827306e2238c0e2836b126204fc4a7871701660e5c1cc809103ae0d041c18545128604643c087ab11321f6444a873903b9151636997790a020b64385402b81220084495830103ae169c0f3859503c600ac82282b30d8641621cfc6ab0a9a1cb2102cf67043e3c7a048c0210121075e0108167040202462ab892e804300840b382590d3e078401381e5003209cc1b585450aae0294048820111862664476822b01263a5410e8eb48123009c00c802102ce09641398545014a1a7c1b581e103c607942d188531f5e3a4c115864a8057059c0f081e304020c047d940218d3e0d040b3825903ce078401381d703c60794976827304ea19d431280210f4a0db401588c312fe22cc4d6899903d608ac0488fd08057059c0f181e5040200ac0f586f52086088c81e402b82ce08040f081e303ca3ecc7d783010de9008600c802103c6078403881e725da059c0f28853005608141008fb31f5e3a4c18088c10dea024c6fb88ea840b214c0b381e703c2078c0f288c312fe26b43b18205073e3efc1158571133237dc0ef88ed2d72269a102c8b310a61a7c1a0816703ce07840eb81e51ff23a640488093133237dc476402b90a6078c0f392ed0b4e00ac28184ff07f20fcc9608205112225fc18789aa873f07840f181e510d9081642981670b4e079c0f081d703c607947e98fc91f663a647fc8feb045a0814951839f0b5e3b14af6867f0f5d22460b381e703c2078c0f282011f663f0c7d78fb11f6e3ee47de8301045a08ac2d785cf29c921b67d782211fa121ae30186d309fa5492429c1e303ca214c1118867843a3ac4125904290a7078c0f28851049640f410f909290a33ab410f8ed6908f19c433b8803836a2622395c1c90e551ffe0e489d286ff1d941bf425f896a097a3fac3412ee9049e3ba8126872b51e492f41cf839e0e523edc5b129691f4ea51869e8527054414947a98bbe40aa3d3c68f1c650c9e07683268f3300d480347878b664a3a3a0c5b718f115ce2d8970e8247048c2b9473b88862142399c4532b2d107632b841c8e63006c12c816726151cae3b193ea8e531d8ca0f46f7897a5a221a1c3432c9d168e2d197608deb059c4c1822b125505a63b681688d3f059c12c869f04e51bce0b3825904e51a9e01b87b68d4306ac1cd469f82ce096434dc2750d331ddcba6464d84562432325c8f10126231a324cfbf20f515de976890a8aaf079c0f192ec86470484b81416782ce155c2bb832308ee22e22bbc557117215dc2ab8167122209c42cd45778aee155c480834526b2248c2a689168aef155c0b3857702ce155c19193f91016217c48681df123a381c4914323864624522bbc3410aee2432322c341287d155e2cd85570cea18922abc1670b3609c432288cb1176073c3b888dd06be0e4c40388890aae15344684557aba2488c2ab464582ce166c13883230c89191e3b292bc8c8b078c0e68477127627243b8864513f64f044d089ff10c20d7c403888913de1534a1c9223136a077c4fa4645839a394c405885f13de13e4aea89fe8c4b18940f081e3224607840f196ae8c4b07840f185e7224608841118fba8b4b02d4a1645a19fba3fc41538f248b3716542d186348b27414c10f91308aef079c0f28337067206cc3a788528aaf235c0ef88c686ff0d24b5f4323818a197c429416782ce09ca140d0971db5080e1258f4082cf079c0f1816725da255a0b3c37f02ce0a044ad832312a615144bd88e7124e1c5c09f88bf0aae1e9c45182030e61155e049942486470a04191895a8a8b079c0f0810d06e20b721bfc3410502256c0f381e106fe254c16f897b06aa239cb71974082cf079c0f0869702ce0d0485982df12a50dfe140895b0696249a0b3c16712a625ec35289770502256c0f381e3117a255c191c27f124e240c0f381e1060207ac7e9416782ce239c34b81e703c20dc416f416792f60c8c140895b027e1a5c0f381e112ce1564355895305c603d40b387a10f461e9c42788a31d0225cc45f837f12d65c6c0a1c50102850dfe0e2855903c64f044ab813f06fe0464979896f0f5a02c405a89632656257c3b18f06864725dc35189668503079c0f2828106d6246a140c97b12a6079c0f28df711ce169c01585950032259c361811301ee1aac0f38f5503c63cf4976895705d23da20efc15903bd080e2ac89668333196413741458ed650b20a1c6d3263604840ea813b00825aea048c1eb01661c5c11582530faa1f443e9879525061fec450825d04b60c8c18f87390c8e192c101819902860514140872b019a16b4048932c8a871d343a2836b2f4e0cea28bc36d2a510a4e149833e8a23197c312425584aa1f4c3ff44d58df61c043ae445d8efe0ed2202c4f917650eb6bb79214875717442d8821f0be10ea623f8a5e874f11fc23d8a4a873b1b442f2437d80760374a6b83b6863b)) (q (ReplayFast.packedGroup 6 0x3243ab81bd03fe0bec17e88fb91f6373c15d95931b7923ee16b80c9057e0adcac98e3691ef010408942fd85ae03248fb959305fa36e41518dbc91e70ad4a5348f19c2a06f43ab82f91bfa4cf4aa88dca91df19d476648eda4c6365a475cdc72972365a410c4cb0e222084a2b48e9aa9e393a46fc44f29f5237633a930c91b7165c9c3410180765594080471189961c4246cce3b2ada37ba46ac4f71a2919fe33e867f11aa371a46bc56d0ad63804aa78e5c91ab55546dc43b98b5e00ec1dc48cda50a494a43dc9290b6e4e74ae4483783f636ea400c311295519ae59384f71659199e7008e0308b237fa285c09b1b190b5e16b850b0a7615ac286c54f0a9a2cd2285d56b05ae15ac2aa952a87ef190423a876d26ae02bc33543cf9916150457242d78a7206dc0d783cf031e0b5c466844b11be396a1c7ca7108ee337a16bc38f05ae199c4668539036e06bc1e7818f014615b42b5856f0a1612541fb859118fe297c9058dcc8a170e3c16b84010ad615bc28588d71a7a373454b450b8cce14e40db81af079e55721fbc56d0ad612549b588d485af20dc29c81b7035e0f3c0c788dd09560fdcaab82d71b8d0fde41b83f71b6d0e3e1c7854d071e14ec33388e90ad632640f5856b17890e3e46c887b11b220dc3338539036e06bc1e7818f011e23a446e83410ade142c286838f11b60db46488d43153a333c158832110021e5493d48db98c207ac5c3438f86821dc41c78c7f270a297a1c7c341057a0e3c40587951a8649ec54e48d98cce23a42b5853f191607ac5da487b8ad6357241bc3cf106d199e33388dd037a06bcbab8539036e06bc1e7818f11ba199c166955705ae0a840ad88830f3a2784001887b11b216c410f958291b306f43ab82f90ad636e46e38dbb09560ba465b853f1961234e01c967a91071c0c1fe92ee8ccf0f3c333883791be36a2333c667110620dc01d83f911a520de41b866707ee14e40db81af079e063c0ad88cd11b2114446948d9854216cc99048d391be38fa441c8370cce0fdc1508539036e06bc1e7818f02b6233421487490ada1d5c2b585050dc603f4384923f2432512440a82e31106494caa7867d1c8120de46f8e6e87ef14e40db81af079e063c46683f70986130446943f793c236cc25484bf1b56368c1fb883691a711447244883919a10a491f92a5102a222c92986b10b6a11446df487b8ada15ac06b849719f9199e0d783cf037a04ea1e7c10d11ba061407a8667013621ec2e19453079e363a43dc53911a5199e333854d0a762a54279856f0ad6352c33a88db1ad219049a681cd1545199e46e83410cce14fc46c887b11061fec40693f9068206f43ab8c912ec233ac2cf836d1a5a333c17c9247196d236633386750a7e179c2b78d431ac21db423a93388ccf15ac2b78d3d0ada35442f388dd11d206f43ab8d5d0ec65d8433a859f11b23564320866710f6220c406839319ca0db46658d2d28820be43668cb091d323a429d854d0ad630d2474c56b11d123762b588dd11cb2394474cc2b0a7e3092472c54d0a7630d246ec1b70a7206bc0c988df152a38b4047856b0ade23942a6853b09e6352c46e81cd016a23a447588e70af923ae3b487711ad65b8c67648e98e9206bc2b58c9906ae0e6c67648e58a7206bc46f8e2d0e92239429f88e919220d5c1cd8cea91d306dcbc248e790ba1e4c10d48e58e9215ac6ae836506be322cb598ce491c315bc93e48df8ade237c29d853f1a8611dc54e48df8ad615bc46e84771ac92376a8c8a9691b715ac2b788d90a9a35a423a8d4a91b315ac2b78e551a79235e6e185091b8d23562b6856b262e5554b498dd491a706bc0db818f2a0203d404d48d1807e532403848cd919a15ac467d5670a9a14ec69b48cdaa76233421684311c7e54ec4668435085a364c6c548cd919a38ec21b8e5a919b396c21d8d931b11232e00994c8919319f433f8e412aaa37f2461c4f925cd1cb635585590e5922e63aa87470cb6195c35b870a90db1b34af246a18a8658a417c87430d411f4e33b971e8de718bc31880908d6f1ae435b80908b4f0e143bb868a8aef4f349e091f68aaf0a7c14d82cd2a510496436812509d10066010801883c3097439e93a083bf024c9f2401983c2241c0b382590d3e15dc0f089070aae242c491890111721a7c0b381e7004e078c0f2801902b6024c05281df06d624341158eb31d560ba475a457791c20dc413941df82b61a7c4888377139a077c48e41e18b36078401085a70aee0c0c490867503de140c489464d88fa15449ac41e183c200842cd85a70542059c32687770fa51936379802d1202193446147d38e861f4a0f0c0270032029401085a703ce078445c890111c2024c463ce991db20acc75e48c585923d222bbc1e703c615da461c1e703c207948418fc905664252460cfa723d23e1a2d3c2a10b4e537245fc7a32dd122f62dd86c2917731b42798c6a916f16e431a48b580d24b6a459c6010bf602422a4c5492d7122c60ac8723285e126419d48ab8a065b6a452c595031d100e37a818e81a302d40e58097274a100c068873927861e3a450d005056a3f5244fc0c3005d22660e69652912b1ec423596fa912311fc0e6900e90db139c9a386d70535111622285c329bd03fe000800d01fd214e3aa87470e1117d6279965e8be756b44ce457f8bea15fc2f945db8bb6) (q (ReplayFast.packedGroup 6 0x40641b801080af00442d9805681ff0bf46f9405585ae03246b3805480af0ab4b4240558e0e550407f879d0b92375c6b8850b002200ec3ce86e51642205443c88112456489c2d7844f055a121c001858b08b2373c1e6867f0016003402b805528fa1acc2058407020103fe285801100761e743728b2110321e7c4089227089e1724156821f090e162c22c80ff07991c1eaa08dc30f3a4d7c2e446e580221e742e4850b087210ac4118d8926520abc11187068cf70b5c064856b0ade00ac73245c9802200ec16b80c90ad619ec2e4879d164210a42af45c98cf61724008803b0dca0ecc4079253095e1cbc90c88831b9d1cbe73e95571ce10abe285801108560b5c15780c88dcb10a4285856f28d119ee33d86e50cf6172400882ad0f3a16bcaa08dcf2aae5a146e346e5a43220643cf85c9002200ec07a82ad1b9e555c6e384af11d519ee37292190022172440c879f0cf6371caaa890a8dcb1724409877d00221e7422792b70dda55046dd45c985ae0324156801112521eec40b85b70a1657b46568e352ab1142e2858e69002217241fe879d0b5e04dc48445c98a1615b42e485051cd119ee008803b055a0b5c064856b2aea493a2e4c011075e1d243ab85c90e1604dc33d84831b5212bc3e6467b8eae1d242e4870b026e1b8c2b6856b0dca125433d8da900220ab4b348e6e8dcb004415682d7019215ac73b8dab0b6600ec26295752641172628580110e921d5c2e4879d0e1e16bc09b890713c11726aab82ad0ada15ac3818e710b9231b4637848518d5142e28586e50996399c0089557262e55547378e03106e36a2285ce4d0a161d443ce84871b0616343978d8b0f9249846e2450b8ea21e7424380110b5e023c01b850b076e204c3be94e31c351f2600882ad043e32b23a8c56f2a2e3932383ce1911c23602372c6e509e20ab42b6856f0b923202372c6e50e0e13c42e4450b80220ebc47984a10f92555c285472f80220ebc47984a12aae399a383c2ad0ada135c27c8c888dcb00441e284f1075e0ab42b685c918da298438389d51925172616b80c9037a06bc2b58563021a04ea008c2d701925a6c0084567952234a423b8a88874b51ac945401185ae03242b384531b0a1b943ce8e3f2a8236fc64e83a50b92390caa38e39104638ec22c80111c9215bc13a825910fe37bc1308dd9043e2eb423f8a3a8dcb0e942e48e432a8e38e471f88231c7611642b783fd0b723854aa08dbf1722182410e85d91bb1159e16b953701910e9616b80c92a6e172472195471c7238fc33a879d2a8236fc2b38d850ea2208c71d842f074a11646b982ad0ad615bc372928b183630843d987bb0ec6489c3c5888f013e015c02a96248dcb18bc2b385c91c86551c71c8e3f2a8236fc6c288231c761164372824b049e37bc714886505ae15ac2b792d719c2338c3b187150e5e228c42f943b0af12196138836b0481159e372801105ae032422985672a82565c172482385ae359c06446e58b92390caa38e39055a0b5c064856f10460ff463486e51c7d208e4118e3f0b92390caa38e3905ae1b9406448238f3a0044724958b055a15bc3ce844f0ada15ac63f8c831c824c5c24a8da30b22162c0fb88d31b7d1f962cc85910c111c1e16b87e48b93004447984f11c92232415682d70e9215b43ab856f0b921e7438385ad0dd61ac46a088870efa47e446f87e5816a22422e4ce3f0ade545c2e447798ba621922e4c01105ae032471c88f30b921b9622c8d671c75172627887490ada1d5c2b78d3b09ee1c2ca8d4011920a00446c282d71c6a0322008d557120a390415681bd0eae15bc0088e430b92368c04d95170b7638e437293cd11e20be43f2933d10461c446ec46e5920a390caab8e410ade545c71c84cb055a15b437288bb0eae5b6c4398e3e8dcb0b5c064856b0dc917266e88011920a0e94441809b006600421d2c07700ea2362008d557120a390406e95471c72220c00180591c2a1e7411081db03fe0e943bc80110f661f0c2b9899d1b7e0ba42e48dfc921b088ca4c456785ae03242b58566921720dc6dc49099b52241e15696851cce555caaa8e6f106e380a482c2d72af20322481c4f7191123fe6e393171b2d23ce3e488f31c9236cc25093171ced23ce3e484b90946561c6d148378b6623ca3e6c2ad1b5239bc733931f1c7d172616885c88b7f49840d782d7019206dc2b587cc85fb55546f442af9ace370a156c2fd05420ab471382af1c260b141638dbb1b3e16fc3c442af85fa0ab471382af12060bf4150883711fe07dc6dd48ff85fa0ab471382d701920b246cf809b0312241c6c048fb804a091241bc5c505fa0ab471382af85ae03242b58dbb0592552c6cf42ad85fa0ab46fc82a11a450ab617e88fb055e0ab41558e27106e367a47dc8ff05fa0ad471382b111f636ea47fc2fd120a23fc6cf490785ae382c064490585fa384a481c2a124750bf617e82a124b923ee15092cc8b9317243ab81bd05f61a24a27829a85fb0bf448182d711f6032247fc2d72b26032217ec8ff0006220c3ab81bd05fa0be434482a1120d0bf60de81af05fa04ea47fc2a111fe240c48282bd054a27846ce85bb1aad241647f890512060a846cb82a71b721a24483c7490eae1afc45e870e920b240c15086bf0e06278415e82a71a4636e2481c9031b9e0b046cb4903857a0afc6d948ff85ae) (ReplayFast.packedGroup 6 0x14d24b8ca8108fa2a3a2e4c1d10b9125be3118090872b0e54951496d81fe0cfc16b86e092d70cac4b4c0872af9259e19580c889cb01a427249658106031a4abc95712ca458c377915a92cb1bb4378915c92c707440c649618cba1c224afc099012e28924adc12f026a03224acd5db1d9d255e87e90fb0dd643da0d3c6ed0b5a069a3ffc13f0ffd255604494fc814b01f405242f3a8f20b5c17985bf0121254e10c86f503ba03224a8c1b3035a06424a7c74d0e861c220bbc18102ee03224a6c94d06be0d74597494d99d60da457e43a9875232324a5c90f1e492526557835d06be2af240fc81f0901251e15e945c928b07443fc4943a1fa0b247ab493f8b9e24ea482c90522a524f601f87a5015304742b7404b80961144054493b8b5e2e3249cc5af2a4257b2498c13102720322497c2c12009117622e93b8925b103405440098b5e10ac22c8009076924aea9281ef1253170432e49278dea0322492c0e5005d134627988a9192a1342491c05b2bb1247e0d981b901e5247608e926892331bd40c849178112032248ac1530a65244e00f849c92231eac297490f857a0b04813490b8b6a00e4aa4409d806a0272484c7590e961c2a483c089010a0bf2482c2c91ee123fe16b829a8c5314b4314842691e714ac40148f18a5a1c92476ca3708ee2e42475ca6708ee3292474ccd314d523863d5853491bf0e1c17680fe91b349349b3954e91af054c20b808c91a71dd438548c991920af41528f5091933d7c15890b69177105c29848b59d5e087476748a58aaa14fc584415182aa054401748a38e161b3c14d44e589ca2db2450c0890849221e1c4811f0191220ea94964290e7041c08787308bab517c4508f2088df1754b04441988321c7cb95846e8d430a241b586a090cb08e4a9448378e6209ba412c2610c59019e03380630191208e019815f249d203e2d692088fa74bb43e6c12b09311f261d9816f01911e7621889b08f131e243ce8fa5097e3e0a3cec4a709523e2a3c4d6631f551d7606292dc8eaf021c06447518daa1c223a4c71706aa210a397c1d3029a0db40c647078b725ad2374c5c129ba4c4c34186850cfe18d2372c6d309fa1c3a2d3cbab0a7e2ec2183cb7116ba135c1838b5e8007000c2d346b3800622d22edc0030bb51a2e00188a48cff000c3e944d58006135233dc0032de9199e00197048c9f000cb0145c980065db22dfc0032ec9165600197728b17000ca70456f80065dfa00dc003003515b60018e608ad7000c8d2448b8006122a2b2c0032cc9142e00196f0890f000c967444f8006193a206c0032c69102e001868a880f000cb7543cd80064d121e5c0032dfd0ece001945885fb000c92a42d780064efa157c00328090ab6001940c8387000c2ca41c180064cba0dec003258906de00191e6835f000c91e410180062092070c00301c103fe001875c8193000c0e1409b977e2ee202bc1d1263204ea02ac0030d1655ba015c46b1a99004601a80331e3d002e2eb94848007015c09b80550ade002c001809b2a2e00442858439006e0b5c064856b005655040808dc11b9223fc6e183b3099601dc22c8811244e48ac1e585830819015e02a800b0dd101560058003013600442858439006e0ab42db8055076a20643de8e2504961c346cd40558022142c0018439055a015473a824b049e002c001809b05ae0324ac9870d1bd9015616b80c9262e00442db850b000610e401b82ad026e0ed440c87bd1c4a093cac98e31094238ba001c00b002201540018d772a9a015a001c00b0a1600442b788e10006545c07f8da71b4a10ac22c81af299a2044913922b2772525c6cc82db1b3506be00588ec8007002c16b80c90ad627840c385610852002c4f0931700221e743c483af055a07040de81af036e04dc08094b7043e088c0018a0f1c3d0406005801111fe12846e4405580aa040447080ff002216dc005850b0ade27846d3951708563694ae484591022489c91593b9292e36649d38d9a8203002c07f93291b2d03fe16b85650191015600582ad037a1d5c2b78d77262e363402a8d7929a248eca8b8d8103f60b3c6c38d9505f235fc99e8d7b05d254542658057826e363a02ac00b0a16004416b80c90ad615bc2db802b193a3624a8b842b1b0e572422c8811244e48ac9dc94971af64e9c6be400b9046002c06e8011095e00ec28582ad05ae032402a8439085636249948e0b055e056c6d6942080ab0ab4008803b0016037425794cf0765002e02b82d70192002c6b380fe8017015c080805500220f3473b95551c22002c40894cd2432373a005c0db0a16015c2b780552a2e396422c82ad244e1f7491593b90016379c17e8282879b015c080856f00aa545c28595571c9e11642058811244e48ac00583cd080e3812005c5870b0a002a205c0550b76555c02b8101002203d4a668dc7008639ec2df440781b615bc02a95171c9e142c15692270fba4ee41418de105fb0b9c99e41018a160044215882301ff19ecaab8e5c80af142c008805701fe10ac411810111ad03fe00885b3007613141db88112456489c2b780552a2e142c16b80c90ad60f340808dff0056235c17e93b901fe4e9c6e943cda456489c2b780552a2e142c16b80c90ada15ac13e954f1c9e00ac46b82fd277203fc9d38de085fb142c2b6856b11ae525c333845911d1002e206800b0799)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf657a8b2f06922bf26bec5910c692c965558b530e562cfa516cb2508ee28b26bdd5bf2eba11fcadf4d798c7a11b26bbcba308fe28e26b9c5270a3a11526b8cb190bd22c6a6b5d29d037935a66988b9d0bd234ba6b3ca4f08ee305a5eacac117c20d545ea4cd38356063246fc77311bd034623980d08e5b1564b00444f86ce1cb21bec4af06f90e7e3b1839e833706b40cd436383a2113a1acc36306b1314e3a28cd293a718846294979897a25e20ddc1bb13a5155e3448556996f1a4465b46578392495a20cc657083122ee0ab88ba91871da44614d65807a5082379c0190de502b622480ac975711e49ab47a98d222eaa034c0690f51094618c8250939707144e54d51896244521a7c34f1c411896b0c862494db11ac3d8498d931a29b23bdd1050ef6445a6a6c3830bc9352e85491a920f2472c50291bc9a7b447c769842f222d0b0e16182c51ed134eeac0801b1545279625989e49a6f3484674c477150525de67489772d0d33a68c6919109863e12400c801193e0c2467449e589722792694c0170799243e48794369a2b44047af84c52249077617c961903b927de4fb81e305e92af64ec91b31dfe10cc8bf49d9957a27624d1c4ab1346462a67ec597003a49fa5f8ca1b17e210ec7654ced97725a345c34ce581da03220aac02502aa5312671c7730e112dd65b18ba716ea2dfc7358ba499c3041c09d4cdf82424c6c3ac8a8c97e3286c88349a18aa2337a2c5cbf113424bf43c44421a8121082156c2ad0b151086210854d0a9e2c7266fc763266257fa636c7630ab615ea4eccc6d255e276266dd5170645265e4cb80fe98f32f8463c8bd699432fa4a43435986b23282395c3550e55334e0f1874d071606da5fcc30f193a2fe265bc329053132c6033927e994b16e431d49cd829e2732651c51d0abd3286563836717f53276185831109ad0d1e1a394d898f30d8456041118212044401749cd836a200c0a689cc98a7170c221863a86b30d6c1ac8ad8986330c47f48fb50442400a618cc530446087482e4c23984631e42798c309847308c6144c95821e041c0174c938f625dc21d2c035074932261fc969894131bd45044c83a85e12644e74c81842a06f6a3c81bc98f313e4611c4f7184531ce2ed89bc98db45fc9578eea98a7413410f90fa986b0f5c1ec8972984b054c2984c1b9d4a09347e74bc5849e092475d450d8a7614325dfd42315692ece1c582fa95d306c404681dc95bf0d8c56f835f15d12ec624c831c97570ccc076829e971b426c76f824b20012dc60ab81550e492db676e8b6d1d7209247514b6d849a093c7e64b5f87e60e725aec5c115212cde0a988a0943b36bc50e8e9c966b10ac77c4b338aaa2c12590c76326652c262d795950bd52c0681b824b21592be614d946c95df27e426a4ae5a142092c7804abd887610b421b8ee2955f3b94125909c865f0cbc1bb814f25352a8e1bd822f06ed2a7e2a7854d15792a5e84f824b20452a5600e83ea9523101c35d4a8f8d462e4a546c50b2df20242544c5af1c8e0ec2538c6db0bc9299e048898f8db6263a532d0a92cba3c32530d04f1fd6087c8844a3b8442088c7db4a1f843a420250ecdaf1d3d286eb55912108723b52428c8511d31286604686f502aa0dda50bd0891d96092c7f54a158caa5a5a509c65d11bd28461c380c8860f2dc418348a5914a58e45874a0f80d204841f54a0b807a17445054a0d8e1251543874a0b843e24ea504c15106ed20c60448153084d120622c84811062525a40fd3b908b2207a503c42b140b186c03c8459243e4ee2292c5250ac5280e08e802f01c204ea4fecb8f19a20c149e08ca2868b27f41a28aef06a62c02500d65f170927fe784902d0496429a295c1b109de14ac24d4307860e135c1888c52866b0cd44014345868a0d7c57c49fd86ba0da41a88cbc86c70d5c1b18365160127ee34882de93f3187c31d494b913a3372487c94b121e0afc7ce49f787160be24fac38b271527ce0dc81ad07fa04ea4f8c04f2d9527be30f8724810f021cad447ff81261ffa466c4c5119927b627080fe93d7021c12247218e421c7445949e993360cfa4f2c9771f552786144837693bf2cdc2aa853f16652776b85926693330e1c07f8101820226624b3c759037613b22b6c9670ad9276e88086ed230527662158ef693af17044eac5bf0c690cb6315832c93a703a447f49cf8e4656ea4e6c5bf0e491b963ba86e49393101c951432d865a09024e3c40b2581270e20a923089cb139423180c893833c3c3768f108ea31dd43a849bf8eea4c424dec6b307d126ee01280c68137101404d49b980ce084a4dbd5d3092926d61c580fe93671d3419482f89363018c10c49af9ff63f4c15a8f1e935b1a947fd49ab837a08624d4c0ff037a0e2c10c49a784b2059c1078d130de526968ff9755261d04960cb8124934713043c449a18f1213145f8499f81e600ba4cdc61f13331c740484997a4661b6c04846cb8d960c0c97449918ebe15220d3d191220a433c8c781a720c5263e1eb85e4931b11dc66d498b8a9a41024c4c475151526162058983855a4b024c0ced30dd63b5a4bfc97f0982130c885497fa20e131489b497d897e3d924bdc54d167125e626284c3231925de25d84bd096e46524bac5db07cd0e2e36e86d901210cae12c8167071608e4195811d019125ce3d5853582a6) (ReplayFast.packedGroup 6 0x53f271acd1f06ce2c3270cca3708fe2e526bbca930d4a2a92531ca631aed227e05f889e99e747b46794c7388da02fcb974a29934615aa23ac4751451147e3d38e1918e6147c2b2417d88fe296a0b9c17d02e60322719c68f2ecd27b6953851d13da36020ebc08d03ad38c68ff8217136938a68bb842f1dd91ff63fe8e288bab1a44a01433381920ccc5f8429985321752717c15d1e2538b63a085b50b62465a6b5cd6b24fd360620592c284bf5b1c6c04247848e097a6c0d1890952465a662d1e5232612b48ec4c8b992214fc6454247848e360425f8cc49b03091c6c09190993314ec2a68c989c4314fc68347fd8ffa12cc25a91448ffb457425f91408943048427587451c410ce6a9496430671097e3fe825f232a12848ed4e29a2b2458425c914286730ce419b868f2b8d389e2f486689c4b053c2984e218e9a1d544cb499da45e267270fc0371d4138763a687550eb2265a450c621114103b6076829a9bab4ffc8ff8dc29a5b370c8ff9234998b12a48c24883910651ba482d0011e42057c74d456188525cbc2b08434858b24141629027058e3c925fcd33d23fe0ffa186cbf9061924de2c685970b3234b44fa435186a20da466248fb926e4bec7d184ad1f1118ae1b59350866318ac19888fb0ad52d8e3d5853691bf19cc46f48fd91fa2d8a66acc0119aa33c453b8d0d1baa33e270dd763173933b64008cec9c3306cc0df8c729c2f4404256911c9c2b53e4a1792ba9c27158c2c54a33948628cc1818a309c231bbc3788f169c170d849ac41df839a077a6f0ca4516892e166f08b4295ff2e145cc8a3716862bfc5c84e07a97614da285c1210a150c365a08b51061a2cea702c38b2429380e1bb82cb139d1d5e04187569c03005cab84dffabf615b265ac30f060232d26fec0a3014204726fcc12f17bf10345ef4df7939e18b49c94df392be4ac254ac41d1529257e4af95109b930ba4761455b8ec6156c05c4bebaea2157a537ca2308ee2b32522cdc91566024c51c4a3595920d545f54a21839a02e24fdc9fb14dd25fe5108a450e5628d24bec97f1eb225f47b44df18ca65c4a5aac4d914e21bca47ec4d7146223f45aa4b7f974e2acc3958b7e95d306e45744def810a03225a3c477168d37b66568ff09333500ca9496b68bcb17944cc4c0b981611dc52549a18e2e26826f4d101296e3fc26f3c40b09292a8655091f894df0b7ca5682e4931b29bc4c64aa189f213cc55049038ac2271c0d2431789ae13e44814117862e045c0f840999bce026404b8a2a9bcf2c4c0498a829bc328dc0498ab09bb306f465842fbadf60bea6ebd47916b9375605a93c49b4f369c85b4b77809e0eca5b3cb77170e0bfc5b34dd385b21afa6e8c121268e5be410c4dcfa33e132c8e24b9f973e13cc5ce41af83ca06bc35b8d9c96e72e5c5b9830316c1327666f8d0497f332745fc8bd69b9b19d413d423d847a09ba481c90309ad0ab615680c889f712ec27d43e3a7fe35ea17dc12b07c64c8c2ef82fa9b93026404b8a209b8f10a431c4dc38cbe370a6e2cb8f08fa28da6e1c0c504dd33f69dc9116848309846e182730d42090467e823e9b87098473c4dc181fe176c3704dbf87160bda425c84b09f536f69ff82749b770dc413d41af8c4e18ac0d74db992e633ea6dbc1b304dd1ad64d1829e8d5f30d495345818d6a16043574d4f8802353a6d9ca6d261d36be125908c815f5b7c05792869b5b1d842a44dab84e21ec24c0c9811db108ee11d82729b5332e4a6e4da7a24a0acc7f84d9d8dfe36726d2c17100cd139e92591ff09ce13a42f095bc9b471b4ca924d9d880e22f210ac6ff0df2275a094c61304261ec410a81292df1366e0498e169afb1dd43b9827a9287250c7f44bf193460a7250dcbf114364402460c63d08cd129623f8a42831747a425284b7031512968f484a5118127964f2897699d74aec23545298936147c294845499a30534abe4cb98b3e35f257ecb4d19a12a9e5538afd197233aa68ccd9d07d12af629d8d188be7132c2f942c5858a5932482c9051ff92a9ea3f8afc94df11f42388a6e93b359dcb39443593b22af46cd843495272a9c23a847f1525367e2cb92c903312fd69138db08f9f471484f91b30f9e43823fac4a31dcd17563fa85d4966b10e459a494d929a30ac5fa8361159d367694e85da9b3710f4b4a4d4f82821452669c1b119a533960a9853682ff05fc0ba80c88c2f185c3d84aa7954e11dc6a749a381d23392271c4e309ba0ffa328c6510bc91d2e3ac874b0e1d1e265b9976b172d162e2c587890986268a6cccb43180e17a460248f38b624edc8f742ad91e60ab2508d63b0d1203b607680e914220a626cbc4d716c217a46384d95ac164ffa3bfc77f2999198633084069b1f2cac23f8a2a9a4f28c423f8b6a98c32edc23f8a3c950f2d3463044359dca10d48b74a8195022a1c23b8d2694c711f423d8a4094bb298c23f847514b910ce7788433233136268c08d89236936361e589aa98cb0da41ae8c64951b0e2436a85be8cdf19bc5464d879b0e18b26c1c03d1b0526d61c489b49b17453c77f815d1f3136262198f008dbb1b749c34b7d97322df43a48ab08c13165c2c786089b0f4ffc91b49e185ca27841714d858a9e15345874d83806a00e474543a7874e304a34ac7550e9e1a5431e477f8efe36c26c0c4a723ad35fe541847f1a5d)) (q (ReplayFast.packedGroup 6 0x377c0cc94fe9dd30e341394519909e1462067d203019d3b9e233846d03722282771d2c1258603ac09d4edd8596483276dc03523dd15be0f2811d048b091412187310add220e53e809316191f363e68882856b0ad4a934ed9980a11fc5244ed7802e007c03840c780b6031a608c1b301e51fd660887f51ddd39660d896d49caf395c72c4ecbacbe2b1a760d61317ed3afead388e097f751ec5fd491392260faa106c5d1041922f62d4813a8cc34c7445e86ff0cc13af624f84b52391338608d8ce097632ec417146dd85ea1b749c547f59e0a1fd264fc6c303dd1f3e2ed83e88547438489082a30f9d200eafe86a316dd14b6044852d1005315662a830b0602327a558cab1161a17a458544af9e7641d4257906499d733ac6ea4be1abee55845f04ebb8a9e153456c4eb9abba0b9241dc83b24893ade87a90fd095a43c26c4cdd504e531e62e3972497c72754766433d8d3e0cf24eac5b90dfa1c144ea433786f60cda587c089084514b6296842495e304ac9e0850495bf0c2c1808be2858b0a040fe82c51581232670e84ee86b30d644644a359b122cea464cadf18f10d464648351161e0d4c57848c9946a30222d0c8c90b413ad616094a49d6708748324ead8442088c3768fc49d574ddc1378dc32c6d3a963a6874313ad236e97688db13ed3a6674c96a89d471bc4b134e9fa46a53e46e1471fa85e4aec122871f0a5d3a6681b821d20fd03ce0dc80f3113d3a56131832a9d171d8c2be4e81ab36295a092d34702490606055818112590ec62d783b098cb4d9c9534adf98ca2b7a724c3d111810a661ba829898ff3a8478182c91d1923fe72488fe96cb28c423b8b6494bf31fc23b8a5e96bb51e433b8b5c9cfb51e44cb4aaf955e40224c8c991147923f647e8b3a93232ad45dc8bbb13222ed273dc369164139e608685689b132cfc5a98b3d1cd62d4259acb351b1139be5528e3395261a8c4c44e299bde381269cd387126e510a2a9d3490aa634e20ebc1d72da92ba636a8ae893271bc44c94b39984a1c92545c47108fa2a2a2a9d3490aa62ce26f7c2f313e9331632e8ce2932b57b421c899484bf097c6624da1835a06e4439813a9aeb490c1724d5d844240926a0c727110132666ba8a1d1932088c59acb351c5132666ba8a1d0446362248fc26f123e20da516ca2d1311322e33a892a88130374255840897d316c49da85f09433350454d84791abd1f2664c8c8a8ec314f42a88d5c8bfb17f43e447598ec21d62163c221058d279627889e4933348dc4cc418b89e2062a1a5c34b17d1284e06193e2938702849b7496f86da4eea313c61f1c6508f605e823c84db189c1364629811218a2492c1e7124925b60f2896e84a30d041284969803a28624a9c38712d924f60f189529233006449e47c98ee6284a295c74d0a550bce0f382f2808f011c3e4475988f24f5a272c75909c9203e407827b03aa18e4a3c8453123204c420687a492330064051813700da2462407c3f9101d1436286952c901f550413d827509fe18e400c8da1101e115431089692576022c458842707e64ffa4b4c13707e60b9415d93ff14ba0a044e1480f803218e413d82751b4207541cd874319720e1427f8539088e158c235880f04c6260c9c989690a6d203e278813705ca0aec52e84d70502203a6d0c1d5026e0634a07814b1ced35b603b840e9313368423f898893872b046f781fc87ab0f544e14aa99ada11fc5544a05a23244448488a0520a90f561ea8e4c9c2f382447d822120cd2fceaf18bf2983711541f68466971b45fca5b90229287250c60d8b8c83af06c40dc81d687170e2c5744a2d88ea15645494475945a11fc23a8a2c9b17270c1f54cbd8dea064a1a5c35706960d9465e48b78c4222da0fec1fd1b1537be5ee847f148d2f167ab90f902be3b222eac0e52b3e175414b4ae995d20be20e7cac715aa073c5114095812a293a23dc09516890e9e1d3847d08f6294a497c0c504ed203e59d966117b90a06407892f050109b613695fa84d709ac13b48a1914237bcb974943978a2e32497c24f04923ada407cea11f9609347fe42c78dda203a161ce1722490aee16182b99cde0ae44978f2085730aec15c8f2e8587250c1618ffb058e3c7a73bc06f1ce301b40174e1d8e8a38724cac0371329266eb24964b0dde1bc48e9433d93360cf2737c2bd056e0afc7bd49db93b64602734c42125ad1d6e89b912f0dd644d20dfc1bf0eb648c213cc46b04f1399e1e9865b08cd399691884690cb60fa2730c69301e2396a0bec17d18e1395e72b84c309523e5a72ec05f020538ee23587b11c75396e44f863d8c7a48c2679ccf3006600e47504cf39e4a00d474641fd99e607f272cce57238a12c47cc4e579f3a472425591d09cab3e9c8f084b123a9393e36b92aa9c5b472c8e784a923851d06b198d29052d13767168741202616b480842ad89ba136c1564e4d913e11b2724c387052d391e2b1845496c7054c5b149c3805e227c4e1448b891606321c4c38905ae4db49184cf382c2058c7464bbf8e7a4d0254fca9f177d26ee5e58555157525ee2a7897a91cf33cc23d91ea8aeb239c2ba43b3a45a0ecc4dd811293db102c4f64e439c423432720c98329e538fe69884f71a5538ee234846701865a02540d2c32aa61664470497192e22a0271cc1b3035a06326d2c21328f236949164e37810a) (q (ReplayFast.packedGroup 6 0x3b1a005c0591d8e00fcaa08fe721ca002c87781272096087c2d8971921b6364c8698897085652242f84059aa823f9c00590ef024e412c10f85d10b62383c02c85ef10ee1ef46b7824b049e421c8638623010e4b4c860861505fa3d5202cc663218201642e990db0c420c0c86985c3088618da181c1272096002c87785d12a823f9c10f85b121ca57b421c943d1022204c12587e10efa421c95b862d0606343a2e9c00b21de439486095411fce016415e8f55024e412c10f90b31c1e10bc2e990d30c3250f22e9c00b21de4304aa08fe700b20af47aa81272096087c8598e0f0b86174c6b786198496421c311808725a60bf22e9d0e5024e412c3d992272772523c86c4059a182049c825800b21de1744aa08fe7043e16c4872878329321eec378881721d657b464490d280172b2c093904b2a823f9c005821d2181002e00580592a823f9ca6688110fc20104093904b0ba6436410582590cea09d22e9c3f52d7501668728437085610e487690db015a3b1a005d0e5024e412caa08fe71eaa1864a2490d30b6e12ecbac90eb07fa002c86082e321b2087415e8ddd0ba6016452d87b3296e11cca604619959655047f38f550072049c82585b7076e20643de90c10c2b08746ee45f1807e55047f38e0f218242cc2b995af132e3d52119c05f1651049e11990ef267a176433a88dd04f61c1c0934135826a37e2119d5411fce16c45678261210e099c12c8e0f2182088c35e861521660af47aa8ad71d8e20941258edb0f661ed4910877d0466160c2f886f11599185602f8acf04c2421caa08fe72182088c35e80710b62099c12c8e0f1c1a2b4c16f82e315ae3b1c412824b1db61ecc3dd87b52442205c3be82330b06186430a85ef17d21d9c37386f10c1e43acaf683f921a52b5ead782fc95a72b3c13090872a823f9c86082230d7a179c1338e0f1676092412590c71d8e56bc49890eb03de2b4a35ed0c12a823f9c01f80411d8e3d54171824b0d792b5634d827295a71bc426b4ad1820a3802567d3872886163446dc11f11b5209603b807521b620948434acd826e43aa565d44921a52b2692080fc958f4ffc5f94855807e56bc92c88550799265ea61807b05f91f3e4cb87ce958b0fc423342a38546453a561cc5516cd2b067048a86957f006400b801f2996100a068cc6918be296c0688c6e955720dc13a42fb85f65052537c7730c06144a4aec9911691025604a8c0c8feb1fd44ae4a23808204ea0b2c1c501260592471d6a91f823a62430c24b21251fae8a686f10dde40ea3d5d2c1048d17fe09683628bf30d644ab4519ae8e0efa12bc09304ad11be0a092f088c32fc4af5829c870b1954b0d41cf839e2b3a190c66304f5073e2378a23039a073c27884f909e62b5c5688ac90da60c8c0909279078a2b3405a8ad91d7658fc32096db15a9073e51181cd039e2b5456c8e8b10b6215c3f5928306420e145118abf15862aac10096e7159a2b2461f821320da13fc2818ad115ae0c241774385839e2b541c28271158d0e161908ac31446073456c8e8b10c620344308aaa8643288c0e68ad91d16218c4068321070a2b5c36a85191d950e161908ac71446073456c8e8b10c620347298aaa8643288c0e68ad91d1621743c981cf15aa09c455f80b301a5073e0e78ad714460734ae7885d10fa389c55541cf94460734ae78863101a21743c988570ff6198c1908ac3070a2b1ca3381ce870b288c0e695cf10ae1fec42e879310c620341908ac310b2222442d884515b20e143698ad110da120c2308ac50e2e17e2230ceef15964d441a0882d144618ac56085ff0e2a2b4c9c9840108222eac566438595b24d441a08775070a288c0e695cf10ae1fec42e879310c620341908ac310b2222442d884508c203fc38985f90c562b042ffc39f159d17e656c8eef15961dd49a881d50702213c3b68ac506f2151456886cd272221a41e286430c822afc56692350802104456994172ef90c863b68a23039a118408f93050daa09f42fc93510eea0d041e5871313662b1419081a101a517e65118ac72d7e14665638a2315b20d641bf822f158911be230846f14dd144e38486cf0da21bca230cac90eaa146456a846111562b5a230c51314de2b342308a228a33198c28c8513159a288c23c84608a332b542fc8519159d17e656b87470eaa140c38745199446179c31f8ebb1a89144e329865f04e911860e6926d016a18fc3aa878f0f2620b442e84612b460f1427b962b15a111be289851908de2b5423f8a228a333bb42218aca8a27119c511847f15922b541f8846f959229bc776846f159e3aec564850315ae13fc5688acf09e2288c0e68acb2d62215c4278ad90a260fccbc445138802104456987150a2511be3298eed15961eac28c83f528a2119c2008411082611bc56945198ca6238c1ff83d107a62aac28c8ad70c5e24aa28ccad1078a288c0e688e309ee5ac442d8863108a20349c88e5315862b1c3bb862f0c6238a2237c6531446073447186030bf217fc56b809100de0fd4726846f08da1d7456895fb09ee0a54b588ac50a32215a3d5c6530f565c4c3d247ab8a72194c4718ef50777104422a8c871cce0eec3d54ef595a614ec5674eef9dde288c2a887631dda07342bd885d10fa2aac713935115ad3bbe2a88eed144607341a090410e7a5eaa776c47d14453bae3b695de8333) (ReplayFast.packedGroup 6 0x15fc2528f9c8bab017c852958103aa032437a80a48b43168490c8f2e8b4316842dc86751b2a09d22d0d4491f1616dc01e8f9d2a2e3e3c2b68f95085611641da8811244e48ac9dc94971e7a4e9c7a3456d8c425d82040c03f0101145e7b48511854a002a272d0b11e2e092c81d44df8e2a14fc590448b836606b40c74471a86a100a232d26705e604aa213c5c100d6178c1f484df07ce52540f187010b7e024434292330cbe1ec220cc1b905f226c2032d3771b86019475543878c623534379434b8eee09c46b542f7a61e0bda17ed47905f9061e0c3937086770bb47158c8f0e8e2aaa176c27b04e6195413741c3a8f2070a135c0371cfd090e2dc95a713aa181211dc1d102760abc4a041bb83a20064a078e7683330d2c0cc8c5c8293074400c8191032a01f40a4803f1ce10666650835306be31620aad35104f5020e00c81d10a0604ec037811d0242020c3a592ad03de5b0c972804904f609d43ba8ceb0e1e101c0db86d12c42171c52d408383a2140c041813b0bf64b94ade89f3033209d2041c9f30bf618040e8850325ca4cf400c850312120744036806f140609ec46986cf14b609d2024c1d10092020c09d804905da055404181b904860744972814d267a2714b9c823b067e09bc07c81ba847701240418243138a09ac1b6973902aa006413d823b0bf909ae00c894104d6500a176c24302aa020c1b7921905c9090e0aa8083009205341c381d1003204ec1219407007e37f4ab496d30e420f32121c15501060744024813b25ca06e437f802d0b7605341c3801914224c4c61686c313d23674121860304f5090e3f292590caa090a0aac04903a2020c972838702765b0c0f792ad0372055415782ed280e1dcc20394dc85db0744024808325ca07bc956813b03720554157872f04f50abe00c826b807e37f4ab44155829a5b4c2ea40d1981611f42388a4c81070414024814d070e074400c812f003a17fc04193c10daa4b8c07c870e81070e1c0a682fd01a207440248105021604bc03d91f112de006444f801d0bfe020c086826b02aa2714176866082ab0554a3686890d1a03e4385426b83de4ab49548154810707441c3814d020a04bc068807f01061722097c0190385034608681050092053400c818926a204bc0688277030e0624085810d020a05341c381d10e62122a097c10b020a01240a6838703a200649e0888700ce1cc444f896525c64ab4a0140d18ee6034419d91f71145034617692ac809304dc09785010a0605341c381d1084e03442d0826b00922fac2af836d0e464e4c6fb841b0a224ffc26a84e519c609ea024c0d100924ffc07c812f04d6074406880490abe1c8c28185010b4210649ff842708ca0abc08f8d910795119600c85910d122582157c387025e09ac0e880d10092157c39193ff0a0614042d093931b0e5b4c28b80ed08ca03fc2b68276809309ac097855f01a214040a681d1070e140c4de865b0b324ddc9e0812f0b42006439193932e6a135420d82af01da04741b7940700920b92135c1d10a06140409780d10b4205341c3818f13ce064455f836d0c3209ac9bb89bd278255ca135c8cb03a22afc280850300321ebc4658e6508ce5e241354619a85e186433694f904d919b6a36957f0e9e49d42334619870e52cc4de45a1829a0e1c24c85a1157e125c9608723139e4de42cc89bd1b0d168624c83871946157c28d833f08d609b44de86b30b2e57ec732426d88ce09b423440d1825e140428181d101a2168424c814d031e2afc465849707ca1c8c4e78d8726f1168606885a10372140424c812f029a0e1c0e88ca3067e1d5c13180c68b431404097838703a2531c4c140d1825e140c0a681d10c320abc443811b0cda33bc1b6836f01a2157c3919393246e531c57c40d186de0db41a0814d031e50bc66a8e571422556c2d080d117b11866097814d070e07440dc86fd0c32063a37ec12f0abe38dc9c9466d832226649c9855e884f1c140168019084e09ea2eaca11067d04be097836d04f604bc00c862f0c6219743b9836f070e1ba433a8708884f1bf446f412f8a060744097814d031a028c1c383cc825f05341c381050216256c398812f0a061404085814d070e256c08287310032227c213810d03a2500c33687430baa4f045af8cb0825f04bc0e8875727f5109e0c281892d9a02143168c83084e34942c7972496bf30b49884aef8442088c7dc4a3b947629822b6c6cf0da21d341c385010a061bcc2b494f50abe07444de856d2a52140436886cf0de60e1c3a6856903a2140ca7a89bd0ada1dcc01686d506de34a457c456d8c46361c9698e40836b06c40da856c95b343cc8a886ed22a52b5e6d88fec95a700d4125949e88bb3fc47f580371ff23fb47d98fef0b5e1172566c90f1bd1245e15d84d685e3078c4d182f1122e00ba35ac2190b321ad2565d4b105bd296e04885a30479265e3a78b5f2559225e18e8d0a904b1c5c3b1853f2dda315a3b3c67d2af51b9e95696c31b191876b9f94c70c3a52a435ec5c115dd18de0dc8619807e24b2239ca7719e233e42398cd481a30344633461594ee11f467845f198e654e22e9c44326f9159e2b3898d062251a21f1c1ad27050c0e6008a771a1a2c140e685551cf508e692c803f0f4a01c44e681d10381049e0128015047220da02cc3e304e9002eaa08fe7001600f401a90d31b26)))) (q (q (ReplayFast.packedGroup 6 0x3de43318f71127250f48d885cf04963cd47b697231e850b6e6ef8f42857309047bc95411e423d5c1118073057206546f08e8885733d5c15c969b1ed50ae61208f792a823c8411180731d1250f4a5b824b057254247a14073a8f2550479082411ef200fc3028f6f1ee20b6c22981810f3655a40398f430c363d5c19e95a51ed633bc22b8e22867b3dbc7a1861b03723dc4111833d07e20fcc7b58f75007a388c4c984570b9a283a19ecf711ede3db4234845917350b6e3028f6f007e09047bc95411e4216c421b84511ed600f41da881124560b6c03f8f43292e1164b5d8f6c80ff392c03f86fd12310b6e120843708a23de4aa08f210b623dac01e83b510261df440c87bd102248ac3f08605007e3d5c1118e5105420ae415285c11e961a2419e82db27fa25b479a82590b9a557c1d5433d9ede1a7c7a19481292e141cb3f8459249a553c7b683d907ae054419e44378f3602ac03e928883eb10a41208f79086e10ac7bb8f6f0c425cfc3f380131ee61bb433e84ad257e0a840fa82b8865b198cac242419ee251e433a85b90d3e090474492631e42181401f960b04ea09ec91a8f571af6087479a85d90ba9090633a85b924323c84b0582751eae4ffc6bd8bf3043a092c0f58f351e86090452e41b5a8f209841968273072e0e640da8dd8813336645588093170a17a44414095813202540e748618fd640cc7fa483b8f7221e43b347e98b5e57b23f2c5c119160e0c26a47d5a99a0ed42d78ff8840b081479947d1913e11a23d7c4f72d611e263c4816102be3b823c4ce2f22bd1de68ff827305da3754b1846f781ba20ea255c1d30319025e04b86f7098612ac8eb47619dca057489e475392ee25e44f284c123c11d3e2d796788bd317a453d43a187421de22a5c54b119d1d2e94187e9115d1c862cc8d13043119be013866e808f51e402341bf898206fa2a3c02714b506d60d981b4826b51e409a446f8a8e11ba2a5c54b0ec10cce3a9833286631d0c198470580c6429237ec62325a508f632c823c8db300544b443898db20e22361c1e31c611a36701837a8cdf007446b466d92ce19ba0f3c1e71cc10cce34883328cb751e45ef459d8b3a24da30cc35313410cc63a783308a3f194c96f84ff07a25b744b3850b0de513664ce8db0895f1a7c0e88cbc88f7013c90344318f122d82201ca45039e11ec51743e789b2244a12bc62328ca37fa129c6390d32095c65f863919ee2ff453983410cea09c462293a9016608ac1298371160637cc12a93aa84a72e3c5fe8c6724ba07ac7e882531f921f44110928304b5095e5c7863917fa29cc1a0836b06da319c5818df3038a095c3ea82710f2a24d462243df90c23fe21edc4eb09d2177c1f343c1839e3aec2aa8c2a877307442014303868206544a64239952e3bfa0dfc4310771029e733858d0782165c2c686350c3208e4053865b246202fc0d681b308ce0f6c2ef83df0bae178c73381bf08d617342ce85990b2e163433186770cfe1c4c4958cc509e252cc3d284550d86147c64a86970dc60f3413980310c562df418184af161228ea257c4af22560874b4190108a2f3acc80840a78cb648c405f81b308ce0f6c73381bf0b1a10a41df80a7086a52bc33b8ed7120508e632d84671cce18642ef81bf08d6166413a86770472145a330c661204a16bc80446618b6216dc8c045178cb6119c1ed83df0cee399c28b81bf0b2e163431d84550aba012468c46198cb648c40dc81ad0366119c1ed8e67037e0f340208505027517f664a82e48b4325442298e388a2f1634a4741039312153454940978dee3952009c6191f1600ac7ce85fd002500ae01580611f1e186404b402b8bfa00ac7c78103012d00ae2fe85170056040c7c5402b8cc6550479785a11f5a282c0158f3c8a2f198428b8f8a8cc310a49be4517875e025c7c785171d220fbe01f96ba812f55047978f8b007a16847d685b10cc6173c33094bd127621dc3de8d6f0bfa10a451b83ef012e3a42330c5a11f5a55043368f2e8a2f10e47ce43ef8bfa2342009c6390b423eb4aa08f2f07de004c7ca866d0a2d0fbeaa08f2f08525334408922b244e00fc2258f950cc25aec7c7402b80d655042fe80711e5e00fc7488f9d0b423eb41f7802b0cdb088c7b443ef84965c8c7a3402b8b623b6c3dd88172bda3e2c33684430b86078c4fc86210e7619dc7184013880219b479e84011d22550479785a11f5a087c2fe8b4304963d1c31192d3002601c4030892307de3e3a009d5411e5e3a442d08fad043e17f45a1824b1e8e10042148013002a01140158f8b1722282c22c86632b4e0f9c7c7466d9f2a17f4aa08f2f00be38ec0388895002a00fc7c795031d2211647a3824b17fd145eaa08f2f0c323e2c21494b7287a5504797844b1d22092c1278f471ef64aec19285168cc311649dc94971e7a3d1c92c95028c335a642fec5fd1f160fe47d495411e5e16847d68f6903de088c3788a431f523e742b8847d1f5611345d245fd8b423eb4aa08f2f0b623da411185fd07e63e747c78619297a198c02c46198bfa0fcc7c78f9d0b423eb4aa08f2f0b6221bc43a9227102e57b40048e911f2a181601f97188bfb550479785a11f5a0ebc7b482231f5207bc3788b51148617f443a8877102e1ef4a668d651ca210a404b89e50576565c74845fdaa823cbc2d08fad1ed2088c0f78fa90de2) (ReplayFast.packedGroup 6 0x26362d783b6887b164427f92c28667061409a416382c610f413542f98e9a0ccc17c45a980de01b42d4891c87d30fa423187f892ab1ad417648c5829a0db40c848bd85ae0b8a04fc09f0a2d2286450843490ab00e4ac741bb92c6052c0dd405b83a200640dc805b017e22f2359c6b307c90d6e1ad8c468ed304840e88a230ba90d6e13a8c5106b6140c52c8167179a1da462487ff8c5e322a3b4c7630aa248121adca59039a29643b4847d08ee31246258855188e09d4627851f189a13dc7748c430d361ffc92e8bcd16ae30f40f5835b188e313c628953313591ffe1a08ee9188609d45e6877714b25acc1b58c5115ba1ffc6204855988e09d462781670a3e313427b86531dd2310c5e68b5703aa0d6c0bd806f03f20f547fa8ce103d630f23b4cc4f0ed2231427893d510a923167748c4304ea2d5c0ea88c5189a048434d813b025254fc33a845c918b0d6c62784f7223d21566278c4704ea1da452c84f109fe15f49cd8c4d10ba312c364879301a602c40d196e125b90d6e627835b10aa09d46238c4f14b21ddc23e84771892312c34c851f16ae313418784f7187a5acc1b58c5115ba1cac620435b86b6310a42ac275189e29644628c430d322d5c5e6830f187a0dc41b58c5115ba31040498854918b313c1adc31116ad0d5e1ad835706be32421adcc2b06b62f6a433c0671211130664695911abd095eb158c22812f095c04b909900250ae61258892856326bc15c80130562002a15cc2b31189095e04b8e55002612a47cf425392b2094c12b86ed2a1e422a12bd0270496543c8514253a04a092ca8790a0813f550412983f308ba027c15c8811244e095c82b91131b624ee422b895522350ae6aa0845d134621441d795ed0c3a137212bd54108ba094c1f984c104a609d433b867104e6550422e809f07e6268c4d08137026204e4281869904ae375c15c898d20310ae610e886705723cea4c6cf2d1f8640ec6d884c519d111764d59122813f268412995411346214401b85af076a204c3be88190f7a1e34408922707e60ebc4c6827304ea198c3388677026204e4281869904ae027c57785cf0bd6375c756409f826e55044d188511342081404f821f1352117422b895592aa26c671b8918813f3ecc81e80750496027c94580f7181926a610f8ad6931b094caa083f309834ffc4d084f1026e140c69b897104e226342b3820509822d32129d541134213c409b89a9040a094c67884c115f926a64d0825313fa59aa4d0c4292a8237d428b89a310a226a421c89aa90a32684428451794c228ec28b49ab935608741119070935735747dd49a1934208741118eb09353448c21c885093471e6c03ec07b00fa24624d0cea704423a4a23cca27162211e458c47e5a8f21f9235ad4790d692676a3c89d4825f51e40974999a8f22f8a178d47905e1090ea3c8242920f51e44834757a8f21d5a31bd4790c6d1f3ea3c87ce8c3b51e430e46bda8f21af2373d4790dcd1186a3c8460932751e47734985a8f22dda0c0d4790301260ea3c8cb0914351e445042ada8f20ab24bcd4791b0125d6a3c89ec82e751e40b944a1a8f212821d9d479076525a6a3c8a288a1751e42854967a8f2379a0bbd47902ed24b6a3c892c866351e41984215a8f208524b2d4791a312586a3c8dc092b751e46ce4945a8f2271a0d7d479035d24f6a3c89a2927351e4752417fa8f205fa49bd4791b1924d6a3c89d6926351e4548492ba8f2280a493d47913912466a3c8930922751e44ba4909a8f226aa481d4791371237ea3c894480cf51e403348d7a8f224f2374d4790dd10156a3c80548d6751e435945dba8f2176a345d4790d1519fea3c867e89ab51e426a467ba8f219ea333d4790ccd193ea3c864e8b9351e42e445bfa8f216fa2cad4790b2915aea3c856a8acb51e42b24487a8f2121a206d4790819102ea3c840a880f51e420343cda8f20f323fcd4790ff10b5ea3c82d6838351e40e040e1a8f2038207fd47901fd0326a3c80c891a309a4b4b48afa8f226123a0d4790e8249747e948a3a8f226a2305c60b2e791506169920c8a1b14342a094e890eb2e645ca8b97146e38640e688752e02217443e928d0e7a2a3c63648758a9a2e4a42ac55503924eb494093bc83eb13040fa47e7857e004a1a3cc0501262c2a168c347260a0b446914347868e4d443f345f7808248321c1d4dd129d0d1e16886d5068e51e43ba8a8d05a25d843748750868f2a8c024837485a351e49e093050daa0b440ea935128160b343a892e304e22f8a168d4790daa344c982801904f61dcc1c182d1068d0e0e9e08383041e09ca1c1c855260a09ec9e085f705ca1dcc00c8d130d720e0c17945f7a8f21b5413d8773260a08bc68980191cc60d1e38485bf0bed0d161a2834690ab4c1416687e78daa09ec33a8ce2868f073c1a38bfa82031d3408045e9a8f2549435e8ce28bb351e43ab8a028bab51e40e8892688d3047c00d4437a8f2215219ec0452e210b6e54d847f1abd0ae6642908084db1144ab44241a7fe18b413641f5897e004a039c1f5008a01cc214949083eb01ccaa08f211ed600f47ab824103ea3dc2120cf6b00e63a2421c8f7080e7550479080731d12090415c8f6b067a50f4a5b824b05b60aea15cc241057201cc2268f77032a2a7a120d5411e4209047bc82231ead0cf67b595411e4201cc74480350482)) (q (ReplayFast.packedGroup 6 0x2c6c47a84f116065b6c64586d50c463622113ca2708ee2bec58d8ab31606140c0428b150512089c0144289860a5b6c36a8aea844f13cc5894145963211fcb6b885d10c621f440686690c8e2bec0a2935106824be458941459ae22aca042c08515f502be559806d09fe4b7c2498b1b015e09c456d927f02562bac18482012cce414a057c493163601b403784ff25be006409080af24fe22b46e884e70fca2774b5083f5033a499c39884791336398c1448666815f2c642498b1b156604ac57580af06122b6c3a582010f8a089a057c1d5028a2c642498b1b1566289c18480af1121124e090927919b61b920a2ca2700da01bc00c80b1016a1fe4588815307a23a7a057cb1b03aa2acc513806d00de13fc00c81cd015e2c646b8879716220f44b508dd115d61f5c56d80c5246a370c3fc815329f102be27f8ab325be09c49c38adb0c262bac10090530ae24142042cab3010a0c4458d886b015d0216513806f09fe00640908145162249e457383d116361d54a7687e70ede3934233808509265cba3f3d66700511dbe27f8a27024211dc9b28b108e730c4455945a58eae0232057cb190242289c19183c5015e2c4493c8b02815f1dbc0574145839602d423b85a524da051439c878f163620b49e38322835306a442447cb9c7e13e42798d3489d75ab489c407b8082530cad7807b05f9087e822821f217d0b3e1108fc4856730040498a768507214c2e0838483bb2ab459d8a3116d62dbc6d68b688253077402f872103aa04a4964930129623ae417182671279077613882d10327569c964416582521f9496482712b4d04a602f816503261f9c133813700be05940c987e7025207720c9c05f026e04b400c801b110d059602f804100e204dc09681d50032059408682b3003616a437a8d3900f60db40c94165825a017c16781650dba084a0b2c05f008204dc0ea801902ca099c49541658082009408981d5025a04dc16784eb2eae0b541a0805f0e42006405e82fd02a6126c273850d027a0a842068757120e09c412c80f504d20e6442a874d036e24dc1738283184637940b2867da15e3c54125903882cb128c550866b0126059476a86ef05b50a0e8f091d521d246f48548a650cfa037c14187cb1125215605e938b01fe367c5b844eb83aa4d441cd874527164b249808aca859f017c0208137025a075400c854101ca24942fb8edd059e241c3ab840d0e424d441cd86990e8a1d0c29a849b0a1a13ac4a18275184609648f09031237a456478690a92b321e620eec05f00821c14133858d0b32178410988db25860774483807b10aa167476e869a8b3b04344b7859c90ab075400c8855110f062434d48558ac63b7447c8ce48fcf010400c82fd02a6158a3f2c1d525c9161637580390592242ca4c87b90b0a21e4a3e44a98952544a3a9d6d904e91c0e00c8121255604ec030925903391b8606795a28da31c244a786d519011b0615287de8c1704cc2ec45c9abf2329c6358cc104fe002a285c50b0a0916ce99585628b47006408089528adf0b8c1b7856a8a4322f475c44d9857a1f9a24ec3fd0e06182a20dc5b32d1508fe20d8487004a08fc49e44638d120b3436041bd837a49fa11fc263047d108e0e892d3110e284220fc25902ce168a20dc2652c450df606e8854861b011490842ff83a21d5c2b741dd924a0772159c10b0ba90a3e186828f05a22b7c5a082ff1679019e0338218851f2cec5eb830d060a0b445e94181823e00fc0c0428b823e17520c5d1371fee0acc85e418393ca25dc3a981f51f4d03ce147837a805719c4310973f0c76274c65285c5005603cc1ff818308c60f441ff806103de020400c806f166e172417e818b0eee0e5c6d588af063a108404a88e301363c320c5c37b13c22ec4210809519da3b520c1c9d30c42329407983ff00c200aca598019083e108c1f580150242060c29384e10cfd060e9d9891481e700ac040867107e617c4079814f030611b40d68137031d060e338808107e617c4079814f005638dc2e440f38c4203cc58789b081e719c41f985f10c4200ac6c380810c76171465294b3187e4ffc93f809f09e213fc6418a9f16fe2c944bf847d047100ae2b4849d0cfe19c420d83f30306062c28d818902b613c43108e8313a618ec2e285ab194a52cca63973f0032140c27f891900de1b8471b80c50e0a03cc44f82e708ae027c14588fd27ba00acbbb837d234e136483b441b8c42274c65294b300320ffc2b481890306157c037891d0276106c507449d8a42157a122c94f126d027e6fa809e8317264ca9c40c19b0a2ccc686405d8cea26e400c805d2a4a4ab464596c30d9e1b4436986210c5e02aca6580c1093a09146c99313031611ceb89879a83175b8cb108cef08e62c8c086818a848b0174a9286d30d9e0064645862f299626e495686210156030424e94f28183053c703405d80321dcc4dc86fb0b7e27243f285c10c760174138803f01820b44a2140c18de600641c389972d75017600c877313721bec2df89c90fca170431d86f304e6140c01f8b2924b23b5c02e80c1048a558a4e4c9b90df6271e342867e937319d43b9851313710f9628083e4937b05fc1bb49b98cea268c0f749af8b76101c04842d39cc60b4c2a080490d7d26b6223862128b60094a5046098c1253fa4d5c9392c361354a6949a989aa52a24d0c04100e1) (q (ReplayFast.packedGroup 6 0x440ae89948b6f16dca2491048b6f447c0bd86752c16443caa08ff50b6e00f4134827520a64ffc4b88429076a204491393b9116e445a2d9d11708ae11aca4b85b28b7b03446f883a68b674ff4847456d88225cda29ac111031d14467958eb5207103be07796068a1f03fc194848688775bdc70d442f877e108e2c6948288370b2cacf43cb857e14421a1c4d70dd60f7c4c0430d818a09d217bc2bb05ca17e426b42ef9292547a155c9670816299a135ca810a61096e75e91c50946474210bc6751331080e1bc95b50e46325c94a41638a024b02032c6210c690166043891880235504008805900ca004479985b90b7a19d4b058f592a0e49cc7ad8f411eba281c7af406580223cccaa08f1f0852058c2dc94490cea582c7ac8f5b0b6e00f47af83b51022489c9dc856d1eb900461348065040610a400842039ebe550478f81251e82085c743824b00ca09a4135825b067a0fcc7ac8f630a6a080a135cbfd26fa14d47ac425baa823c7c0928f41042e3a1c125806504d23d9c2d8805f04d637d47ac85350fd2522c4088819057648843c687bd04b607d47b2426b842e3a1c03282692a823d8c1ff82ef0405085e0928f412a823c7c01f86051ebe3d7410b82f680cb23441348f67024a3d0402f81e32a823c7c155867700ca09cca21927f037a52cc37482a10d425acc94e826b1d0e00fc3028b2908a6380461292df297509ae214824b2516522c3d98f59245609aa032c8d104d20aac33b81251e82078caa08f1f04ce0194743824b061a375c214862f19161bec50686e90542522c7ac430d8b82537c1258f5f2e4e0342032c8d105563d7c33b85c1024a3d0402f81e32a823c7c3028f5d00ca01e430d8f5b08b2388c7ac845128aa5c340d481d108d227e443342ab8556534a17bc06500f2186c7ad84591c4651dc7ac42ab9272017c6be893684d34cf433a92e3252e1c1c1348d7d0795081615086e882c7550402cc20500b10046aa08f1f024a3d040088e8708a218147ac8f5f1eba019403c861b14f23d6a092c1b504c22b52008d5410022004c78f8f670b62092c1558f6502c61ecc40881f308360a841588f591cba0cf41fc8f6303de049461141639eca550478f824b00ea017c910922b04d63d644be816303ea3d5a135c443067a3d7c7ae94bf1eb507d6125807503ea39d413582a10562056c1bc837b06320ca41cc823104b206f2155d5411e3e092c03a85b12d36111c7ac8f5f1eba1fa4a458811132a0a8415d922102b610bc108425bad363d64aa08f1f04b6004c3cc8f57036a3d0431c94b304961a9c9c3815b04b209c4155425baa823c7cb9f94b30c42188c9c38f5d1e82096415c420389e23d9c78f801303de096c37581b504063052177cf5f289255041a18f65061a004c12d82f705dd0d0e216843b0a1d085e2dc8f670b82004c2e28f1f0b863d642c785ab0b1a085c10293870e0a5604032825904c23d6c7a085cf0686198c3188f5f27fe14d4a668811102648843be85eb0dd63d8c48c89a3161e3a1c15c8f5c868709ec0ea80c9068609241258f571d0e00fcad74343958e3d7a10bc5b900b301647af4065aa823c7c19e8f592e463d0410b87b104b247fc2f1958100d6078c7af853500ca0fcc037801b0fca09ec33b82ab1d0e5c640558db30c621192155d4cd10224884125823129160c641a183771ead0196aa08f1f067a3d64b918f4123fe3d7c29a94cd1022488410b87b104b23b5c03283ef24ce3a1c12582311db22ff418c8677134e121a02ccf6700b23d043098f592a823c7c01e8535299a50f4408824b049248ac7438f57007e5c643998f5d1eca525c22b84591eb60aac1f985711ec50aaeb7d8f3314ea46c202cc6131eb2550478f86231ebe14d402c8f57296e50f415082bb0556093c7a48e87007e392c91c814d084501667af8059036a3cccaa08f1f0c263d647af85350dfa25aca6688130efa52dc01e8f6723620eac33185b30ccd01662dc86752c160162333c9191ec5184e2e180452d320fe49148f631ebe11342b88f648b671b8c15086eb1b6a004a29ac42b0872143e7ae86051d0d139e3388b5c88f3074c462425b8d2e0aec172825a885f0c641bc42f7885e274c7ae42ef8e663a1a12dc69709e23d9c0f79462844f16cc2b442258bc601ac46b4201a4ce0fac2ef82f683c304fc11581e0828b1cf412e40afa7961eb2042ca27039a02bc1138085162a1b2458e938116250336059820105de1fbc3f687950f8e1f6406682250496096a057c47915d602bc0428b15044e289c58e84f7028a073a23cc22706122aca057ca27015e2bec113869915660d041878ae30d422c74579871711322c4a057c739044d021658180af0109089e23c822704f511e61138b19144e11fc0e6876d163623d45818493162a11e458880b50c820b44575806f00da0e0408c86cd24da22443c78539105a1e044348bab0e26143c2008535162d11e65818b1b044e23d413a850303aa1dd4062865f05a201bc036892b08f21d34484812719d511e628187750e1e234c2dd83f5080e35e2113cb1b11ea089c23c8b1103aa2c0c3018503187e22ac0f78c8b0d9e01bc20e802f19c2537223cca2708ee089c0e68b1b24da1e3c9418ab308f20b445754479944e5b9c1388ada844f089c57d81cf163a0d7c734428984e61d74235862107e6322a113c2271622) (ReplayFast.packedGroup 6 0x16ce3b985128b271a1c4db435986b20dec03944ed87e2520a0f0cd831d3a00cc791418ba5061fec0f0409d813a062a044c089019106be07f92ad035e1c2a266ca8b1a6d12be473978919dd12063b2974b1d0911a69a0873d1315116e5f0957688831ec42ee846c85670acc582443188ce1f44072869484af0aec172817c80e7550402294492d320fe41f880731b26170cb4d970904ae1a7c0368133025a12bc220843116da1bf42ec443188623b8474d8ec91dbe088c54f44418d3e5e3c96f8db908f510c62188441012628f42798a3e88832ad42798ab6886330c41d281250ae2250a12bc2572d86119c0368323095e073c218844108b62d246b383a488b713cc2a78a5108ee453a220cc1709e63062218c04b22b62a146078ffe84af10c434f806d04ae0f048ac42579846095cbc792df0dae25cc953443180da12ba216c49f10410d36251848e80e74a7ca24969900e60fe421682e5069910b62e384179aea1afa039c0732d320fc41fc9449008a1a7c37181ef2d864844b4d842d1b26110c23387ff082d10b68a88ffd228e43cc1d282bd0072572a20bc19500e611d45e289050f12088c6bd43ab92ae05ea1d2d1511ffa088c879434d92ae07bc48b4335882623020bdc10701ca452204cc83b121500363ee87e105d208846f1800d0419010e34f81d50132010c0bd803f003a07040b7891c82f72ca404cc04302f62502021c69926a2010c04c804b0c1a456c43a822304423ffcb20905a865b347c58693971a3502660ea839b0e8a4d441964043a4b24d4434c833503aa0e6c3a2869f06a202641e681c10086534c2fe4099a4b21e9430681a902b2043c45285632d764c6c6828f0d0132477a19ad351066a07541cd87450d324d441d2829706990e9663a8ae106d22f621a6c34d0d4a0d9c5128b0715622c2c27b873e869b2e6418788d500950cd671a84d6865b341414bc1210e0613b20bdc1d507361d14085817b020a04341968297029a0f32196d3510d3218340ea839b0e8a042c0bd810d0d7e57e48f98431021601c4b5d805f2636341483e804b0442478a169c2cd1aad09b602782d284630afc37695ca8413471c8e684cb234107d6a8e8791131905ee9fa921482bb047caa2415180da01bc0a840d18b7e4b4c3ab957d04ca0cd406440cb8cea59ba04ec3cb2f4101de96a82e309ad012e04e805f009601dc00c827b04ea099c0658ed3007e08cc5fc81d5023e103449540cb80ee441410495411fea533440c878d10224884025827504b20274092908f007a092c11887b729160c641a6815b05420de487b409d809616dc88f817b2a823fd413a85931af656146e1404b82f60cb40bd804b1da600fcb8c866300ee441410485b722625334505881120a648ac2d9823307fe178c9878a1517f219dc232404b8cc601dc88282090b6e44c42d7804b223e05ec3f480cb102207e4338867724423fd4505905300be0494373908f049601d4a4582a1013a301c038804102ba249c60490f703ea4ae204ec077220a08240bd81f91fea16dc89886631416414c092908f0496522c150867700be1b9c3388bf907fe178c1798927105101de0bd832d04da00640bd80770f4a16a4ad040779da601140bd921704da00641f8910f00ee017ca81908f01a216a4125844d078244ba03bc5b7226216c404e80770cc6447c8298593099a51a44378443244e33f2136c0770ce20074136910f013a447c06883a51ace0eac88b845918421534226912e8757105c22088e5225d0e9600e80d10b6e01dc94f8ff504da443c012809d0032447c0bd8677088618bc22683a519be445c8978593128a116454f8e250b4d0e962288125193503462db929f1fea447c04e94690b2603441d294b3270d0e9694f8ff5003205ec1308267211e092c31d8ed31b3e11a4b86409d82f601dc04e865304da11b4b8483e284db05eca47409da91e5e2203bc17b008a485c0bd911f00fe2fcc0fc8ff512e2114403b407f87e236f2025c5b72262447c03f91052a823fd42d8804b0e76445c6c98ed31a7a09b404e878b0f763b6c2c98e3b17e509b6025817b2a823fd403f91051b2601de769824b2b0a423a025d5411fea01fc8828045223e198c0258077222e0e94ad2826d07e2423c8878249090243dc2168733225d0e960258077222e198caa08ff500fe441488f817b1da634f4125908f024a0eac829407780fe274c882404b80fe4414022817b2e0e19dc33895411fea01fc88280190b6e44c488b804b085211443178ed31916295c03b8a55074a0a8435289272265012e03f9105223e292c69e85bd00950eaea47881f221d01fe104817b00fe0cb60fc8ff484130ebc88f84290ef610e40408ed280ff00f40f485b72262447c3ea881124560cb4769803f2e3216cc88b807f211e173c33186652e2e447c0f485b7007a1f54408922b292e1164887845b2262186ca40807910261df43f0922102f6224c11b82490e3243dc2f590530b260eac2e894b70fe208222f5c06111a2178c8ff827b04020e6417945cf82f60cb4769803f2e32445c88f81e90b6e00f43ea8811245601fc847949708b2443c03094810a0e44c42d980191416414c46885e30f6247fc100846905e64dc433b89df225d01fe196807f1da50cb60f485b7007a1f5440c878d226205ec569908f024a414c1968a0a82bb447c0228041220a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4c125816f073207cc13886750a0a322433884371dae006409881372a82029c129812b013e238c121836d06d6080c286425384e20e6402f81bd04264e1c6d5861f13661634a59929d1ae62322125c16f03e609c433a8505026204dcaa080a7049652cc9c3809e849719c41388ed70732006431786311c3a39f4125862709de324c121424b86da17f2121c56b05c617220f9c16f048601640988139026e029c1298275086e3b5c1cc824b06da07cc3a88283129e23fc0db8db7067d07ce15d81f304ad016631192d300b10aee31c9541121e3b6470c8cff03d64d8c23588a5088e3fdc2889036849709d492c838d2a8255f4196838503e6243c67f93ff018a197c675976f05f203fa0f9d54102fa135c6cb8cf312b2409415d90a1049616d40f9873b148e2f743dd89db1102205c3c3438584ea1d444a78ceb036e33fc22e890f16c10cb676b832d02fa095c67991d3224a409c37182230b62045a196c90f054e33fc32f8486854f004c00582a70561095e0be8d9723a5094e13a816f086e496476b8399026e550405382e3042e0dc41b58cb90c720a7c3a8957d083e36641c28257088e11ac67f8253065a29f21c2ced70b86011472e8385106d107e31c8429026e550405384f1083e3b64592902523a63e6c22e8c851cba460220fd2592afa18e413a8437026e550405384e505761cec2238256857709642358cff1e0240947cd90a110fe46d212bced719720a7c31c8275086e1154310850515e21b7c468826701fe23c448c416f826e550405382bb05ca05bc9a886991d9a203c31c8d970852496412b82e505762b6481291d31f36107c22e8e5d0466540c4ed82811909107e5b58a311a822dba1c1c675198907062e08416814f17044d5861d0ce2006431785c1083e38140988139026e376c24e80a703823b5c92c8b5d0e021bec28084d50b2a101c1c383832a6a018421384110c562592213c0190cee08ac225844704e60e74b68871f2c0a50bc2ab962e873b37549ff85df01a1029e05381c18a062d72053c41f1bb612740e083e50de652a4053839c87cb1a0c4e341c18272127420f806103820f943418685108d0f9600c86f3070e29c4a86439d87ca0e7220fc05f0b82107c2818468883f017c2e08497083e109c3a189a8884f017c11985c1092e107ca2a843b08d21bec26a82d1084e510c9ff8267123218a44e6852508a910ee02f85c1092e107c21d449783c6166424b821889b73e6c7a28e8f0496359a255c223293615ca252ccb9127226a224bc59f0d1227d2234c6bf0e421aea21dc5c10c761af4a6a44259b8a04c409c81371dae4df4280805d0abe125c1f486971142152a1f4c43b0b162d245ce8bbb147a1d8c90243bb8a3a136c33f435f8ee65bf44a7816329e1020604f813724b23b5c9be862129fa537c2c685910b82020418f877305a2058c1af858b17250d7e3299259084a371476b85230ad2243c4b183218ade2d8218fc0810c42496421294fd1b8a04c409c813709e209540a79605123207041f4945b0a0a0314277890f0e8a09ccb5988fc84ab02842018dc512b1094600c84d5198908ae20388328343231c1e586131d51062e50f903a816700640a8806f1d2a0cfa054c4b10ded02860508abb17962d441b480b317161a540548ba50c9a290a059cb51014226ec5e58abb148602cc0a6c1df275a068445f885881672f2c0508abb029a2f1c5218b5101260da44dd827116b602cc1158b8326a6062c3d0422b845605345e38bcb01422aec5218b5101264fcc5d7827123f62f2c0508abb14862d443b189cf0a922f0a115c14d178e2f2c0508abb14862d4404993f3175e1ddc23e8ba5172e194c3b182d70de615247338411178505365e580a115762d442528686815302844dd8bcb15761b5c3538bc2814302a45e38a4301422e2c5a88bcb06be193428f8ba481530c84050cbcb01422e942a8876316a2481452140a196a224840508a43094a11dc5e38b97175e1ddc3298c8f04e200b4b598bcb06822d6c5c1933709ae1c5c115814d04a20eec0544251938608ac64783410eee5acc138808f298609442348255063d11a615293e6814302845e38c8f06821ddc0168b83148607345e5871713162ee20a6cbcb0aba02a65e193dd104902865e581d316a2190c5ad8a43039a02840548bb90a9a11a41a08e730956043426b40a996a2053437240a1839a2d44490808f014602846fe8759175e031405480c90dcb2e0c0a7835328262f0a321cb51114e2e0c521864302d24e64047853912dd147e372851e8e0f1d8cb2b451f9772153428f46e597960d7c5a8451fa6b24b5c5218477175e2e5c28f809a8daf05043b88a43039a0d8424092d7139612f45dc46a794862f2c1b0935925ae11dc5cb8baf0ca6104423383d101351a565e38bcb17162aec9ca8a428d0f0da40e4855526821cf4a0c4673a96649fa334d1cd0446012a20fc41f2d01199ea2481ee83fb07f40ca8281039d152e51c8ba70a962e840e6871518d919962e19720858b0654162461b867a5d1a0b7c2bb05ca4d4426b412f814224740e8816f15a204ba0fac5af03e9184e1548e968bfb1c8c2b144d9995e0ac426c9677158517e633989ae8bd70f2c6d3403d8bd600f401a8ee48bd7387c80445dd920e32522e7c04304e5022644f802f011248c22dec09d18ed16de2c68599193d) (ReplayFast.packedGroup 6 0x6413592df11c106f611c902707961f220ccc655106d0036154800c82df043404141398cea1822080c743020104c611196c8825319d410a4015802a19ba07dc3f1085d009e01386d881af16bca9140d1ab6a14c2052c1ad0c6d020600c85fe807704dc04083f3037a000c053954104e61d7433183fd07f213c401d80d10a0613fc05080a501ae382468a84990405035e06b87d309320b8c18340d789ba23ec4ec90670dda1744255801281a300ec04081bd014e000c338805f0cee0ff412280a104e6099c1f9875d00320fe42788139026201bc27f8919115e17540a98e13014b28f45c38ba90ed64e6a04fc37b02de0dda01dc1bd014e550400180810cee19c4139801907fa0fe409c813100de01b427f809f0076117413389190baa05445538a090749027e09488af04ce062c10e84c50a2d00ee04f808100de140c1f981bd0006029caa082730eba0ff41fc84dd1ace13341c78a8b280218bc318876b0622314c008818b0a2e00ec1db88190f3e0294058873101ae233407d86c52c79029600c891905da05444f5409f810213fc036806f0a0604c409c83f3037a000c053954104e61d7433b801907fa0fe42df80d1013e13340cc81db04ce24642ea80a5106207820edc6310cee19c41398019242a17941768837070e247c33d81b30521066633b8671115e102c1338386813f19fc33b8671003204a43d388af081625f413383870acd02060018dcd2a82076c053800303e6062c04088e3037a04dc10e84c30cee19c404f85130c6218bc139813904a621440cc8ed704b2059c644850510020c0c12185171cfa30c440d8329043e3f4a0f9c00304e606f4338813903b6094c0cc8677010204c409b8ed7014e13c40f985010a2632244a283e884a7496476b803f0f4a0f34668883683e719dc76b867104e609640b3954103e618bc3188aff08d64ffc6e1839d19d6018465d871d0f9d07ce6e28255121e0c840ca419983b62bc2040d69b03b606f409b8ed70cee19c4001827304b2059caa080a703e602042cf859105ae0e0c70282e3060e13647048c6a810306f476b81f32d36076c0988139026e19dc0019541014e02040cc82530a0a144c2af41998cee09cc278874d0c3e253c392921501a20bb429c85630abe16841b78329060e13645604081837a3b5c0f9969b0a72076c09b86770ce2000caa080a709e20204280812b04a61c8c2b582e3060e0a640cc83751d6e2a1a040c1db037a3b5c33b9541014e1414289808106bd094e0de867f1dae07cc0ed9541014e140436d86f329e6027c18f41f38cee19c4205849b077625120edc1bd000609cc13389190ce2017c33b80a7048a4964a8181391dae076c28281f308d64ffc6ea973b0c425dbc23286310a5907ceb7d82fb0a1614ac48441db855a14120dec00304f505be19482e28253382447d822313b102a61cc96b3005a121c14e86710b22586a03bc2a905823c7202cc09310a1000eaa080a7026e000c1f983f907fa016413a825927fe01dc054818b1af6243c83991d3224a409c8d1918329ce3942054c00300b209d4036806f07f205bc00c8131027204dcaa080a704ce24642ea86392b4e0544ad7815306f24b2472382f105c501de00183f300b209d49ff84ff00da01bc28183fd07f205bc1cc8019027204dcaa080a709e202a40de81db154a243c22e807709ae099c1b88129123218e417895af03c3054c72341db9c661374487845d13b623441339685115e07820dec0a11dd635ec4ed84c517524e6c51e40a9802202a40508d7b0dda3e6a054c0111cde0a0a02cc00307fa550405383f909ba13fc036806f0a0605bc02c8399003204c409c813709e2198c138867103e610a40ed8213270e06f436e85990b9a0ca424c834b0a0e054c12584610c9e0a841b88257164a028415d80a900221bb41558f2c815302a401d968504a624ec8e342bb89ba004c2728ec509560aea12bc4dd04ae004c15d82c90446442cb42912c8593465cb4291dc857740bcb42901284af137412b801105763cb47918f270dda2a2215dc223055723ec26d42839e4a088c7cd425781525a1412981e1a38e407c111911c815307840549103201612ac8c44253898a5a146b3940113fe1bb47f98daf1da1092e2088e3a83b707cc318862f08520ff4aa080a707f21374036806f0a060fcc00c8131026e2ecc125845d0a2e0874af38811031613141ad81db2f12112c2238411077208b628688e283b713141298cb50592359ca008fed1f663f2434e81db045a0e820c5c4eb0316088c167421d8022087411182211e310876796821d1e75094e46684c501ae148452f424b803204c40f9862f0c622ecc214806d00de140c1fe83f907e604dcaa080a70142094c125890f13b62b34a5b90270dda4092129c6310c5e0064bc4844b088e10441dc82ab0b162572125c13704060b5c19389192bd63ae447f420385c62d949ee82a683e701bc2818131027204dc49683fd07e6550405384f1296600ac9c38467013e51a4050890f12b223f41b88402800707cc338867504e23b5c0b783992a82029c00185010e121b444a78513128a1b3c04f808129e21092001cc8903e619c433a827102de04dcaa080a709e2080c282824b2886094c04f8e1700062d52129c341014228dc0e68b990d465d7a125c16f03e614146448437003204c41298af08407)) (q (ReplayFast.packedGroup 6 0xf145ca9279175a35ec05a882f275a1cf442c8889073d086632b883d0e5908565db86ab06ce153c52081c509f246aa103c0b12a5208a4131825d16b105362aa814c83474c0c5a74181973a0c4469841718b1e167c31088c082ab10dc0aa414b89f213cc598411b8296140c036806f05a2006499e860302e25ce44e2883704de09ec08d81ad13e636849a88025003624940c041718bf6140c168801902e236846cf86b682e3180c04186010bf60b4499e8171004a02f42a3963b05da1a140ea9351030302cc1bc41718c06020c036806f003200bc0b888b3052a0de40aa41718cb2256a0a5c50305a235f4036814b00325b0c38781ef04de3684989892882974cf437340838006020a0a2c25902ce176413741418446028208ec1ef0141046627e81ee81a707bc26b402381a6309c5298215185e073427983a71872575442b885910c6213c444880d0046073c08c8bef0e6e1c5c1bf8c3317ee15740a58341073e086208cc023039e309c52981cd042a30bc2798c392baa215c427885b108a034c5f983a7009230dc3648181186615749b44023984e294c0e68215185e13cc61c95d510c6203442d883f01a62fcc1d3802326f630cc5fb8411271e2fbcba7939302e20872011cc270a9e034c5f98a5308ee11f410a8c2f09e607340a0811d186e0b445f3811900461cd4420885725cd04760a08215185e12142a784f311861b2490d84d110b6215c1e288452506213c9ff84d30a2a11bc5e781a311360512069c27b042a30bc61380d3039e13cc08e837106da2f745f7834f1871047610a8c2f184e034c0e784f314a64d4461b86c92b46216c42b8845109e0474609814b0aba30cc61c8181890a13cc2a6820682974d4461b8003184e0854617847902922fbc0a7921b186504765298003184e10a40c08149032a052c3cd40d38c7230e452981c5275a216c42e88450f26047461b821f0346034a08ed3ad10c620349bd8bf7042a30bc61384f326a2047410e421f842a30bc613934318661d8c2798a530d921a8c269874909062fbc9c984112736307210ccbdd06e208740e74215987208542a68c26842b309c61c821f042a073c5298c05047630dc27c8225043108ee10f8121092649e45fb8ec117e64d6210ccbdd0cae1cac4318bef101a57a49bd8be717ee124c10c8c36844b07341b386ab235508560e78c39184e301410a8bf7092613fc61b84f90095087e0e88003024204ec27f8c04842b155410a421d97ba1cac1b58bee842b2d3410a8c2f09e6309a10acb4d042a30dc27c8c26842b1b4c6028ae717e622720c0cc390ad253d40e685390ec60e9c2bd88591112060461b93512dc601241a08bdd17de1c5c1cf41818006073410a8bdd06e2258c0c08be72b6e08661848b4e842b13e400183a70d960d3c5f38bef03021cba101cda70bd656c20f9c03b07fd078647d89d92cfa419a03bc077056106f621480ab086901de15382bf00ed066639d817388d609d20a4c0032511043635282a6817314e42b1810d145e2d4c5a48149168a073c0e4847f168e2d0c5a784110496399cbc48653078a0f445a584f30172216c4318845101a4e449bd8b3d16821ddc1c486f282e3120c396414988fa28ba086c539021a2d041779358821b073c5a9810d16762d2408ec6ab0e5104365a481cf16a64eb45178563021a0dac9c78b3e821b0754480869926a21a6c5a780a10d4613e43a4873f167e36640ac952910ca098c064806f0239015e01d80568217165c54a410584b638b2045c10501de01bc085837101de01bc082810b06de0f8c0e892e504e609ec32a808b0cee25a2045c3e304f601bc00c891d04e619540e8806d020a03bc085836f021a09bc0459727047a1da417181712962052433c89ae82e3006445586b90cb90526a5883eb0292171c1ff414984f609cc32a8677126104361f192e5267a086435a858d0bc20b8ca92846882170744670813b25ca0064669823b05ca0b7409785570abd0416037927681df0064036806f07724ca40e8813b01de00640e8806d00de1bd41dc978113ce4b940dc82af12aa0b8a077c01900de07440a4975700da0ee415781b90dea5e04972827b05da01743f1404793360282001c17301de011c082810b025a07440b880c90e62006444f818503120434aa1827504e65d84374836d0152078497681992e1227c42e1947114de076c0de818b11c6000c22d87c90c9207ac3f584b51a8d06f60508a35037a200caf98bba837b3b140de8a3316ca11dc2d3809c83c305c40c28189021a07446d2859d13050666082810d03a2006497680030d16241c0f78455086a31f40c58b7482e703bc0238105021604b40e8817101921cc400c818503120434aa185970b1e167c989862111c2126c13a82730c5e02a4a3884350006233c12385bc81df04b4082810b0c460bfa023c1e1025a0414085810d03a2006402381f32d9603bc147827304f61cc41b18199019205cc00e8225029e286c9ff8d2517f9011e0968105021604340e880470e622b520f0c1e103e704b400c820303e609ca101c12d00321a6c0f9c06d06c507860f080efa6a204b4082810b03a20064021869b191e0e6c282873106c632e43a2833b11be007407782252cd90786139810b2d9604b40869543020a074400c873106c603240238173003a053c19d8281044a4ffc6928cee83b7) (q (ReplayFast.packedGroup 6 0x4d441a080a318562a749ae8093084214349b193ef1a8502c61689351068209d40588319283633ac4c440b184ea028c058898908fe086453b40b18aaa4d440ea8687149e2fb444085e71802140c08d92ad064a02ca051c0b116562a646b080a3029a309a058cd091ac22a640e680cf0a72000c05187630af62164444810d19ce18e401180b10e5e33341a99438821b2a640e680cf0a72028c3b1857b10c6203400181d1071a04346af816f0a064b946468ac30721043654c81cd019e14e405187630af6218c406810c8147028c4c38ce6825f000c0dd40b19ac21d8c0678539153200640478dfd02ee02c449980a3125e2622067ca99039a04bc67380a31ac205d4047813d0292053c6ac80cf285105d60978ce71ac2000c23c8ccd00460d4c0518a99039a5814a098d58827b04bc67386391ac21d8c00180a3153207340e88019011e05d46fe80c90162086c3c9885d0afa13c409d412f953207343b8812f010a11f40bf8d590a7a15ec431880d027a35820bfc12f010a000c0e8814f032235841a0864d153104be3b8800303a22a64097819f02fe356469f814f2c0a02d40c8808f0c8904be6b08a99039a000c0e889891a1208740418d590a7e04bc66689e706ae1304240412f8a7e357c54c81cd028e04bc405837e843b0e349b1827682ff35843b8800303a22a6400c819f1ab24da40a79605199a06440478dfd02fe0d249c48215818a0d6a0cfcd6115320734a148863101a04f61c98c26825f217c40290610f5e13c46a983d12e6e53b420084830a29043672980d8814704f4595812f191a028c0018a991a12262410c8d5f004611f404281cd1ac2067c2ae8d590e2a13041b292eb021a13dc6668d530e5e1124b9b412f80062a64684847d010a26240ea80192d660dc43a3812f281e01bc1ea419f9ac2028c09e8b2b00062a6468489890432357c011847d010a11e46668353021a32341b8812f032904366b0871715320734ac88e6b25d632cc27887e4814704f45958003153234244c482191abe11f404285391ac214fc6ac814f042a1044b0297810a6223640518c8d0d7e483c086413d827a15546b0413d8046067c68489890432357c10e813c833f0da46b0413d9532024c9a98ccd08fa02144c481c51bf6366c0cf813d1ab21c8c10a84111aa614dc36487af09ee4c9210ec7a310b21e844278a99038a11f44c480851a1208646af96b10f5e13c46a983d12e660854b9b84831a9e356210cc1d526a20b4413a8dd5018a33ac037832a842b08544c4412f9532028c04780191bfa04bc04184f100da357c2ea86e1061a262210ac56d1a11084e5808f12831b07440018195031a1134a7a418180063b7208ac00308f503be5098470819b19e42fc408599e200a6541802919ba07340778d311a661d8c0668c772dc618ac04280950842318c66340cd81de34c41688cab173a0c040148cdd01de34c42498d2b150607345ce8c0d05a232ac066835b04e218e2077c03b0dc600a466e8a831a6604541388d2f1afe35a4606814d1102021429c800308f203bc3f28cc718ee39ac65541158dc600a466e8b9d04ea1ddc60681152d6631dc63e86bf24ba0c3cafa4115981a34cc3718a83010a02ac04a85690842053476a8f0d099a0c243e596a1195500a61098181071a00a42668115042a2d3208ac029099a084c6988a8303960604a6d8809108a0e342b88421119e07440a782732db24ffc0628d2b078a04540644029842606041c6894b0052108427887cb00060744090813a842b1f2cb6c827284270e344f18219173a084c92d880b0f2a2a0c0e5821484330a2413d421595063484266926c84270c141688caa840f26bc37f9354834707443fc86b32e4e0324223844b2631018e109806308810566b998d0481ef000c47b40d99792068c1a080f71782036455c8bb714821c540ac41a384f62f245db80f7178214ec52081cd26a20284454885911123bacbc940f79482036455c81cd03a2000c5db814f179215343b180f7029206342ae808f1746298c38388591056068c5c493510142008c27c8575087e186405884011702237cba741a39482036455c81cd1792053c07b81490aba298c5d1870710c620343238b4e81ef2f241a081a301ee2e220d1c341176e036455c8a4106da2e0438b8159913202840418b9481ef2edc5e4854d14824b5c326935909e62e8c70c8d7b0ada2ef206ccbb7040e2ef40d180a109ea036410a8b8081b3068c0508bb701b22dac35480f7040e2ef427a8a41038a056c775854f1152216c42c883f1112131c241848517922f040ac844e81b3081c5de81a301422edc27a8a4102b62f243af9343178203641b588b12e9e15a4208939b1759068e1038bbd176e13cc10e821916d618ac0d18b88843308745db8207177a13cc0ad8a4117921d8c1b393430d5608645e08843090605660ac87230a664e4c39e85690802104422f8bac843b2e045db8207177a13cc10ac72b1791081e5e48a41042a08740e2872b17022dac5db95e916f2081c24195ab014256dcae081d506d60e6c3a297531c3205345a742078cae215c4279283176e153c52081c52cb62f040ac80d903aa18ac1b587f90142081c351873d0ab503665db854f01b22e2210ecbb70a9e048427c8b95014249e42498d7b1c162e2210ac763176e153c0908a41038a0d9c10a80a10646) (ReplayFast.packedGroup 6 0x6cc38282671206178403a940b0bed0236a24804f08ba017c0018133067a008417e80e102a623dc22e813700be374409982d9059607bc4cd8565011a19a405b91250446474a05bc0b9094602dc6aa84cb21ad02e688e8223238d02de2518d55091e0824111910c811b408480f90151fba0d348134067803a4a7c033808d003902be1418010811b512422e80af0b8e011402f807107f206a4133826104b2059c438811b1b2607f423189d328ea0234325899e815f0114a24845d00be01c41fc81a904ce098412c8167121e07bc4cd84d705ca274c03c8d93011901e62d4802f12560e5c0794067803a512494f845d008a510c02f806700e101d6567845c80cf0fe43f28272803b01d48c09101003a1bc401d917c803b007403a91812a8240240a09100803b01d48c09541201244041118067213a19843718079003a253c49c86850b82198c02e896d007a17342f688770f7a08140f840798ce25d14429401d80ea4604aa090092202088c033909d0dfa188c0f2807901f24ff49fd862d01fe00f400e92310cba57bc2e091650462460a03cc067213a079403c91830b8213540aa4079a202550480482bf00ce4274130905f0dc601d48c082232cfa019c84e826120be0964aa080750cc21efc8c0407580ce1c3484e406780ce19d4ad388dd00ce19d4ad38229029659ba033d1012a8240248c0822301be1b8c03c9183057e02bc7c085730f721fdc05c80b722024604aa09009015e3e042b987b910f21ecc3ee822301be1b8c330807923060afc04c917b00ea44f40cb90cb001a0ad4a26905f0632130c1bc837522fe074c4df817900cd02e61738314816f01e4057954105c6440480491810446037c371866123060afc7c0809922f603c40f7869302c502be06f8079220255048049181044601d489e80af23025504804910100f2460c06f81ef016e1f6c3dc8879057e1b8c111866100ea44f4114917b095245fc3998189155e02e205bc075227a5504199803c815f07bc27880af0ee60e6465c92c309fa2802057c8532dfa25e203cc075227a01e416c86e880f301d489e85c100f20b4c8654079a2024604aa090091f0215cc3dc87f7057a037c3718223062a3e0406d91012302550480485730f6a1df43d9922b24420af401c80750b82037c37182230cc2076471e82eb02c253fc49c961b0c72569c308862109aa10a40d7916f22fa09641d18079292e52044a38237057202dc0a381172b0612dc0e380ae82c3198c2bf40dfa20255048048075227a05842e0846321960a948c082230cc251d48bd868101be374c7c085730f661f746e5828506320f240ad83772962534c13881ae82c34404aa090092302088c4ed80a080eb5504804807523064404124834102c23b940c386750c72569c229917f0e4e06ec61d92f70dde203c8be41bba3061c9c33a899d22fa5a74615418782c23b9403a91832202550480482b704920d044ed81bb085218e44dc8c3b09ae1c9c172818722fd06eeaa0900922020adc8c08223049207b43dc88790f6648ac910807513b6058477291830376112c229916f22fe39b4a4096752196141c10a41bb8c7226e460a416182c25504804807523061e643dd878b0f6648ac01a82490c72008c214950b293e45fc223916f27321904a4b4161aa82402403a91830f321ed43be91010cc619d48c089db044615fa03ad1012a82402415b8249019a4604330822303da1ecc3da92210efa058477280752566160c0dd86630ce219dc2f684070dc652a20ddd541201209240b08ee500ea440415b80cd2302088c0f687b324424acc308823522de00f43dd878b0b8218cc93884292a1645fa03ac1611dca5504804824900ea440415b80cd2302088c0f687bb0f160c6418d90cb1cc63e04267842906821d840e7861d12810586aa0900922020adc0669181044609240f687b3245648841a0803f0c0a45bc736821121960c647318f8102c206ec8bf895125a207ac21494810a0e142410ad64322f507ae1a0869f119617520ddd5412012092488082b7019a460411181ed0f664884302916f1cda432c10883191cc63e040b0815b1126096433083410452114c0dd94b322f64e1c3e64161839e4dc40b0917e83773e04aa09009057a0df20d7c2e9270e417a0cfcc110c7901f603e87a483230fb45c9417f85ca0b8c1b5946e82ef467486f91c3239e41b415487de82eb006406285d91b8505a60f7899b0406135a0aac623191656120a7d313191636a20a6c48d185104e60b2883681db106c1f180ec819b04e406682170bf6180c37f86f904ea046c13281ae8297046c13a40cd803203320a4c14b0cd504f62cf84131c9103362dd94b129aa0334303410da20244347f8877f20a1033e3d5824701ce060a059c27b016302c40418c010162000c02493510682075400c80a30166333c53481cd18b614fc29c855119965814042814f011e37f43ac81690192085466440b38162020c1688ca70162020c00180a326a20d040598bbb147a316c29f8539176a0554b0240b38162020cb718c6b01060124b7182d126a207540f5830104fe1d02058c0a301624d440ea87751456363c13a876d05a22bb41c08341165e316c29c84210a1a02cc1bc8af50a8a1c5c59386cd0c1e18fc3208b1f018a10444578d2d11764d3c29740b3a6ce4da420083f7163d02c613a80b102b6)))) (q (q (ReplayFast.packedGroup 6 0xdc01989f11fae002c7e986ed01f2179c7f184bf1a16253c686967101824dcc71040338062002407c800b1e3a00cc26284c31fae11347f1403385c601dc6354031806e569c65c859b0012002c07c80311fae11347ee8fe300663c74171807709860ea2019c0f9089a3f8c22185c3001600cc25a8c891fc100ce7ed8fe31fba3f4c00586ed006e179c0198fdf122214240598d5a806300240478fe31fba02b401b8cb900623a5c7e9800b0dda02c406a84d705be06240a684b9026e3f8206ac2a12166116c0c4848d0d562aa2058c0f91fba02b4223800b006e179c08c92c31fbe12b40588279131102b600580371e3a0b8c03b84c50751023e004800b097e3f4c01b86ed1fba02cc16d406583de0b6a018c00b0b5a3f4c37680f9015a112c2298fdb1fc612fc1d88811102a48ac43c803100ca3f7c254879d216612247e340659fba3f4c00586ed006e179c019d2c30ea6046450c40319fc6002c2d68fd30dda179c78e82e300ee3ad42548119129e26dc7ef400981f202b401b85c11fba00cc74b84510896114cac28fd71fb63f8c7e3859b1972569c03280090f3a525ca408fdf08ae11642838fd907ce035a004c5af1fc63f6c413922b103a20441da8009076200c4bad8fd9094e02347ef4065806e00cc74b8fdd01f211447eb95a70b5e1704ac28fc708963f6c0568065011e48ac40883b500f65d6a047d49708ae1164a988fd880cb00dc2e086352b0a3f54912835100060b746d440339fba03e4047844d1fae1fa4409877d102248ac2d780331e3a01947ed85c1015a00dc7e9961b2b0a36a42528fc705b23f84a4b94812a3a11642838fb11fb233ec30b408f80ca023c07c803708aa03cca6940658b8200dc03240338b8200dc0328fdd006603547eb87e9102a2134408922b00c2170405680371fa63f6c6ef8fc7292e115cad3961b07d612942648fe10de213ea019c03b00663f7407c8fe101fe11342b88fe281ff3f4c7f086f11fba3f6405680370bce3f5c1ff84bb109607d42658fb10ae23f7c4688cff1fc626b423340f9806e18e2056cdc7006f3f7401d803701ae3f8a01bc037015a19947eb40ad9fa603e421584391fb63a5c056805d0e663c7416e8eb50d7e002a07cc3af006e00642f38fd30cee00ec7f086f101f208847d8805f0dce33d41ff8bf90bc61c14037828b0ad103e601d8fe1171e02844358b9e806f00dc7ee844d1fc600ec06bc5711fc100de06b8e971fba19dc338862f0c6210a43318fd31fae16bc01b87e910261df407c82211f6200ec6298fe10de22c242e6938b259103e6331857f0bde1bb42e6800b080e1bca06bc4510c5e18c400c8fd301ae08847d880f90465035e2288fd7085219c433b805d08a63f8c07f83b110261df42d7844b0c5e18c400c866301ae1d3ca5e85cd1f623f6471d80f92a6103fe25f8dd7001503e64fa803b17f103ceb4c850307f607bc2e386350c46052a078c90f1f32474481191c5013316d404c40e783aa09ea06fc20f1bdd036e5df8c6c81771d9c41c849080eb001c01a800da89201d41fc800c80eb523403a80b98a0602de2e186bb07ca534a046c0e70d5e4b0203ac9d30b86013c993826d1a9201d434286830cfe32e203ac1fb0d3e52a409492ad00ea14bc0aa828111ca0a8a03ac69f288e4f3cba88c97186a55f40eb403593e20072003c01d13e2000600e83f9003a00840008007253e0fc48108007233a012c1fd91cd03c600bc8e78231006a364c77e402f85b200ba003c0070dc613c403a808d05b24f2408a8e4e811b13c4a24899a80eb1014003406781ca04240b44047830205a2017c14f0d7d001e02f84f1000e512405081ef0dce000c09985c705a61d144c285b70831001e16c944902390006010801d000e00042789449001b07bc023400198f2013c16c85c70aee0454000800d1fe2171ca9e400d8b963eec7ee901f05d217cc1f8901480030b6408a85c70aee5124006802f2896019c2d886f12a3a21bc91387e100ea0004b3e82a50119000600080351b920832033c0672341023686e871121ad00be63c83f105b204542e3857709e25234017400da89241442e3804f0aee411c83882d9022a13c437882a509ae4ab40018019022648b4071800d078633942b1400da0d641bc299849f079d001e00e8021000e27c41fc800c80eb2b442c44067a38e1b04871400d8d5a41b40259021239e171c63c82d9022a15dc8e190df054a1f7c1f8919c800f007402781810d2e0074a248007001a0b54199804b0d2e41b44cd90df204202343f99410801b0614a24804f0b9604d40b44007803a0084003811500ea27c2003c01d0042512415082d5000e3fc48128fbb1fba1bb400682e92439001e150944900ce000401a8ecf1d5e3b0c78082e9000e1f0410640678b6a0a84a2481f10f6a1df403390e3208e0b1c85b4067854216d40f887b3289202344f88075087a019a046d1cd20da003402540758d2e0fc41fc81770095019ea24948f28a646748e68231009500be828804b223a448485b842d22190086033801d253e5124010804f08ba0cf402f800300e20234039802f0b8e150424b807504c2046c35d402f80be01c40018133025a04dc46881ff03de266c0bd8e4d005e1d5c2068281183e073c52a81c524da1e3c94180bb17a2099c17e815102722bda046d44908ba000c0998137011a) (ReplayFast.packedGroup 6 0x1842f187b11a764b22019c05b0ed1009e33a84e1004e0f842cc95250032550492c8703033a07540e894a9013e19fa013c4e10032550492c870300c254c40ce81ad03aa0744b93837706f65d0c0b682ec801719dc3388675004e18bc318801903e6002c2f18e2923fd002e3178631003219d401986770ce2009c0f983f300160b5c37985db008a3814acf4045803238141f18cb706621a64176400b804e19d40f9862f0c62006433b8671001638741eb8e7d01221a3cba9400b804e19d40f983f30c5e18c400c8033001619dc338892703ee10a40228077062e0142022c0190c6218bc6df80330cea009c0f983f303ee002c0208133008a0f4c07b80030cee19c4493867501c603841d986fd04e20dec19b834507550116013867503e60fcc096800302660104030862f0c620064019800b0cee19c4b108d8b02ea038c8fd82730b460de434c4033804e19d40f986770ce218bc318801907e601840fc80330b320b5c205840705c6010409984a1025a041c0449620806718c431780270cea19c433b8033003207cc1f98c8b008a07e403086f3131e176ca5482a10852006402781330bba000c09681070cb6391c391856b00a2026c0a48c2300b22a82028c1a70c920284a5b8860809f006417182e5065215ac00b802507c601e2022c0191c0900ce013867503e619dc338862f0c6200646d585e300d61b0c8ff80910e0a04041798201051a1a14b9381b10356111c22584150a6a0ddc16f8e5f05c1009e1fc862f0032322c33a89d3016e4a7c013803300e61144022818d05dd01161fc929f0cea11341d7802100a609cc1fc83f1253e02dc33b86710cea1144317863100320494629805f04ce04bc06f867f009e0bdc3d482fc806702dc33a89d3253e1a64013c3af004e008405083f91335009e1fc802f0b860114914862f0032322c05b802f0cea170c02292290c5e006402886770ce20fc4bc48871004e00cc029c6490ae2238a019cba908ee28f2013c3f100da21c42e18cdf004e00cc24c8096804f060409681330006009c96985d880a300bc02f85c3008a48a43178871003219c433b83f1036a228c629931b009e0b5c19484991671013e0198acf0102009a017c00119fe27c4028803328c200bcad2873b0b86586cb5a95851db2321c02788a505a6250a017c639089a170cb0d80012b4a1cec4f8848b246233fa000c0010c72569c2e186352c361cec00c802f027a13b4233402fa53e18e4228844d0b865614b5a961b003226245498bf308ea013c2ac94d309aa250c169802f006500062e18639077a114422680012416000c6dd81948003170cb0d8639077a1144226873b0032014c0278bf307aa03bc08480e50001014e6d4816f29a5013e39d85c30c72113402984512b0a18d4b0d801900ae48c420e80c3091647c4088804f0302000202bccff020619f471980831549014ea248639089a170cb5a961b0e76014c2868c871459014e2e1873b1972561431c844d08a2014c02b961b0cfa0114b65807f158a262203fc63908a211342e1961b0e765b2c03f8c1b03ce025a03fce33154a140c0f740578032013c0728e5b13122a4c23a8edd0ab2250a029c63908a211342e1958519725ad439d80190066015c0278053004e0fb404686670a5e143433e8a651bca1bbc25182da804f00cc6c9948d004e06644c48a9317e611d42ac867d1c6632243338aa4804f00cca4680570002364ca2480530b864c544e982df0032013c31785b32f120e2c01380ad1ace3a04351807e815b02c405640279b260064a4680a1280225ec4718c8900be009ca2140b18dda084c00c850d03b601b40a940ad8cfa143454f868d031609c4a21407fa91a0f048f286f119124782029c5c30066523402b80011b26274c98a842900a60fc464482df009601fc2b88a0480ff006402f8acf004f368464a8165004d014e019800105be25ac37e82fc800300cc2e1931500ae000402984430066045400c804f0b86000c08983f1004a038c21882fd06b209c4063405793e200ca029c07f14b900ce01982e30002014cb4c89d30cea0fc41fc978902d219c433b80570cca170c00c867507f202b41f8862f089a297c04b840b03aa337c77140ad83de159c183862f13e9015e0f784d7009615c4332844d0eb5014e31c8451089a015c31c844d0e76170cb5a803305c61144ac28053000205f416295c3075e00840ee40538c72114422685c32b0a32e4b5a859b0e7600cc1718001075e0ef40298753136e067a029ca5d058a0084ae187c904722cea019c5c32d320064019873b1272534c31c961b2b0a113422883bd15d2014c2c98193123e09d2029c0332d3218e41de84511272170cb0d94d309aa561439d801907e2075a01bcfbb20e241a44864033ad3202e4b4c86750b86186c00c862f191602da018cebf1cb2574a000c00100ee0a840188da8800300c41508da9291a00c42e183af21660274b9280010332040a018c2a10ce219dc018840729b900c68598077291a0a8408a86650886034404e850d000601da005c6e9198900260048fe50b7219d445b95851fb63f1c00583fb07ea3f747eb8fd9140e09a47d8400b801256747f240099fba00cc0188fd30012002c07c89f11fae00dc22384531fb63a5c3f488111026489c3be82c71f6222547ec8459111e014c4d0408f94da119a01bc0310012)) (q (ReplayFast.packedGroup 6 0x13ea248ee4809b3c0c0108ee50b0a3bf402684c31dfe11346fa404d80423b9401585e703d2013478180210b0a3bf40c88ee4807b03347804037801618e2015c0f5253e33ca014c0291616009c9ac85551a3900a6024800303a2330c68e9779069234442fa80a2804f0d74011401b827e1c5c1aa85590ec613cc2bc935b1086216c42b8859012621143fd87a32856274413e84b1260a21b45f2400b805219d4013800b003600ac6448518805719d4013801b03e500a633a80270036170c0f940278076009c00c802b191600a4318803d0096013c9fb803711d623b4702805f00e20c4402087e511d1013e01e80290c6200ec00c802b191619dc338801b2f1211b412084110886112c22381b90cda375c4b382471a1a30046838a77039a14fc26f90a9049a3c3201ec0290c6200ec00c802b191619dc338801b193900de18488ec805300ec00c802b191619c4013801b19de00a4236819b02b100a600d8671004e33bc236803b0052016c0528df301823c32014c02719de00a400d867108da12bc015803b2e7e146c2e9805b014a37cc3fa86148057009c00d80190c5e05c4677402980365cc2013c6750cee009c027801b0ca611b40dc81ad27fe00640b89789005218c42088063136a27dc34889ef13660a1a014c04f0036194c013846d01864ffc3394027aa82013c00d93ff23f6117400d804f0ca611b40dc801902e25e2422b8663004e10a4318800b0886112c5d9801d007a043401482a10076322c5b94027809e00ac22e801b0ca611b406180bf035a06cc00c81712f12198c013863b13a6170400e803d009a01040e18925040600a40f9813700ce257a015c65308e5009e013802b0b8200ec4cd402b8036013c00c81710c75009e679845d00560284027801b0ca611b405f978929ee17c428d845d003205c422b8c8b04a213546fa85ab121e00740f08027076e32b401b881117ea4052015ccf3009e006cbc486530be2117423681ad036600640b8818f00a2149c0298c8b09aa01340fe802b1be5014e22e80a080a3013c00d97890ca617c422e846d03660064299874d0e36194441985e90aa603c2027c01b003200ec33a9541009e170402887731916549495686d50c5e015cba3805280af06dc22e4053aa82014402e803b0cea006402785c102aa006c3718da3191618bc31083bf00a6422c01e801d2a4a1b3c3318057204a405450e893e80af0074572857f10ee1ef472882a129b9014e01e801d17fe2ff46018433166a326450e83c711e50146273804f807619d40f7899b0036013c1ff8d1f007619d40f7899b14fa340405a8c072a82014466c82711dae02842e781df08ba2c340548ace80a3072c323936124d9013e01d867503de266c1d78021014101367678ef11e023a841188f02805352dc0149024808b0af40af84c31592242a014d4b7127e4052013c01d058637b200dc03b008a006c013800b0ce200a4239812e8053009c00594b3005253aa022c029004e002ca5994eb004e002c01480fb298e006c00c80450b1e1704645804d0ad2033c34c894c809b002c055867512ae154c2b4804e808b009c0058677003618ec3109727035a0e6c9374029804e0f4433a8da30016006ca6394a9005202ac2b48421008a013434c82f6809b531ca388699009e25341a2804d048e48dc19c404f8ffa025476f404d929a0d146328246808b009c0058569298e00642e28deb0c7618840228183048e013404640458b8a18ec3108deb037a0212014c02707b2006400183e30ed1009e00d86752a825aec1f78699008225040138da303820bda013c01b07de5aec02089410d32550421194830032165c6458675082e0bda00dc6752a820cf4338867700a207bc022801b00ae5aec76b804107c606a40139535290634144a294b30c920c740d1841113222d0a013c01b00ae5aec02081a907c601141d6862100c2006401381210ed21fe425083db044e07542c686311c2a1de200dc0450cee018400d96bb00820f8cb9389132a6a1d3401392aa8037013c33f801b072e002ca5994c7008a014433b8671067a0184aa086750032014c1f59727036602fc0cd80a500b615a40d285610051014e90a806f067a4a6409092ab027624b44ba841b000610d421088e3013a51a45c6404f80360e5c00594b300a20cf4030804f06e202ac02983eb00d2138409d8e79086a00a6123802880a7002c027874d298e011433a805103de19dc338801907a25c9c4b0812300de227a027c74d00360e5c138800b298e011433a805103de19dc3388061009e0f44b938961037202fc17a806f124a1f92027c06900de04ec00183b28037002ca59804500a219dc33880612a820064139926f07d604ac027867f00d2006c1bd8273003201bc00d8da114120ddc17682fd02d9013e139954113f20cbc029804f10e60bf2029c27300320dd41bd81270b51011633b867100c2178c9648dab008a015c30b8e3b1b66014c10084e113ba143a022c5e325920064bb7804480af002c01540539b56178c38292c900a20cf40308675112a185c71d8db30016138c10084e12bd20b2c33f89bd0c4e10d40c1802880a319dc33880610cea006402881ff0bc61ec43738395045611ac4d24051867a0184aa086750032139c02e95251916368caf7862f0c4249bc0a782cd0a860dc42b48421086a238c5cf8b7e808b) (q (ReplayFast.packedGroup 6 0x5a2006c011000a00740068379004e00da010c01d001a0044002803b06f200dc02f8021004f4da4286402180820044002800b0076569c65c80cb06f60de400d8db52a8233fc023401d801a0044002800b0076569c65c80cb06f60de400d8db507320e5caa0801d0072135c04e802102ba56cc19480ed02760324149807b0082015c67f8238801b0044002800b0076569c65c80cb06f60de400d8db5006e114c2238173001900760088005001600ecad38cb901960dec1bc801b1b6a3b644cd8c0680370e5c00581ef1c8a377ca7f80ed2afe06cc6cf8274800b009c00d800b000a33fc017803b006e007418e8247025a01040018133020e111c2b180570192248c02640278016569c065803b003607bc65c80112a82009c025803105c60f8c02f8ced072e24f475c4031802201ec00595a7019600ec00d81ef00620012013c00b2b4e032c01d801b03de0014008802700f600c600182db056600fa013c00b2b4e032c01d801b03de00441f181a91a0a1fe41cb827a803b006c005800519fe00bc65c8011007600dc028804300f6041c29482fc8037002c0028cff2b4e32e400880370b8253fc024806308d60072002c00b2b4e032c01d80050dc6534c4cd40058016569c65c8011006e00142e08ddf29fe0124b0d801b011e370c031801d84ee0e6449a976929a5006e008800505b25504b4c801d2d1e002cad380cb0cc253fc3088697068200dc214953100360ed4408922b008a00c49ac802714fe292453586872dc62892013c1cd1122036c01340318016569c65c80491272170401d8539006200f2022cd1f14fa340462d853f07ee35b49f740058016569c065803b2a8207bc022800b2b4e032c01d8037000a010e02f8042800b07bc002844d112d017e00587e504f5010e005954102fe09ea008c00b04f600ec021400d801600ec0f78cff001a266c00840458142117492c805f00b900fe4c08e11138100e63ad8ea323ca1bbc8ef40138f4a1152008c883180d001672b9541121e00140089023204e407c81285ad0ece037444580bb254a141c28488232036524c0064011aa82001448780390022471c8e985b51aa10046aa080050072243c2d88011044644746a89124802316c4aa080050072243c07887830f764a9400891c900d656248e7401180721e0c3dd88170132447400880450019004601f95a52e3200740df91ae800b395c487801100263e647cd8f971e4a02bc2d684a9110a223441a87bd0f0639440028cf3003a124422285091f2101ae8e491d10812056c0af807d0019006600c8e7680630064018400f8032003a034c01902a1019e00c85dc80c7006419a405d8032325202dc01919c9016600c8b6280af006444f4053803224aa028c0190335013600c815280930064419402d86da47cc0164033801609ea014c00b04e9009e05a8d0280373474024801b19ae496c40388891016201442f804d005233fc4738a7b014600642a68a2109e213cc688832307ba00cc585802700a231c4355952e803729ec0e6804d01464d4402b814300b20d046888b0b0a9e3474510801b10b2330c3d1862b18e20d1c0b54049809a028c02980490006330c68e854d00b2335c014834919fe4b5c27884f300b606a446f8d1080b3028c0268d1d0a9a0124661871714f607349a896e300ae0d04b2c8c7080a729ec0e6804d01462c2c02981431a220164638862b1a3a006c6614059809a036418082d11951015e0ea804d014613c42798d110da60a5a029c0a31616153c53d81cd009a335c3b8802911ce33fc01392d716f613c4279880b1a2220140288c7106160362028c019009a56ac0cd8483117234748fe965b1a2d009e66b80271615013602680a31a36014458584f900ae01646388d1d0d461d2466186a100a5016668d8057061e036202bcd1d1a36028c3518051161613e40e493812c2e1d24adb86c718e2330c1178ca880a3346c0518a7b039a015c0288d1d2b6e32a202bcd1b00a2014e654830901b101460e88003023e013e01d813a809b261c66b403d957a390a017c00b005d00d616f895701a500ae001808a80430c941b98325047d003e020860a801b002c13a8ecf001e0034746803b1dfa001caa08ea12d92088c01e400f800e5504750803b1dfa003474684bb1aca20643de8f0312163b3c45a822304d23c02006c25900760034778800f000e0ebc010804100be01c406683fe8043001caa08ea100763bf40068ef11e0612e46b288190f0a096400783af0082017c0388ecf17f21bbc15f82e7130e0c4a007cefd2a823a8475788b5000e5504750820b2bae1f0c26484cb102e3bec6b293cf09723c0a006cecf00763bf4aa08ea1000e01840068f01044604c43788e8d008201c405096c31afa1b9c099812d0236098c0a2400d9d9e00ec77e825902ce550475080070bae545c31c83f508d6197c2148413040e3c0c25c82bf10f622d430682d12679001e0038e8d009a3bf40068f03004200d4750890b0f764a9463f84bd28e6003c07e87b910f21ecc91585b51dca00ac0058ecf0dde045c2c086b1038e1d941b085870e7631ec7798dc7081d00d694f8ee4801b3b9494f80cd1d423c042d88ee5000e3a34015804d1dfa00840058ecf0de20af44c38116800f001c772803500420032026cee528aa3b94026929f1d4101360108ee5009e3c0402680751d19) (ReplayFast.packedGroup 5 0x1800509fe0002002c0010242000c00383f1001a002c002800901ce196a004c0030002001c1ec8011001a00dc004806708a900260018001000e0f640048011001a017400280370016158c00a80bd04e90026006862325a6003a003c00b000632e40008005002200dc274800b001a041c087827b00320754953865b04ea1cc43ab8014800b0044001803b005500060089541001632e401d80030012004c0018005092a00dc00581ef002e0ffc1d784512d3600040158007133604140a640178026000c002849507e20014005802b0ac6091c05181ef0a1a00e45968d6315364e5c61440138016000cad38005092a00cc01b80cd0b8253fc35d80492b0a5b8c2b1850d002e0fc40858012802f002cad38e452592238c2148d4b07fe114400082391b9e2d2a002c037000a000c00d800b04ea4d8cad380170b72007200bc00b19725ad400b8634803b00ecb10401b801632e439d85c32d6a574a00bc6212ba500160058cb9000a005c96184992a82006c17180108037002c65c8005002e4b0c07580a70019001601d801d006e002c65c92c1088e00140d495410a6e24e400d401d806e002c229844700060064096813304ea055c05e85a48037005c01b84472726002c65c855d05c60b9414f837700761f9200bc037088e4e4c00595a70aba005c012801f00b2016c2e085c50e9a004431289fb06ee0e5c00d82e301d2013a00dc107002300ec002c003000a00262dc800b04ea23bcac2811a800b00a400186e9000a002caa080090c464b4c0b4801114ba42cc03b808705f90046aa086e9000a00240b48261006e5b649b1846b088e4aec017800b04f600b465c80cf045a3182004d541006e1ba4002800b00361cec30283ff02d2018400480232bc6031420a827b00220e5c0378052801300dc00d800b0e765504374800502d2111c302801d004202741e5800910c20aa4809903509660192010d5410016006c39d8605006e111c00e86e9000a05a40f784d714ba218401f96d9018a4d8c32f824f12ae09ec69383970732088c02a825f07510076374800502d207bc0258ec50686285c76284b9001606841ef86eb05b5006eaa086e903de0014005816908d62fcc52e8aa5216601dc430807b079635dc7624011801609ec37481ef000a42cc48d803509ae04bc5ea8861049e00fa002c00500220a6c0058cb8802303a4072800d8016039c09d4005800600cc005811f03aa04ec03780e504ea1cc4064806919720a72001c0050016569c0658cb900765504006800303a204ec0ae86e900ee05f40b4400d800a002cad380cb1972004401d954106f60de41cb801b1b6a0084076800d19fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36618 : (runProg 6 (evenMask 217) (s36618,get4 s36618 0) p36618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h68 h72 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7244,(R u1 Z3 1)⟩,⟨Z922,(R Z4648 u126 126),Z922,Z922⟩,⟨Z1871,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1871,Z1871⟩,⟨Z2687,Z6420,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z227 65),Z3831,Z7396,(R u65 Z227 65)⟩,⟨Z1242,(R Z4868 u72 72),Z1242,Z1242⟩,⟨(R Z2053 u36 36),Z5560,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2932 49),Z6700,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,(R (R Z4190 u84 84) u86 86),(R (R Z7645 u92 92) u104 104),Z484⟩,⟨Z1396,(R Z5147 u126 126),Z1396,Z1396⟩,⟨(R u76 Z2278 76),(R Z5766 u36 36),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3109,(R Z7019 u104 104),Z3109,Z3109⟩⟩,⟨⟨Z712,Z4372,(R Z7751 u104 104),Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6056 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7130 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7273 u104 104),(R u65 Z26 65)⟩,⟨Z979,(R (R Z4751 u72 72) u84 84),Z979,Z979⟩,⟨Z1919,(R (R Z5396 u86 86) u126 126),Z1919,Z1919⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6476 u92 92),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z282,Z3877,(R Z7471 u104 104),Z282⟩,⟨Z1288,(R Z4892 u72 72),Z1288,Z1288⟩,⟨Z2138,Z5606,Z2138,Z2138⟩,⟨Z2976,(R Z6910 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4246 u84 84),(R (R Z7669 u92 92) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,Z5166,Z1470,Z1470⟩,⟨Z2329,(R Z5789 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z7042,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4438,(R Z7779 u104 104),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5280 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6128,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z7159,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3716,Z7303,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1071 u86 86),(R (R Z4781 u72 72) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1955,(R Z5447 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2814 63),Z6548,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3994 u72 72),(R Z7577 u92 92),(R u79 Z343 79)⟩,⟨Z1304,(R Z5074 u86 86),Z1304,Z1304⟩,⟨Z2154,(R (R Z5665 u36 36) u106 106),Z2154,Z2154⟩,⟨(R Z3015 u106 106),Z6962,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4288 u86 86) u106 106),Z7692,(R u15 Z622 15)⟩,⟨Z1500,(R (R Z5197 u84 84) u86 86),Z1500,Z1500⟩,⟨(R u48 Z2352 48),(R Z5821 u106 106),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7070 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4508,Z7814,(R u79 Z755 79)⟩,⟨(R Z1762 u106 106),(R Z5304 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6200,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3500,Z7184,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,Z7356,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1156 88),(R Z4820 u72 72),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2002 u47 47),(R Z5535 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2855,Z6616,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),(R Z4122 u84 84),(R Z7614 u104 104),(R u65 Z434 65)⟩,⟨(R Z1337 u92 92),(R Z5105 u36 36),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2229,Z5727,Z2229,Z2229⟩,⟨Z3068,Z6989,Z3068,Z3068⟩⟩,⟨⟨Z690,Z4336,Z7729,Z690⟩,⟨Z1516,(R (R Z5225 u36 36) u84 84),Z1516,Z1516⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5851 u106 106) u126 126),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7112 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4593 u106 106),Z7845,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1811,(R (R Z5339 u86 86) u126 126),Z1811,Z1811⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,Z7222,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7250 u104 104),(R u1 Z7 1)⟩,⟨Z939,(R Z4668 u106 106),Z939,Z939⟩,⟨Z1892,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1892,Z1892⟩,⟨(R Z2696 u84 84),Z6436,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R Z7424 u92 92),(R u65 Z238 65)⟩,⟨Z1262,(R Z4874 u72 72),Z1262,Z1262⟩,⟨Z2089,(R Z5566 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2947 113),Z6890,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z491,(R Z4200 u84 84),(R Z7649 u92 92),Z491⟩,⟨Z1403,(R Z5152 u36 36),Z1403,Z1403⟩,⟨Z2300,(R (R Z5771 u36 36) u106 106),Z2300,Z2300⟩,⟨(R Z3119 u92 92),Z7024,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z716,(R Z4384 u36 36),Z7756,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5265 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2521 49),Z6072,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3375,Z7134,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,Z7278,(R u65 Z30 65)⟩,⟨Z1023,(R Z4760 u72 72),Z1023,Z1023⟩,⟨Z1924,(R (R Z5401 u86 86) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z6496,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3881,Z7479,(R (R Z296 u72 72) u86 86)⟩,⟨Z1292,(R (R Z4903 u72 72) u126 126),Z1292,Z1292⟩,⟨Z2142,(R Z5614 u36 36),Z2142,Z2142⟩,⟨Z2981,Z6916,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z556 79),(R Z4256 u86 86),(R Z7674 u92 92),(R u79 Z556 79)⟩,⟨Z1480,(R Z5173 u106 106),Z1480,Z1480⟩,⟨Z2339,Z5794,Z2339,Z2339⟩,⟨(R Z3198 u54 54),Z7048,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z742 79),Z4452,Z7787,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5285 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6144 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7166,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,Z7326,(R u65 Z67 65)⟩,⟨Z1081,(R (R (R Z4789 u36 36) u72 72) u86 86),Z1081,Z1081⟩,⟨Z1959,(R Z5474 u106 106),Z1959,Z1959⟩,⟨(R u63 Z2823 63),Z6568,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z357,(R Z4004 u72 72),Z7588,Z357⟩,⟨Z1308,(R (R Z5078 u36 36) u86 86),Z1308,Z1308⟩,⟨Z2189,(R Z5680 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z6971 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4304 u86 86),Z7700,(R u79 Z645 79)⟩,⟨Z1504,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1504,Z1504⟩,⟨Z2358,(R Z5827 u126 126),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7095 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4522,(R Z7822 u104 104),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1783,(R (R Z5311 u84 84) u126 126),Z1783,Z1783⟩,⟨(R u113 Z2576 113),Z6216,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3517,(R Z7190 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R Z7363 u104 104),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R (R Z4842 u72 72) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),(R Z5543 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6636 u104 104),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z446 65),Z4132,Z7623,(R u65 Z446 65)⟩,⟨Z1343,(R Z5114 u126 126),Z1343,Z1343⟩,⟨Z2237,(R Z5736 u106 106),Z2237,Z2237⟩,⟨Z3082,Z6996,Z3082,Z3082⟩⟩,⟨⟨Z695,(R Z4344 u106 106),Z7736,Z695⟩,⟨Z1520,(R Z5230 u84 84),Z1520,Z1520⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),(R Z5867 u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7117 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z864,Z4604,Z864,Z864⟩,⟨Z1815,(R Z5352 u86 86),Z1815,Z1815⟩,⟨Z2665,Z6300,Z2665,Z2665⟩,⟨Z3572,(R Z7227 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7254,(R u1 Z18 1)⟩,⟨Z962,Z4688,Z962,Z962⟩,⟨Z1899,(R Z5385 u86 86),Z1899,Z1899⟩,⟨Z2700,Z6448,Z2700,Z2700⟩⟩,⟨⟨Z259,Z3860,(R Z7430 u92 92),Z259⟩,⟨Z1271,(R Z4881 u72 72),Z1271,Z1271⟩,⟨Z2108,(R (R Z5571 u106 106) u126 126),Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6900,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z502,(R Z4210 u84 84),(R Z7656 u92 92),Z502⟩,⟨Z1412,Z5157,Z1412,Z1412⟩,⟨Z2312,(R Z5776 u36 36),Z2312,Z2312⟩,⟨(R Z3123 u92 92),Z7030,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z720,Z4404,Z7762,Z720⟩,⟨Z1629,(R (R Z5269 u36 36) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z6088,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R Z7145 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7283,Z35⟩,⟨Z1044,(R (R Z4770 u72 72) u84 84),Z1044,Z1044⟩,⟨Z1929,(R Z5406 u86 86),Z1929,Z1929⟩,⟨(R u118 Z2791 118),Z6516,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z300,(R Z3910 u86 86),Z7487,Z300⟩,⟨Z1296,(R (R Z5063 u36 36) u84 84),Z1296,Z1296⟩,⟨Z2146,(R Z5633 u106 106),Z2146,Z2146⟩,⟨Z2989,Z6929,Z2989,Z2989⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4266 u86 86),(R Z7679 u92 92),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1491,Z5181,Z1491,Z1491⟩,⟨Z2343,(R Z5800 u106 106),Z2343,Z2343⟩,⟨(R Z3202 u54 54),Z7055,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z747 79),Z4472,(R Z7798 u104 104),(R u79 Z747 79)⟩,⟨(R Z1733 u36 36),(R (R Z5291 u84 84) u126 126),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2545 49),Z6160,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7175,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R (R Z7336 u92 92) u104 104),(R u65 Z71 65)⟩,⟨(R Z1097 u24 24),(R (R Z4793 u72 72) u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u118 Z1969 118),(R (R Z5493 u106 106) u126 126),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z2837 127),Z6584,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4022 u72 72) u106 106),Z7594,(R Z377 u24 24)⟩,⟨Z1323,(R Z5082 u86 86),Z1323,Z1323⟩,⟨(R Z2210 u47 47),(R Z5708 u36 36),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3049 127),(R Z6976 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4312 u86 86) u126 126),(R Z7715 u104 104),(R u79 Z656 79)⟩,⟨Z1508,(R (R Z5206 u84 84) u86 86),Z1508,Z1508⟩,⟨(R u48 Z2362 48),(R Z5838 u106 106),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3255 127),(R Z7100 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4536,(R Z7829 u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1796,(R Z5325 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2598 49),Z6236,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3527,Z7199,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z3794,(R Z7380 u104 104),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨(R u88 Z1217 88),(R (R Z4852 u72 72) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u48 Z2032 48),(R Z5548 u36 36),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6656,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R Z7633 u92 92),(R u65 Z452 65)⟩,⟨Z1381,(R Z5128 u36 36),Z1381,Z1381⟩,⟨Z2242,(R (R Z5754 u36 36) u106 106),Z2242,Z2242⟩,⟨Z3091,(R Z7002 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z703,Z4352,Z7742,Z703⟩,⟨Z1538,(R Z5236 u84 84),Z1538,Z1538⟩,⟨(R u48 Z2465 48),Z5886,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7121 u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z888,(R Z4624 u106 106),Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z5361 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2671 u36 36),Z6316,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3579,(R (R Z7231 u92 92) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7262,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z4708 u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5391 u86 86),Z1911,Z1911⟩,⟨(R u49 Z2718 49),(R Z6464 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z267,Z3873,Z7439,Z267⟩,⟨Z1283,(R (R Z4886 u72 72) u106 106),Z1283,Z1283⟩,⟨(R Z2133 u106 106),(R Z5580 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,(R Z6905 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4228 u84 84) u106 106),(R Z7663 u92 92),(R u15 Z531 15)⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨(R Z2319 u47 47),(R (R Z5782 u36 36) u126 126),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3140 63),Z7037,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4422,(R Z7769 u104 104),(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2531 113),Z6108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z7154 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,Z7289,(R u1 Z43 1)⟩,⟨Z1063,(R (R Z4775 u72 72) u84 84),Z1063,Z1063⟩,⟨Z1937,(R (R Z5416 u86 86) u126 126),Z1937,Z1937⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6536,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z3982 u72 72) u84 84),(R Z7572 u92 92),(R u15 Z318 15)⟩,⟨Z1300,(R Z5070 u84 84),Z1300,Z1300⟩,⟨Z2150,(R Z5656 u106 106),Z2150,Z2150⟩,⟨Z3006,Z6941,Z3006,Z3006⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R Z4280 u86 86),(R Z7686 u92 92),(R u76 (R u68 Z609 68) 76)⟩,⟨Z1495,(R Z5192 u126 126),Z1495,Z1495⟩,⟨Z2348,(R Z5816 u126 126),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7062,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4488 u106 106),Z7804,(R u79 Z751 79)⟩,⟨Z1737,(R (R Z5296 u84 84) u106 106),Z1737,Z1737⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6184,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3493,Z7179,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7342 u92 92),(R u1 Z104 1)⟩,⟨Z1129,(R (R Z4806 u72 72) u106 106),Z1129,Z1129⟩,⟨Z1978,Z5521,Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6600,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4032 u72 72),Z7604,(R u1 Z408 1)⟩,⟨Z1333,(R (R Z5087 u86 86) u126 126),Z1333,Z1333⟩,⟨Z2217,(R Z5715 u36 36),Z2217,Z2217⟩,⟨(R u127 Z3057 127),(R Z6981 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4320,Z7723,(R u79 Z660 79)⟩,⟨Z1512,(R Z5219 u84 84),Z1512,Z1512⟩,⟨Z2367,(R Z5844 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z7108 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4560 u36 36),Z7837,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,(R (R Z5330 u36 36) u86 86),Z1800,Z1800⟩,⟨(R u113 Z2624 113),Z6256,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,Z7218,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,Z7388,(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z4862 u36 36) u72 72),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2040,Z5554,Z2040,Z2040⟩,⟨(R u88 Z2903 88),Z6676,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z480 u12 12),Z4168,(R Z7639 u92 92),(R Z480 u12 12)⟩,⟨(R Z1390 u92 92),(R Z5137 u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2254 48),(R (R Z5761 u36 36) u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3099,Z7013,Z3099,Z3099⟩⟩,⟨⟨Z707,Z4364,Z7747,Z707⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5244 u84 84),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6036,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3317,Z7125,Z3317,Z3317⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4640,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u68 Z1859 68),(R Z5371 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2679,(R Z6404 u92 92),Z2679,Z2679⟩,⟨Z3587,(R Z7235 u92 92),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7245,(R u1 Z4 1)⟩,⟨Z923,(R Z4652 u106 106),Z923,Z923⟩,⟨Z1873,(R (R Z5376 u36 36) u86 86),Z1873,Z1873⟩,⟨Z2690,(R Z6424 u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7411 u92 92),(R u65 Z232 65)⟩,⟨Z1259,(R (R Z4869 u72 72) u106 106),Z1259,Z1259⟩,⟨Z2083,Z5561,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6708,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4194 u84 84),(R Z7646 u92 92),(R Z485 u12 12)⟩,⟨Z1398,(R Z5148 u36 36),Z1398,Z1398⟩,⟨(R u76 Z2288 76),(R (R Z5767 u36 36) u126 126),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3111,(R Z7021 u104 104),Z3111,Z3111⟩⟩,⟨⟨Z713,Z4374,(R Z7753 u104 104),Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5256 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z6060,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7131,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7274 u104 104),(R u65 Z27 65)⟩,⟨Z985,(R (R Z4752 u72 72) u86 86),Z985,Z985⟩,⟨Z1920,(R (R Z5397 u86 86) u106 106),Z1920,Z1920⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6480 u92 92),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z291,Z3878,(R Z7473 u104 104),Z291⟩,⟨Z1289,(R (R Z4897 u72 72) u126 126),Z1289,Z1289⟩,⟨Z2139,(R Z5608 u36 36),Z2139,Z2139⟩,⟨Z2977,Z6912,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4250 u84 84) u126 126),(R (R Z7670 u92 92) u104 104),(R u79 Z550 79)⟩,⟨Z1471,Z5167,Z1471,Z1471⟩,⟨Z2330,Z5790,Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z7043,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4444 u106 106),(R Z7781 u104 104),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5282 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6132,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z7160,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,Z7304,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1072 u86 86),(R (R Z4782 u72 72) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 Z1956 118),(R Z5457 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z2815 63),Z6552,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3998 u72 72),Z7578,(R u79 Z344 79)⟩,⟨Z1305,(R Z5075 u86 86),Z1305,Z1305⟩,⟨Z2155,(R Z5669 u36 36),Z2155,Z2155⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6964 u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4290 u86 86),Z7693,(R u15 Z630 15)⟩,⟨Z1501,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1501,Z1501⟩,⟨Z2353,(R (R Z5822 u106 106) u126 126),Z2353,Z2353⟩,⟨(R u127 Z3248 127),Z7071,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4512 u126 126),(R Z7818 u104 104),(R u79 Z757 79)⟩,⟨(R Z1763 u106 106),(R Z5305 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6204,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3505,Z7185,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7357,(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R Z4823 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,Z5540,Z2016,Z2016⟩,⟨Z2859,Z6620,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),(R Z4126 u86 86),(R Z7615 u104 104),(R u65 Z437 65)⟩,⟨(R Z1338 u92 92),Z5106,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2230,(R Z5731 u126 126),Z2230,Z2230⟩,⟨Z3071,Z6993,Z3071,Z3071⟩⟩,⟨⟨Z691,Z4338,Z7731,Z691⟩,⟨Z1517,(R Z5226 u84 84),Z1517,Z1517⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R Z5852 u106 106) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7113 u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4594 u106 106),Z7847,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,(R Z5341 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2636 113),Z6276,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,Z7223,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7251,(R u1 Z8 1)⟩,⟨Z940,(R (R Z4672 u106 106) u126 126),Z940,Z940⟩,⟨Z1893,(R Z5382 u86 86),Z1893,Z1893⟩,⟨(R Z2697 u84 84),Z6440,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R (R Z7427 u92 92) u104 104),(R u65 Z239 65)⟩,⟨Z1264,(R (R Z4876 u72 72) u106 106),Z1264,Z1264⟩,⟨Z2095,(R Z5567 u106 106),Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z6891,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4202 u84 84),(R Z7651 u92 92),(R u76 Z496 76)⟩,⟨Z1405,(R Z5154 u36 36),Z1405,Z1405⟩,⟨Z2303,(R (R Z5772 u36 36) u106 106),Z2303,Z2303⟩,⟨(R Z3120 u92 92),Z7026,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z717,Z4388,Z7758,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5266 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6076 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z7136,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7279,(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4761 u72 72) u106 106),Z1025,Z1025⟩,⟨Z1925,(R (R (R Z5402 u86 86) u106 106) u126 126),Z1925,Z1925⟩,⟨(R u113 Z2744 113),Z6500,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3882,Z7482,(R (R Z297 u72 72) u86 86)⟩,⟨Z1293,(R (R Z5057 u84 84) u86 86),Z1293,Z1293⟩,⟨Z2143,(R Z5618 u106 106),Z2143,Z2143⟩,⟨Z2984,Z6917,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z557 79),(R Z4258 u86 86),(R Z7675 u92 92),(R u79 Z557 79)⟩,⟨Z1481,(R Z5175 u106 106),Z1481,Z1481⟩,⟨Z2340,(R Z5796 u106 106),Z2340,Z2340⟩,⟨(R Z3199 u54 54),Z7049,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),Z4462,Z7790,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5287 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,Z7331,(R u65 Z68 65)⟩,⟨Z1082,(R (R Z4790 u72 72) u86 86),Z1082,Z1082⟩,⟨(R u118 Z1960 118),(R Z5481 u106 106),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u63 Z2824 63),Z6572,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z368,(R Z4006 u72 72),(R Z7590 u104 104),Z368⟩,⟨Z1320,(R Z5079 u86 86),Z1320,Z1320⟩,⟨Z2191,(R Z5688 u106 106),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z6972 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4306 u86 86),Z7707,(R u79 Z646 79)⟩,⟨Z1505,(R (R Z5202 u84 84) u86 86),Z1505,Z1505⟩,⟨(R u48 Z2359 48),(R Z5831 u126 126),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3252 127),Z7096,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4524,(R Z7823 u104 104),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),(R (R Z5312 u84 84) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2577 113),Z6220,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3521,(R Z7195 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R Z7377 u104 104),(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),(R (R Z4849 u36 36) u72 72),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2027 u104 104),(R (R Z5544 u36 36) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6640 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z447 65),Z4134,Z7626,(R u65 Z447 65)⟩,⟨Z1344,Z5118,Z1344,Z1344⟩,⟨Z2238,(R (R Z5737 u106 106) u126 126),Z2238,Z2238⟩,⟨Z3085,Z6997,Z3085,Z3085⟩⟩,⟨⟨Z696,Z4346,Z7737,Z696⟩,⟨Z1527,(R Z5232 u84 84),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5868 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),Z7118,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z875,Z4616,Z875,Z875⟩,⟨Z1817,(R (R Z5353 u36 36) u86 86),Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R Z6304 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,(R Z7228 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7256,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4692 u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,(R Z5387 u86 86),Z1900,Z1900⟩,⟨(R u49 Z2712 49),(R Z6452 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z261,Z3861,(R Z7431 u92 92),Z261⟩,⟨Z1273,(R (R Z4882 u72 72) u126 126),Z1273,Z1273⟩,⟨Z2122,Z5574,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6901,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4214 u36 36) u84 84),(R Z7657 u92 92),(R Z510 u106 106)⟩,⟨(R Z1417 u12 12),(R Z5158 u106 106),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R Z2316 u47 47),(R Z5777 u36 36),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3124,Z7031,Z3124,Z3124⟩⟩,⟨⟨Z721,Z4414,Z7763,Z721⟩,⟨(R Z1630 u24 24),(R (R (R Z5270 u36 36) u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),Z6092,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,Z7146,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,Z7284,(R u1 Z40 1)⟩,⟨Z1046,(R (R Z4771 u72 72) u84 84),Z1046,Z1046⟩,⟨Z1931,(R Z5409 u86 86),Z1931,Z1931⟩,⟨(R (R u118 Z2800 118) u126 126),Z6520,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z3923,(R Z7567 u92 92),(R u15 Z308 15)⟩,⟨Z1297,(R Z5064 u84 84),Z1297,Z1297⟩,⟨Z2147,(R Z5635 u106 106),Z2147,Z2147⟩,⟨Z2990,Z6933,Z2990,Z2990⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4272 u86 86),(R Z7681 u92 92),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1492,Z5184,Z1492,Z1492⟩,⟨Z2344,(R (R Z5801 u106 106) u126 126),Z2344,Z2344⟩,⟨(R Z3203 u54 54),(R Z7056 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z748 79),Z4480,(R Z7799 u104 104),(R u79 Z748 79)⟩,⟨(R Z1734 u36 36),(R (R Z5292 u84 84) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7176 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7338 u92 92),Z88⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z4796 u72 72) u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u118 Z1970 118),Z5510,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z2840 127),Z6588,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z4024 u72 72) u106 106),Z7596,(R (R Z378 u4 4) u24 24)⟩,⟨Z1324,(R Z5083 u86 86),Z1324,Z1324⟩,⟨(R Z2212 u47 47),(R Z5709 u36 36),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3050 127),(R Z6977 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4314,(R Z7717 u104 104),(R u79 Z657 79)⟩,⟨Z1509,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1509,Z1509⟩,⟨(R u48 Z2363 48),(R Z5840 u106 106),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3256 127),Z7101,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4544,(R Z7831 u104 104),(R u79 Z787 79)⟩,⟨Z1797,(R Z5327 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3531,(R Z7215 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3797,(R Z7382 u104 104),Z194⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R (R Z4859 u36 36) u72 72),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨Z2034,(R Z5549 u36 36),Z2034,Z2034⟩,⟨(R u88 Z2892 88),Z6660,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z455,Z4148,(R (R Z7636 u92 92) u104 104),Z455⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨(R u48 Z2243 48),(R Z5758 u36 36),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3092,(R Z7009 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z704,Z4358,Z7743,Z704⟩,⟨(R Z1547 u86 86),(R (R Z5237 u36 36) u84 84),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u48 Z2471 48),Z5914,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u127 Z3295 127),Z7122,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z889,Z4628,Z889,Z889⟩,⟨(R u68 Z1853 68),(R (R Z5362 u86 86) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2672 u36 36),Z6328,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3581,(R Z7232 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7265 u104 104),(R u65 Z23 65)⟩,⟨Z969,Z4724,Z969,Z969⟩,⟨Z1912,(R Z5392 u86 86),Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R (R Z6468 u92 92) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z269,Z3874,Z7440,Z269⟩,⟨Z1285,(R (R Z4887 u72 72) u106 106),Z1285,Z1285⟩,⟨(R Z2134 u106 106),Z5584,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,Z6906,Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4232 u84 84),(R Z7664 u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,Z5163,Z1452,Z1452⟩,⟨Z2326,(R Z5786 u36 36),Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z7038,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4424,(R Z7776 u104 104),(R u15 Z727 15)⟩,⟨(R Z1655 u92 92),(R Z5277 u84 84),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2532 113),Z6112,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R Z7155 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,Z7291,(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4776 u72 72) u84 84),Z1064,Z1064⟩,⟨Z1939,(R (R Z5417 u86 86) u126 126),Z1939,Z1939⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6540,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3986 u72 72) u86 86),(R Z7573 u92 92),(R u15 Z320 15)⟩,⟨Z1301,(R Z5071 u84 84),Z1301,Z1301⟩,⟨Z2151,Z5661,Z2151,Z2151⟩,⟨(R (R Z3012 u106 106) u126 126),Z6942,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4282 u86 86),Z7688,(R (R u76 Z614 76) u92 92)⟩,⟨Z1496,(R (R Z5194 u84 84) u86 86),Z1496,Z1496⟩,⟨(R u48 Z2349 48),(R Z5817 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3237 63),Z7065,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4492,Z7807,(R u79 Z752 79)⟩,⟨Z1750,(R (R (R Z5297 u84 84) u106 106) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2569 113),(R Z6188 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,(R Z7181 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3760,Z7348,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1150 u24 24),(R (R Z4816 u36 36) u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1980,Z5530,Z1980,Z1980⟩,⟨(R u127 Z2849 127),(R Z6604 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4044 u72 72),Z7611,(R u1 Z414 1)⟩,⟨Z1334,Z5093,Z1334,Z1334⟩,⟨Z2218,Z5717,Z2218,Z2218⟩,⟨(R u127 Z3061 127),(R Z6985 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4322,Z7724,Z671⟩,⟨Z1513,(R Z5220 u84 84),Z1513,Z1513⟩,⟨Z2368,(R Z5845 u106 106),Z2368,Z2368⟩,⟨(R u127 Z3261 127),(R Z7109 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4564 u36 36) u106 106),Z7839,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R (R Z5333 u86 86) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6260,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,Z7219,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,Z7389,(R u65 Z221 65)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R (R Z4865 u36 36) u72 72),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨(R u48 Z2044 48),Z5557,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2912,Z6680,Z2912,Z2912⟩⟩,⟨⟨(R Z481 u12 12),Z4172,(R Z7640 u92 92),(R Z481 u12 12)⟩,⟨(R Z1392 u92 92),Z5139,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5762 u36 36),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3100,(R Z7016 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z708,(R Z4366 u126 126),(R Z7748 u104 104),Z708⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5245 u84 84),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6040,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3318,Z7127,Z3318,Z3318⟩⟩,⟨⟨(R Z914 u84 84),Z4642,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u68 Z1860 68),(R (R Z5372 u86 86) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,Z6408,Z2681,Z2681⟩,⟨Z3589,(R Z7237 u92 92),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7247,(R u1 Z5 1)⟩,⟨Z924,(R Z4656 u106 106),Z924,Z924⟩,⟨Z1885,(R (R Z5379 u36 36) u86 86),Z1885,Z1885⟩,⟨Z2694,Z6428,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7417,(R u65 Z233 65)⟩,⟨Z1260,(R Z4870 u72 72),Z1260,Z1260⟩,⟨Z2084,Z5563,Z2084,Z2084⟩,⟨(R u113 Z2943 113),Z6888,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4196 u84 84),(R Z7647 u92 92),(R u76 Z486 76)⟩,⟨Z1399,(R (R Z5150 u36 36) u106 106),Z1399,Z1399⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5768 u36 36) u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3114,Z7022,Z3114,Z3114⟩⟩,⟨⟨Z714,Z4376,Z7754,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5258 u36 36) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),Z6064,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z7132,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7275 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z991 u4 4) u24 24),(R (R Z4758 u36 36) u72 72),(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,⟨Z1922,(R (R Z5398 u86 86) u106 106),Z1922,Z1922⟩,⟨(R u113 Z2738 113),(R Z6484 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3879,Z7475,(R (R Z294 u72 72) u86 86)⟩,⟨Z1290,(R Z4901 u72 72),Z1290,Z1290⟩,⟨Z2140,(R Z5609 u36 36),Z2140,Z2140⟩,⟨Z2978,Z6913,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4252 u84 84) u126 126),(R (R Z7672 u92 92) u104 104),(R u79 Z551 79)⟩,⟨Z1478,Z5169,Z1478,Z1478⟩,⟨Z2331,Z5791,Z2331,Z2331⟩,⟨(R Z3175 u126 126),(R Z7046 u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z738 15),Z4448,Z7782,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5283 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6136,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z7162,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R Z7320 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1074 u86 86),(R (R (R Z4783 u72 72) u84 84) u126 126),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1957,(R Z5464 u36 36),Z1957,Z1957⟩,⟨(R u63 Z2820 63),Z6556,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4000 u72 72),Z7582,(R u79 Z346 79)⟩,⟨Z1306,(R Z5076 u86 86),Z1306,Z1306⟩,⟨Z2156,(R (R Z5671 u36 36) u126 126),Z2156,Z2156⟩,⟨(R (R Z3017 u106 106) u126 126),Z6965,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4292 u86 86),Z7696,(R u15 Z632 15)⟩,⟨Z1502,(R (R Z5199 u84 84) u86 86),Z1502,Z1502⟩,⟨Z2354,Z5825,Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z7079,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4516 u36 36),(R Z7819 u104 104),(R u15 Z760 15)⟩,⟨Z1765,(R (R Z5306 u84 84) u126 126),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6208 u104 104),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3508,Z7187,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7359,(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),(R Z4824 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2019,(R Z5541 u126 126),Z2019,Z2019⟩,⟨Z2876,Z6628,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z440 65),(R Z4128 u86 86),(R Z7617 u104 104),(R u65 Z440 65)⟩,⟨(R Z1340 u92 92),(R Z5108 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2235,(R Z5733 u106 106),Z2235,Z2235⟩,⟨Z3073,(R Z6994 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z692,Z4340,(R Z7734 u104 104),Z692⟩,⟨Z1518,(R Z5227 u84 84),Z1518,Z1518⟩,⟨(R (R Z2398 u112 112) u126 126),Z5855,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨(R u63 Z3268 63),(R Z7114 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4596 u106 106),Z7850,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,(R (R Z5342 u36 36) u86 86),Z1813,Z1813⟩,⟨Z2645,Z6280,Z2645,Z2645⟩,⟨Z3560,Z7224,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,Z7252,(R u1 Z9 1)⟩,⟨Z941,Z4676,Z941,Z941⟩,⟨Z1894,(R (R Z5383 u86 86) u106 106),Z1894,Z1894⟩,⟨(R Z2698 u84 84),Z6445,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z244,Z3849,(R Z7428 u92 92),Z244⟩,⟨Z1265,(R Z4877 u72 72),Z1265,Z1265⟩,⟨Z2096,(R Z5569 u106 106),Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6894 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4206 u84 84),(R (R Z7653 u92 92) u104 104),(R u76 Z497 76)⟩,⟨Z1407,(R Z5155 u36 36),Z1407,Z1407⟩,⟨Z2304,(R (R (R Z5773 u36 36) u106 106) u126 126),Z2304,Z2304⟩,⟨(R Z3121 u92 92),Z7027,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z718,(R Z4396 u106 106),Z7759,Z718⟩,⟨Z1606,(R (R Z5267 u84 84) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z6080,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7139,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7280,(R u65 Z32 65)⟩,⟨Z1027,(R Z4765 u72 72),Z1027,Z1027⟩,⟨Z1926,(R Z5403 u86 86),Z1926,Z1926⟩,⟨(R u113 Z2745 113),(R Z6508 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3885,Z7483,(R Z298 u86 86)⟩,⟨Z1294,(R Z5059 u84 84),Z1294,Z1294⟩,⟨Z2144,Z5620,Z2144,Z2144⟩,⟨Z2986,(R Z6920 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4260 u86 86),(R Z7677 u92 92),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1482,(R Z5176 u106 106),Z1482,Z1482⟩,⟨Z2341,(R Z5797 u106 106),Z2341,Z2341⟩,⟨Z3200,Z7050,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),(R Z4466 u126 126),Z7793,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6152,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,Z7171,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R Z7332 u92 92),(R u65 Z69 65)⟩,⟨Z1084,(R (R Z4791 u72 72) u86 86),Z1084,Z1084⟩,⟨(R u118 Z1967 118),(R Z5488 u106 106),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u63 Z2826 63),(R Z6576 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4008 u72 72),Z7591,(R (R Z374 u4 4) u24 24)⟩,⟨Z1321,(R Z5080 u86 86),Z1321,Z1321⟩,⟨Z2197,(R Z5690 u106 106),Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R Z6974 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4308 u86 86),(R Z7713 u104 104),(R u79 Z647 79)⟩,⟨Z1506,(R (R Z5203 u84 84) u86 86),Z1506,Z1506⟩,⟨(R u48 Z2360 48),Z5835,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4528 u106 106),(R Z7824 u104 104),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1788 u36 36),(R (R Z5320 u86 86) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2594,Z6224,Z2594,Z2594⟩,⟨Z3522,Z7197,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3774,(R Z7378 u104 104),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1171,(R Z4850 u72 72),Z1171,Z1171⟩,⟨(R Z2028 u104 104),(R Z5545 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),(R Z6644 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z4138,Z7629,(R u65 Z449 65)⟩,⟨Z1364,(R Z5120 u106 106),Z1364,Z1364⟩,⟨Z2240,(R Z5746 u126 126),Z2240,Z2240⟩,⟨Z3086,Z6998,Z3086,Z3086⟩⟩,⟨⟨Z697,Z4348,Z7740,Z697⟩,⟨Z1529,(R Z5233 u84 84),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5872 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7119,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z886,(R Z4620 u126 126),Z886,Z886⟩,⟨Z1846,(R (R Z5356 u86 86) u106 106),Z1846,Z1846⟩,⟨Z2669,Z6308,Z2669,Z2669⟩,⟨Z3577,(R Z7229 u92 92),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7258 u104 104),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),Z4700,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,(R Z5388 u86 86),Z1901,Z1901⟩,⟨(R u49 Z2713 49),(R Z6456 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z262,Z3866,(R Z7433 u92 92),Z262⟩,⟨Z1280,(R (R Z4883 u72 72) u106 106),Z1280,Z1280⟩,⟨(R Z2130 u106 106),Z5575,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,Z6902,Z2961,Z2961⟩⟩,⟨⟨Z512,(R Z4222 u84 84),(R (R Z7660 u92 92) u104 104),Z512⟩,⟨(R Z1418 u12 12),Z5159,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2317 u47 47),(R (R Z5778 u36 36) u126 126),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3127 63),Z7033,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z722,Z4416,Z7765,Z722⟩,⟨(R Z1631 u24 24),(R (R Z5274 u36 36) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2529 113),Z6100,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,Z7151,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,Z7286,(R u1 Z41 1)⟩,⟨Z1048,(R (R Z4772 u72 72) u84 84),Z1048,Z1048⟩,⟨Z1933,(R (R Z5411 u86 86) u126 126),Z1933,Z1933⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6524,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3946 u106 106),(R Z7568 u92 92),(R u15 Z309 15)⟩,⟨Z1298,(R (R Z5066 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2148,(R Z5636 u106 106),Z2148,Z2148⟩,⟨Z2991,(R Z6934 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4274 u36 36) u86 86),(R Z7682 u92 92),(R u76 Z604 76)⟩,⟨Z1493,(R Z5186 u126 126),Z1493,Z1493⟩,⟨Z2345,Z5805,Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z7057,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4482,(R Z7800 u104 104),(R u79 Z749 79)⟩,⟨(R Z1735 u36 36),(R (R Z5293 u84 84) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2550 49),Z6172,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7177,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7339 u92 92),(R u1 Z101 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4797 u72 72) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z1972 u104 104),(R Z5514 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2841 127),Z6592,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4028 u72 72),Z7597,(R (R Z379 u4 4) u24 24)⟩,⟨Z1331,(R Z5085 u86 86),Z1331,Z1331⟩,⟨(R Z2214 u47 47),(R (R Z5710 u36 36) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3051 127),(R Z6978 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4316,Z7719,(R u79 Z658 79)⟩,⟨Z1510,(R Z5208 u84 84),Z1510,Z1510⟩,⟨(R u48 Z2364 48),(R Z5841 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4548,Z7833,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1798,(R Z5328 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2622 113),(R Z6248 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3533,Z7216,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3799,Z7385,(R u1 Z200 1)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R (R Z4860 u36 36) u72 72),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R u48 Z2038 48),(R (R Z5550 u36 36) u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6664,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z459,Z4154,(R Z7637 u92 92),Z459⟩,⟨(R Z1388 u92 92),(R Z5131 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,(R Z5759 u36 36),Z2245,Z2245⟩,⟨Z3094,Z7011,Z3094,Z3094⟩⟩,⟨⟨Z705,Z4360,Z7744,Z705⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5238 u84 84),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z5938,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3297 127),Z7123,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4630,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u68 Z1854 68),(R (R Z5366 u86 86) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2673 u36 36),Z6336,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3582,(R Z7233 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7267,(R u65 Z24 65)⟩,⟨Z972,(R Z4728 u126 126),Z972,Z972⟩,⟨Z1913,(R Z5394 u86 86),Z1913,Z1913⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6472 u92 92),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z270,Z3875,(R Z7446 u104 104),Z270⟩,⟨Z1286,(R (R (R Z4888 u72 72) u106 106) u126 126),Z1286,Z1286⟩,⟨Z2135,(R Z5586 u126 126),Z2135,Z2135⟩,⟨Z2969,Z6907,Z2969,Z2969⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4234 u84 84),(R (R Z7667 u92 92) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1456,(R Z5164 u126 126),Z1456,Z1456⟩,⟨Z2327,(R (R Z5787 u36 36) u126 126),Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z7040,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4428,(R Z7777 u104 104),(R u15 Z728 15)⟩,⟨Z1659,(R (R Z5278 u84 84) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z6120,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7157 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7295 u92 92),(R u1 Z45 1)⟩,⟨Z1065,(R (R (R Z4777 u72 72) u84 84) u106 106),Z1065,Z1065⟩,⟨Z1942,(R Z5424 u106 106),Z1942,Z1942⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z6541 u104 104),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3988 u72 72) u86 86),(R Z7574 u92 92),(R u79 Z340 79)⟩,⟨Z1302,(R (R Z5072 u84 84) u126 126),Z1302,Z1302⟩,⟨Z2152,(R Z5662 u126 126),Z2152,Z2152⟩,⟨(R Z3013 u126 126),(R Z6959 u92 92),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z618,(R Z4284 u86 86),(R Z7690 u104 104),Z618⟩,⟨Z1497,(R (R Z5195 u84 84) u86 86),Z1497,Z1497⟩,⟨(R u48 Z2350 48),(R Z5818 u106 106),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3238 63),Z7067,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4496,Z7808,(R u79 Z753 79)⟩,⟨Z1751,(R Z5300 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2570 113),Z6192,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,Z7182,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3761,Z7350,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1153 u24 24),(R Z4818 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1989,(R Z5531 u126 126),Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z6608,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4046 u72 72) u126 126),(R Z7612 u104 104),(R u1 Z415 1)⟩,⟨(R Z1335 u92 92),(R Z5095 u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2219,(R Z5718 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z6987,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4328,Z7726,Z688⟩,⟨Z1514,(R Z5222 u84 84),Z1514,Z1514⟩,⟨Z2383,(R (R Z5846 u106 106) u126 126),Z2383,Z2383⟩,⟨(R u127 Z3263 127),(R Z7110 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4568 u36 36),Z7841,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5337 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6264,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R Z7220 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,Z7391,(R u65 Z225 65)⟩,⟨Z1235,(R (R Z4866 u36 36) u72 72),Z1235,Z1235⟩,⟨(R u48 Z2045 48),(R Z5558 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2920 49),Z6688,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z482 u12 12),Z4184,(R Z7642 u92 92),(R Z482 u12 12)⟩,⟨Z1393,(R Z5141 u106 106),Z1393,Z1393⟩,⟨Z2276,(R Z5763 u36 36),Z2276,Z2276⟩,⟨Z3105,(R Z7017 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z710,(R Z4368 u126 126),(R Z7749 u104 104),Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5248 u36 36) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6044,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3320,Z7128,Z3320,Z3320⟩⟩,⟨⟨(R Z915 u86 86),Z4644,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1864 68),(R (R Z5373 u36 36) u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2684,Z6412,Z2684,Z2684⟩,⟨Z3591,(R Z7241 u104 104),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7249,(R u1 Z6 1)⟩,⟨Z937,(R Z4664 u106 106),Z937,Z937⟩,⟨Z1886,(R (R Z5380 u36 36) u86 86),Z1886,Z1886⟩,⟨(R Z2695 u84 84),Z6432,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,Z7422,(R u65 Z237 65)⟩,⟨Z1261,(R Z4873 u72 72),Z1261,Z1261⟩,⟨Z2086,Z5564,Z2086,Z2086⟩,⟨(R u113 Z2946 113),(R Z6889 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4198 u84 84),(R Z7648 u92 92),(R u76 Z488 76)⟩,⟨Z1401,(R Z5151 u36 36),Z1401,Z1401⟩,⟨Z2295,(R (R Z5769 u36 36) u106 106),Z2295,Z2295⟩,⟨Z3118,Z7023,Z3118,Z3118⟩⟩,⟨⟨Z715,Z4380,Z7755,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5261 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),Z6068,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3335,Z7133,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7277 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z995 u4 4) u24 24),(R Z4759 u72 72),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1923,(R (R Z5400 u86 86) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R Z6492 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3880,Z7476,(R Z295 u72 72)⟩,⟨Z1291,(R (R Z4902 u72 72) u126 126),Z1291,Z1291⟩,⟨Z2141,(R (R Z5610 u36 36) u106 106),Z2141,Z2141⟩,⟨Z2979,Z6914,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z555 79),(R Z4254 u86 86),(R Z7673 u92 92),(R u79 Z555 79)⟩,⟨Z1479,(R Z5172 u106 106),Z1479,Z1479⟩,⟨Z2338,Z5793,Z2338,Z2338⟩,⟨Z3196,Z7047,Z3196,Z3196⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4450,Z7786,(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5284 u84 84) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7163,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R Z7325 u104 104),(R u65 Z66 65)⟩,⟨Z1075,(R (R Z4785 u72 72) u86 86),Z1075,Z1075⟩,⟨(R u118 Z1958 118),(R (R Z5466 u36 36) u106 106),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z2821 63),Z6560,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4002 u72 72),Z7587,(R Z349 u72 72)⟩,⟨Z1307,(R Z5077 u86 86),Z1307,Z1307⟩,⟨Z2159,(R Z5673 u106 106),Z2159,Z2159⟩,⟨Z3018,Z6970,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),(R Z4296 u86 86),(R Z7698 u104 104),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5200 u84 84) u86 86),Z1503,Z1503⟩,⟨Z2355,Z5826,Z2355,Z2355⟩,⟨(R u127 Z3250 127),Z7081,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4520,(R Z7820 u104 104),(R u15 Z761 15)⟩,⟨Z1782,(R Z5310 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2575 113),Z6212,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3512,Z7189,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7361,(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R (R Z4828 u36 36) u72 72),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),(R Z5542 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2880 u54 54),(R Z6632 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,Z7622,(R u65 Z441 65)⟩,⟨Z1341,Z5113,Z1341,Z1341⟩,⟨Z2236,(R Z5735 u106 106),Z2236,Z2236⟩,⟨Z3080,Z6995,Z3080,Z3080⟩⟩,⟨⟨Z694,(R Z4342 u106 106),Z7735,Z694⟩,⟨Z1519,(R (R Z5228 u84 84) u106 106),Z1519,Z1519⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z5856 u126 126),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 Z3269 63),(R Z7115 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4600,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,(R Z5349 u86 86),Z1814,Z1814⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3561,Z7226,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7253,(R u1 Z12 1)⟩,⟨Z961,Z4684,Z961,Z961⟩,⟨Z1896,(R Z5384 u86 86),Z1896,Z1896⟩,⟨(R Z2699 u84 84),Z6446,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z247,Z3854,(R Z7429 u92 92),Z247⟩,⟨Z1267,(R Z4880 u72 72),Z1267,Z1267⟩,⟨Z2107,(R Z5570 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z6898,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4208 u84 84),(R Z7655 u92 92),(R u76 Z499 76)⟩,⟨Z1409,(R (R Z5156 u36 36) u126 126),Z1409,Z1409⟩,⟨Z2305,(R Z5774 u36 36),Z2305,Z2305⟩,⟨(R Z3122 u92 92),Z7028,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z719,Z4400,Z7760,Z719⟩,⟨(R Z1628 u24 24),(R (R Z5268 u36 36) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2526 113),Z6084,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,Z7144,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7282,(R u65 Z34 65)⟩,⟨Z1038,(R (R (R Z4768 u72 72) u84 84) u86 86),Z1038,Z1038⟩,⟨Z1928,(R Z5405 u86 86),Z1928,Z1928⟩,⟨(R u118 Z2782 118),Z6512,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3886,Z7485,(R (R Z299 u72 72) u86 86)⟩,⟨Z1295,(R Z5062 u84 84),Z1295,Z1295⟩,⟨Z2145,Z5627,Z2145,Z2145⟩,⟨Z2988,(R Z6925 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z595 76),(R Z4262 u86 86),(R Z7678 u92 92),(R u76 Z595 76)⟩,⟨Z1483,(R (R Z5177 u106 106) u126 126),Z1483,Z1483⟩,⟨Z2342,(R Z5799 u106 106),Z2342,Z2342⟩,⟨(R Z3201 u54 54),Z7052,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4468 u126 126),(R Z7797 u104 104),(R u79 Z746 79)⟩,⟨Z1712,(R Z5290 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,Z7173,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7333 u92 92),(R u65 Z70 65)⟩,⟨Z1093,(R (R (R Z4792 u72 72) u86 86) u106 106),Z1093,Z1093⟩,⟨Z1968,(R Z5492 u106 106),Z1968,Z1968⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4020 u72 72),Z7592,(R (R Z376 u4 4) u24 24)⟩,⟨Z1322,(R (R Z5081 u86 86) u106 106),Z1322,Z1322⟩,⟨Z2198,(R (R Z5692 u106 106) u126 126),Z2198,Z2198⟩,⟨(R u127 Z3045 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4310 u86 86) u126 126),(R Z7714 u104 104),(R u79 Z648 79)⟩,⟨Z1507,(R (R Z5205 u84 84) u86 86),Z1507,Z1507⟩,⟨(R u48 Z2361 48),(R Z5836 u126 126),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3254 127),Z7098,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4532,(R Z7826 u104 104),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1789 u36 36),(R Z5324 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),Z6232,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3793,(R Z7379 u104 104),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1181,(R Z4851 u72 72),Z1181,Z1181⟩,⟨Z2029,(R Z5546 u36 36),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6652 u104 104),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,Z7631,(R u65 Z450 65)⟩,⟨Z1366,Z5127,Z1366,Z1366⟩,⟨Z2241,(R Z5753 u36 36),Z2241,Z2241⟩,⟨Z3087,Z7000,Z3087,Z3087⟩⟩,⟨⟨Z702,Z4350,(R Z7741 u104 104),Z702⟩,⟨Z1532,(R (R Z5234 u84 84) u126 126),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5882,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z7120,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z887,(R Z4622 u106 106),Z887,Z887⟩,⟨Z1847,(R Z5360 u86 86),Z1847,Z1847⟩,⟨(R Z2670 u36 36),Z6312,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3578,(R Z7230 u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7260,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4704,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1906,(R (R Z5390 u86 86) u106 106),Z1906,Z1906⟩,⟨(R u49 Z2717 49),(R Z6460 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z263,Z3868,(R Z7437 u104 104),Z263⟩,⟨Z1282,(R (R Z4884 u72 72) u106 106),Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z5579,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,Z6904,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4226 u84 84) u106 106),(R Z7662 u92 92),(R u15 Z525 15)⟩,⟨(R Z1420 u12 12),Z5160,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R Z2318 u47 47),(R Z5780 u36 36),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3128 63),Z7035,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z723,(R Z4420 u126 126),Z7767,Z723⟩,⟨(R u88 Z1646 88),(R (R Z5275 u36 36) u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2530 113),Z6104,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z7152 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,Z7287,(R u1 Z42 1)⟩,⟨Z1049,(R (R (R Z4774 u36 36) u72 72) u84 84),Z1049,Z1049⟩,⟨Z1935,(R Z5415 u86 86),Z1935,Z1935⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6532,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3970 u126 126),(R (R Z7571 u92 92) u104 104),(R u15 Z315 15)⟩,⟨Z1299,(R Z5067 u84 84),Z1299,Z1299⟩,⟨Z2149,(R (R Z5637 u106 106) u126 126),Z2149,Z2149⟩,⟨Z2995,(R Z6939 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R (R Z4276 u36 36) u86 86),(R Z7684 u92 92),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1494,(R Z5191 u126 126),Z1494,Z1494⟩,⟨Z2347,(R Z5810 u126 126),Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z7058,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4484,(R Z7802 u104 104),(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),(R (R Z5295 u84 84) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),Z6176,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z7178,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R Z7340 u92 92),(R u1 Z103 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R (R Z4798 u72 72) u86 86) u126 126),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1977,Z5519,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6597,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,(R Z4030 u72 72),(R Z7598 u104 104),Z406⟩,⟨Z1332,(R Z5086 u86 86),Z1332,Z1332⟩,⟨(R Z2215 u47 47),(R Z5714 u36 36),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3056 127),(R Z6979 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4318,Z7722,(R u79 Z659 79)⟩,⟨Z1511,(R (R Z5215 u84 84) u106 106),Z1511,Z1511⟩,⟨Z2365,(R (R Z5842 u106 106) u126 126),Z2365,Z2365⟩,⟨(R u127 Z3258 127),(R Z7107 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z811,(R Z4552 u126 126),Z7836,Z811⟩,⟨Z1799,(R Z5329 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2623 113),Z6252,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,Z7217,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3800,Z7387,(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R (R (R Z4861 u36 36) u72 72) u106 106),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R u48 Z2039 48),(R Z5552 u106 106),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6672,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z478,(R Z4164 u106 106),(R Z7638 u92 92),Z478⟩,⟨(R Z1389 u92 92),Z5136,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 Z2248 48),(R (R Z5760 u36 36) u126 126),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3096,Z7012,Z3096,Z3096⟩⟩,⟨⟨Z706,Z4362,Z7745,Z706⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5240 u84 84) u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6032,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3299 127),Z7124,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4632,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1858,(R Z5370 u86 86),Z1858,Z1858⟩,⟨Z2678,Z6348,Z2678,Z2678⟩,⟨Z3585,(R Z7234 u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7272 u104 104),(R u65 Z25 65)⟩,⟨Z974,(R Z4732 u126 126),Z974,Z974⟩,⟨Z1918,(R Z5395 u86 86),Z1918,Z1918⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6474 u92 92),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z272,Z3876,(R Z7470 u104 104),Z272⟩,⟨Z1287,(R Z4891 u72 72),Z1287,Z1287⟩,⟨Z2137,(R Z5601 u106 106),Z2137,Z2137⟩,⟨Z2971,Z6909,Z2971,Z2971⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4236 u84 84),(R (R Z7668 u92 92) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1469,(R Z5165 u106 106),Z1469,Z1469⟩,⟨Z2328,(R (R Z5788 u36 36) u126 126),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z7041 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4436,(R Z7778 u104 104),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5279 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6124 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z7158,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R Z7300 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z4778 u72 72) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1948 u54 54),Z5429,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2806,(R Z6544 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),(R Z3990 u72 72),(R Z7575 u92 92),(R u79 Z341 79)⟩,⟨Z1303,(R Z5073 u86 86),Z1303,Z1303⟩,⟨Z2153,(R Z5663 u36 36),Z2153,Z2153⟩,⟨(R (R Z3014 u106 106) u126 126),Z6961,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4286 u86 86) u106 106),Z7691,(R u15 Z621 15)⟩,⟨Z1499,(R (R Z5196 u84 84) u86 86),Z1499,Z1499⟩,⟨(R u48 Z2351 48),(R Z5820 u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3241 63),Z7069,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4504,Z7811,(R u79 Z754 79)⟩,⟨(R Z1759 u106 106),(R Z5301 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2571 113),Z6196,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3498,Z7183,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,(R Z7355 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1154 u24 24),(R (R Z4819 u72 72) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2001 u47 47),(R Z5532 u36 36),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2852 127),Z6612,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4048 u72 72) u126 126),(R Z7613 u104 104),(R u1 Z426 1)⟩,⟨(R Z1336 u92 92),Z5104,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2223,(R Z5725 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3063 127),Z6988,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,Z4334,Z7727,Z689⟩,⟨Z1515,(R Z5224 u84 84),Z1515,Z1515⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z5850 u106 106),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨(R u63 Z3265 63),(R (R Z7111 u92 92) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4588 u36 36) u126 126),Z7843,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1810,(R Z5338 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2634 113),(R Z6268 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3555,Z7221,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,Z7392,(R u65 Z226 65)⟩,⟨Z1236,(R (R (R Z4867 u36 36) u72 72) u126 126),Z1236,Z1236⟩,⟨(R u48 Z2050 48),(R Z5559 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2921 49),Z6692,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4188 u126 126),(R Z7644 u92 92),(R Z483 u12 12)⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨(R u76 Z2277 76),(R Z5765 u36 36),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3108,(R Z7018 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z711,Z4370,(R Z7750 u104 104),Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5249 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6052,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z7129,Z3324,Z3324⟩⟩,⟨⟨Z917,(R Z4646 u126 126),Z917,Z917⟩,⟨(R Z1865 u104 104),(R (R Z5374 u36 36) u86 86),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2685,Z6416,Z2685,Z2685⟩,⟨Z3594,Z7243,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36618 ok36618)
