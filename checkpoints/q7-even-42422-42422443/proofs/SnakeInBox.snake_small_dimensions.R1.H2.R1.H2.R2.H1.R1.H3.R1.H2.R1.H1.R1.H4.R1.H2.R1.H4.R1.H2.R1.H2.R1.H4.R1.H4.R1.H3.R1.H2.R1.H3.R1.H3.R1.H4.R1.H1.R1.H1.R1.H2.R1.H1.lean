import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s39469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 7231970434992514236436) (lf 57349)) (node (lf 6509830169) (lf 819738698689216528) (lf 9003056051943247773766) (lf 6509830169)) (node (lf 130306960629963) (lf 1117005965339246656) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413930598604) (lf 909834883244310596) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476770955) (lf 3178857) (lf 945859281344233508) (lf 11476770955)) (node (lf 102816619585683) (lf 1135024762163740688) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 123158993436768) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 882786895388639240) (lf 2039929) (lf 2039929))) (node (node (lf 702645114753925252) (lf 819744752580083736) (lf 7969822195638356869162) (lf 702645114753925252)) (node (lf 66524816023577) (lf 10469359644) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 120952655151112) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245757) (lf 1098986069003108360) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 136350381572160) (lf 7305793459875714990136) (lf 14698111115)) (node (lf 178125514752004) (lf 1008906378532094006) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449944167) (lf 118753631862820) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3211591) (lf 8707836061681529323540) (lf 1204363)) (node (lf 1315106069256880132) (lf 13422149648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 113263389507662) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 1098987173548294214) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094371930116) (lf 3178869) (lf 990902974870536228) (lf 1206980094371930116)) (node (lf 3422855189) (lf 900819991233216536) (lf 3422855189) (lf 3422855189)) (node (lf 123709622395033) (lf 119861129461846) (lf 123709622395033) (lf 123709622395033)) (node (lf 136905775325369) (lf 115454224138248) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893331) (lf 109962102800412) (lf 8117477213021594533930) (lf 10268893331)) (node (lf 138001394393267) (lf 85769423683612) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474265) (lf 846753702135431180) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872510601273245884) (lf 666609713080860684) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386186389) (lf 123158994116704) (lf 9002983986652628320312) (lf 103914386186389)) (node (lf 12027664488512300269574) (lf 138550679928886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1044940128051331110) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 9003074034455920082956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 1062940778772611108) (lf 13221601413)) (node (lf 58827831894059) (lf 113254932676624) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668972421186) (lf 16644636792) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 1062968266563772504) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113259295359110) (lf 3359103) (lf 9002776811174164250662) (lf 113259295359110)) (node (lf 11363716797751540088852) (lf 1116976278525181976) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 121510733439179) (lf 981902374027870294) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 828760191729549320) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 109963377926198) (lf 7305757427780161077298) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 117658213859356) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1098955282677751820) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 882782497342259212) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939724) (lf 15033172035) (lf 7969903270327254335548) (lf 8117414157133615939724)) (node (lf 128106595147973) (lf 13691732026) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 1098983323848310826) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195173) (lf 6936723450620822208532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 972875381952888868) (lf 13745036271623)) (node (lf 15906349197) (lf 1671184) (lf 15906349197) (lf 15906349197)) (node (lf 103366625961301253300994070) (lf 113263388786766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147507) (lf 846753699786227720) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403094675) (lf 85766403489808) (lf 8707755006783841157158) (lf 10403094675)) (node (lf 135801968418983) (lf 113259898847256) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067610) (lf 105014769303560) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846119099) (lf 1044936275599491080) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878685320454292) (lf 13087752250) (lf 8117540267814424346674) (lf 972878685320454292)) (node (lf 1564855) (lf 1638446) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1098959680724262932) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 6789203536828359393292) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 1135024764781297750) (lf 7969885260326791331908) (lf 1564833)) (node (lf 129206509478091) (lf 13691846720) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 1062950674377728056) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 7231925398996240449556) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 8117414150532183326740) (lf 548869)) (node (lf 10805813401) (lf 10200743952) (lf 9003002018643323879512) (lf 10805813401)) (node (lf 121509793800333) (lf 15033172032) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 1044942878508122180) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3309929) (lf 1062952873400696868) (lf 11476885643)) (node (lf 837769598262853778) (lf 136347495825424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769369) (lf 138552156323952) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077753) (lf 990873288056143880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 10939990040) (lf 7453331375972059414570) (lf 85771907383428)) (node (lf 136901614297241) (lf 900822190524940316) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 129749620613128) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 1098987168514752520) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025421) (lf 1638595) (lf 8707746009480191049784) (lf 33537051025421)) (node (lf 125907840344261) (lf 963880283634581558) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 127550328922148) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 8560136003903971360780) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3342663) (lf 9003001981259928535060) (lf 1089541)) (node (lf 56628003266567) (lf 12214255632) (lf 56628003266567) (lf 56628003266567)) (node (lf 999912930287337614) (lf 13691846768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 972888576562495562) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 3375481) (lf 1098993765584617508) (lf 10537246853)) (node (lf 4094107669) (lf 8264961083723387158552) (lf 4094107669) (lf 4094107669)) (node (lf 1008925627905540248) (lf 138552827412566) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 129749620129800) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159251) (lf 13087506460) (lf 8560280135584721895466) (lf 12282159251)) (node (lf 138001260109979) (lf 981894680399265820) (lf 138001260109979) (lf 138001260109979)) (node (lf 9445746397716005191840) (lf 891789698409218060) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007735) (lf 6936642381429482881036) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 136353133650040) (lf 9003056044246666379320) (lf 88521223348365)) (node (lf 127007486189767) (lf 1116992771199991862) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044900) (lf 1098969576328912934) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 828743699055018004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 846770192460890148) (lf 1006706695)) (node (lf 15772115115) (lf 136347495432208) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222074355730) (lf 1117010368754810966) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131109) (lf 1044956066809110620) (lf 8121131109) (lf 8121131109))) (node (node (lf 1140957193) (lf 3539327) (lf 9002812839971183280166) (lf 1140957193)) (node (lf 31339772698647) (lf 13423018008) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139035) (lf 1008926170815397978) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 972875381952888840) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094462613) (lf 13087719478) (lf 8560136024794692288562) (lf 101715094462613)) (node (lf 8389107741) (lf 136349911810076) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 860290892853379092) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 972854491231846412) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 917571) (lf 9002920938456868274236) (lf 270359)) (node (lf 118760746303684) (lf 113262180548666) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266859) (lf 891817741525762098) (lf 8255266859) (lf 8255266859)) (node (lf 3326245) (lf 9002758786880050085908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188959098322862084) (lf 3342685) (lf 1098976173398310948) (lf 1188959098322862084)) (node (lf 11142112669538808283150) (lf 136353133035536) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415315) (lf 14631403610) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896951) (lf 945832893064773640) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 13423108112) (lf 9003001991155533185062) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977997) (lf 103360468844552) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727732019261) (lf 891816085010481160) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107144219) (lf 102265521045562) (lf 9003001997752602951730) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 123158993305646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693605) (lf 105015708942372) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 8117369110137863028748) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 1117012567442522202) (lf 9002983993249698086980) (lf 1826971)) (node (lf 129206375243915) (lf 13422690368) (lf 129206375243915) (lf 129206375243915)) (node (lf 13429788193594314408036) (lf 891816086688284732) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 8707664924895688933396) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7969876226739257507860) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 837755296490422288) (lf 9003074078436385194076) (lf 1335331)) (node (lf 990904631520952460) (lf 1008926169741606976) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407344877774) (lf 1098986074036666436) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1155085) (lf 3244397) (lf 1044942872669356068) (lf 1155085)) (node (lf 8929061901273685835922) (lf 85772107743256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956297240) (lf 13825343566) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 113643749955258445950812216) (lf 91262015537160) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1677910023) (lf 83570400190488) (lf 8707709972986590625834) (lf 1677910023)) (node (lf 33539064487979) (lf 837755300114546716) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 666609717040283660) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 1098989367538040840) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 136352864952440) (lf 8560181064089500958776) (lf 51131384569869)) (node (lf 1026932878649893058) (lf 963882482657837110) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 134148203995172) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 8560172032700990390284) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 765703198936973348) (lf 4630585349)) (node (lf 1035927981061849222) (lf 109963645501456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7584096335) (lf 981897981886939214) (lf 7584096335) (lf 7584096335)) (node (lf 16443662515) (lf 1062960575552520266) (lf 16443662515) (lf 16443662515))) (node (node (lf 918820095354028164) (lf 3539321) (lf 1098997064119549988) (lf 918820095354028164)) (node (lf 7852204053) (lf 102264782405656) (lf 7852204053) (lf 7852204053)) (node (lf 1117015867454455960) (lf 138553095848026) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 141303956054201) (lf 1044926379994693640) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429905047) (lf 89620667564060) (lf 6936804531906789441586) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 1135017067730141212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 972882532268441612) (lf 876645) (lf 876645)) (node (lf 909407) (lf 8559955859918876213260) (lf 909407) (lf 909407))) (node (node (lf 121508719763613) (lf 1008919577168183374) (lf 8560172059089269456956) (lf 121508719763613)) (node (lf 127008023109831) (lf 12482773050) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098148) (lf 882798991828877354) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391773) (lf 972858889278357524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 990885382684229668) (lf 2617434119)) (node (lf 1400973) (lf 1638416) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 123158725001312) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 1099005865245966440) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 100066497421366) (lf 7231970444888118886438) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 109961364242456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 1135030259722092640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1098976173398310920) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307817394325) (lf 100066497790006) (lf 7969876243231931924530) (lf 119307817394325)) (node (lf 139100906021021) (lf 9150593952646429409308) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 909808494965243924) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1098955282677268492) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 16644595832) (lf 8707836083671761879100) (lf 221199)) (node (lf 127557845983428) (lf 12483166266) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726091) (lf 990896933328093234) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 7453250299084138692628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3440993) (lf 972878680487821348) (lf 1138699)) (node (lf 1466419) (lf 14362001424) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 16913105020) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 1062926485121237000) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 1597456) (lf 6936777505910978658346) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 963853890657894424) (lf 3825655833) (lf 3825655833)) (node (lf 121510733389981) (lf 108858027065352) (lf 121510733389981) (lf 121510733389981)) (node (lf 68726792364093) (lf 990895278289027080) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590957988797898440714) (lf 13691543616) (lf 7231970454783723536440) (lf 85232590957988797898440714)) (node (lf 614467) (lf 15033172014) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 107758515421220) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 6936804511016068513804) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 1117015865977405536) (lf 8117477228414757322822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 1671232) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639378441600868452) (lf 972880879981101116) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522871) (lf 7305739396888977145876) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 9002902902068126203924) (lf 1335429)) (node (lf 417827) (lf 1008892084880637968) (lf 417827) (lf 417827)) (node (lf 1062970472097415308) (lf 1135030259721961536) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194665) (lf 990900776048754758) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 1044943972181000228) (lf 9887580933094851559428)) (node (lf 7852204083) (lf 9150287705672744402968) (lf 7852204083) (lf 7852204083)) (node (lf 136903762043081) (lf 8265123242996786741326) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775554793) (lf 103358119837704) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175943) (lf 1134996726496591896) (lf 8560172049193664806954) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 112160655540252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 860280996711710732) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 1062970465587003400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280076) (lf 1671235) (lf 8117513249515194957880) (lf 85837127663781805736280076)) (node (lf 1026932878448541828) (lf 117659958689846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 860290894061338662) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 8707854071681992327180) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 891803990382395428) (lf 2483200005)) (node (lf 1908921) (lf 1116994970222805008) (lf 1908921) (lf 1908921)) (node (lf 184725470445646) (lf 14362935382) (lf 184725470445646) (lf 184725470445646)) (node (lf 16846315699) (lf 1044950569250971730) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 3391869) (lf 1062977062656868388) (lf 3154239495)) (node (lf 7852040213) (lf 927825091357048856) (lf 7852040213) (lf 7852040213)) (node (lf 67626072694811) (lf 16643981424) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812229816) (lf 882798990016725000) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 1335342) (lf 8560118010396182773810) (lf 48929945329673)) (node (lf 35738222026781) (lf 1135019266753396764) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1044912086343999500) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 765688905285795852) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730829) (lf 14631067738) (lf 8117459208518689669180) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 1116994970222854202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1044940128319766570) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 1098959680723779604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 828760191729549348) (lf 11208417415)) (node (lf 15906201741) (lf 13422690320) (lf 15906201741) (lf 15906201741)) (node (lf 1089990970752647314) (lf 138551887888496) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 666609712007053320) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422773267) (lf 10939662403) (lf 9002857875967457067046) (lf 3422773267)) (node (lf 101717107957911) (lf 963882480644571160) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 81370235961352) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 909828284765110280) (lf 16846315739) (lf 16846315739))) (node (node (lf 972865490711134356) (lf 109963646361658) (lf 8560181060790966075442) (lf 972865490711134356)) (node (lf 516155) (lf 12214255662) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 1044940126843371540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 8560036924712169029644) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 9003002003250161090620) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 9150566947541339553850) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 1062947375842844722) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 8707628896098669903892) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885902347) (lf 3195235) (lf 1098979471933243428) (lf 2885902347)) (node (lf 3959840787) (lf 16643981328) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 1117010369023246422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 765693303332175880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893637) (lf 10939662352) (lf 8560090984400371990570) (lf 1677893637)) (node (lf 66524279136281) (lf 9150593950447406153752) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 115455096930312) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 909834881834975240) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698127515) (lf 117658683621440) (lf 8117414170323392626744) (lf 14698127515)) (node (lf 1663171) (lf 109963377115190) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 111057050353700) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 7969822179145682452492) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 138549404860528) (lf 8560280150977884684358) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 136353133035584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127590605) (lf 1098983325056270396) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440955) (lf 8117396136133673811988) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7305757411287486660628) (lf 90117)) (node (lf 4362346513) (lf 83567178874896) (lf 8560280153176907939914) (lf 4362346513)) (node (lf 121509793849485) (lf 1135020364117164096) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3211625) (lf 972880879511109668) (lf 13624254603)) (node (lf 133603213631667) (lf 1008926169741606928) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 1117015866581385312) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 891794094777597960) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 702645114753925252) (lf 837759151089598488) (lf 8560118005998136262698) (lf 702645114753925252)) (node (lf 11511308769138242404376) (lf 918834390011133980) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1135028616763637916) (lf 127556167467016) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067180253) (lf 990900775847247880) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 138549404860480) (lf 7969876246530466807864) (lf 14698373275)) (node (lf 1459221259480481796) (lf 100063074844726) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986815079) (lf 120959097602084) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 7231970430594467725324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3227975) (lf 9002983966861419020308) (lf 1335435)) (node (lf 1368103) (lf 376848) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 1671368) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 1098987168514957382) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 3228021) (lf 1062960569982205988) (lf 10537246859)) (node (lf 7852154917) (lf 918834389742698520) (lf 7852154917) (lf 7852154917)) (node (lf 136904298930329) (lf 123159664394326) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956283625) (lf 118753161674760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893319) (lf 112161126055964) (lf 8707773023381373927466) (lf 10268893319)) (node (lf 138001394393259) (lf 1116978477548437532) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890961569) (lf 882810539720867852) (lf 123709890961569) (lf 123709890961569)) (node (lf 1056891) (lf 6124985642184786214924) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 13691543664) (lf 8560280143281303289912) (lf 121506572230805)) (node (lf 12027736546106338197510) (lf 8265123229802647207990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 1062954526560845862) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 747678904554389524) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 1098969576328445988) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 524304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404365078690807826) (lf 16913072252) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121131123) (lf 1098997069152944216) (lf 8121131123) (lf 8121131123))) (node (node (lf 9346855575561) (lf 3383707) (lf 6936777503711955402790) (lf 9346855575561)) (node (lf 11363716799950965997588) (lf 1134990677303099416) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510733439131) (lf 9150566962934502342742) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 846774590507466760) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252196339615170568) (lf 112162401181750) (lf 7748479285549995622450) (lf 84628054252196339615170568)) (node (lf 4362575901) (lf 119857237147676) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 105013292859412) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 891789696731217932) (lf 2056383) (lf 2056383))) (node (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117477222917199183932) (lf 8117414155484147122316)) (node (lf 128107668906183) (lf 1008918479200059450) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 860290894866645042) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 7231871355800711905300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 990889780730806308) (lf 13745036271621)) (node (lf 129754989936780) (lf 117661435084816) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038939215151126) (lf 1117005970976735310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 882782497342062600) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 100066497314832) (lf 9002902911963730853926) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9150512885654113337368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305453124927516) (lf 105015306240008) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9298289549712696230074) (lf 1062950674377408520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 963872585778118714) (lf 8707836078174203740210) (lf 1269787)) (node (lf 11806208975238779568160) (lf 123158724870190) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 105014500835364) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 6936777489418304241676) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 1008926174237950042) (lf 8707755023276515573828) (lf 1269911)) (node (lf 113813212455051) (lf 113263120072768) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930667) (lf 1098979471933562936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522863) (lf 7305712375291212873748) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 90119) (lf 3473729) (lf 8560136008302017871892) (lf 90119)) (node (lf 15100813469) (lf 963853888912556048) (lf 9003056061838852423768) (lf 15100813469)) (node (lf 130305886822541) (lf 917568) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1044942872669577284) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3342697) (lf 1098981670956531748) (lf 13624369291)) (node (lf 1089973376620322978) (lf 6862891440528599253016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248956297302) (lf 117661569302606) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528305946681) (lf 1044916484389896200) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85772108734596) (lf 13087473688) (lf 7969840210036866383914) (lf 85772108734596)) (node (lf 16711622809) (lf 918836589034422300) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 134153237331976) (lf 778331) (lf 778331)) (node (lf 141304224719037) (lf 990902974870536200) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537050976269) (lf 119860190535770) (lf 9002893914660080746552) (lf 33537050976269)) (node (lf 112713432342661) (lf 1008916279908368438) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 129755190755364) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 8707709956493916209164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3162443) (lf 8707908119275567382548) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1008906378532012048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998050958) (lf 136353133691000) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 990902975072010314) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093893) (lf 3424633) (lf 990910671452045348) (lf 112710479093893)) (node (lf 7852236857) (lf 819738702581776408) (lf 7852236857) (lf 7852236857)) (node (lf 1117015867454570648) (lf 123159932829786) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 134148203511816) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 963859940924637212) (lf 9003001993354556440618) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1008916278163537948) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 909832137485139980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 7305577262904345001996) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638229) (lf 138552156643452) (lf 9003074058645175894072) (lf 103914654638229)) (node (lf 113812943986823) (lf 109963645550650) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621357445551800420) (lf 860285396771553322) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490073) (lf 846758097832935444) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 882798990016725028) (lf 1543577607)) (node (lf 15771984011) (lf 138546787123216) (lf 15771984011) (lf 15771984011)) (node (lf 133605361377491) (lf 1008926176720978010) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566565) (lf 1062970465587028060) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731789) (lf 10939293712) (lf 7231952430489609371686) (lf 2214731789)) (node (lf 30239992635415) (lf 963880281621315608) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 9150593986731289870426) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 990889780730806280) (lf 8255332411) (lf 8255332411))) (node (node (lf 119307280507029) (lf 963870386754863158) (lf 8707709977384637136946) (lf 119307280507029)) (node (lf 11658900736126696767516) (lf 138548935098396) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1925351) (lf 882810540257738772) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 990868890009763852) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 1597552) (lf 8707809062073997606972) (lf 270351)) (node (lf 127556839325892) (lf 927843785336537146) (lf 127556839325892) (lf 127556839325892)) (node (lf 7181262891) (lf 909832140035276850) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 6567806583544469602324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188963496369373188) (lf 3318163) (lf 846777889042399268) (lf 1188963496369373188)) (node (lf 11142328850567594852390) (lf 138552156323856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441748119) (lf 15034056800) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 972854491231649800) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 13691543568) (lf 9003056034351061729318) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 10201464856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 107764957872136) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 909830483788398600) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 1116994973108994106) (lf 8707908135768241799218) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 13825065006) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 105015977410596) (lf 7852564549) (lf 7852564549)) (node (lf 141304157634784) (lf 8560090967907697573900) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1237135) (lf 1135026963804553306) (lf 8707908145663846449220) (lf 1237135)) (node (lf 129207314800843) (lf 136352864600128) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 909830485197799484) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 9002812830075578630164) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 8560172037099036901396) (lf 1106053)) (node (lf 303139) (lf 85766202163216) (lf 9003074085033454960744) (lf 303139)) (node (lf 1062962225558880396) (lf 119854284357696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 1098986069003329604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3260781) (lf 1062957271447273508) (lf 15944059559947)) (node (lf 4094107699) (lf 8043483061248158040088) (lf 4094107699) (lf 4094107699)) (node (lf 123709622509769) (lf 136353267253326) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643491687329514818043960) (lf 93461307228168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3691192343) (lf 89620399128600) (lf 9002857878166480322602) (lf 3691192343)) (node (lf 32439015923739) (lf 9150422815860589019164) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 105012755988492) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 990907372917112840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 138551888207996) (lf 9002902921859335503928) (lf 85835946946058649289785356)) (node (lf 918844288368394372) (lf 1008918478931623990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 860280998456541222) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 9002893890470824935436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 828753594659684388) (lf 1409392645)) (node (lf 1515687) (lf 12482723856) (lf 1515687) (lf 1515687)) (node (lf 6510206993) (lf 1008919579651211342) (lf 6510206993) (lf 6510206993)) (node (lf 16577880275) (lf 1062960569982378058) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 3187075) (lf 1044956066809085988) (lf 1171471)) (node (lf 4093943829) (lf 9297996766251510611992) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 15033303136) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 1098969576328445960) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7896026202252887867526) (lf 1116982328255512604) (lf 7231952437086679138354) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 13691486236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 972854491702034444) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 8707529812508821061644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386137229) (lf 1135020366734786638) (lf 8707746011679214305340) (lf 103914386137229)) (node (lf 118211393151111) (lf 981886979388473402) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915977) (lf 891817740988891178) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473693) (lf 990873288056274964) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3178841) (lf 1044928579017981988) (lf 4765048839)) (node (lf 1941675) (lf 117661166649360) (lf 1941675) (lf 1941675)) (node (lf 1089990970954113218) (lf 1117015866312949856) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 1099005860212703327) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 10939293760) (lf 8117414160427787976742) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1117002668952191000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 105012755791880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 846777889042399240) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007061) (lf 1116992774085738550) (lf 8560172053591711318066) (lf 119309428007061)) (node (lf 16980091037) (lf 9298167905236374257692) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 945860935041040404) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 6567788564747913576460) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 16912769148) (lf 9002983988851651575868) (lf 778267)) (node (lf 1663051) (lf 136351925076026) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1044940128856637490) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 7969759133148945661972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1812045835) (lf 3490145) (lf 990893079265738788) (lf 1812045835)) (node (lf 3959873587) (lf 14630469648) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 981902380201885782) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 1098955282677071880) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 117658683621392) (lf 7231925411090868355114) (lf 1220629)) (node (lf 8120639543) (lf 8265123213309972791320) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 111063492804616) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 1044938474622779400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 13691805760) (lf 7305757431078695960632) (lf 10537361555)) (node (lf 680003) (lf 917550) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 108864469516324) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 1135030262339436640) (lf 8707773038774536716358) (lf 1318945)) (node (lf 8043708269824413548682) (lf 117661435084864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127639757) (lf 990895278490615868) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277113) (lf 7453313349478921994260) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 8707773011286746021908) (lf 1138823)) (node (lf 1368227) (lf 85769423388688) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 136347495825472) (lf 1695823) (lf 1695823)) (node (lf 8657969257) (lf 1044943978019749958) (lf 8657969257) (lf 8657969257))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 1062958370958917668) (lf 1206973497100812292)) (node (lf 4094058533) (lf 9297861658262689251352) (lf 4094058533) (lf 4094058533)) (node (lf 119311441666201) (lf 1008919573745631310) (lf 119311441666201) (lf 119311441666201)) (node (lf 136905775554777) (lf 107756703219720) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838659591) (lf 819744752848519196) (lf 9002893906963499352106) (lf 5838659591)) (node (lf 94905178124558541550600218) (lf 927827290380304412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321753) (lf 765688908842614796) (lf 6510321753) (lf 6510321753)) (node (lf 9445872513900345000124) (lf 1098999263142838280) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663780156267462668) (lf 1671363) (lf 8117540271112959230008) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 882810541465698342) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 9003001976861882023948) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 972868784883023908) (lf 4630683653)) (node (lf 15570763942) (lf 1135009369000722448) (lf 15570763942) (lf 15570763942)) (node (lf 184724396556304) (lf 14631370842) (lf 184724396556304) (lf 184724396556304)) (node (lf 16309182643) (lf 1062964968028889170) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3416479) (lf 1099005860212703268) (lf 5301985295)) (node (lf 11363464596172407341076) (lf 10201071640) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 104575551798932480008470554) (lf 16912449648) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9187586568371679461560) (lf 1044928579017981960) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48932092846101) (lf 1597486) (lf 8707691962986127622194) (lf 48932092846101)) (node (lf 68723839311931) (lf 113260167282716) (lf 68723839311931) (lf 68723839311931)) (node (lf 843843) (lf 1062954524816015372) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 801717702841630732) (lf 2105567) (lf 2105567))) (node (node (lf 6936696433977169445004) (lf 14631329882) (lf 8560181066288524214332) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 13423296570) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 1044928579018416170) (lf 16712016101) (lf 16712016101)) (node (lf 3440927) (lf 6272640663966070390804) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 846774590507466788) (lf 13355901063)) (node (lf 1548429) (lf 136352864600080) (lf 1548429) (lf 1548429)) (node (lf 1761367) (lf 13826097230) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 76968229961736) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570256915) (lf 136350381572163) (lf 7969876236634862157862) (lf 5570256915)) (node (lf 135802102669491) (lf 1008918476918358040) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 12818087944) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 945857082320945160) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822190145161576596) (lf 112162669617210) (lf 8707755013380910923826) (lf 7969822190145161576596)) (node (lf 516151) (lf 12482723886) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1044916484390510612) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 8707610877302113878028) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 1008923975214694486) (lf 8707908141265799938108) (lf 1319067)) (node (lf 12175328519691862294538) (lf 9298167921729048674362) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1098983324385181746) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 9002776801278559600660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033517067) (lf 3228003) (lf 882808885621522468) (lf 5033517067)) (node (lf 7717937171) (lf 16912449552) (lf 7717937171) (lf 7717937171)) (node (lf 9076798002144061571222) (lf 1135024767532761174) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 801722100888010760) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 136350381572112) (lf 9002812842170206535722) (lf 10182728842672787832836)) (node (lf 4362543129) (lf 9298167903037351002136) (lf 4362543129) (lf 4362543129)) (node (lf 139103053652125) (lf 118760074313736) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792886373586534460) (lf 972885277557686280) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 119857706909760) (lf 8560136028093227171896) (lf 12550627475)) (node (lf 1728707) (lf 112162400370742) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 115461539381284) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 8117396131735627300876) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 1135043456478969976) (lf 8707854103567829532742) (lf 6509830173)) (node (lf 121509793849541) (lf 138552156323904) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484325) (lf 1098981670956818492) (lf 16980484325) (lf 16980484325)) (node (lf 3473723) (lf 8560117993903508357140) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7453331363877431509012) (lf 155653)) (node (lf 6509830161) (lf 109961363521552) (lf 8707908148962381332554) (lf 6509830161)) (node (lf 130305886871693) (lf 14362001472) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 972885278027612228) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3228009) (lf 990895278289027108) (lf 11476787339)) (node (lf 133602945163411) (lf 1117015860944044048) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348761) (lf 1135030265090900064) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122665) (lf 909808493555515400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85772108734610) (lf 89620398735384) (lf 8707691958588081111082) (lf 85772108734610)) (node (lf 12416639129) (lf 100066027552796) (lf 12416639129) (lf 12416639129)) (node (lf 1135030266232406172) (lf 127550328922120) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 139105067049149) (lf 1044943972181000200) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618171440365453450) (lf 1638435) (lf 8117450199120411656248) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 1116992771199598646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 120952655151140) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 7969840193544191967244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3260743) (lf 8560280123490093989908) (lf 1335443)) (node (lf 30239724199943) (lf 100059853537296) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532684431) (lf 119860459274330) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896947) (lf 945866978798223434) (lf 7986896947) (lf 7986896947))) (node (node (lf 112710479093899) (lf 3277173) (lf 1098989367538040868) (lf 112710479093899)) (node (lf 7852154901) (lf 7600878297068635340824) (lf 7852154901) (lf 7852154901)) (node (lf 136903761928345) (lf 14362214486) (lf 136903761928345) (lf 136903761928345)) (node (lf 141303956283609) (lf 120952453365768) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282175639) (lf 927831143905607708) (lf 9002920928561263624234) (lf 12282175639)) (node (lf 138001394393243) (lf 1134992876326354972) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564942040) (lf 882782499154460684) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1056887) (lf 6272559594774731063308) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 13691125827) (lf 9003002001051137835064) (lf 121506572230797)) (node (lf 12027736550504384708614) (lf 1008906379606097974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 1062940778773078054) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227927) (lf 765693303332306964) (lf 3227927) (lf 3227927)))) (node (node (node (lf 107762072780933) (lf 3195219) (lf 801734195516096548) (lf 107762072780933)) (node (lf 10994736881380117200906) (lf 117653516058640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512451469747699730) (lf 1008923977697722454) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389566579) (lf 1098997064119607384) (lf 8389566579) (lf 8389566579))) (node (node (lf 1140973581) (lf 3473791) (lf 7231925408891845099558) (lf 1140973581)) (node (lf 1499191) (lf 112163609051160) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 1008923971792142422) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 882803388063301640) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252200188107210760) (lf 927841589735833654) (lf 7969840214434912895026) (lf 84628054252200188107210760)) (node (lf 8389140541) (lf 123155772080156) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 860278798225293332) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 909804095509135372) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615890572) (lf 917539) (lf 8560199080687033729084) (lf 8117414157133615890572)) (node (lf 128107668906181) (lf 112162669199418) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 7305658332095684329492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 1044932977064558628) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 123158993305616) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215052822) (lf 1135020369486250062) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 891789696731021320) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 102265520603152) (lf 9002983976757023670310) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 117657945423896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 105015708942344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 1098979471933243400) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 981886984287633466) (lf 9002983983354093436978) (lf 1946378251)) (node (lf 11806492703664705601592) (lf 136352864600110) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 105014769303588) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 7231925394598193938444) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 119857707090010) (lf 9002902928456405270596) (lf 1269903)) (node (lf 129207314784459) (lf 1638464) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930661) (lf 882810542942093372) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195187) (lf 7969795161945964691476) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 8707709960891962720276) (lf 155655)) (node (lf 15100813465) (lf 1008889885857349648) (lf 9003074076237361938520) (lf 15100813465)) (node (lf 130306960629901) (lf 16643981376) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 1062957277017636932) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3178861) (lf 972885277557686308) (lf 13624500363)) (node (lf 1089971177395601554) (lf 702645109048705048) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549291054346977304) (lf 119860592590926) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 66527500640313) (lf 1062930883167813640) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 981874339165716504) (lf 8117414162626811232298) (lf 1237015)) (node (lf 136351858475160) (lf 102265050841116) (lf 136351858475160) (lf 136351858475160)) (node (lf 778327) (lf 134148203995144) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 1044946171204288520) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 123158725419104) (lf 7969885253729721565240) (lf 51129237020685)) (node (lf 125907571875973) (lf 1117002670965456950) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 129749620613156) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 9002857861673805905932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 12282290311) (lf 1116992771199516688) (lf 12282290311) (lf 12282290311)) (node (lf 1071978770998018190) (lf 138552156946556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 1044946177043005514) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758472325) (lf 3449251) (lf 1044953867785797668) (lf 13758472325)) (node (lf 3825508373) (lf 9150404799263056248856) (lf 3825508373) (lf 3825508373)) (node (lf 1117012018962432152) (lf 14630649946) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 801731996492808200) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159239) (lf 981874339434151964) (lf 8707908131370195288106) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 109961632677916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 909804096918732812) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007711) (lf 7969660049559096819724) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682645) (lf 13825761358) (lf 7969876248729490063420) (lf 121506840682645)) (node (lf 127008023060679) (lf 112162668806202) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598311524) (lf 846770194809847850) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244315) (lf 882786895388770324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 891806189405683748) (lf 2617319431)) (node (lf 1053944578863022218) (lf 13691846672) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 119860190117978) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681444) (lf 1062977068226936936) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035172900632860393480) (lf 89620398759960) (lf 7969822193439333613606) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 981894680130830360) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 1135026961187209306) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 1044932977064558600) (lf 8255266875) (lf 8255266875))) (node (node (lf 119309428007063) (lf 981884785264377910) (lf 9002857882564526833714) (lf 119309428007063)) (node (lf 12685107357) (lf 981870488190664732) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 882786897200971796) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 1044912086343516172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 16643981347) (lf 8117540273311982485564) (lf 778273)) (node (lf 1044953874296258756) (lf 117660227125306) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 945860937054306354) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 6789167512429386874900) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188963496839159814) (lf 3375457) (lf 882806686598234148) (lf 1188963496839159814)) (node (lf 11142328850567594852366) (lf 13825064976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415303) (lf 1671280) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 990868890009567240) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 1335312) (lf 9003074048749571244070) (lf 14161240211)) (node (lf 1515577) (lf 136349643374616) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 107758515421192) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 945859281344233480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644171) (lf 1135009371618508858) (lf 9003056040948131495986) (lf 3959644171)) (node (lf 565315) (lf 14362001454) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 103360468844580) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 8707664920497642422284) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 123156241973344) (lf 9003056050843736145988) (lf 1564823)) (node (lf 120410416439435) (lf 138551887888448) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868458) (lf 945859282216828988) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408183) (lf 6936804515414115024916) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 8707745989688981749780) (lf 1138821)) (node (lf 319523) (lf 109961631989776) (lf 319523) (lf 319523)) (node (lf 1062970472097464460) (lf 123152819290176) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211053) (lf 909835989198389318) (lf 7584211053) (lf 7584211053))) (node (node (lf 15944059559941) (lf 3309933) (lf 1098986069003108388) (lf 15944059559941)) (node (lf 3825623077) (lf 8264843990133075312664) (lf 3825623077) (lf 3825623077)) (node (lf 136904298930391) (lf 138552290541646) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445145505848) (lf 97859890610184) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 83570400452632) (lf 7305793452179133595690) (lf 5838675991)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 76972189581324) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 1098993765584617480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 1671203) (lf 7969903268128231079992) (lf 85837127537679366701088780)) (node (lf 8412634141899923931268) (lf 8265069186607118663734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 860285396503117862) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 9002983962463372509196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 846767993437601828) (lf 2483134469)) (node (lf 1908903) (lf 963872580610506768) (lf 1908903) (lf 1908903)) (node (lf 7583948817) (lf 113263120351310) (lf 7583948817) (lf 7583948817)) (node (lf 16577880243) (lf 1098989372571549770) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3219847) (lf 1062970465587003428) (lf 3154255887)) (node (lf 7852236837) (lf 109961363849240) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 136354475212896) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 828755793682972680) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 7969822200036403380274) (lf 1253401)) (node (lf 1548349) (lf 981896879422521372) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 990868890211549196) (lf 827459) (lf 827459)) (node (lf 2105595) (lf 9002677717688710758412) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 14362632278) (lf 9002893916859104002108) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 1008908577555349562) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016103) (lf 909832139498405930) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 1044916484390027284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 1062942977795899428) (lf 11208351879)) (node (lf 12684976269) (lf 119860189937680) (lf 12684976269) (lf 12684976269)) (node (lf 981902380672499858) (lf 1135030264822464608) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 1099008064269221996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 13691543619) (lf 8560136018197622521894) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1135017067461705752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 76972189384712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 882806686598234120) (lf 16980599003) (lf 16980599003))) (node (node (lf 119309428072601) (lf 1135007172595253302) (lf 8707746006181656166450) (lf 119309428072601)) (node (lf 138551150198940) (lf 1134992876326748188) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 972882532805312532) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 6789149493632830849036) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 16913031292) (lf 8560280145480326545468) (lf 778263)) (node (lf 12175328519692063694914) (lf 138550948364346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1044932977064927282) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 8117333085738890510356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 1044936275599491108) (lf 2885787659)) (node (lf 3691405331) (lf 15033171984) (lf 3691405331) (lf 3691405331)) (node (lf 135804116066455) (lf 1008923977966157910) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 81366276538376) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893651) (lf 119857706909712) (lf 7969795174040592597034) (lf 1677893651)) (node (lf 35737953558553) (lf 9298140881439586730008) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218701) (lf 111057050353672) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658288700) (lf 1062952873400696840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 1335360) (lf 7453331383668640809016) (lf 10537361547)) (node (lf 1614019) (lf 16643981358) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 108858027065380) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 7305739392490930634764) (lf 3227907) (lf 3227907))) (node (node (lf 2214830105) (lf 136350381572208) (lf 9002920943954426413126) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 123158993305664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484331) (lf 1044940129527726140) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 7748461254658811691028) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 9002920916466635718676) (lf 1204359)) (node (lf 1400995) (lf 1116978477548142608) (lf 1400995) (lf 1400995)) (node (lf 5302214727) (lf 138546787516480) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 1062958376529264710) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206980094371930122) (lf 3482023) (lf 1098987168514752548) (lf 1206980094371930122)) (node (lf 4094058517) (lf 10200924184) (lf 4094058517) (lf 4094058517)) (node (lf 136903762043033) (lf 9150593980134220103758) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554745) (lf 108856349065224) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 837759151358033948) (lf 8117459198623085019178) (lf 5838921751)) (node (lf 103916399648939) (lf 10469507100) (lf 103916399648939) (lf 103916399648939)) (node (lf 8657838173) (lf 860285394758287372) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513899808129212) (lf 1099005860212703240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736230924) (lf 119860458971226) (lf 8560262128882793775160) (lf 85837127663781805736230924)) (node (lf 56630687883271) (lf 12214730806) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 891817740720455718) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 8707908114877520871436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 990883183660941348) (lf 4630814725)) (node (lf 1400875) (lf 13422297104) (lf 1400875) (lf 1400875)) (node (lf 184725470298128) (lf 15034024032) (lf 184725470298128) (lf 184725470298128)) (node (lf 9224480056519836713138) (lf 1098993770618060882) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 3441021) (lf 1099008059235991588) (lf 13892706443)) (node (lf 11363716799950966112292) (lf 1008889885857677336) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 104576584825608357357961242) (lf 138555109113976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302006923448) (lf 1062942977795899400) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 48932092846089) (lf 837769597188259894) (lf 9002839868166017318962) (lf 48932092846089)) (node (lf 4094124061) (lf 8265069172313467502620) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 1062926485121916940) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 828739301008506892) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 15033172003) (lf 8707755018878469062716) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 1117002671233892410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 1062954526829281322) (lf 15638241481) (lf 15638241481)) (node (lf 3490079) (lf 6567788569145960087572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 882803388063301668) (lf 13356032135)) (node (lf 1941693) (lf 138551887888400) (lf 1941693) (lf 1941693)) (node (lf 48934106587207) (lf 981897982155374670) (lf 48934106587207) (lf 48934106587207)) (node (lf 138555110105316) (lf 801717702841434120) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570453523) (lf 89620398407696) (lf 8707745999584586399782) (lf 5570453523)) (node (lf 135802102669479) (lf 112160387498008) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 6375637000) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 972878680487821320) (lf 16846250203) (lf 16846250203))) (node (node (lf 972878684850667668) (lf 927843788759089210) (lf 9002902918560800620594) (lf 972878684850667668)) (node (lf 516143) (lf 524334) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1062954525352886292) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 9002758782482003574796) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 117658683834454) (lf 9003056046445689634876) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 1135009369001164858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 882810542673657912) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 6789203541226405904404) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9597722763) (lf 3309923) (lf 891816085010481188) (lf 9597722763)) (node (lf 32439284424723) (lf 1008923970718318608) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061472918) (lf 1008926176989413466) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 828743699054886920) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 136352529055760) (lf 6936804527508742930474) (lf 86321931657363)) (node (lf 8120705081) (lf 1116976278525575192) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520908) (lf 118753631862792) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067245805) (lf 1044942872669356040) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 123156241842240) (lf 8707709980683172020280) (lf 14698111123)) (node (lf 1613893) (lf 927841584031465526) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 115455096930340) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163))) (node (node (lf 2214797329) (lf 1135043458626453624) (lf 9003002008747719229510) (lf 2214797329)) (node (lf 130305886871749) (lf 13825065024) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 891820491177246788) (lf 15906676941) (lf 15906676941)) (node (lf 3506491) (lf 8707691946493453205524) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7969840197942238478356) (lf 286725)) (node (lf 6510092321) (lf 112160386777104) (lf 9003056054142271029322) (lf 6510092321)) (node (lf 130306960629957) (lf 14630469696) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960527) (lf 990899676537126980) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 3260777) (lf 1044938474622779428) (lf 13624270987)) (node (lf 133603213598867) (lf 1135030259721961488) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 136353133035632) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077785) (lf 972858889278226440) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 83572884127876) (lf 109962102767640) (lf 9002839863767970807850) (lf 83572884127876)) (node (lf 16711622839) (lf 837755296893321244) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 129755190755336) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 1062958370958917640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1638467) (lf 8560172056890246201400) (lf 1286173)) (node (lf 1459221259480481796) (lf 13423263798) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 127556167467044) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 8117414146134136815628) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 8707854076080038838292) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 109963377033232) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998051014) (lf 123158994157664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332403) (lf 972888583004946506) (lf 8255332403) (lf 8255332403))) (node (node (lf 13758472331) (lf 3252619) (lf 1044950569250865188) (lf 13758472331)) (node (lf 4094107685) (lf 100065759117336) (lf 4094107685) (lf 4094107685)) (node (lf 1117015867454570696) (lf 136353804124246) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956283577) (lf 127550328438792) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429659287) (lf 10940022812) (lf 9002983978956046925866) (lf 14429659287)) (node (lf 102816351084699) (lf 13423050780) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764448) (lf 891817738975625228) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056863) (lf 6789068428839538032652) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730843) (lf 136353133387896) (lf 8707908139066776682552) (lf 121508719730843)) (node (lf 118211393167559) (lf 9150593966940080570422) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 1098983323579875366) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 801722100888141844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3227987) (lf 828755793682972708) (lf 1105927)) (node (lf 12550758539) (lf 123151745286160) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668770955282) (lf 117661166862422) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389599349) (lf 1044956072647655516) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143082815497) (lf 3506559) (lf 8707664934791293583398) (lf 18143082815497)) (node (lf 31339772796967) (lf 927851484602286104) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1117010363386036310) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 945853783786012680) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107194376) (lf 12215148598) (lf 8117414167024857743410) (lf 84628054252200188107194376)) (node (lf 68723839311901) (lf 10469900316) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 945832893064970252) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 1335408) (lf 8707773033276978577468) (lf 270363)) (node (lf 1044953874296258756) (lf 1135019268766662714) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742763) (lf 882803389875388466) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 8707610881700160389140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9739988966106397196292) (lf 3293533) (lf 1062947375842476068) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 13691125776) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 14362968150) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 909804095508938760) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 10939269136) (lf 8560280133385698639910) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 119856968712216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067548) (lf 105015977410568) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727732084845) (lf 882808885621522440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 8560280139982768406578) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1671214) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 105015306240036) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 7969795157547918180364) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 1117012565295038554) (lf 8560262135479863541828) (lf 1564827)) (node (lf 120410282221707) (lf 123158724870208) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408036) (lf 882808887433527356) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 8560090972305744085012) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 9002857866071852417044) (lf 548871)) (node (lf 123156108116120) (lf 1116976278524854288) (lf 9003056064037875679324) (lf 123156108116120)) (node (lf 1062970472097464516) (lf 16912449600) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 1062957271447494724) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 990899676335603748) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 900805697581842456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691900407449987498008) (lf 123159127523406) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 113643749955258445950943288) (lf 1098959680723648520) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910035) (lf 1008895936929988632) (lf 8560136020396645777450) (lf 1677910035)) (node (lf 1531963) (lf 8264979100320919928860) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 860268902083624972) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 1062960569982205960) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569877) (lf 13423108208) (lf 8117459206319666413624) (lf 51131384569877)) (node (lf 125907840311429) (lf 13691699254) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 134153237332004) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 7969876222341210996748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 9003074038853966594068) (lf 2483101701)) (node (lf 15503646887) (lf 102258876825616) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 13826064462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1044946171204460618) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758603405) (lf 3506553) (lf 1062968266563715108) (lf 13758603405)) (node (lf 7852204069) (lf 837753097870065688) (lf 7852204069) (lf 7852204069)) (node (lf 9150593986187843141784) (lf 136354072559706) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956185305) (lf 828753594659684360) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 9003056036550084984874) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1117002669220626460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 945832893937762316) (lf 843877) (lf 843877)) (node (lf 974943) (lf 8117234002149041668108) (lf 974943) (lf 974943))) (node (node (lf 121506840682637) (lf 13826023502) (lf 8117450201319434911804) (lf 121506840682637)) (node (lf 118210990497927) (lf 927843783054721082) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361844068098150) (lf 882810541734133802) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375389) (lf 891794094777729044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 909820588183601188) (lf 4764803079)) (node (lf 1548459) (lf 113263120072720) (lf 1548459) (lf 1548459)) (node (lf 133605092909203) (lf 1117012567778066522) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 1062977062656868447) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 89620667195420) (lf 8707691956389057855526) (lf 1204243)) (node (lf 65424633159703) (lf 1008916277895102488) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 1117015860944175200) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1062947375842476040) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715631349909) (lf 1008906383028650038) (lf 7305793456577180106802) (lf 101715631349909)) (node (lf 16980091067) (lf 1008892085954936860) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 909832138022010900) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 1062926485121433612) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 16644333688) (lf 8560262131081817030716) (lf 221207)) (node (lf 127557845983430) (lf 123157785346106) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846266603) (lf 972882534818578482) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 6936741465019331723284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188963496839159812) (lf 3408225) (lf 891813885987192868) (lf 1188963496839159812)) (node (lf 11142328850567594819598) (lf 1117005965339246608) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 16644669560) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 1044912086343319560) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 548880) (lf 6789203553321033809962) (lf 14161436819)) (node (lf 4362543159) (lf 138548666662936) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766861) (lf 108864469516296) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329235005) (lf 972880879511109640) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 13423108160) (lf 9003074055346641010738) (lf 6107389979)) (node (lf 581699) (lf 14630469678) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 107764957872164) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 9002812825677532119052) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 1117015863829921888) (lf 9003074065242245660740) (lf 1564815)) (node (lf 129206509461643) (lf 113263388508224) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441399517284) (lf 972882535489667132) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 7231952420594004721684) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 9002893894868871446548) (lf 1204357)) (node (lf 352291) (lf 10469212176) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 1117015860944044096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084186217) (lf 909835982755938374) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 990900775847247908) (lf 9887580933094851559428)) (node (lf 3825623061) (lf 702645112269930520) (lf 3825623061) (lf 3825623061)) (node (lf 123709622509721) (lf 8043744299713359953998) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643749955257345633878072) (lf 101158828146696) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691175955) (lf 1116982327987077144) (lf 7748515309948968140842) (lf 3691175955)) (node (lf 67623924883483) (lf 109961632284700) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 1098997064119549960) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 1671331) (lf 8560199078488010473528) (lf 85837127663781805736280084)) (node (lf 1026930679425286276) (lf 9150512902146787754038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 860288695038050342) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 8560280119092047478796) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 882796790993436708) (lf 4630618117)) (node (lf 15637880999) (lf 981886979388424208) (lf 15637880999) (lf 15637880999)) (node (lf 7584096273) (lf 1117005970708299854) (lf 7584096273) (lf 7584096273)) (node (lf 16846315731) (lf 1098989367538212938) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239499) (lf 3375485) (lf 1098999263142838308) (lf 3154239499)) (node (lf 7852236821) (lf 112160387104792) (lf 7852236821) (lf 7852236821)) (node (lf 67626206978131) (lf 138553498501216) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854497302812360888) (lf 846770192460890120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 1134996726765027356) (lf 8117396152626348228658) (lf 31337759285257)) (node (lf 4362575931) (lf 1008918477186793500) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 1044940126306500620) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 747674506507878412) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730837) (lf 14362894422) (lf 7453376421863937851452) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 102262098100282) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 972882534281707562) (lf 15638257865) (lf 15638257865)) (node (lf 3522845) (lf 1062930883167944724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 1098971775351734308) (lf 13355835527)) (node (lf 15906349227) (lf 123158724870160) (lf 15906349227) (lf 15906349227)) (node (lf 1089988771729391762) (lf 136352864600176) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105330) (lf 1099008059235991647) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5570224147) (lf 123156241842243) (lf 8707709970787567370278) (lf 5570224147)) (node (lf 101717107957927) (lf 13691453464) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 105013292728328) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 891813885987192840) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278484) (lf 102265520652346) (lf 9002893911361545863218) (lf 828750302635278484)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 990896931314827284) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 7231871351402665394188) (lf 8658067521) (lf 8658067521))) (node (node (lf 778255) (lf 981902377450422358) (lf 8707854098070271393852) (lf 778255)) (node (lf 12175256455500754599946) (lf 8265123232001670463546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 1062954527366152242) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 8560054943508725055508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 1062950674377408548) (lf 5033271307)) (node (lf 7717969971) (lf 917520) (lf 7717969971) (lf 7717969971)) (node (lf 9076798002144061571270) (lf 117661435297878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 747678904554258440) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946361877) (lf 123156241842192) (lf 8117369126630537445418) (lf 1946361877)) (node (lf 66524816023607) (lf 1008889886931681304) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890863261) (lf 115461539381256) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672121417788) (lf 1098981670956531720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 1597504) (lf 7969840217733447778360) (lf 12550643867)) (node (lf 1630403) (lf 16912449582) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 111063492804644) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 7748461250260765179916) (lf 3252619) (lf 3252619))) (node (node (lf 2214830097) (lf 136352529055856) (lf 8707809067571555745862) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 13691125824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 1044938474623066172) (lf 15906726093) (lf 15906726093)) (node (lf 3391803) (lf 7969822183543728963604) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 8117540251321749930004) (lf 1335431)) (node (lf 1466531) (lf 1134992876326060048) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 1135043453861691456) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 1062958370959122502) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 3539313) (lf 972888576092618788) (lf 1206980094170578948)) (node (lf 7852236851) (lf 819738699360550936) (lf 7852236851) (lf 7852236851)) (node (lf 136904298930377) (lf 1117005965339525198) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 111055640756232) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84023517546404981246148614) (lf 89620667170844) (lf 8707755008982864412714) (lf 84023517546404981246148614)) (node (lf 103916399648923) (lf 1008892084880932892) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 860288693293219852) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9335178535360133824700) (lf 1099008059235991560) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86322065875085) (lf 123158993854560) (lf 8707836081472738623544) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 136351656640566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 909832139229970470) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 9003056020057410568204) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 1044926379994693668) (lf 10000375941)) (node (lf 32438747488267) (lf 13690732560) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 1638512) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1062968272133914712) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 3539325) (lf 6936741474914936373286) (lf 13892706439)) (node (lf 11363716799950966112276) (lf 83570400428056) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854496202495295672) (lf 1098971775351734280) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84626873552489231146975240) (lf 100066497396790) (lf 7231970451485188653106) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 927827292662120476) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 1098983321835044876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 846753699786424332) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615939732) (lf 15033720928) (lf 9002902924058358759484) (lf 8117414157133615939732)) (node (lf 119310502125765) (lf 1135017069743407162) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712016073) (lf 1062942977796333610) (lf 16712016073) (lf 16712016073)) (node (lf 3178789) (lf 6789149498030877360148) (lf 3178789) (lf 3178789)))) (node (node (node (lf 891803995751956615) (lf 3490139) (lf 891810587452260388) (lf 891803995751956615)) (node (lf 1941645) (lf 113263388508176) (lf 1941645) (lf 1941645)) (node (lf 48934106587159) (lf 1008919579919646798) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 828739301008310280) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 89620666875920) (lf 9002893904764476096550) (lf 10134659219)) (node (lf 100617327796375) (lf 1117004867975446552) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 105014500835336) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 990893079265738760) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878685320454294) (lf 12483584058) (lf 9002920932959310135346) (lf 972878685320454294)) (node (lf 1564859) (lf 123151745286190) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1062930883168428052) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 9002776796880513089548) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 1117010366271782998) (lf 9003074060844199149628) (lf 1319055)) (node (lf 120410416455883) (lf 9298276008120105762874) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 1062954527768805432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 6936777493816350752788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 909830483788398628) (lf 10403029131)) (node (lf 92487031319406406267060242) (lf 1117010363385823248) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798001593970114710) (lf 1135026966556016730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 846758097832804360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657349) (lf 138549404860432) (lf 7231952432688632627242) (lf 86321931657349)) (node (lf 8120639513) (lf 1134990677303492632) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197264028) (lf 120959097602056) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 139105067245789) (lf 1062957271447273480) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 10939662400) (lf 9002857885863061717048) (lf 12550627467)) (node (lf 178127595151426) (lf 12214337590) (lf 178127595151426) (lf 178127595151426)) (node (lf 1892455) (lf 118760074313764) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8707691942095406694412) (lf 3326211) (lf 3326211))) (node (node (lf 4362346521) (lf 702645106632753168) (lf 8707908146763358076998) (lf 4362346521)) (node (lf 112713566560397) (lf 113257214492736) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 891820484734795844) (lf 16980484301) (lf 16980484301)) (node (lf 3522875) (lf 9002839851673342902292) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p39469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c263a886470de94c1e2b085aca60b085c03a8244a607121c2428c52a603171c10b807525ce0914935878ea5ff1cfc39a86bca5fb1d4c37a52fb824e11ea97cc35f0c5a18c419947d786e2172c3eb87d4870700dc1c152f783b6078c0ac52f586be18b4318832c8fab085c03d8244870f159c2e3836d042e01d401b82450faa0e1a40dc86b10354bce0ed81e302bd1e8643587a0a5e31c5432b52ef903a1e8e40187a28dc7152c2a686e2a5db18141ae80b504d94bae3ab83668e4302bc051872100aa009a974c36d0707159c1c152e780ea4ad2972c5650dda17ba971d26b0f7d4b8696487650e994b7e09e81391fdd090e03d8242a5bb4b742b6856923dd4b768498565212905862ac864f0c0105760ae81dd02c10b4e1ad82d2a5b700c41c1806725b31afc40a52d7890a2b5a948c35725214b560188382a5a7121457752d1804e491414282e6a59f05e40ba83f294bf10dc2188a5ea59b20143edc8c30fb521be43787b191761ec2965c12702bd4b2636986d10ab14b1e2ea8610a583020c1fa52b38daa13cc38e52ad81060fda94cc4f306a61c7a94bc80d10e721d44395291840e0daa8cdc6cf02de0c624d2c51306be1b843a648918c7603bc14641c58c56156433786588387070c0ed81c4910714fc95685ee8f0b162c02983a48efb48b43bbc0690ee71f0435fc8b50f09088635f8221233a1f1c3be881b0aea460c1b69071007a4a6235fc221233a15d48c1929120e1088676e87730442465435f8579233e156c838922d0f861ddc44885c511063b7483887730ab61afc2bc919f245a1f0c3bb87930442465494b91a10dda45dc4d2825b1ef1269603b92b2910718642f446bf9dba41c43b9855b245a3b748c18773044246541b8855b0f8e1df440d83848d771afc39b86ba8ee700bc8384221a52e46842ad822106da460c2bc9071233e466c30c89a48443156c11091830af241c48cf922d0c32156c3e087c30ee61ddc4418891257716ac29b85eaa3370fec8cd86eb0c324a3691685ed0a8f4a843e14221a576151c2a1929910361df43e3928d04420fda89ad2670bcd08861be9297234216842a4854520e215f420282b9056a0a8c7bc8ff722ee44d411080e3051e0c74880528da53220543b9878506fa4b041ef928d0b42467c1e892c58c3230fa946cedd0b4210147bc83d101924a3403452c38282213446187a6a51b151c2a08047009e4a32960c37d0b424afe1e88c22a57b00fc0da80b0a5773b740418f79005601c42ad9071245a4ae63e187770f264ad295bc6eb0bdd4ad601592b38192026a958c25f1ef14abe29f92ad911a22cc43b52ab8b8a17aa954c5c70bd54a9e37685eca54b0e0c2f792a3902e4a864538890a53718642d55297a53641c42bd9183252300f494b47d5a5221f5294fc81b0efa4a763e3922ca5371f1c3be881b20e215ec8c1803d06da4a662ad8382a52f156c916482b8cfa04c4173476f90561dbc94ac7bf24594a4e41592919166204a947c6190bd54a361dc918ca51720ac45987be844300dc10b856f04414a262b5803b070d4a1e2aa8545250b10241cc52838c721b8414752818cfa04c423d486d83f6076428f87b9118621b23cfc8990f3d49fe41588b30f1d49f634c86a30e9949ee0208394a4f306340505275822a198c0a28695115f1eac43a88ae82171b5426841058216005c082452d8a2214b2357c69f0d5e1d322f8c37924e917b62f885310bd949de2e285eea4eb177404683f4872f0dd41e28396a4df1b7c19652678a6e16aa92dc0e101be07c23e5c5ad24de1f2a910c58524ce498a1c9c37507251c860cf81a9014607c406f92208e3f1c7c39a8720a443086c0588027033e06a4910523f843e48fa3e9c0090006496a215c51708551e063c087d2904f1f444358826a4ab49543ea5273916620aa938c3750731207e3b7881ea4df22cc440525186ea4942936c5c70b8a413a935c8b30fa949a60108108a4cf209c2d6877d11114996410882c9093049c0f847798ef22122931c009000249862c283a2a4bf101c1cc525d8ee6220a410c7731041496e2e283d8a4b320bc45388468fcb0dd41cb47cd8f9a22d43f247d787b220cc3eb52578bde20ac92ac8b31119494e45a87cca4a315ec1cc524f81c60422419c77d1065493645987caa497161c2d6524981ca04223cdc89d0f35491e095812f004d49160968129004d490e0918121004d2e1636a817909a12b0628983df08550da61ab8368955b0214126465d81c60a3232bc65d0a8a195a54fcaad15820bfc1798a9e95832ab45c282f115812ab617e82ef05f62ab2920ca7914ea120c538523f81c618c4146523d83ba078c0e04c7995be320c2428c78a477082491cc12502bd48de0ba817907ed1cee39e873b034606b40f8523583be07940e0522d84260882915c21b0a9a0a0c1185229a45648b491452339ec63cfc1518f8ca45b48b48458295229948c639e8735048e0cc2915d22b05560a4c1539068a45f1cf439a8177065d48b614c82af20b548a6914922ba4560a7c15a9058a45741e414d913ca45341ac89882a322fd489e8bd861922f9489661384371499488e02a922180b207c290fc305024a057290bc041242d487601f810887030db41c0521ba432486c015802f1e41486e90c8e75006a396290cc02d006600e472d521787fe0e6290ac20706cd) (ReplayFast.packedGroup 6 0x4e7e36a84eb0e394dc61a39370a73b08f4976539b8af61f92424c51510914e663ab939786d24e5637b939390fe201a9c8c0ff01fa009a9b7c76726dd4e3e0bc9362a71b4974447538b80820e4a9c4c7c910394e1e0f58156a70b08342945383a48a0ba29c0c6e109a94dfe09282e6a6fb00fc05847b78f6e22fa9bdc16f0d9e0c6a9bcc1df03d605629bbc12505d14dd62bc8390a6e704540a253718eae0da29b7c20b09f214aa9b6c20b09ee14aa9b5c17909a54da62ce83baa6cf05a426e93658d8e12fa9b1c3df09a5151e2a385eea6c30f8c047535f87be4d760c186e109a54d6e1d3842d26b31d1423e535783f24d563b08368a61f1e7440652eb8ec60da2437c86f03314b6e12e92d584b6106244fc80f113d4b4610684a10a591eae3d5880ca56f182c13752a58ef220623ecc1eb02bd1ee63ec87b8a4f3106420983df0a0149d63bd87aca4c3076443c5215878211f2464c3a708f9231e3aa84df0a3d2316077863b051d230e009801d0211230643f86fa91771bd42b286f68e4300fc39048b986c24b420b0c57702c121b6284886c916b0db49524625842a1892459c36d25b522b6017877c914f121c93a48a5806649e244ec565256d1f5e03d87d687330de41cc489b86ba4c3a43ac35725d521ae1b692d48487172c121485f86de49821b5c35706d509b61ae826c848b085c12243dd86e20f721cfc36f073d0e961b783a485ab0d6c16a422b842a08aa137c35d04dd09a61ae826887b30dc41ec42d186b60b42135c35d04d509fe10c827e90230d5c90a436786ae0d9a1b2c35706c90d8e1ab836286ff0db41bf444586e611121d0c36f07410e8e1b783a288830dcc220444986e61122221c373088512ee28584ba897f142c25f480f9022203a3ffc8110ffd1fc640887f08fc720443f141d990ea07623dac8750f69200e43a885e8f3b21d43ce47ab90ea1eaa008c80300211f2640187c88f2f200c3cb478d90061e323bdc86b0ef5219e4358866907f21ac41f479590d61e5244cc89d11351f7e44e87de8fd322b43f4484f915a213a43fc8bb1171217645d885c8fef22ec3fb4877918621da3bfc8c30efd216e461885a909b230c42647f591861fd23f5c8c30fd521f644c88a490cb2264432485991322162400c89910011fce44c87f282e3229c0b84863914e218a41dc8a7107520be453882e8f27229c3c94855916a215241cc8b510711eee45987ba8edb22cc3b648439166210a399c8c50e6521ee464873290f3231c399487791821cca29fc87b0a7d1ef643c853e8f7721dc29f47b990fe14fa3d6c87d0a7d07663de81d88f4b1eec0ec477f8f7207620b8c7ad02e1047e3d2811e80231dfc008477b8ef600423bac77500211dc63b880108edb1db4008535388320fda9a8c04324e10c661ac831886370d6418d44bd8a1612f2231c50d08c51186286846088cb143423243d786e20f5a1edc37107b50f561b883d4888f0dcc223451f8a12147a92fc37524bd4d0e2899342a673081c99c533386be4cca085c51302154a161ba9284a5f7145497d5325843a4c9298cc35f26314c7e1bd931ea5231d8c94847d58b961f52967c379259d4ab61bc92aca5130db49445283843e4a0a8cdc35923354b061bc92c08f0b0dbc3c2528780824a1a93dc37524f50e5e2ba8396a4df0d7c9374b8589e62e12217c517085d485e1bc9216872b0dd41ca44cd8a2613321c8c37507210fe61bc83f887e70de41f943f186f20fc232ec21f0cb910a628b8428884f145c213442d8a2e10b2172c36105c90ba61b082e885d70d84175445386f6114a199c35f06650cb61af832c86570d7c1954231843608c2556c21d15590a2610f8288851b087c146445586f611521ddc377077511fe28a847e88fb145423e447b8a2a11ea171c36105c50b9e1b082e68523087c148428b843e0a2a147c21f051d093610e824c877b0ddc1de43b986ee0ee21dac37707690ede1bb83b687eb0de41fa43f786f20fda22cc37b08b111de28a847688f3145423c45298a2214a226ac51309a9134628984d0899f144c26744d38a26134a91bc379246d149e28885268a4b1444292452b8a2214aa99fc377267d4cee184933aa50314549404891843e2242415c36110554d3e0219250a69b15cc32a534b836e04123d4c8ad0f514d260d081f090a321d442847ef915a1fba9a3c1770375497e2bc925ea68b0834250815ea6870604085534180ba0f3299fc05d0b3a0ef299ec21f0dae1b44148438586da0e1299dc3610ce6049417353398a121d8c28f523182fe48c299bc6d509e61c6a22bc37b08ad4cd60fc833902ce065a3dbc8110f6d4c9e1039326a6671b5c196533186c2049417148ab915a22aa997d32f2662063c0c88e58a6633a240c58e6ca65f39fc730818d1de14cb639b873f0e2d115e31d8456a65705d405181baa653145433c83ad08f9115e0778456a64f14243b1851f252e0da2992c3790bba1562991c511094208343b38528a50b0104942432f86be0cba990c1db03c6055a3ecc8030fb10e661fd8398a63f039422c459b8b36165c3a6531d8412055a5e9cb4917a60ce4606531b86f6039422b53198dae0cba98bc37b08ad4c562c2804f0b5a4c4e035931191121e2e435878aa61f02d413746258b121894166853f04561e0443f433186be0cc2986c35f0dae0cc2985c1770381)) (q (ReplayFast.packedGroup 6 0x171c20d83f51c61538e6858cdb299f0a8c67153eda7da16b267dd3a70b5531e62e387ba95b3337ca678cfb0e8e532c0f6848108fa0d849388013002e08c4677854d262e33dc22e8c6681db31e463a80ed15b1536e11a8cde99f7533c66f836119f6536c2c983c50462004c1ca54db99be07b40f094db299e337c119873d0e8e3394a7186b7269e336c1568cd6a9c70d8454f54e18b960f62a6fc02f005a350aa6ec01724e131e622d8c790906121c56d54cf99be0d7c1b092710026005c02180410462153414894cf01922982a6dd271008608cc0ab4539874a14e422254d9888a535e3bc882494fb121c2448a7ca9ab29fc507848515091dce3b9922ca9a7143c05d81d89403280417b8a02a9a315b47284dcd88b64c5c6e654cf9a1e34741508d12a99b1dec3e354cb86c253262ce805d0461531e2e892aca98b006c05854c3a796065aa60c13d00d552fe2ba9350a97b01dca5dc7c70f2a027a1cfc585073d52e626092aca96f01ec2e583daa96b01dc95a54b380ee027aa58c015049952a62bd9284a93f102c93854878c5e194aa2bc3c51b4f15d41c84da386be0d84077863b052136862e886009b3f15d41e2927a9b3b15d46ccc04124e10e5e02183969b2f4a842f44d9588160e523f1c60504d61f8c43d4d938c620a2a6b1d3b7013d351603a809e9a2f171c9824cdf9ac6521c6ca82a1052a0a6c1518d451b2e36646d38cdf06161aac6d08563020a06cc68b8035245a364c6cdc7930f85364e1af81870366345c04f807100ea01dc6c98d9f0bba093266fd4871b2a0a8c6d3829b1b32337c0178d9b0f8e48b42b494a91b45366e66f802f0f16206c6ce94571b353676a438d950542351414a8d9706c20c3466f802f026a0a8c6d394ad03da1d2c0f787470af61964a4f854d0c5e01ac68b847b008e013c90b8d9d295f10ac1de54ad86c2054ca55c6ad061952a63898656a94f18bc9e854a5836a4872a51c7110cad528631787110cb5527e064806ea93b1a04186549b8af2101c1c854998b0a525e02783a4a92b08eca41c1ed03c2520c1e2815ea90715d40f681e12905524e233931aa92300f4a2b548f8b220eeaa46c62901ba1112a45c1ed03c2057aa44c0e5020d521e1af8361051650443188d450572369aa42c18706a9520e3f2804302ad5206317931e88c7121c231547f868a21d2a3ec3590d9221daa0bc1df03ca505aa3dc33f068a2eaaa3cc33b023a19ac13982ef05a621d43f58804a8ef203c43d4a4fa8ee293c619843514ad293e21b8431149d51de52c8c350866314294fc03d253e0dfaa3ac44f08fd4eb631c93aca8e71b2437b547183c61352a37c12702b151b6043807d082551ae0c186e109a151a63b486b8a8bb1da4a2e5467841a4f3e3b393cea61f4c3c1b5546582ce518e3648318a8c30d3c986545f89ea1d9c2ff834f0e3951761058528a8b719ac08e82d488c704543318462a8b31fbc3fc54578ade0e123d9c8990f65515626e8cb6a8a707ec0b484db10df21bc28f5451890e328a981cacf26063112a27c13108fd513626c8a9aa897512c62484891595512e241848515a55126331869082e705cc0dd40ed891231e2074c0ed01d207c25c8c113022a2e42a23c1ff068a1d5c17d8366a88b0d7c0bb81f0a77f13b42954c9d82ee0cc2430c4a10fc912fe363876302de12fc430885b101e1ffc45b881123360a6437a446183ca0e6c2108461087e133a544d22b277d29be5378ccf151210cc64f4a6f94de10dc21a8c9c94df2a142188a6ea6c305d405e9360a80f0474a035443886e314aa20c1ab24b550fea089228a87b010c083543b863650e63fb8806a7cf4f9c1c253bd86a24ef2975c20725d548be9b79437015e48baa1bd43714d150d60bb9318a45f4dbca1a922f286f320c21b8c86a86b48bc534543385de28b2917c3530bfe13ec131871f083210542bd808d0bba196412686db0c6248bc38e54318c624eeaa17c6310cb150b60a9823a89f313e4a15c20b261550a610192ed0ec21f6c402836aa83b50740be8288a84f15dc32a5425809a08aaa11c1eb05d55076448941d0515508607b81f5032d4fee9fd8196a83f0a3c941863b09a1507631c84d0a83702bc1a6930aa8330b8c33b828ea82f02bc0dd541584e6466aa09c273063150460718288a81f04c423e540d824e11f2a05c37b06f2133aa04c177037d501e33582d287cf0f9c0c084d2a80b0f7ca005403823a19ac93054018e6a1ce49ffc4d303ca10aa9fec7b703314fee3da87fca7f3088c44d53f78f521e929fac15302094fce026858724e94fc609388c8a7df079426953eda4ba1ef29f5c09b27d31e5c40e53e78b5a4f9692e8814a7c71d0c38e53e1874e10b29efc04124bd4f7636f824906614ebe1af93aea7b71ea4404836aa6c71b549b1445f900605a436381d908be12f29ecc3ab08514f5e0bc84ed03814f562a185510cb14f1612393c4a7a70e9c1e353d18ae619629e7c4f50a554f361b4819927971ed440653c98fae12fa9c4d38907094f1e23f8477024e12c29e2c281004d4f0e0b98175004d4f06317931aa77f0b7c14653bd82ee4c329ddc57b0cb14ee639b873f0e394ede3cb8896a76b093413153b38ece1b5c38e53b18cea1d329d7c6db065e4eb631a874ca757182c13653a98b5a4e9e92e87c0a74b00dc04f53a38bb609329d0c6df0661) (q (ReplayFast.packedGroup 6 0x363c6a182b71ad5387667f8e1d0ad635ba70eccff06be0d846c98d8e99ff09c467f856f0ada38f270dc81b251138562a685450b8138261af83611b2537f6026813700c937261af8361282136ce6d983a49b7b01340354db3844608ea6a5c017004202c267fd29f04e20d7c1b08ceba82238f415c8d4a880b1014a634cdf8b0e1f0492e929a9797171c44e4ad9809e53da1d2cbcb074a158c6de8cdf245a1f0492e8d2719d62b6467f83ff081637246834cdf99d62b6467f83ff081636f45e583a50ac6337ca658e1d1c2a18642e28d2b8bd634666e6889699ff33fc6de8bcb074a158c91687c124ba3464693c585253534665e58dbd074a158c66f922d0f8e1e543c594cb19de349c95a80c9001601a267fccff1b7a2f2c1d2856319be532c69d8e1d1bfa341a67fcceb15b2337c1298d1907fa101c6de8bcb074a158ca65825d245a1efc3e3881f0f2a33fc69395152a2e34aa67fce211a8a032467f819119cd34666de8bcb074a158c66f94cb1a3236cc6708dfd809e1df6064877c9bb701a498885aa9b930e945e5856319be532c70e8dc91c621614027841d103e0e8a675cdbd1c1233ac1d28cdf299637f42c28bcb0ac6013c6ed4e099b7a2f2c1d28563245a2f2c1d28563271136f65e5803d006a00bc6698ceb15b2102c5e5802f006a00f41d28ad919be532c6758cd319de341c1ff8bff19e50e96a6d8cdf15b236f4a7d8e091c9a102c1d24e09a9b6340c6de94fb1c36382495c881d0f9254445e54e1ba9b649946de94fb19be532c70d8d03179600bc56c83ff1c5a1074a928db900f6546c1ec552584a236f2a8dc76f179553ee5e594db15b253ec2b4840b1c9936f6a6d8d031a6e36f4726951b0a625492a8dd4db1b7a393456c8cdf2a36094c6dc85cb1c5a0ff41d25525a9b6337ca658e1b009e2b6429794fb07fa38b420e80772a1e0e8aa8dd4db1b7a393469b8bcb1a0600bc91694db19be532c70d8ad90f7e1f1c939881b257238241fe8e2d083a544e03b83d8a5732f2c01783849b7b536c69b8d031b7a38b403b92b9179615a4a88c02f245936f6a6d8bcb1a6e15a4681802f1b7a36e491680752571542e3ca92b4a4cb171c2e28db91b7a38b25e5cbcb2a252ffe20e87d324ca498a5e5d51b2a160004a6d8ad919be532c1af874b03de361c6b994ed1ade54441ff8d65085a35dc12a8619083a02bc6b58bcb17fe0ce459f5523905e2212a8dd50b15b2544ca769522aa27542c689802b19b5542e56c950b2a26546ca91cd6f0816362aa8dd5132a16536c56c8cdf2996361c6b98d6f07fe546aa90cd191b7a34aaa8ec5850b55544ea898d8b29b6361c66f94cb1ae654746b2951f8b8e5462a8ed4db1b0e337ca658d731b7a546e6bb85c52a3315742c286190b564e342f55513aa26094c6b25517883a217aa8accd3009e349aa89d50b29b62b6466f94cb1b0e35cc6b78d1307fa01d46bb841d0b960f64416882110be013c66d551187fe102c6bb8d8b0b8a107403d885f2a1f49941ec550d80261f92a85d4db1b0e158466f94cb070a205492e881d0f1a204c40f8d7319b6375e02785851bad542601c94df19ad541e3179316aa0b0c446d74ad999be08d456c54ed807a53b2a81c62f0ab154062a8824ca9ff1aa42e054fd81a603546b38da31af5377e018838525b201a256ccad91bbe53eea7d85630ac235baa7dce090ade361a6efcad91bbe337aa7cc54b0c0153de20e83a2a9eb03743b64e118aee3842a79c115289222be4578140a9e30f2c25654ed8062336aa75c5770e2238426efc3a51bbd52b6027806a9c2318046eec5510ca90e96a7583a51ade3714a76829b05420a547088de51a9637742bb871329e10e96a7594cb06c24a7c6b98d6729ea35a466d8031009e0e946c78623054a0a7c6a18d6b295a1b941c2881d10321e3443e806b0c9a527609a949ca95b0d7c1aa81870366095c68994f31ac90e9694f94eb1ace53d46b483a51a860a7412e8d6a874b532c6b98cdb009e00c46c3858503da1d1ca56847d1afe0e14409881f074a11749e08d7aa9eb0d7c14c82970526363c6a18d6b0e260d540c381b304ae344c6b2803729e70e149f48d44a9e30d8432d86570a9a08c418594ef8026007408354ed9ade0a8c6e254eb86be0d84a74c28b05121534a72c01d046138f61af83611c22364c6e24ddf9bbe38246c3803d1c7a340aa71c10906a6196a71ed22d0f8e206c4354e2180ea026a6efcddf1c424a7c6754e2199b6377ea658ddf1bfa35cc70e803d1c4248b26efd4cb1bbe362c1e58619185138863e3881b25d1377e2c2804f005e376e91687bf0f8e1f0440f878b24ba375e42f8069086a16aa6e6c7c9245937260178585009e0d843c1888100d616b409a82ff0d020c346ef4dbd86be36d62ee808d04992b6666f94cb06be0d8456c85410ab6150c2a285750af615e4118804700360074126829129c636d47108e511bb6363c72a8dc106de161410c802f0b8e48b43df881f0f760e94314845b262e38f26dac35f06c20a441268db51b92359c6e98dab1bae0dbc2c28213005e171c91687bf103e1eec1d286211b9936d6a748db50546361a6dac36f0c4608641af824d0b0a53ac40f87bb29ca217c6de841b0b8a0fd46da54eb910216ac15186191b1553962c2836f29c953a61518d72a9cf1f0c95085eaa9cb207c3dd885f0b96) (ReplayFast.packedGroup 6 0x14c2c583a2aae332dc64a84311975527e0208579293d55963ba9451905e54fa28bc48928a1144628885172aca323c659843514e95596ab284312ad710cc53b55658a2e324421b8a6caac3102c9a75557880e55162bc9350a9ab0ccc1aa544d912a206c1c153ab811a17741fc53978c620a3a9b4d4a90e314bbe57492e395c210c45754af581c6041a3cfc79f25c62bcc26f8af4a5c7136c26e8afaa53b2ba426c8aeea52b18c432d528f81764eaa946d2ef01f5215642a88149d67035431092749d0f1e4c3c34e858862322a741c76106c92a4e10387630d8e13641a2947f14fb4e4c37a48a78ee601ba452c0e508a922763aa86fa90cf2d2c26c8b42906b1b840c1833090670d1c1a08aae8fef1d5c36393968f730cdc152919a8f4301749b4479f9526513454a4533860a0ba228ed3e50b55139e53e94d484af1fdc18c424384860a8c1528e74848739ec15c8e9484530c3c68b40cb81963aac12b8e870052005c114861f0c523b441598ef709ce3c441fe83fb1e3e3c6c28e878f24d60a3c187831d0485139e065802904ae3aac11485330c3e3a1c00b84e7031a3c6c20395351e3d1dbe2c883b889cf01dc065802904ae3aac11482b31dee18a4768861f0a7a3a1c00b809f0f1e49ac93983db096a3c6c1478407049e0c3c78f82439a2e3afa114c0cb1d56095c11482b31ded08a606584e701961dbc7888eab04ae03547438029002e0dcc1218f1b054208a4768424381aa063425a8d45088e210c3c74229855a3b942038f1f0ad208a475982d705120c3c97142298ad201dc10992950b9649ac3b687bb0452090a3b7c0cb1d56095c743802907fa0fec78f8f1b0ad20acc77b851d0a7f1e5494e451d831a3514273c24f1d7d032e12b8e870052188406583fd080e0ae406a8e9f1d4a01dc0c684b5088e212c4238797105e218c04c83d70866138a065c2570c42005c1b980cb0a9a15fc15c8ea9056e3a642b282a51d2a0a3c187831d1d26085c3dc40cb84ae032c1cec2b91d51032e12b82b901963a9c014856504ae3a1c1c580130c320e741fd8ea5031a1bac27388930bd9139e31080d510fa1e7c3bc80fb0c9a111409a86810d0e116c2568ea2873b159474f851d2a8a54fa065c56504ae188406a8e87071600a400983730b420ae427380cb1d4a0fec74f80770a3a54fc41a8831105e1de4222845b0776261474e8011073a14fa065c0cb1139147620d841d07723a72273c2570572171c74982b7049e3a62065c6eb031a159431080d5111a225444988430f421e54433887d088a03ec45284e70c9a0ac4065851d114d095e743838b008600a400983731cea3a3c109856d0c424a347458257080e0fec7468e8510661dbca9f841b083a0ee474148338b8a15fc2c8853f1d0620bc20e953e84af010c7478e751d0e01040148e8904ae3a3437588330b8e39e4127871f265e070c5a548338ada346444e425780863a243108e750ada084c1c5801306e610fc1fe8e8500ee12d4ab2825707b620c441987790f5a11042bf845b07763a0c20e8c2f1876109c3a084cca51b010c74786211cea15b41098e870716004c1b9928d1d1a0ff42038e851d1201dc25a956504ae0f6c41788470a7e11042bf858508b60eec74142578b96095c73c528d80863a3c74380431cea18842b6821300520dcc30c928f2ac2171474283fb1d121bac946528f8ada14dc68c928e9d0f010caab8e8f2ad63a34743953d1d155586957928e9d0f010c1c68391087e0f141e08e872ac23a0aab5c25d008639d4ab2c2b51cfd555eaab956b2ac955be3c9809eaad70ae4ab5556d8d0e122aab5c2b704ba3a62ab4c6d50999559675595652aad559e2b1922caacb0acc12e8ef6aac717441fa5557871a0e4421f9557078a0f04ab18f172ac23c22ab1c2b9087e3a8c74e956188ba319c23b84790e6e19c40ee812718de14b4aafcad7091231aaaabd55705723aa4a9e8ea6aabb3a7422e8ea2aab717741fb55598aba349c9d3922caaaf3c74a9e8f1e871b0e3c1c68c22aaab0324050555380ee026aaa8c155029a07c2aa7c4fd02f21412aa6c4fd0a0a552e0bc84d4aa93002c95a5547896219c42545545a4e62234aa1c5c5251d550618e828eaa7f01dc2e283d88f73171c3dc8d16aa7b1864636553b8b0a013c1d14ad98b0a2b62a9cc587284954de2c285acaa6b0a841598ed11dee0a3c187831d25c63afaa99c2d705194b8e2e3922d25c64c12a27c67d289d54c603b85c524ae0f6227cc35109f154be01a802f1cc554b6123817f065554ae2b7929eaa53494c3e05527a9961a42a92d3710efe2012a8dc6ad25e14f360fc93cca9a70374a6955178ade00f491654d38c52111a43cd4d310f1545638895118aee196aa7dc13900d553de2e385ee8b5318642d454a18aee5282a6dc6ad0cad532e40788b09c3b33fc6b38e1d2996350c14e8d6aa99733fc6898e1d1ad6359c1b094cb04e60cdc5bf54cb9ad61d0c1af873d17620d0c1a28b0d17aa06d412f871ca98f21f444954b9880652e29c4c75d0d224ae6458880f06d54a263ae836a9c3b096c6894ddd8a86377270dc781103933fe67f8e1d1c36344a71ec3411761386e6b7835f06c20a24a08828b0042350c2a88631049a363c6b28e3d25120d540dc82611c36360c3758d8aa513363c6b78d430dca386e1308d8b0b8e386c44a85ee9c7b)))) (q (q (ReplayFast.packedGroup 6 0xb9a428c85110195b2607b8b04ad8f03dc5a256c5889613bc26856c383f20d0c1b356c1906a13fab36c2fd2cd95afe2a685510c21050607b834303ea05041b356bd83ba14aa0a0c809101a1ea43da81408f6f065c3db9308915f044c33288aead77077423d56b78e821d1414196b705d5549e18094470c8e549ab5cc66328f95ade0f18332ad6b0e9c23b564d8436087c1724141ac9a05029fdd45f0682059c9fd56b38b1a17023bbc02f0eee56d2aeac60f2ba95abe09896af289d5ac617d959d83fe5672b57c63b05d55ab6b53944eab3b03dc1a1959cad5700fc08156a986f60ddc23b56a7843e0dec31d8558ad4b16fc35e56a3809201a2050c2f701415a8615b90b0ad3f491c23e46978c5e1962349c6970e4a1a4ab4ec17903795a6e06081f0ad3307ec509569789de134ab40c47d2d0211dab4ad31709a95a4e26a81e308fd5a463238b74ad1722ac43f86472d155a3e3f782d291831d44a2383450c8e2302b46c4f326d522be4578690ad13008400e80c0ad0b04c4175567989a659e2b1cc0f7168d57ae39c87452d09417eaf5905f2d1242ea121c2432c715a2e37987290d21227643f889cad130a9415c90649d9b3a9c1518eccad0f076c2685685893e1ad2b41c4df068e4a5ab40c12b08b159fe0f182eaacfb044cb02567b80d21dc635f877088cb198c2325679a63e4bea82fd5eb1f693f8e7f1905eacef4cfc1e542d58fde0b52b3ac4851949587e027961f2a39229e01788a6ace70e9c30853f7a7ee0502b38c0eb03e123064608806acdf1b9c43b566d86864a5ab35c18302f61162b34c02f2b6a013c3bb566782620ba2b32c4950d79598e01780351ce1189e31387baacc31d0439c965f86a21c72b2ecd970f85596e0ee847cacb303acb17565783f259561a3887490bb2174403453f806a14fc7105653806a14fc04e56519d1a0a847674ead85423ab2945c0f7027d090e1218e8f05423b420a3c1471d150f6e94583da8337066c0e3819cac9f00e4916414785423b320a1c1470392050ab26c1cf032d3db61518f6cac97333c57e8485198d2b165628be1060230aab24c2f314492806b2482ff1401592651682f1141d591eb2382ff05e62aaab23cba905e22bf2a29cabf05fe306a609cb2128a6304ab22c4090725590e1528fa4a0bf42747d782a520bd59062778716ac7f321c2418c76ac6758cc65c563d83060cca96cd2d900dd58ee0268ddeac73090c7555637893e12841865635a9961a52b19caeb091232cab18c647197505c60b88774ac5f0c7c14755efabde2b22b16c78300d158ae3a886470d2158a63638876ac4f4a8c9745373890e4dcab12c8090fde516ab11c02d1d35588692d8100a52f4ce494b8810ac3f4c44034561d8d5a12c2050c6650d29027605080030139586e96c886aac33224423d451d8a3a0e12a79c8a90d211c8610d87208ee700bc3b953e78ac24f9a9a9c48729e512fe1a284be917317549a945558aaa22e245ac5671169583e33a960eabdb080caf655978aca565aaaac02b2aa92a2602c8a88abef1634afb55e781d6579aaefc1fb2bbd585e01b83849a4f157469352778ace49daaa1c55d2a85515626d9454abdf1224620552f825a57ba299c1250a6551d601e952ea8cb19d4a3a545f868251929ebc6d728bd4efe10593bea6e307e49b8538f84164f5a9b1c4ef26c52e16278938e87070db41c148118ec62042289c513170958562b0886aac2715ac1c2561189820fdab07c5570aaa491c01383af08f9583692d8108ac170f8c05e8428a81f19f4a0756098b1a163c3a656078aea49eab02c66505a5580e0bc84d0ac03082c29355ff855a0ac475555fd80b60edaafdc1e303ba06f2afcc5d507f157de2e685710ab157d62788458abe716541dc55f180ae07c2af7c22d05d13f96af78fe505363ec2af7c2b3053a4182af6c363259a226a7f1cfe305460a8480c4fe39fc60ae48ae55ebabd645b415c8fe6abd70a8c150902c8ee71dcc03255e9aa56348aaf3c1e903ce57969d6828eabc707fc0a055e184360ddc2ce92c8abbf136c28f49ff83f2080c0ff89feab93120cae455dd963a03dc55d55db9d463b2414d8eeeabb309cc15f55d78bba023427d84f307ed57563068558aba713a41ef94050a56076c0ef84d32ba31d0421555cf8e721d0438b55cd8eca1ad2ae5c1fb033157263ad9448a9bb1514a6e55c7968a2cec2188b46ab8b15ec6cc55c388ba5232ae0c4db14e556fe4558690ab7b30e42428c3cab7718c432a486790ce2d12a29c75b28a555ae648956b196556e609c8ac8ab6f12d428d8caaab6b00bcab355b3805e561eac3888aab63365c40b55af805e0134ad6c77300d556ae07195a9807e041aad3c3cb267e08eaad2c2d7051536562bc80411b29568e02087e4ab4316144414c79842e157463c559f85f656760a087ab06cd33366668b54ab37064404f55998a3632ca9f2c4df19554c1e9f29306ab2f1bac326544d86da51345e5559580420402ac9c04d1159564640e87971c41333666684db19a1563e2bb8713252956360718100ab171074ab953e9870a4fa404f529b8aba4a6aac4c5870b55561e2b18dccab0b18c4a8a5583840e1d8c1b59297267156069f48384a5274a4c1c2557f87360f2aabec04d0192377aabdc0352459534e25a94d2aaf30c443ea55778c6255d6071828eaae7) (q (ReplayFast.packedGroup 6 0x5efe13a82d288cb04542438464af7b124cbddc3a7079d1eae3d5975aaf7316ccbdc52b98eb60bf495c95c8af7316e496457b78eca1c5ab21cf21054a3cea822d64320895ed6338847c88a30d1c9e6406f88a21352036c06f000201b2bd9c769093e1492bd8c0412f5f15d43f257ad8ba20fe2b9cc5990e9951eeb0485c0977f51ec5df53f9a5ee06f26cdc415082231662bc87e4989312842934bbd8ed2128c29444f9841613dc27c852696cb0c1491d4a21867e0d145d844f9815e13dc1058a210ece13e41a985ff0e3a07043698175276928865108b64971b080c1b44b658942310a510c4a1092e12045b284f70416506c295874f18b251ec5c68a3d14a628c4510835705fa143433186c90c0a51dc1b24b8d98725cd45f24b6589ee082ca0d852b0e6e1d3c250849709465ce45f58c5716ca296c6248bbd04061814a3c8369171a201429987db27f12fb66cd8d44977f2fb419b8bbeaf5704940ab4c5997d2311c52c973518b15ea611c8156af4f5e7421357a58a9a1702bd1c5910b815e8627b9600af3f0ed4bcec3bb00ae10aab1ad63506d55e6e1a983f18bfe1c7a12bc043072507262ec83f0838f07240e38256ae93202440287ef0fea5d24169579984660baabc8c20d0946592e3b4852c980715e42038600975f0ddcbc84b1b96362ebc1a08c0296ab0cec5aa4bdb97b6592a60ec75f0eaa3072bcbcc5517ce0d1c5954dfd805a37f2544c0e71511165e2eb8596aef315bcbbc56ef8bc25bbab98c1fd2e615c0e3ac9702acfb0be4b3e56af8cfa5abab09c0312c255e562b4957aad1b1b54b4656678cfa599aa32c12b28c950d61a89434aa6b00d4a9a445f8a16117a3f1c35d0fc55e4e26b9582af2316542ac578f8eb6147abc6d2a306fd5646ac88384aeaf145cbab8cb4af1730f46208483187104c609892808b1b16343085789874e503ab3ad67519655e1e0a287ab06c5227e44f975aaceb59d457545978b2e184244fc89f2eb1538603d94e0af0b014c93a578380ea063404c57818ad642ea81cc04d009e40e2bbfc4090e2d5df62c3929aaef7158c90957798ace158485c57778ac615a42b791ea9d8f18843118ec6aeeb11fc25557738962129c093847e954b0bdc55257719f6204dc83852c7883e4b1a808d011026e460abb7d24302bd4b66435803125b14386027804d21c15c9631d9724aedb107c209576b80723a02bb4c56d0a7d5d9e4408d26addf159c96e4bdf97be5bbabb2c49b25955d8e26d8c6896fb0be45be48af85f222bab7fc1ff06025d6ab77d6ff2ddd5d1e3ae974706d55d860748454adf72b24b7d8c40921f081c0ff890eaebf15bcb1d575d8ac614fabadc76106d55d663b0861caeaf329c2428aecaeab0f7c21456a78ec2187444f93548a2f145cb538ae8ae130f2cb8483d0aea70ddc1ba83c897bf5bfc0ff81f915292f6e5ed833b068e2c3a5edcbdb06722d4a5abc6c702d2137425e4b1396ae0cec1a38b1296af2d5c19c8bdeaea315dcadd56738b2a59cab61d6c311615d3e3f495d8ad87203cb61574daa9613f2525c7ed14955c460f181eb011e490a12bc2572c091d263a587490bae0934b88808503e11fc61ac866505e609cc43d87f10ffe5d2eb029749839e0c625d6c33f17595d1ea658692ae8b532cb1557438692292aba0c8c5289d5cfe029822a976f0d145db559d890e5672b9bc5ff0e391fb6b9b8a13068228ba12bc2570fd95cf61d3847e964b0cf419f8b24ae770d0c19b8a10ae730d1419f8bb88f471e8c44547b786921eda0cec0f703395cde19d834714215cd6323875104060bf4a3f9733a9965122b98c1ff03ea284ab97c5cd0c015cb67f69131054241aab95c177069a0cba5dbc33f176d5ca62fd8558a7e3126c9f856ad8c1a0e9cb56572785fe2ad2b92c0ef08b15926b248a4905fe280ab24c2fb05fa283aa19d4332c922922a19c2fd2865596eb2d852cae4710dc5fb57218c8e29eab8fc3450686287ab8ec3b300bd5c6e105852cabdf57bc61e44e7826a139ab8cc019004602c2b8bc3ab00bd531600994c4ae2b171c45a571383ba0ba2b49c43714b959c63a087452d2558be3a587490e8a0bac0f896712c5d2eae19e8baaace31d2c3a480e72ce1459e81290b30542459ab88c0892df15c3e3ae8366ac972c7c5da834118312bde072810295e3592cb878af115ed5c3e244848719892bc62418af0ae1b119c1e5570b8b2a0ef2b84c3a709555c1e7db82a520cd5c16318828cadc35b845db833d16415c0e3ad875d18295c061518fe8adff081c0fd820115195ae628696b8a2a347a41519150adfb0d2460f56fb890e30e2b7cc5d704995bde26d8c3aadd71504b7556f5983a2c841a08bb6ade72a341a48ac2a897191c5775303a8964c0a5c4c11502262e22b78d52f0aa95a7eb54969e962b0cdc1a1834516295bbe55e81f5163d567608a959caddb0bf45c6419d86865b0c9e5819cadd7150c3084bd982d2059c5ec56e989ba31f2b73c5671bbd5b960fc83432d864f2c0c956e386860d145ab56e186860cdc58856cf8e961d043a487392d9d5b7e2ea83f4adbb01fc03e81f0adb7004c00a80c0adb303ac18f8288adaf015c1dc56d584e6501ab69c3cb07a2126c1de56d189365032b67c59b04615a9e2418ae4826304c4b5382eaad9b4be432a4bd78d8e2f5a3dbc6c709ba05a43db56cb83ba) (ReplayFast.packedGroup 6 0x35c415a879984ba379a30ec50f0a12186421c8261907a21946c841d7992215142ad861d03ae0984245837f10261e6442184408f33204c40a881f10720e7c3cc8e3b1c3e3904233845318bb143c2868d51081e21561ef8c8a8f33143c284980e84c315142ad850f0a16122c1bf8813103e49cc1cf87990f660f5c001807b254a1e6c15c8e53056a098412c8dac8f37097c68a47998a1614243cc8d751c32524440c886509c21bbc12e8de88f33156c245885518ba35843cc879b007a4a9412f8d2e8f371e6c6be4d6184be34ca6a8c50d18cd31762ad848b0a8a35e4714803d254a3894a4982b91aa121562ad848b0a1a024401b92a510aa31743cc84670822319a62ecd7d056a09746f648559b020ad412e8df08f33119c2a285410a1a114c98b801d077a0f7c63341d78c3a32442a2855b03ae1e6401b848b254a0e14409881f24e60e7c3d98d7d1aea35e46c084c108ce114a3cccc910ab61e643cdc4410ef220641bf4799992218740eb8d150a86156c287850b0f3210346be94b91af2122c6c0879b1aea0e7c411881f105e204c1eb800307091e6e286846718cd1e6630e85a10af9122e28685090d0e0dfc42a848a83af18742d08c910afa317426b98050bfa156c01e8385103a1f242f0872d039a075c39385fb2b6a033415a87990f3621fc40586f706d22fea682c50b0a1213cc9b78c7c98bb156c01e92a5070a204c40f9273073e0ad43d98c5d04ba37aa62ec40104ba143c285850d1bda37a42608c2518ba0e9c6394ce984ba33a23d9c50f0a1638da30ecc910a8a34142b887b3102618749398e391a123374709803d1ac233d467c84c1263e0ae466c4e3989ae205441c881324e6150c2ad850f0a1200c49528e391c2610ec0648e571a2a35f4a5c8d789caf156c94f4e539a5e344469494931a6538e62a1850f0a16394cc0280c91a7a395c1eb807b1b7f09446df47b38ab621ac6848cdd007a4ba230ec81910ca18746848d911a0118762ad881910ca1cc428581d3039a1c9c2848e392d0e394c72598052fb6138427180c90dde064c3d9861cad0f20644328d911c8a361406482b51a6a096c6f94e399032219471c8d910572361271cc2b91ca534162ad8d051c7239244358e45103203244328d391b22097c7274e398ab600c49528e39257a143c28584c11c5e21ac40992731c260f5c727807700f634e412c8dbaa57b143c285850d0a1230ec6468ca119560e9c24983c69ca7394c6c452a5870a4a942204e579c9634f471994b91c751106285850d0c421102729c5711b193916287850908765f641bf4e23836a06e46a682b71bcd1126310850b0a1a112406a92bd1a99364628585091b21378e00e93169ac3142c28686211ac24ba26c8c6eb09c1358695284409a830324bfc4d0d802a49c2648cd0d1bc632446b082ad1b2134366a08d0c9c27143c28585c507a9343611c8e531a1a601c709850f0a1210e421d861901925a1a6a0cd41046636a26a0c2391ca620dc40f839f1c4620fc44488410f1a32446b08d0d005a601c709804d0b0e01a4035929b019204e472b8d411c8a0efc6ca439f8a1e14341cf580388ce30e271bc07707ad3246c038e13192238dcc0188370a1e142421d980b1cae601c709949f1a1a03246a0580bb00e384cc058e530aea324471b80430a1e142c28685c507aa20b4410980d0fc9602ec038e13192238dcc0188370a1e1424c058e57301f186421c580bb00e384c6488e37300620dc2878509293e350421d80c91a19600e287850b24e60f541eb85c500ee5a1e72b949f1a813306939888d2a853246c038e1300863244aab83fb1cae095cc078d910f825e54c018d409923601c70980430a1e142c284980b1cae324412b92710aea394c30c8439106e207cb438cc118d15a1e28683bf1a1a52647114cc18a125a1c6404c91b016143c2848cc107be32446475811903e5262648ce57300e384c0219687072e394c30c850f19215a1e29297ef2c02149c39a8af72d0d3306c038e130086142c286981319821494bf796010a4e1cdc57b81dd08f63282660d80b1cae601c70983971ca61864c09850b0a1a3304c058e57300e384c1cb8e530c32124cc0858138a16142465558118a163132c07d8071c26143c2868509104220e421c86191ca660361e08d0d1c46013c1d0580bb00e384cc04c0430af20ff49385807aa563642c02c50f0a125244bec843ab00706d404180b0afb7143c28497dab0031e1c41d843aafff49ac03c824502d61db2bfec68d0b615e6e27d979aaff700741168288aff300ac03457f790521f24ada57f5893a5ed22f4c6ed0aca17a2bf9c64f0ca25752bf8c3610ce61d32aadc08d2ab55fa602e97e8afdf083429357ed8ce21adabf5c7390859488e9118230afcb5f9415c82a31fc13da67a582a31ed15fa62ce83b8afcf19e423e57e59f5a0a9482e57e3a75a0a2abf0cc430c8e31024e8c9d50c8e2742319c6370c661d32befc6750e9a18dc23f57dd98e2191c63757dba9225f6421c406581ea0192becc83b102d5f5e316862b0e995cce101875d2e660daabeac6d706655f4e95686df0bba0cc295bc0bb256d5f462b885c0af9f19bc3368558af9b1c64b94c5f52e515f2e092820d0ce64cec184815b2aee51a2be4c663090e1a52be3c30926ed5f1633897c3874e2324be0c1eb085949feaa9927f2a7d))) (q (ReplayFast.packedGroup 6 0x349470387991bfe33b4678883710861104701846710aa4af23ccc50b0a120e7c41288650f32138a2d3c2d71922097c2d3855f0f36122c30ecd251c021ecc416883919e233b22d3c2d71922157c2d38e051a6639140648cfc8b4f0f7420082d71922157c245861d1a4a381c42b88630b4e1e660c887988f373814699883d1c510b5e1ee8c3505ae102c20383fd0f3634cc71487b3105a20e46788cfc906334d46788d008f3702646488831088221144238839105e1e6c67887b319e920c628688311a5e3374694839f104620bc3cd48318a1a20c43d98e2519ea33c441b881f2932337470b4831906220b4432883919e233e4680850b0a1a14242718187031a33640218af70fca218424d8ca299e3143c2848cf085af0b5c69e8c351c823244287850d0a123424064843b106e207c42194990882387c71d8cdd877e600a16bcc351c820264286804105ae20b441087e51a120efca4c8e1e85af0b5c1ee4c3587ba30d4648850f0a121874429885724e620ec21d8d4d1a7a0b5e1ff8e3305ae36fa61ac40b07fa324428785090c3a214c42b9273107610ec3cd87b3019233d23cdcc351a590f7664883dd0f363374a4f95451a2a0ae46884d1b8ed2149266ec3dd0f3655141ee879b1a3632449ba8d5f0192336415c8cdc9abf14346af83a714e1357e2878a6c9ab70d1c9cc4d1b99aa168404c83cf072133c6064843a8f3732441ee809924e2010c6c682b91abd0f761ee879b1922157c2458e4119ab14246d6479b99aa00f401b879a99ab32442af848b193617a42e88099254a0e14409881f073e180412e8cf11a3633546be82b51bd933562338cd49a37360415a8df099e335d415a8de899ab142c286850918e631d436a84c1198b1d9c38d4c9b84be157c41e8c9b10d6335264dc81324e630d616b82531a3520f601b92930f6517a612e8d79056a37aa1eece0f1ac2324216bc50f0a1601ec2e583dc84c3143c285850d0a1232fc1d38c9883af1d9c292409983ae150c2ad8c910a12098404c82d70c3230d441e8cc5193617a46bc92ad04b635b43768cf109da13cc65b4cf1998a35e40418cc7808202c22f4c55b01320b5c64d883d2b6a0b5c30c8cc5013201042ad87bf0f861f0440f8843254249741cf85b10b561a1c29b85e91c2e34e471445e98a86020ca5c80b1037217a42208dec9937186464d8d852b6a1f0c3e092a124ba16ac29b825b0bd237ca662c50f0a12384c21c8c9f907220b264dc6190a1e14243758439107220fc4478889226920f630c850f0a1210241ff8439106e20f493988651c2636447154c3583ae32441308c3519e1313633886b4986b098464886870902075c16b8619013215d42a0850f0a1a142461a8c4d18a23314bdd8c9a989b01049c583cf189a57acb25876903be082c35a80b1298a19c404194ae989b143c2868c9f2f7a331a61ac50f0a1614241c4840907fe30d46288c4d28021492678c09919e20b5a69cc3bf072533c630c8cf1073e207cbb34cf18a1e142c2848cfd19e20efc69c488790b2221a69ccc3518a23134ae9938a85af15e46c680990a8a156c16b8d391c810b5e343861d10b2221c15c8d5f05460abc2d68dd91bc2161c32e82d71b4934e6287850b0a1234e49c58c3d1876574c6174d398af236342ad83bf1a12387c017839f1b9a20a22d3c50b0a12138a04cc5790b4e186469e8d8d006a34e40c38d090192143c284843b10821e343cb97f9001602622d3c5790ab6143c2848d5b087220dc41f881f11120e7c2d38e1f077e390434385b09ab730a469c81870af2156c287850b0a120e2421c8449107a21942d384e31c9534e62bc850f0a1234e46c68d150c3210e441b883d103e49cc42c8865073e1ecc6ba8d791ab630a41fd8d911b09356e2868509077e55b46c04d4d8192342269cc55b0b4e15e415c82a31abe35346ec4d0588425b5a2d3c50f0a12186421c8839107e223c44485eb0bda14dc32385a684c3075c2ba8c9104c234e42ba85791b12341415c82a31ab637546a6c043249d34167278d051c920ae415a8d5b036e37da682c187006a142c28486eb09ca21a43cb8d45056a36ec1278df691271f24bca44498a16142427884f7189509860eb85750af2393c2ad8c9104c210241ff8e491c5e1bac71c426183ae15d42bc8e4f0ab6324413081871126112472448938a1614240dc8d051bee1bb463f84ed1909112628585090dd61394432889304a217bc2e38dba84c3075c02085750af2393c648850f0a1602c403880831c5e17141ee9273111a4b9412d8df683af075c6488d6104c2075c6488e0f1a9a11244468d711b62100c6e34db1889222343df8db11b8f38042e2825b25ca379a6d8c55b0106388c0588029245911262a192731086384c70080832972100c2248e029a9b075c6488d251ae236c415c8d4c9b6335c42a28e53006a143c284843b10821e5c71082b51b620a8c6f38dc701c6550230ec50d0a1255b2130c1d71922381c30e8e0b1c3234942b88e0f0a1e142472982610875394e0648cec9c33075c648861d1c1615c47078e070dd6156c70c8e011c73384c2e292569c33075c6488d711c324b6c15a8de69c6f171c2a34e199922075c703861d1c1615c470786eb0a86143428492c104b61c7c6168c8518f6124c1d383c88c3b075c6488e070c3a35847074dad9aa2308c2498c6a9ac3) (q (ReplayFast.packedGroup 6 0x5c3a3d9c2610a0e026431787390e6e11041d387b28a0f2e8c13087350e720264317872d07be141c26881e5085a14342848c75074e309a5d1c261013218763b487670cad141e13080990e6a1ce4317872d07be143428485070c3a31d2396c4270dde10aa30ec26101321c243b486568a0f098404c862f0e721cd439b8441074e1bbc21583df1845110662e842c84c30264284844118660984317850719aa31ca283c4410a16142430e8caa84c330cc22085091a6a2e8c28389bf0e5a575461a83eb07be156433c8c5104c11cb628484411a6634d4659872d07be31aa396c0990aee15ec26b863f0e5a074c0e6850918d613c42778413168a32dc0488d25066a0d045e78cd984a220d2283cc330882026428485070af615cc9e98c3c8a0f30cc69a8ba30882141c28489bf19b12e8e1bd837906ee2e8a66cd5d519da33a4444855907d610ac0f78cd90e9934d622098129a6711042858509195630cc22085090c3a215466ac3a7187918761ef84410c3930ce41884418882335429681dd03be4d6c2858c331875326e1d38c9a99ab124c2858c3b2ba63352220c50b0a1a11046504d2f8c7e0cd438a970f0a4a202424095be9a5b026434086569a5318b431796029a4b4ff497e4d2186aa1e64a3583df0a0934560c186e1065d344645f880f06d1342602083a90fc9067617d819c9a03078429548c98ce212644644cf9a9961a3a66cc73f08e21bba628c1ef03d6141c3a68c51074e3362628c47f0996109a16bcc27133e0b5c2ac4b638aee1802225c49508951a562bd83908897195c04c42d78af615cc1e542618c1e0ec4216409999f20b5c34a8c510a5a07840ef81dd04c214942748b630132141c4cd899719da34043a295d5089611ea680c8890e9a10ac33a83eb0ab133e616b82610d2a3144680852498a32d8c16b82610d2a026428787370e6a5aa46288cf91a12149c0ed81dd09a61344994844b135a15641f28c5a9a13098416b8c511a03143c67ec4e918b533e6628850f185d33d60ee852698a31a545b18c5119e31ce439b97c299db15342a783b119d1314616b82611867574c6114b638a1e1434645826105ae1106ae98d5085af110416b850d0a122d8c62884410d2a14342848c3298a31104130869501321434284837b18a2110416b850d0a122d8a628cca3089626fc6744c339936328a5b1c3a71945211e1d393f10e8a109a422c17d004d11262878c8e85af143c2848c3304c21a5416b80990e6207343938509108e0dec422844b131a575467483b1111215641f5842b16c607942698a5718a2309c224936317ce5e5cb538b8d0bc220142ef87db273933a6aea8427085a0fac0f597e70ab1211e423884499bb078c0f595d109a9211e13086951936211c3a28741083e51c423d4847908e09840f5842b07be33662848c26908f1a5464d83b106ee098404c850908f61cfc33a86ef08560fac4c685588ddf079421084d484c31a54287850b0a1a14241308847197e32643778c9b88f211dc0f587450859211e286850b108e3282612d64b0ce25aea423c69504c2211c612847698fb4e541b34c258a1631f41d38c3a908f1a54287850b0e6e1d1429681df108e10ac64648478d2a098439b852d03ba11e41bb85252e3619e433a884701323092648d3cb06cd30962858c7d0a0626e464848478d2a142c3b3852509ea211c64d8c7d074e3092130c5a70d2a09843d9850f0a16326c1d38c8c9937143c2858c9b03ba077c23e8745085a323264dc52d0e6e1ce423e97c118fb143c2858c8c84c314242858c4b0a12142c34a809918fa1424285850f193209842868cbf13c60decb058c9b248e0e2c1e44c9bafce23243a28675084e32461f0855898e7109c214874518bb07ac23f4855884e10a43a093ee8f33060c9c0469581321a543cc88550916143c2858509191e26fc65589c3074e30d4b38844b2ba920c6286850919451e663cc8830986b109c21584670762079444484d4974759c421348898db21b742ac4799892a125c249848105ae1e6234ac48105ae215434a8493092e12543cccc410e5e07343938ac90f322f9234ac6950c3921562868509194620c641e84a1093e120416b872f039a1c9c2868ca7180a1e6457246958a1e143441888550d2920c634a83df0a1e11042498c2e8d2b0b5c2d388310d2a125c240872f0a1607343938caf15ce301c3ccc3012c691a5628585091062332c2d3848105ae1e6424d8af30a12142c6648c110e5e073439383010d2a532cbad486380861f92418c5090b4e1264285883090af535c1d048478a16143463948458a1a1424622483d8a1a30e2418c49518951ece2858c3a8f375acc2e0859108591e66285850918951bbe1308c4a85f30be44158ba28c3b142463541038032009408145e9802a5652270c58f0cea1562245c509187911062878509191d0f762878c5a85af324416b86190abe143c2848439107220fc447888925750e7e411883b08710dfe37585ec85af32441ee82d709c2157c707848b1c821434284837f1026207c421839f0882387c71d84670b4e31742748ca28b4f142c2868ca089c3097c16b84e10c3a324464d85e9192113861ee85a71922157c1bf88151072100441885091922157c1bf881910ca142c27086ef0f32097469047998abe39140648ce88b4f32441ee82d70b4e10042d0850f0a1a) (ReplayFast.packedGroup 6 0x38eeb6e969a82630eb433e81309c7315dc6b84e33855e0a9c8e94e2f8bfa17dc2ac4e2b968e302c6599683197538a63398bdd8eca1af25aad6f516aa2c441a38bdc96ab0ce45aa4e27836a5802712c0ef2501388e277810a957f1da4b8d4aab95560bc455f4e1f8256380270cc62f08b1385e3a287390d790fbe05e83ee9c275ddcbbc90930aba4242707c64f0ca21562706d0ad0d1242c2557cac3067e2aba55fc2ef157d382e39a833095572aac17d8b829c0f166433883bc9c0b0ef42a583f89c075e342f64e018ce211ea6ffcfb5053a41926fbcbf509062fca6f9c20d0a5937c61bb83ad025611ec22785589bdf15842c3851c9bdb41d434390789bd71d9c27a852487df0fbc2154de99e9a06347da4da1880236826f3c71116c53796462882a871b0e4c1c683909bc3049c338849d08f5376627d84189bab19f4b424dcfa60e5852645cc8b2129371e19f8273282a5164a034dc5827a52b26dfc04d298136ee2ce8233105608c2262c5d9098a0fda6dbcdb5049e0cba6d8c63308b1215e26381a309fd110e027845d10ae110a6d7c57b0cb536b626084589b4b0a8c15a82b91fbd36466c882a1056645326c8d00f05363faa6c6c4a502b936261068125060a057a6c2c6732f8d36061a486470df535fe19c93569adf17bc92a87d49adb5d044154d558a86154432d4d319aaa37bc6988d7f1ada00d46c08db700ea52ec6bf8d6f2f2a38fa6c0cd55049e37ba6b6cd551bde35b46aa8def1b0234c612d8d309b0335fc2b4835f1aaa37bc0c383551b021b94449c5ef1126225a6c0c35f0b8e17146db8db51c4d35f60df94a903752c1e58a8b25160d35e62c393ec9aeb01dcacd4d6f84ba35ba6b8c62f0cb535be6f78d559afe355414d8dce9adb097471f4d5586be0d847048e43057250446aa4d6186be0d526afce37245935462a884589a9b09cc8984d3d8a225f5a28ac515276134d62a2860088eb11d41de4d33a4b6041c084814b269134bea1a832f0db6196a696c1e103da0562692c75702d213749e64d2386724d5c0b3943a99fb1ca418c4cfb8a82153432d40fb867e03ea676c6730d7925ceb92944e92e325cc4b8802695bf0bf417d8ade99d7050c674c1ff27b533562e883f699972adc1788b7a998f16d42dd8558998757a46894cbf843a098a64bc4112f5a1062645d7e522ae0a8480b4c5d8ade158c8c34c518ace15842b59212989f1584bc04c37ab02027261acad718ce121c63745538aa615243004c318a96150c2e04c2785fa0d1432382be982319cc1734ba38e820cba579cd6f17462bcc14d8de495e72bcc6b7824f04b609746d78d231c1a2f8e68b926b0f7e5e52579cba31ade0d7c5798d2305363794127825d1b5e38342b497950f8e1f0c3ca92a117c60d5437294f697c7093c6d78d6f006a061c6a24af384a2096c5794ba39ade0d7c1b08ceb1b892bcea828de4934315a4a73979490eb07fc1018a0c90df2ccc63884df18d520f69db8d448fe3085c03a876c8fd70854bc247e7819214fa3d1d3eb10d51df601a877c8e5b1174a4c47278eae0bf443a88092d16201a2c0c5791b410b461ff8cc6838f158cada93a72a6d03ee17982730cca1b243a886470e4e1f9c45488b72bb20af434786f30aba03ec3fc831903a61fc43098581007233ec91640fb8c8e1b243a8827305e61c9c45b86f30dea135c33288a90d1e15743f395d92c56120415e80392e92071c43a87ef05a259f4b02858703aa045c3f8861301f63024bf78abe81f7137c07d87a30b55071e1798273038d1c9e3f587f52e95143eba787f88a0f05e410584ed037d112ea1a8177261656ac0df44498ce211da1eece5d1ce60a8c72d426183f621ba04cc4490a0e143428582610a1e026464b849318610266283844904c2143c286872d0a1e098404c8be2839b02bc20c4099907a0264224844b0a0d02662248507107a12541ee84e904c20264397850f039a1c9c3b386d5279e076cb6286590aee1c7461b82fd1a5d21162c883b48e5b124c64545078892026439688450a0e13a41ee45078f6615ec293852503b61da4a43850687bb09841ee48458a16143c1308c8c906318bc97d472d84c2143c2858c8d04c20264287872d0ae60f44617472d84c2143c286872d19160264315862f0c5a1124130850f08f6078c67e84d08e5b112439687b38ece13ac292472d8a1e026413084490ca61da467e85248a0f134439a8524891713ac08543e789de0f9a0c0c18110891126284826108910fae11a83ca85f3049c16bc20902b1098616b8ba304c20be4678848a85f32e8c41842d797460be413087390e6a143428482d707be109c396846719450b5e04c82610d4a141c32c82610e7214342848ba318ea1ecc23382f9084e0fac04c89a10a0e150416b47b38a122e8c04c82610e6e1ce4352850d18ea169c9f88c268b4f12c425583a708810be613082f90ece34b42d342f98a12142c13085a70f66312c28585090a1a32fc17687390e6e0e9c9f8844115e65c9417c47b38b4e098404c863f0e5e142c0e687270a1a14243d98cbf189633c424086911162203c1b58c108f67169c13087671a59169e13085a70a1614342848cbf0ed2330a2d3c5a704c21ce404c850b0a12332c35297c51895169e130850b0ed2169c6788c4e8b4f09843b4850b0926313a283c5070f66169a619c6f52726))))) (q (q (q (ReplayFast.packedGroup 6 0x237c46cc4dd28411f361b5880512720d7404c95ab10ed1cc604c81d88ccf24e41ae87310c0a23e448980b50226076206cc8050fea25d4adf82391272087c10e816306560364302896911f22364489833b04fe55b44a8427f843e086c6ea954713ba27d4243973481b3087c10e81630656074c0e8880710fe20143ed89750eae56fc11c893906ba09bc13688770b12577c8a0866b0cc6199c1a280d904fe0c4c76194252a5257a213fc93d2a8e25aa06cc21f1d32416ca1287cd0626036413f55e98eae00bc91683450ad2192c3795141900a1f6c0e8893904da087c10e8163065623cc4b1914113b9577e402821f043a058c19587f504363754af488cb11ca577c47155e9843e086c6ea880512720d743ab81d310ee08740b1832b0fea26c44a8896911b2577e19d956c936320143ed81d1127209b410f821d02c60cac21a8437136245044ac97bd12b9450619d83131d86452406486191ec6097c8a549b1843e086c6ea821d02c60cac4c689b112ce253c1d3833b062619948a0905b1d86071c8a446258fea1814364831928fa090437985e50c4955a619b9568ab7f155c10f85490cb648a2ad8c80512720d74302876110ee56ac33588f2ab5720143ed880d06ba02d4101889b2b370b3c0ec5595841613dcac054c38632530c18d55818ed214aaab6c939043e084410d821d04e643c482d90c322920c647618241044a56d401797ff0f7d55a61778d4caa8f087c10d83072801550641794e0921f243c4be8201120954963318876aa0b00dc6a25503843e086c10e832d06561cfcb3f54c384821892a05d71904c54f4e6ea84aaa79b196438f5307824e5fd2930cfb7052e419a643c21b190d0b3618a82cb059a498297ec92f0672259a4dfc8e711ca0ce446f4927937e249c26d89b8a57b080cbad52bb9baa12b2946c4f72469495698b848a9e2b0cec5c64ec7a3b2421415191469c17087c10e834f2665356e2ab85490cb533f626e9438997f087c10e834d27f9321e18585bf0475318e2ff80af197d24d667e82d28df7060c49a46f98df61c8c37c4c4b9906318c2188c8694fb119c3d049fd890a530a4fbc69b0d4a1d324f4c1b501064df24ecc5372b61275662a8b2b09ba312a4e1c5870ac616b24cdc03b133526ee3a287390d6926de337859e935f00ec06a899ba51a0e124c4cc3b1776310c61c8dc7170d0d963ab8a7d06c925de1a28b3892c3093c19949499d8e3b443148f148fd7162c3f548b5806222d249dc1fb03f207dc5234935843e087437083328def137c37b492989aa133c36a850492170d141a18b4a91fb15c430047ab83fe1eacaf14379a072377a1bbc4a309ea4f4a1bac98906ee0dd41bc85bf079523c63a0871a917b1da424f96a48d8b0d5c0b495248c1719cc17444518eaa147a1bcc37913361b141bc899b257a182c22889bb1252136c4e144518c1611449e68929138659b44bb486d80624ec2362c4fb13d1182e49a837886f71b1436187bc86f323c44ea899b01322524494898906f60de445e89610f3226ec0b484dd0d8e11443a888fd1336276448589b703ea21b44d7893b06ba182a436c1f5136e0ddc1bc8429127602cc1ae886c93e3199417b8690917b266c4788949117a24a24a4c37506f24bf245ec949117a27524ecc4a12ea522f60c3837906f622f426b92bb09ba26eca0584cd13a3076c39a852a917b0d0422887510d9225249e688fd13a21bd445e88ab0d220bf44bb486da79a0ddc1bc837b10da270cae98c73084e276430192608ee31dc403549e986ea0de42ff9254935307fcbad494991e224d649a899a91fb11441bb837b11f924d61ba837909ea4c1a47ec6630cca2522228c45113e227dc21b88fc88a326a4a81893509d227a427a89fd0d8e135c1ba837911fa07dc22884130bc2356c4bb4451aa0624d427489e902d213d44fe8e0b09ae02442288976aa070dd41bc89a9081e097c208475b8eb6577a7e5cfa51f960a8c7ed50f7a1ee0a8c89554e7868a0bf440854c3822a578aa60c223256d382e3a9875113ed2766286850b13b121e60ed8e0a8c17182c43c54bbad1e1fe2692c3471a4952e61858d8ca79b12049e654af841a51c29e5c34728424f2ca2354ad8ed24b4249ac93509ee26a2a38c7670a595166a618b8c88bf0d5c22f880d26e150ee0fc8169032d50e636387570de907a60f4874ca80319cc17253fd82ee0caa9f7c2b50566408a695c02f0ad234aa9f5c23104754f6e2c28dcea7a71da49c253cdaea626229d8d61b00d54e9e39f87350d714e7617893998b165cfa9cac6b727031cfc38c53498ac24c5295ec4ef25794c1e2ff840ea5fb13dc05784109b4b12a4aa3847e9b2336946c852e5a16e418c14c90729ed33da47cd52bd86f20decab452bb9252137c4e152a5824e11e294fc127093611e25dec20d17794a4e24f8deaa4af078c0ee81bea4ab02bc20b49cb841a14aa4dbc37706f6044c08a894891e323c44e18437139525264a4944f136d418615a9060a29b50e48cd4fdf860e304272bd397118a03ac0854e53a716095c0de4e4f84125112725c2092d39392684a918b055a405a0c2c017002a069c0c24e459c8a0ad46c84e459c8a3ee414f8fa69c8b0a7415b90689c871c34381874c9c830d349a34c8bafca322a44ec4df2caa0d1c44e88069c7f0ddc1d695031c0117362e685cf0e99) (q (ReplayFast.packedGroup 6 0x1f6c3fa92ed11360c6c284893d2b560b2c43b9147096e11648a14509927218149aa88050fb6226c97687f50ec2142c05a80d90ece0d74367919b10ee0b344a98663129614942498940863705a428581f7127202d410f821d01b24ccc1ae84f512b6250c166919a85930b1c4ba8193016e03641648099063624e40fb819326aa20143b0860501b202dc3b3835d0a12279c4a6866510ee1b0438e85ff1339142606c80b70ece155c2a486d50cb21c6a164c0d90ece25444fa89e50eba0bdc33286d509d62e3438d88090c7e22ac34884810f650b1e06c80b7058e0b2418dc4f509d62672164c7670aae0094292852b093e12540ed898b262e042a163c2c7127225d40c981f7016a036405b876706ba142c0b482c926aa20340ec97910636149424f84951712241a18dc4f5132d0b2606c85ff13450b1e4ba80b701b20b24163850913c90b1e4ba831b02ce026416345098636059c28582c7138d0c6e06c80b70592087c10e933312d225942858169058d0b263b3939e858f07dc0c9893926aa203418d80b506ba076416382c8863702dc06c821d06ee502a164c9390c0a07dc0c99355100a1f6c44d80b504da203c3b0821f043a036499986e506ba08444818901119a0904ad58227059a21ec82d914b0d961b32163c0b7043a03640898115129612541318deb2e31064e10f821d01b24ccc0c9427d8a56099e0ee82ea83270cf41a1895682330a6c7de40b7816e064c4be40b7832625fc05b821f043a0364999811884cb4cc44824193816e087c10e80d926664bf40c981191261064e10f821d01b24ccc05b833925fa25a408cc437137d02de05b81190326254421b88e2832704640c9821f043a03649998969043e087406c9333086e23920c9c21f0436064c13990c283974bac966826e832709f449c823f04820464163850901b21b941ae821f0422099c13282270326416c18d876325d6201416481cb02ce0c5c2ff88cf10ee452c33486cd8ad2220a164d2eb101a087c82d8939044a0b1c28480d906ba08440ec8113022e0b2489886cd0bfe097c7b18239006a452476195b50f7e23543b646cd843e416c8a585691d861dcc21b8d2a832724e413282670a120d74189819305990b1e10381fb123d064e3b1875f12fd046605b894f04fa24e410f821d01b24ccc4b3823f125e0b1c0b388d712720d74108897d11ee24ec4f68d7f016a203404c87b50f3a07640c980cd0226046408b8667805a1dc2163c0d9043a024413185ff133d02de05b897d125e267c10f821b1baa276c28681f9043a0364999896702ce24e42ff8263012223dc05a82c7101a2e341b1875d05da50044f742c781b224e41ae821f04361ed40ec8199021a199a05bc21f043a036499980b702c6072c163891d11be05bc219892d26c62492163c163043e087406c933302ce05a4472896508664d8c4ae41cb843e087406c933312b6059c49140b992ae059c48f40b792720b1c05a88e712720b1c05a88df127209f416392eb101a1ed413280b7017202d40e586cd127202d447546cd843640d410f90c301b21b94108821d0bfe098c86b80910b8e15a40c988cb0bde034c01c92a10ee90b1e06c82c70bfe14ce4d1843711d50b1eaa38509043e086c6ea80d912720d7410e826301220b1c26b93b90e3e0bac17285330c7e0434176890f0efe201445492eb12f257244c042c78d9a0b1c284821f0436375449c835d03f606643bf87b1021a201c17192eb060a25e408a89048d9b1ebc40295cb25d6247a333c2eb09ae4ee213ec66704fa25f4497893911ee27b497692cd1afd09f6333827d0637239c21b897e84fb09f4163c8df086e24c213ec0d91272087c10d821d0672059c85f90f125d620143ed87f506361cac36786cd0d9609b405a80b9016e232c47a827d21fa23ac16385ff09de238c9dc82e48ccf087c10e80d92666259c472843712d109f610e9049043e43c410d90bf042208e48878eb70b0e158c01787ad0f7a1dec929827d284909fe354823a81b3087c10e95bf05da08e406c898313f223fc3b0820306d6026421a8437132626cc4f997bd04fe25b4196832b2a061b040b195b112a909fe06c95bf047227e447f8983127218143b08203086a26cc21b89f313265ef44f089ab2ba627ac04c80b506ba05bc367940311e60c144aa40d9ab7e25d406c81f9040607fc46f88dd197e0c1418588e511c603ec47d40d9843e087406c86c10d8e1b24196896512d2239421a843712b62574ae9896681b325d43ab95bf05da0dac402823912720d742ab854901b20c1418583450caa09fc47c86670f9a23ea47cc9390436087430289f50c8e444c13390d88ccf20143ab893906ba199c4fa87cd8cca191c6fd88768ccf20143ab893906ba026443b95ab0cca19ac4d889de84ff201c43f875712a2254c32386f30c32477206cc9750eae56fc176836b100a08e449c80d90cce1f3413f860511e724e405a82ed06d620341ae88f3013210d418381d9120225044a2810d022a23244a5427f922609fc4a848f3927202d4402880d06ba087c10d8099086a10dc43b81d90cbe04341758953128225144a786632f7a252a3e6c939043e086c47c88e30c0a3754a81954711e62394b5c88fa8ccf25d43ab95bf05da0dac06c880d0cce1f3446e88cb100a1fd440687b512ea56fc11c83452ada239437d8cbf11ea) (ReplayFast.packedGroup 6 0xbfc132400f927223b405a827f016e249c11c825d04b603d443089c7001e09ec29a87591272181410f8211043608742d285a304ee1a0c8938f95241a4594872804d04e9003e49c8605016e0cd446995ed04f6003c29ac0c91f3d003e29d8535001e233c0648f5084f73c7c30c8f1c84ef09ec026827684f724e41ae821f0422086c10e90c12192410c876826f1b52171cada87df0f7e189c3994277843e084410e88cf20d23d4485e905704eb00ac03a85c704f654e413a827724e909ee3e892530ef609ec3de48cfab6a00bc3df87c70f8249343c585ada4ba54e416285ac90c302dc19a821f04361204430897f0eba2e34b99880913ba22ac6ea89f112a121863ac8481016e0cd410f821b12ea3a0cb998809136a22ac6ea89f1128d03d605b892704b6097411c868111da09fc4d6841b043e191c324898f13f2090c82f921b01ea271c4ba89390c0a04d405b8335043e152400c84372bda013403587830f1a207c40e953b070a3f8c64583bf10c230f207ac6850c92190c34080b7043e086c1868dd513a60d3c1a980f512fe244c4ee8509126103d624085a3136a242403081fd127202d41ae850d022a03d405c891f01ee4fda07ac1fd016e0cd449c82112d6250a4acf88cf123a08fc12080f524e9274e34089d293f3120405b8335043e009410d801901e6054c080830d06a637544c189e113f22464101876113570454acf498f843e263c4d58ecd01923d324d5c6871e920324751498f8c92191c10f821d0546263c4d5899f21f21a1c87a49ab9ed61a1c7b3498fa2d61a1c8b14927931e1924323827f124e23b405b821f04ba096c4d589b19e7a032474b49ab854644ec7b0899f9c6e5e524c7c27f11da02dc12d898d9f0203247724927843e087487790470546441a46cc16911b123a66ea830c8a670f7c20a427f816e086c4c68d5b0e2a1c2c29985250d5a09fa299c0b7131a09746ad871504b615242ab8019004a538c1a989ad043e23a429985bf082a0f7c493916711da249c2df89c7136226aa4c6c5570a921962299c533133d23a64c788e9086e26324e9c9d30c8e273a4d6c9c711da10d44d64c6389ea10522d6c5ad293a01aa4f5c6fb1c1627aa627c8ff02b131262b9865a8b73016caf845b38b7216cc2ac4c258ea6191c17e86f327263a0a60ec9630379101620283f70bb21c72592c209264206ea2cdc5110b35143e287941493e7422c152905a93df02fc01349ed8152028c47d49e58e2a18bcb359318872b15d402083ff07820e524edc477281e19d41464325864a0d524dfcd6d2fd2599a4d9c7450e721ada4d8c0c90c323c624d5cf970c323e622d8c353038516be02194888a5f16c429785ae934700b4a7d499d8b2a5ce24c9c2fd2e8a51fa1bac3751c1d262e1ba8e2e92f30dd4b94496986ea331a4b2c3752f9922261ba888889c30dd4270418186ea06024b1c375278525761ba97b892b30dd4be7495786ea4e0a4a7c3752fe5252e1ba976e928b0dd4b88493d86ea4f1249ac3752ba924be1ba95f6924b0dd49c8472186ea1c82487c37525c105861ba8160838b0dd40e2490786ea4b22481c375248923fe1ba924291f70dd4923402786ea009a2acc3750ab123e61068c4891ef0d1cb2b93930df123d619f941491e7202440287ef0fea24d2475cf2505723d7a473d6431ea123965e594c72b2d238e0128019020d099610f821b04ca24fa46fc10b06a923760ff97868327064c20948d789a2325a0f4c1e703d12356101836a919b1d5c78a48cb868e33f2454c3351c8921d61d28d3c8f9b01746dd4117822e5efa3d9c4992f8914263ae8508897f155c25f42d58aae0b5223ac59908e91ec62508d888f5b1b54b4b479d8ade313a3b9c20710e90b4604182d08d9b1254612458187fa16020bec4a32f9501be0be806e8d231d8c60e43ef8c1a0fba2aac5632a691426180959c833b07fc0ce44bf8cee5bc225bc60f2d590c6e3ab952682830bec0a0431589b212fa16ac6770aa90b2e19b8b24859302fcb8b40a18eba02820c9c41909e20fe206cc2d5101102de05b88eb0326268c05bc0b718c60362163d36f0955064e05b821d01b2064c21b899f015e17fc1314193816e4dbc06c40b78326036405b85570a92248c49085ff09ea5ecc9e6419391da24e44ba819303ee02d406c80b70ece087c10e933306ba086c1638dd505920c544b489e513ba059c36a84eb0a1a1c6c18d877f100a0b2a18dc21f0436155c2a4810d05d619cc32c4315843e086c6ea893903ee02d406c821d26660d742ab80250c0a1d849aa880501321f6c976889b062a1dfc0b1816724aa259218ac9390c0a087c10d8dd5058a0d7408682e305d6197c43b831b043e0c5482d823922923b0ca9c95292b690c6e10f821d01b24ccc4b2896309d60454481932312b10b2610f821b058e375449c8975032607dc05a80d9016e1d9c10e933306ba142c0b482c90c0a1d849aa880d100a076408682eb0cbe21dc3678963022a240c9688958859324e405a821f04360b24165cb8d06c61d74176940113e90b2610f821b1baa2774285893906ba20340ec810d022a0b8c1828912858f25d40c980b7043e087406c9333058e0b24165896912a227d4367875d05ee19945c682732e910b2e0b4850b096624e40fb80b5043e087406c933306ba155c01286050ec24d54406880503b2))) (q (ReplayFast.packedGroup 6 0x134a62fc74d0e2e3582594c4df09b22ca20bfc17f189b05ec0134b3981160fda59ac5711b412b7e0ef9386956f0d8409281f094fb0c2433984a50b7e2f72507c30b0946283610692389417032477b49f39b2227cc7d549fb85e235322e9d3250ba6104a4fcc3bf14f927de3b384eb0a5127d63b384f50a5127ae02c805503e1279e0f292cf246e183421649e381de18eca9948d1806223424f0c06d1d0e026a4efc55f2495277635685410cb1276e010810693af256c0cf81f0825711ec97d812b020d274e338849d0d71273e1778810938f5324183882a937302240f849b5861605724d6c3f507e61764268498f83e2258c4c749ab8ce2126435e49a7934e26ac09e81391f5126ae74b813b1ce9269ebb88ea28b735e9432945118a2216e24cec5111339265e28889f693231444bf1498f8a2258824c1c5111c75173628885cc930314446d8497f8a22393a4bec5111c8525ee2888d328d5f144435749758a2255424b8c5112ec125be28897de92db1444af2496b8a2251ea4b3c5112db918ce288863292c31444911495f8a225fc24adc5112c192556288960892a714449d649518a2251024a6c511288903a628880e8928f14449d747218a221c82487c511121d250e288927c9283144492d474d8a221d320f8c51103e124fe0fc833919224cd249cc5110b720ee249bc769092a3132499c03500663ea2498c02d01925e0a1ecc53707b124b630c92a88b17162c3dd492bab161074a2888229167032445949278f824974a8e49238812581a490c40924f5247e2db8558923b188463c491b815e13f248cc54d0cb1245e2df975692270324b29490d805e36f2484ca0d1416120c50749058b220ef2480c45d11a6535ca4648ed85e22e0246dc96106a9234e22e878491a303243d148618b8e220a419c04d13451ffe5a28b4109062d223fecb45168e10dc50b47fb88662ff23fcc6eb196d1f7e8a683628f7b07fc4d5477b840e120c33189928e67120c65e472f886a323a37dcc65086629aa367cc5f086a3202341cadf17f20bfc55b46258c4a31aa334d2d718cd189e2f98b3909b22cd2312cc7109b231a22f9c4db09be31fa2d1d7631665099602782648a7713dca2e4539815e070a246c83315160cec54642d386764a5a167d70705725c0213fcf3305723d3a13dc5f30bf2256213bc4851d0909d6a1780e3247e3614083426588ba04e406a848d10a6207c42185388483276c095847883ab22443cc41d382c602e63608332804b3cf47c082a31ec1003e00789c680330ae47ee400f801e1d844ba400f83a602dc49c825b04ba1814007827704ca23b413f89ad004a007c0118019048224fc4b88273061e02dc13a83530eca02e448f821103ee25ec36781d484eb09cc18780b706aa260c364827503aa05bc13d897a83ab24e405a80b7066a0d7418c87f90ffa1fec3ff87ef0fbe226c16781d50e5e0b4a167d59b10f509d610281fd12fa13e4482424183a60c3c05b893904b60974302800f04ee099447680b504fe26b419a835d04063a0ca1495ed101a201440387f510fe090413a8355059e23444aa86c9128609ec4a6850b02de0764a3e80512986192c31242cf816e074c187827f04ca09dc007825d066a3a0c40287f5048209d41aa825b135a50544cb89b904f713c42994275816e0cd41a987651236505449682111245090613280b7066a3a0c40287f5061e097413b827f030e0d543b2894702ce02dc19a8273282a0c643608717132e13bc4dc41d3816e074c1a7895e84231b54b2041d392721814007827704ca23b405a80b7066a0d7410f821d03a6260c4aa896d04061d847418cbf13d6203440289370a1605a4ad581d910ee044c08e86c112322784199830b093a4bca0e9c00f11da02dc0e9835512b610dcaca896683a7003c13b826511da26b420d821f043a1bec65f82410422058c19986c10e82074c4bd8169123d074e0e987531272181405b833506ba155c0128e83100a21dc335827513ae10dc4f184590d9909d60b4892b0f662482120c0b7066a24e449f894d12363a0c13a942884231bec007826511da09fc4ba89390c0a02dc19a8e8304221cbcad54211816e0cd47418805101a026410187531272181405a835d03b221dc089811d0d8e275c4868671093a0c2c21b946913c5003e13b8265001e23b405b833512720d744fa89530c0a0844120896b0df6279c28589811c161d8474189fb100a56acb144241842209dc007895313ea099447689ad04e624e430280b7066a097412d89810ec23a0caf6880511e61fd40ea82cf282a51f44f389fb134e0f7c2778414842324e400789f50c0a09dc4a9826511da09fc4d680b7066a073c0e98163042226043b08e83101220143f7827b13be09044b5827305a6197c9f889908a6b1e3c6a2427b92720d7410f821d0cd621dcb6a86c1066625aa108c9390c0a254c46d80b7066a096c4c0830d1d0650a4af68809044e08943f7821112d6090637d8cbf13ce05a4499421180f2073c49c821f042209cc0b5824105a644f482c8f610cd215b401a927484ef003caa389ce84eb203426e81690d8e200c9e44265801e087c10d82ed04ca5004998891705f62602132c26505e20bec49f4265801e099413b8c8704ea25ba13bc90505de240213ac2ef128109964a982ef130103d633886b8801f003c17682fd05e6) (q (ReplayFast.packedGroup 6 0x174e2a585430aa2174a367c6cf14c95bbe0bb960caddb1cfc39a86b4ad775aec6da56ddaab634546da56d3885a5b163a287410c7a24d2b5dcd1527555ae62b19652ad5b31ac530843718d957ae3b295eaad532d145a0848515215a96ab5969d0e5f10dc397569d9486560c53a532983c206ea5a7d60f2652262a59fcb3f143610cc5a7569b926a10b2ac8c0372b2134d62a88d34a2934524159829b1fcd45268a482a120155a5e82e8fad053a41eab47c1dd03752d3628c8b4c925b157449647d983be1f62285c1f90a1551460f69450ac8b15a4a7b49f18eba27c2af4c6392bd1231e020964483f707ec46349e9880627a223ac05b08e901be36c806e898313041fd854307ee00842a28458a8b3003c013459b8446166a2aac2b90aa938fe0fb945888bf137422f47a39c7e5ed2362c0310f45142e28586c49a5f05dc697559f83fe567a225c35108951bde3aa86f6913b07ec44e41318262503a61bc561186d36063a88d80a573081c95c53f984124fe249ec21f127957b615982b51ffd3e660bd8f989bef37dc5fc5527aa4e104aa10c6312bd905063ab81409833059ca104b5396a60d1460c568b856a0a7c831568785ce59344815685816e249492154e3a9c6086c1715683adfa2c8a60cc349163d2d4e5a983431831242e4858c0f06922c72b3fc63b2cd62312a20d441183130ce3a88c32ace34c6c26a4957ac9a255ab36c2ff1819595617e82fb15d92b4e17d8ad2a447488c17796ec96f70bf41798b7aac87320c17e8bf4955309cc0b388f291db23b417d82ef1551590617782fb15413e6605b8f99066158f607581f0aaa7554c9db92aaac6b120c6354bb5ac6a0d0c19e8bb4ac6b2c7c19b8b0e98fb07fc1a2875718f924fe3ae893eac573f94b14d00721060a848a25621996e2f3c19d8c089f3309247cc832eac0b581477854fb8aa2176ca7d874cac3723ec23d560d81120932b04c8fb08ce017ab02d1d5210a071c8dc55f78ce22f7228ac5150e9957c60ff8727868a1c9aaf6c62f01e157ae4ac947b0dfa1d32af4c32105150fce04583f2abcb0c844b655df8e821c7261bc037186d177e39f85de8b370e942cd55d5933a500aae5c0431b354e4e1e7954702b11bce3ab86f32726511aae4c55f1bb556fe1d683af24a956c60c084ce9adf079c6b755ab83c6023c481559d802e5a52acdc33102f632fc196529d89be2c9a573d29d15cd23765648be5170e044c46e556d8b4631aaaafc3cb133a5b4a4b7c96f2fce156233cc6790b3d55461af81f0965300fc4ad49d593aa2ca4b7b8b30aa8f016c09383bcaa6b557c63755298a821534329552787f2131c20c55138b9601ec20e950f2b1513262648500aa1b54343b747eb86de1faaa81c67d0955327e20e953f193e10f2a7dc58f0cfd53962468a9a959b5f9c1184a8f95aa2ad45478d251599538e48482e6a9af24249bf54c780863162a61c6471501527648482ea9be3583c6f894648dbf224437045b38dbe1b6c2d9456f8ad615bcb7790bca59f34f432c4ccd86661b6c9674bb382d22eca5a6cccd09be13645a6548d8e8a1ce435c547d8db61b7c4b44e259c4a20aa2efc5df09c1517639f945ca40f44bca709206a8f7256435a545d8bbe2422a28c0e7197d1b86370963ca84f34f4a1352478036491aa22c3e3085551063238c16a81758e45754de59bca4a02a01c51107754fc601080c0a79b34f432c85410cfd4f262cd8960a78b539414653c382723b8a9d7c9090e994eb639f832105cd19a63348c6aa73f41e482c82a51f514e4624d82f8a4a741dc9298ffc9827304c60d424191220902476c8ed15794e1e5218a0905ea28a29c1c5cf0db6156228ac5150cf215626fdcdfb182d4bf655d8c05090a3022975ca17148629d4b418a7aa5c329ec53c8a2901f628ca96bca7309b229ea100c20114054b3e36f8558a59b29b42188a7481d303a498b52c98362148c107527d841206f292dc99d0771242633d86770ab1139e2738908a4ab2224269c18109a517662ec874ca4a70a8489d524b8d3a1a9c3a65247804204ca85fc9510356068485f52458d421ac43a6522396f20bcc5f54689a4461a248ee868b239d1a26344868d23a5490e10481ba9b2f365c442523992b21ada91bc14b02a207c2911d17f22f61a1c8bb51678b3e241a8a6c6730d6d450e11183a512a60b842e68558a28311ac49484fea263088c1d281f112062582893c7650e31444e0f290f583be06fa878c73f0e6a1ada877c1af034a07c286bd07f1e4a544a85fc13303e13f8e10488489f3b45fc15c8fec9f330a1c2ac4f9792b2243a7afc7071a793cce833829d1f6d3c9683f841d20f914762b0851c9e2b10ac5274ddb809a161c6ed4e858562422a727c59b046139164b181f09c87038c0134d718af635c271dca0901ee285a71bce371e9e15747a64e378ac615a47ce4e2fa72e0a2c0948d889c1f241c38b4e0b944e296c17b8a3c9bf70bcc5c04dbd830213426ddc1e703c206f26d8c08f004d36a644484cc9b230ab415890b0980318c44b49750972f300417a8b969b13182c174858f0b8135be3a184d29adb15a42b6902e9ac323ec23c4d5b806a554a6a6c7470e7a1ae2699c5c513410f6e2e283da99fb38843f8878e863f0c7c193826284ff09fc7d04cc78572474a65fc953051932462ec83f8990f171c6b74c7f9112) (ReplayFast.packedGroup 6 0x10dcbfa584d98120d0c5a24c259812309465b584b8dae264228ac73f0e8a1452c24c1c102ea2492830d0612e49611e0e1930b2ae92b9e9698ae73055418641a88c4875b17dc1d6967312a6262a763d0611d8d611641a941cb08754acb5c80c91dcd6106755829f1d2960fe7da82b7217560f614596bf132160e63438f4cafaf5f5c5a4568b9a6a60e42815399a0fe53848244827904e4e628e9c2b505663f6c80c901d2a263f228a2d14523a645a28a2c2b3228944266a2809f00ee4422827c077209d474e150952b227d45a67d5952b2001451614d952b1fc14186b4590b7053645a259fcb3f228a0a7c8305145a2ca0a6c8584b3fa3a645141519082967b2cfc50c843516792ce639f87450e8e14522e8c5d116715546aa8828cb0775f8432b977113aa14048ec48f78cae55c453787fb08621ff432388f7201e06347c65839906a0a3ac1bcc3f306b2944c19c437187960c6c158cb6b05f42147d5818d1e7d1cce6548733196d60b621b8cbab0572e6c6518bcf1b8e32aa7f2cfe5235b46b4a959082886355c42188349167d287651c8339143960a6492931c930706bc0d28982a5474a8c2f558278a82152c2a6957529ad5efebdf8b2489ab222426a5825836e4cb2c0fd81f05fa0bbc5cf5823810e24929d8c031009a4ec2c10d7351945607e5bf82f3181960760f281ef2ba9606e5f082fd1855314e62982fd17cd4c4e0268587262528c62e385c52211143e5138a550a1e28c2c0cca4705fa2a124a3c9472cba02aac0bc085246d605610697aab027241c38c580f8a2207c449c80bd004d37ee28881f1010a009a5d3cdfb05de0bf45d3580d91fe017ac05c90926ed601e1018726ac4f589c2f657bf8152028c47f931c97f32dec5fc49b9810a26e2055c9472f7d029605580a511fd6016071896caccb19c4b32580395da0bf455d57c185663fe2b93c01d018258f2b20c66f2f812de6b208ab505e22de2b8ecd1509f904be097971c88a308142284ad3ae4e0bf45695743856a462ab8ec0bf2e395c7eb8f974314255c9eb938beaa5474a8c1c257ff83d656aabfad2d714e95fce04381f0ae9b46947fc82b920e52be6ba68af915795d3617f82fb182d072664e883503910fce986883507e511a6234974c95f30bf457c49d9870a276428e57f1806200f474b5313a62616aabf3cd4b2d55255e05480a312ad5f964b380b0afc72ccc5f8833917815f7e77282b91cf924fe5998ad718de2fc45e080f7127d114e3198452a0bb417414c9094afb75f6c15782991d295f6e76882951d555e76899906d0546462ab2ec2490ab12116bce8844a9cb59749164b13a30654ac8384ac3a2e254ac835448d8ace23421a0cbdb091a12241a0448d891a5394561833915650d065898340afb30a3c45457d7890e2d02afed7e92bf925bea9591709063049c28a896f0e8a20c45d757cf8086256a719ce332e915f36021894aaf97005408454038b22500abe3c6190a5d5f164aa8558af87242417455fdacce0ed4afe859905d15f0633883baaf7f4e842ac57bd83b64e82bddc86308255ee623d97568cff1d344ce867eaf67242417257ad8a363ecabd2c5610ace469abcbd35d2e49176e2eb85db12855e36b1e8290af0f010cbd755bfab7e4c7abc2d1ab20ee0ae41518ffd0cba44eabc1c6a30d32243c69e8c48af033b7c3758ee2aeef03ac1984e339c66420c15590b09f3b3e748355749a0e245dc15a91a0ae8358f41475423851a224470f50fb884e10a43a29422983f24d42134bc7aeb60dacb818cce975b2eb45fd4bb9866e0d145e34341ae922ee41a08c1ea08b5ddc61e4fcb9f96411415082b921f547868f0957321b5407e1a28cb69c7b458480f82a121552c561aa97790a012b9e57384852e812c1e58a8b071c7a303abbcc6e1049e3452bbbd58317c9227644e8b26aee32f946218347164d431e8e88619239d3e867e382a1218d2fbe51f843517dd23f62e688fc8ff7290c3fd8c089edb3e847b68f4eaedf32dc65584dd16894b8e6028c0d090e2aea13bd67504ee4b8abb3cf4b0a363d22bb1c81f2ae55d867e78fc12006544c80257538c324242af5ca7114ea2824242969c93e717d4af548a9915227ca4bbc97717f60d2458c4977868625da969ccb725a632a2ba8d149210d5d3e62d8a61086a31b2ba5d0bb0dd642caba4cb1316454ebe38386fd275d5d161d483e10ab15d0665484d919415a3e0f1968e834f06c40d381f0ae7f060426a5739816e06cc081545d8e8a51724b9c97309555ca614796bf12d958f6073963c88e711cc23583c6a64b4c94207571b9282041ab8cc7470e7a1af2b8bd1a9054644e2676c76919d95c463a3873d0d6d41168229056ae0f3fec83a82a122714ea62b193a924595846380865a9b5b58442a88dacaaa303ac073955105155c062ea83f6adfb1d9435b55bd959203dc593558786ea14026a8c65b0bb35afc69e45d58baa176252fcd5107f11b3e52f86ce98c356f45644a67992257e44af414381ee050a52fca5f14ce10cc63049c3ab0e270a5b1cd5516c50a161428026adef1fdc61d47498852109c0ef81eb0e9129062ed85d7249510c65a9843708625c7c5204a07940e2b7421b8adaa9f30d8433985cca6b31504a7c496fa6b225ba91cc5fb24715bd63b2871aa75f0d849d755eb8bf657aab78c4f30385540619395010521)))) (q (q (ReplayFast.packedGroup 6 0xbb4183830b020a48f4b018c7d131130de0a082670d5a1aac1e887111a3617fc33c42678282099c32b4a45928a0562133c1410e0e099c38885ff0996149433cd2251851099e0a08657028215dca1785ff0e221c1c11982670c22272cb5642678466050438387110bea15dca17825d016e0714c3a852b04ce58da308d2bb06190a161d88678828329143088141050a097405b8c3704724b0c3b486b50cda19bc4c58c22a5870c346f9870d2fc2308cbd0977130cd31f659c847a986f1844c1b4a4598fa291425184970c22120461b8a5117ca310c61c9735188147a683088a8948b18442408a4505094116282954f185931f60a08c37061a184463e8284948b135c5224db1b0864ff263ec6b1090217841768c7d18464db4b7b4c7d89ae12045224c378c2230da5f9caed02b11846308814104720f44142825304ba097c5f98c7d080236c40a9815502e6390414488a89b63061c1e896370796120426b80b705da0c3424c8db1008a505caf596a5075610ac4b187410662325a6d8c18709ae0bb4c2193fd2bd6325e5108c97197b617474c4c7d87a231eeb1b96ac985b054c9214bf3828208e41e8963730e918460a0823907a258dc142825d0c2207bc3a58af32d5a17fc200952b085610c46b54611850a08e41e893f50282097412986110a0a1404200883511520a2c5f0c06f0511184612f828504720f449fa80450796050412e82530bfe1c3430884ff0e8a20d44c888a88e0705240f846118b9a097405b825304be17ec2ff897d0c2213fc212841f126a0eac03781811b61050611c87030282094c12e8233060e0c1439496fb17c230dcbf04be1a416439478b91e92162161c026879d119d2bbe2ff977095db06b40d181f08e070c1c38148c197c20d14616470382821c0c18284ac8e070a143818497092a050426b85e11182050461b48c198862b245f288c118811c0e0a08307060a12c2308c70312fa26743084a4585da41120a0c14109951ca66ea839ba0c24a020a0c30709020a1412e825f04720c141e5839b2686124c29185210e52050427b831b82e639049b78d352fb105061b0828509ae097405b85e105da22a416d82d9148a242c18d85a330ce61bc1d4898b12a610940f8816315de30345768cbd02822d22577c647289658c45a58c0f0eb203dc71f4a4586c2173412e88a909ae02dc2fd85ff12fa2ebc141893e8e53120426b85e105da03cc9fa84f726de0c6c3948c0d15da329c65e8757068a1ef2394c7291576601c577472983fa291408a92c308c90c6e5048a4314f229ec394831a948b31ec4608bf28e531ca43318a8118fa29124edc01513b54d0e1e584d705da4d0ac3cc0c91c7561de830944eb0e33cfca958f82adef135c5938be5208a310cbb881f909d25bdac30cf3901923a4abb7caf32a5635aa919c08f11f50cee19d836491bb032466d4285a4660a14b0088dd306d48ce142823904a6097446e9233060e0c2cb7681052dea5dba919c8dd04ba61cc61bc5ff1845237614284cb84720f42142c23904a6097412f82ed050a070c0a984cb186e0c1c358984311ba082c29548dd84ba094c9fe825f030e1204c3a8a21192e2944c2e88dc986f070c0a984b104164c2c9b78a2130e1132e12e825f050a070c0c382390466094c2658307093e610c9fe9875144248ccc308c971d3230dc84358758bfe5ab238dc0b70bf6241c38d5861a0f644fc15191b4b087504432e92838c7232728b3c0b70bf6459a265c1c302a6061c18684cb04164c2c9b78e2b9442325c74c907b210e3cfc61bd85d186d325ea9591b130863e0a265c1c3095637540719061020e4a0ca278015074e325c664428584a6097417693f509960a141838e2b2edf22a4485984530c138ae240825304ba127c45492eb1c56611448591af086e5dba142c4cb04ba61cc14284cb0902094c12e85e105da12849758e2b121646bc21b985a850b132c12e828530e7242cc38432983e20ca4ba05871afc2619a142c30d0996097c9fa8045047208cc12e80b711520b6448598670b4617f420883cb30de0b24ba283e3050961bec34864730db32e453c8435192556ae5a38cc5942e10d459d46d192060baa2d1d7dd30cd132e2ff84cb1845114e2338452899717d42ff85fb047208cc129825d04be168c26584a12d59168e9fa83072dea1b4436b828b1151132e9fa8045016e0bb4265830d198a0f2cad585a318d61d9c38d890707525d3aad5d3430ece1c6c36b893ea687120425583a72d49459e38d874122cd331636a93430216133448181810592558a265d061016e0c341b0890905d637540ee81eb2b5612ac4b884cb1989274619689d1065561ae3ce856d0ac647b2c34ccbb192a10d453d5867a11654ac8da586597aa31b2c31c49f092a0edac30d1af30bf310c59384dd187561760648f3eb0b318cc98d485190a211928d7d0852a5646ba941d2832c0530961768c091966588465b8bcf19563a0c3648805184a1fd465a941530b12f5621a8c5a94432884607833717a9616e1768c09196632dc5a28e8309ba201465587f5106a2f3c364945f184a09cc65a985986122e6ac2bc4d91875611e1049846b09b3024c268337277a2f3ac2ac12708f6145639b8514979b0ce45e6501fa03e3022c29d2812ead33261e58c99874e1b3a541ca83193210d4664585182f2133ac27d6a52ad6) (q (ReplayFast.packedGroup 6 0xb76b0297612fea1e7c5a696c684ef101c282417b826204ac24c8141077e1acc24098750b02094c12e825f0af2555c02193f52bd65dd491a93fd30a210a41768307305655c2095c25304ba11a416e8141080e04ac29c838b0bee04c4c3a8581001e15e41768239060e0c2c4dd96ed28f6611447b83312462078c0f2817b169e10ac93784312ae209dc541867a91ef0974129984520c22c1c14495e71c3e2b9c33dd009210a0ae48ec446984ba22a4095c14105ba0e2c098825304ba04ac0718109020e0c24c21412b828215e4098800f05ba17dc4ac838b080e61d42c0825304ba097c23493fd05da08e4183830b2eea04acc288ec715ce2cfa234c1310616041216ec131028261d42bc8d3526a249c400b8f85060e0a32098c14130ea1604129825d04be1dac16e84690bee41140e18131077e0f1447b8c25046619ec3a091b9160e0cc40f28429086146e6612814108d204c412e8253077e23dc24d845730ea160416e876b0bee41141e282330cf61d04266825f0386178486997f5169a616a869d1b923864434a8990d28cf70504129825d001e15e4b5289530ab247342cf873f0cf6566ab52c25d04be070c8a28d491bf20ae46b54c2584ba411445448f784665a92098d045028211a41c585f705ba61d43b5858104a6097412f800f0af20bb409889451f0a418463e8c250ab223dcb97c3a90c1e109a47bc1c30bc223da8e6c30505153096129825d20c2153431c8c2525ee0cc2612c1410b02003c2bc8da904ba097c0e182530bc22c1caf39241184a47348ec4c258e66309432384371971579e12e8cc69f0b0974454413184ba097c16e904503860504234838b0bee61d42c08253001e15e418689092ffe08cc11c83cf02620bacbab926f0752262c1418b07200e3bbcc3c8f84a4df10c46635045828211a41c585f7001e15e49378153028215e400784690bee0e2c16e825d04be41143a2874104725dd41e78baf313a18f2822c1410af2003c23485f7071649bc0a4814f05ba61d43b5858104ba097c822923512fe070421581792bce29bcab886471d8e2cfcbfa851b2c42282a937c30d04666262822c25304ba1784082810901c603841958b07208a3b1c8e6c51b30b5411612e8b3e8e5347347c280c92fe911a6c3a876b04a609740a085792e5e180469a98a308d222a4c53828a88d3173c1af926f314e566a16ed8750ed605042c0825d04be101caab8c030b9e0b74282954f208a06ec25581e108d2173216ed8750282101c6018d350ed616042e79557080e094c12e825f24be1414aa784fd002e06ec921954b03c20c3498b85cd05ba1ca2c53c36105b61732b60c45711513e3664e96c09417282c7c64cc7a00e331c84158a3aa8a0502c27c42b0852183c1dd5797af2e231231dc63b01de628a795c1c71e5560aec27982ab14b396c72c82b91ce5628e47898a1926a10aa59ec42708520154b674a8395062cf2c4fc20d09420562c4ec0e3020e04240a7830528360a22bbac0430b5e03940a781530fca04241e781c12eea05e41d788a4b1370c349409302b133242491258978cea04aa50eca1d149161ae0728d608f3b61ac3ce90950abe4242c4acd83031a350a190c2db06421d32c49c8f1085962461af8288b11f060426a561b8bd22bdcb0d5445804e23c4a22432586aa0d7c192504f806e0e1440e87970f92026c7109517209d62260ef852cb0ef107c208432583e20c943a65801b0ee070a9d7c5f50bf60d8448493af31115f5e19886db05195dbe78082a31d8927dec00806c92ab1d9c4fb86d503c22552a06c1df0a551386270940c95f75f5c5484a95a28a5dba3a4ca9506922bea0eac1d505151b7e6da8748830715c459a850103061b7c26a497980ae030238dc0b70b6e0f0c4bc871ab11b1bf4383896aa1eb2bcca958e1c93cf10b44f390f4b11725cc474563fac7e3202b9ad73511fe0b22c06c42b0d9d2a5ec068026952b2a5421b8a9695f72bec21b8afeaeeb02dcc2493f892f325e4317862b2ee92f0e5e180fb190962264be9166a6471c44991588781924b62c42c4a107a1620e461895b27e20422c40c4a1079961fe3b4947ab0fb0704985960cb0f704144545877820e03840e05857806200ec73a5807b0ae310ab1acc6f2c6a319abecc0a30152009ab9dc0a301525cd61048925189d5c8e38396f78bb21962b71c7a1250253225adc33716b55a9625588e930ee0c32b41cbb1067a2c72af5c15315e956e6182830711d323a42554e1b9c3654e29a1c30704614b0e6ee949d06194aee0f281df037548964ed81071206038c175432985b20b6c19481e903e145161af8b069fcb5b8cb414ab3a10e420c343908a955f2abc19b834515652a0e26f84dd150530deb918a3e969b10dc5a64b09aae2191c53749ef883e0f2a478c0bd13dd22fe02a842c913b0cdc584450f976a5b8421b973b147d099e39c88f0828305041338c3716c61ab435583d10aee18fc129825d0bc20bb444e8da11c72544431692f50c62143c27486cd0df30c1c4c4450f87a22efc287830b228a3f948b495b91d31143e1e88bbf09ae0bb407983070616041461e954b0a1e310c37c88bf101e10dc9488c0a913b097c0a08267186e2d8c2fb86ad0d560f442bb863f04a609742f082ed1a3638e4a889225038630f45f2889d1885489635686ab07a24bd431686a7016e) (ReplayFast.packedGroup 6 0x50412985fd0bee126c0078b2501fe052c91885b7046a2df4919d80b287d48c612985fd13a208ec8f49361156d47a62fb97c3097e08bc4c54bdf8cea4c7a59cd7572f122bc6ab5872f259915c611d94c9079d0d060768341071604ac57844b78ae2247a206cb0f28890d0625b84cb068203b42ff85f70bfa097c129840d001e1dac7198af1208a041491e975724520e6c59c961895e32bbc57a9228952b2bbcac6922889cf2bbc32e9228868304ac07684b706821036bd083ad820a2bba1a0c0ed096e101c0958e3304a617f42ff840d001e0f441e485a10b6e47a454a83ad0682619c56198712c9203241578e98875b003c07684b70bfa04ac2f084071c6647a45ef898b0bfe1dac9c1832d075a254c1418af109ce180c54f8437184a227ca2051e996fa5d5c577839b287d2df69c18c9c96230c045be4b0f8756624a508ca11162210dc58751d383c607ac919490992123e124c7c98f0322063c79351cd845e167a8dcc96303813dc614697770515263e7f69179031a3dc225bc0ed096e0e2c1e283bf0816003c095823b04460e948dc8aef287a041400e80df04164a344c751b98bfa17dc2ff800f09561dac59c8cbd287a16bc8d0c0df08fd32f60958aee896f097c7ce814101da17fc25b8105041613dca0d8cbd22cf28845614cbdac922884c3382af197912de0768f9d0282003c914810501c6094c25b865d25060a2225bc5fd028217fc3b584b71476262a25bc36101c60a0c4a99729096e12aa830c4f70385411605680449f3b05045774f85affe0b9a66ac8f1085517462e8924719a93a16146828b01d64c322e8c5d12fe63352632c3052f552cd6aba865d024a25fa55bc2352ced275601b93e881db04ac07689d5001e319455b97bf2a8a003cbdf80ff04a6097c9a29885247a2cd44a2472184460e943904ab793aa31940768d350412003c9148aef2aea038c32e80ff02ee2adc663c8f10d9d31960768d3515de48a4aba9359001e27541298c9d270615e434197dd184b41e4a95918a95df30945778c651d0a3eaa632c2ab05523ee2612cf9d2bda41e415b8fa881db04ac07645178e6e2ce2076c9d5001e48a407697bf04a6097c9de8c2481db27549b792290a2e31947198253277a2314a1f928101d9319628b89d526de48a43678253277a2314a1f851309560e9c4b9451793aa4dbc367943718ca4dbc719825f25765a3c9ad851698cb27549b792290d9e003c12f85fb0bea070cb78968f0e1a12acb928b392e79309607e80ff041255d4a0884bf06c205d40e08ab70e1a02f4b944c039212156449a85b7045e0ea42cf4bef840a5a625d7d43705fa2fc25a7c23507a12d369c1833093ab2754b564aef855a0a9c157900e93ab2bbc082812b13aa1a0c4bb8f9c95f708d4b334aef8f62128410689d502561f64a45815d128234d4146922894971d9c96849d58ece292c4ea8df2950746848bb82b71fed292e2fa85fb13aa04ac129868324525d243b3800f020a41847ce8a8314962ce423d831b28a12a0e0828f9d2e920e6c525d2e306862bea1cdc39b105528ee2db8a0b845e08ea4eac4a1092612046368c6f15ae2fc45998c670eb20454b5849d1879625f6a64823a927f58f414448f7aeae1e7e66393ef2d423ec218dd67308ed0b76b748c848257003c0a0825f04ba04ac16e820b06360ff4203928d2f4214e491e81c10086366c4b183bf0466017a266c49f157d0c6e09582dd0416097412f81412a8a0c6a16ec12b04a6097400781410af20b7447b83fd080e17fc26686810ed25e4468d852b0fca08e424a81db03be004c00b984f30c61e7c583960530f6507cc2f479f8ed214ac0ed89d106621d0431c93832a6626da266c8f70bfe050420383fd05ba04ac129825d127e1e7c4e587352ee25f848f491d9099a617a3cfc25f04ba0b7447b85ff127e2bbcbf0879f201d1fb652587ed14760ce450f493f828223dc20383fd05ba097cae548f785ba18069ba814085bb04ac129825d04be050416e83fd080e17fc47c81050c020efc119890b11ed18060828d1b0a4a149c39a873903b6077c198842b160e1e7cc37900e85bb04ac129825d04be05042bc82ed0c020efc1e2849f2c6e12849fa92710466005416e858112ee23da16ec00f0bea1d9c48493af22ce135c27583f705ba23debb0879f91ee38ea16ec00f127e4ccc141893505ba0d0c599460182821e7c095825304ba180247bca0b057232f2300c5790c0234d49a89271002e22a4b45828f2f7a149a3cfc12b295e05042bc812b0bea003c3cf823930fd1e7e0a085f50256094c176830d046608e41e78579001e24241b087670a4a135c4be8baf2d6e24fa234c42708521ce4a0644319f0e03247784391991210d463242dd97de2fda165c7ef2cf909de22e8e6482f707bc3a5842a8263077cc0e412b826205042bc825d04a604ac1c884070bfe1f940218539060e5dc4454867b308a2752098c1410af20974129812b07220ff420385ff0bee1f940218539002604c4258830511526114c1d413184a609740078a4f2ee2579c45495ef20c234b49bc9855309d04ae098814130ea160412e825f025612640bd82770386101c601925f2a9e13f469a85cf2b3909de129825d028261d42c081310d0204ac35983bf02f609dc45484a504660c1cc2282dd2e3e2d4c8e982cb08662d3485087d720a1))) (q (ReplayFast.packedGroup 6 0x298a383c59b0461180e1df84288a1f00847cc824c896f129432b44318d922f5a16ec2dd0c4e2cda066c203261e0332200c32b2a5a31321cdc137135d0b0e07e872085575f748bf41f3820e52248d04173a10a451c14a917882c30ea4b4d40ed8556402a047c08f028205841c583fd080e17dc2ff8579025608e4176825f04a6178400786571ae2544467d830706161ab468d8da90c624bd41e781f3020a2c1cba882ab01da05cc43342ab9f563f3c73f8f290ac61f9a0f9c00f19f636a432b8d1b0c7e061c91e92350a721e8c0798107003a46e41de81f30856180c51082ab25fa59d474196a710121fa41618ae71f0e10c4b5c42ab8e52576a13ed1d308f1060e696830c82e703b4c17818d02e5058612f808f028204ac9a7827d0386060c2bc825316c61bf438381610cb250bc31792f50a4a0aac18692f709a255b4287834181da4022155d42f060a2ce4287962882c3023c095800f16c617d4383827d030608e40b083cf0a4a0ea4367427d8e222d8a0c1c08f02561ab40a08e110af250bc38887070bea08cc00781c5015631ea0b9c2a11ec503b684282a1228d02ae13e95b8811f02ac076838b07fa17dc2ff817304be094c00781830cae0d040ae948b0fb24bcc4a281f1011e082446183592451060e2bc800f0b7e1c344ac95110c623e142b840ed815615e40b9825f04a6060c07694eb1c224d3c0e185f50e0e4d3c0ae800f0cb20714938854d0c5e18c497a8013055608c454f823b078211dc29297570a1e45da155c39b29c6078c0ee810b0a5255b4bab8e3c830705cc00785bf2e32385c38689f316c502ae15580ab030617fc32b4183855602ac2bb81730bc2003ca758e110bea1bf438381830b4208d425b86312f661004991948b10623d7c3018875248258fc6fb8203303e227a43ad81f1625100654f8b130a4a54d2155c5bf030705cc1e840ab82e61c3407685ff04be05cc386834101da17f42fb8253001e0aac11d980b0b6e003c07692f30792060cbf784110ed64b1c05585f283070f2497987d929160574200808f10ea060c96893450e7210acaa34875924a016c5764183830617ca386c5bf0d750aae5a78173801e05cc15588750e1924265708aeb086a282243ac3c50476088c1d2857704be094c43a85ff0bea1bf43839271038a166c00981610ab2393c318882b26fe0b9cb5e84aa90eb088c1d285770cae35545b195110b021a941c5863110ea176491989092d9d1c6e5aa87ed086e2f6a386c00f02e60aac386871b0aee097c12986570cb217fc2fa862b0c624bd45c282e516f6041454f8c03131e2c2c58c95691605300e8bc97c120e52dee155800f02e61c342bb86590c5618c4129825f0e36195c2fa8b8505ca4bd42ff84a1286e143c5bd8ac2970b15dc32c86310c56195c3838223046a0e9443a83cb13a25c8c20f8b3d008a2422386c57704be16fc24c86a50e1a08ec1e589d1156e07b41d494f918060584c3b8d3c967b0414461937f2d9d1c6e155825f02e648f4007870d0cae097c0e18577247a1c34a1792350bea4dbc38394e313a208d41e1871b00be0824c24470d8b7e1264352869b04760f2c4e88ab707520b9ca7c81610c62262a1d6d0732a564612155c2ab04be2cf425283ac89ab01d403b91208557097c59e85bf21e2094c64e8173247a070cb7a84a5001e276c91c85fd05560e2c8f485f28557097c59e85bf02e6126424f90f12dea094c64e9239030e0aac26a8c972fe9135651091ae85572e14ad3417384be003c9238499093e0aac352869b0e2215dc6d08173080e1c3428085770e2216fca8a8cfb294218c426a81e31bcd1c3692382ab04be094c3864de798222742386c00f0932127c352869b02e654543888407030e16fc97a8e2a82e71c442bb8da11bce141427e93592a9e34d436e85cd2d2a450c0f081728557491c25283ad15de491c2df90f104a632747c68187001e17dc2fe84070f3a2564200870d094a126412f89db0be648a4a978359005208ec1e5933f08364424946909520f60aac836528d870a204c9398a2127314426a95922d0f8e1e5493791091f0549be15397429f1b491c2df90f1093e094c7c6800f0b7e1c3491ccd3515de55d4914470d8bea1c3491c524784be528c59e4b97877e5432588cb11172d17cea1f8aee85bb17cc16e41c98be207221f9c5f107e50226044950096fb1cd45be5233817e4f62142c60f0509390e3b4966486b3087c72142cd86b20b32717c6311c5d450e4449670a283004cb0451318e6e4f326f8c5451be1413e0f19140933f15a44cf45df8e8a177a7cec5d729f5300610f8c00997b086c89849d7807e275a202c0830809117e0fc845e8f4712643d14965816e25925bec7412bc91bce1a286f2967b03b45be83fd0716003c1a08253128a0f141df84070af204ac11d8223074a3e7459e8cbd02a2620a59ed60b23d22cf27cec34101da04ac00782092f7e506c8dc822d287d2df61a0849b094203b400785ff0bee17f40a0876b16fa3e74208904f046a602c0a09142a4630abc8b851439216607c561504f93a208ec1e594d714762adc20f91429f3b05042fe800f164a082407f923d283607040ba91e9287d2df61a084a10282094c07685fd0bee17fc2008b7d0a0220d47ce800f160e413c11a9232a09f619c3ce987115860abc83d8e9930ba413a5bec0ed0682) (q (ReplayFast.packedGroup 6 0x57ac11d477386a645e438f979b02f61dcc131473b8e3e2bb439d8b8491630d4c8bc817b16d11dceaeb877282f70d4cbcd929922f24dbca1f938b0a864ab40bd83bf084e1b3a0bdc17b06a61c7c0da9381253202fc05b936f2b9a22c4bab89ed08f65c9445448b186a61c7c0da879e82f70d4cbcd9299287e150c956938b0e3e06d48bc8a25084e10ac1df9378817f0d4c047817b0e3e02fc0d781b5014602a405b88b106a6023c0bd871f017e06d45fa938125325e6c9b780b711522bbcb928c23061a305c94088f6817f0d4c047817b017e2fd605b87650b6a16ecc0940bf811e0d4c0bd9179017e2da695d871f04c6575c2158a25af3621169b786ce817f0d4c047817b0e3e098caeb9381253245e4bcd80b726de52fc51281eb010a1b3c05f8925084e1a0ca9a859116d238542588845263e11ea5b4c3c304722c4a512c353011e05ec38f979b04c6575c8bc8773a6de60320bdc35328c2023c0bd8773247a16c49dc85bf047208d4174923f286a4f54a06417b86a6023c3b9826328c216fc2b984fb09e619649ea8631286a556ca5884fb28c216fc2b986590c6250d4384877306a602dc2db8907011e4dbc92885bf0ae6196431593d50b6e098c11e8239046a2ab4b06850f05ca28940d681072eca2da491b817b0d9d2da65fa92411bee58fc21b8ba728522da25facb13174e50cc5fc84371751289632c862b0c5e5a3c9948b252dee2a7cb9e84ab2eae2c4a3b9c23906a6023c3b993b9046a255c5128573016e518405785bf26de2fd4317943f153e54d45898c17878612ac4f6847e97eb0d4c2b980b728c216dc2ac9461170316fc9ea4a49986e2fd2148c027045a0a42512c35328c24dbc05180a9015e02dc47f8239046a60a416486ce8ee7028c0548353016e06d40d78773116323fcbd44773846a08e405794610b7e18fc2d0936f1162197c4ab922f144a1dcc3328a49173610dc5144a49ac66591cba34a25949219945128b81086e2e0a458d36f116129265248c1b086e305a458d4eb17e250dc18088b0a9d72bac504843715d122c6b81868f1162203ca3d94e5981652f660494a1886e290aa3dc77306d551868a18765011e0d4c2b980b70b6a241c38e84fb1845023e2ff8353011e308aa28c5ff26e9279e4f392c0a7031cdc9c0532983ce4ca2a20c7090dfe34f4be2543f815e02a4938541f8eba1a3aa0ec25128c150360e1826330fa093410489daa7e315a4a7253ef8dae597a9f4c46d2ba93dee5f88337178103a607481f09bdb5e641864d81a1e21c5a48ec035297a55ea0ccc1992a091a2e356942e83a335140ccd3b729ed03160e880c5033112e686c90350546430a243cf7b1f360abc7a544639bda1a3434590ba86530ca4aa84317912251aca0e417186e624720a2c6471b020bf430c868e81b74fa49f7407983fe121c33183012711018e18087590cc6121c30280b503fa0d7408a850d2dfe50a4404880d100a1ea442781d910ee051423180790972036c18b806100c605c29f7c493074e33c4c44842ca7d30e9c39c87450926596a172d64d05ca18c42ac42458b8e091256dcbf505f62b6a2dcc5730b714f8e39c95de997f523c65f53d9add65bda9e6c15d041a5f329d7c74d05b626429ccc02f2b594e0e07f80fd043a009c4b19816a6c311bc02d4c2989f6070a45fd4c9117e08c2610cc29149a10d4610535b83ca2ce2789cf13019639b2991cc2f086a2942987c76522f2612c89352dd8816102438f52cd88165dfa963c5410a8a4f12946c6eb1885491e1e584b0a4733a9c09c8fb4a4131654963405b80b604ca6edc6191bb548063b0959e8fd701dc2e287eaa3d319c4ae6446b89565c3425840e988d603a28d7c36f009e59ea5c4cb891596047455051a18b0e08aa8c5c6a922851c0e0d08702a30b50d4b8e51798e721d0438c5177863a24fa8b0d52b2edd224e2b48892a2b342b430c90aea28f1aec5ee865a97575dc498c889c933b26741dd489d97560d0c44e51439c2a4f42890c569192d4426387876a9f1b15044314f678dae449a6cbc55d0c32365c69341e98e121bfc0f44f63971e31bc17b8bf09ebf0b3c8b790bd054240ba2b7c56f25b93c761e297b09df315ec4314b4d816e2d326ffcdff05193146628855d0aca47b2767c30f2aed3b36b338d85094d24662a089189d97145c23f4e8b8c623a12727ce2b1d312eae5d58b169c7b1cf49f14e2bb0820a6c15a8ed097530bbc17e8ba898274c9c60947d59d721f5477c4dffad7e26b26f3d1491bfe5d4246fd46b11bd34b62a685450b824faa65fc7a104752ee62af8bb8992f31ec85c8565217531ee2b1855f0aba42f2626cecf1d520a8c78f4c039d9a3c725edd09924020a8c8ac4bd7a2c2482415190aa97731a1c3264bad9e3a3a2c15c8ea6970b1d0c38c4b7b83e258f404446138c2659ba5aac84f2afe1192100c773040129963b98a6503fa291a59cc1eb01e223c255ecbb9175929963b98201157928fe51f958314c90906a078240815708cc0554b37819227da58ccb3f0cba1e7a585d8391ea108061028200935b624465f44cf935a133a581c1a102012b9e14793f12c5d2ae6009801d161d27fe4ff8a8c954b2a9455c49f3a3160a8c89949af9d4a3c6c1518eca931f3c5c76482a31d4525167ca8f6705463d2243ac25d011d1e8e39a810901c20cca394ca650906) (ReplayFast.packedGroup 6 0x5584a54857b242e14aca1f8d6f2902358c6d8823b03da1d1c2df8f1d2f7234c26d8c3a5044652526b1c1050616195c12d8e3c99b3024487a47cb8f9654e24bfc22f301525962bb988c8863003cb9d436598e231a45e08b8f1b8e319a0e4d2f72485056e2188364826308240e481310616056c307c209001e0d34720932b015223fa143c2d702460824007973b1c81072618581c884b34aac03b8d6283930724098923b069a36c20e4c209026203fc1238193801e252a098c17706be003c251849d032604c407e80ff246e23c412c81b7230a072422b879909fa1d949de938300aa36146ff4259801e04c407e817706be48dc07f88f104120d3498587211b0a0a1c12c87412d7e197419742878e6a09441984259869a26b412893fc8263064c24e84a302ee0824007834d1c824cac0df91850152115c47f897f026207243cc84fd0dae4ef412c91270d5a2b7a098c00f04120d349958e41015223fc4bf849d02ee06fc0c984a3230a115c25288f1050e183c0988cd909f904c60bb876509e61b5cbe981308c1f1ce43a0860f084655344a78964832708240078193227a25340528e40a27b064c1a69416832712940bb835f0412003c0a5815301fa03fc91b88f1227a06d48ab938313720154124825303265e1c11d5157a27a06d4252817706be48dc007834d02a6082464e93fd308636144f58925010e51f48788ef92b0a104a89ec20928354326138933a826304c42134b0381c22c0a834cee505463b02585cb0b1e913fae30c8f4c8653254c1944f7d806a38827bdc5c7255e4aa27b7c61920e93b4601a89c29c53411c83b951f20dd380e9cb8aee9bef1c54b7e46a18d4212b26eac73705b626b2694c14119d721d49ba4cc98ec20d5c17b866528ee4af228ac51508ed32060a8814b2fc931462bd95a28f9b1f343d04bf98ae653fa56ec15d1521233e2c38563009a233a35bd0690d6e432456e916d1da201345fc8f6f182f03243bb4bf9a0d22b748b686b72192161c768825f2b6a45bc5eec7c124ba4a6a5c2c25d24512b7656e8b8522b92f16064975e95bb1adc8648ed1009a41a40178add178a455c2ba8bdd00d21e0c35f881f0f82562c8af9809242e45bcbca8f6e97bb2b745e29157072e45942ba8ed120d200bc35b90c901923dbc11c913d1b7e1e0c40f958b242e457a5e2d52b20d12e168348b852a56455a5c2cadd0aea0f044314b69819201961b88039042601dc6ad878f0f221db435f806495bb41a47f58239055a44f2512c04f2ff11ade7688a2504661adc89e4a25944a08d48b68f6f04be18648b74a25846a45b48348233227a3b44ada87c70f82206c92e8a251ede096c91449278ac6249cada4aad861e5212541c563009e4e6235bc0c920d208d48b695b50f8e206c3c5966922ba1adc8b2813d00d9289611a916d20d2158cbfe91650d6e54748ae46b7a0d208d48b685630f9a1e841df86b693b319ccb7e498381924b9c74397f890cb00ac2ae80c91bb521162b392a28d6f585c8ab466987fe49ea2cbc55d0b564e3495444e5918a3752259c74d132e4f540e2444bafee54ea0ccc2df011e05ec0cc918908962074a48907688971f24a8b907683330b7c0cc844b02f63dcc05f91870aba1b9425987c3254218642f644b382f655ec836444b817e0b7c0bd8199230e0d4c8b880af0c322fdc19b88451789066616f8597017e023cbd28199089602bc240936f0dca18646408bf715ba27643b1803b006233aa225c199015e0b7c05f835322f6112c7fd82b320e9112e0da81a908963dea0ccc2df017e023cbd28597033205ec1a986e5030e19a47be80370d6e465c0e891032bae070cb0b8813103a206440b881f0f2e2194950809f013a17bc005853709661064aad44b3817e468c37281870966144c69484e5292610cc1d191908cd31b94334459785be023c0bd80bf0dca165c8cf9183233a19a62b386191c05165e05f86692bee260c05785968cd3260c057936f0cd1260e047817b017e0d4c9b7898327722f7420c9534930702fc9b784fb13062f743388668930713ec2cbd36f2a69066604780bf06a64dbcbcd93812dfa54d405f8353011e1c7c16f817b0b2e467c628817b23060d4c0cc8f79036a2a0a0ccc6e5030e1adc8ca95d70332440235bc07724ee4edc9d24597a6de0d4c04780bf27025bf425584b12f3605ec66442df85be02fc0bd89d116f10b7e16f859709f61a0a2cbc2df26de2894255867d2a5e20ac258808f06a64f8c2cb93bd127a112c05481df27c205ec04786b7083217c235bc4170d05165e1a9808f0e3e0b7c9b78a25095620acabb85390d050b7e05f8353016e1d9433986b70ca20b7c37f8907045e19cc4ab923d0c150b7e05f87650ce61adc3278651011e0d841a980b70e3a1d3449a823b0b2e4ef416f8c11272e00744c1826285bf0b7c13180a901465a1a512c0bf1c5205ec05f83d115a527b6c0196552cd923de43a8c2282f705ec3b9c87528a105ee0bd87730af650fa422c25127791dce3b9817b0af60d4c05b8c2903864aec9388263002a575c47b83531852211247bc57b085624d4b7c863128691dce0bd8353269e010c05784fb246a1dcca1a88b1882a36d413147738c622cd457a417b86a61c7cbcd88b126a2150c0218257034606b40bd8263017e02dc3b981eb03de0214556943501c60d646fd8055079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd842df8b79074a175c66d804d04721e3c579813529161aa46c7856b11651e3e70e85d799b2330c11c878f0bae339c1538ce491a30d8454f85bf16f1175e579952b0bad1e3e5798bc50749175e9678af319b2344c46e824f19b635942eb80750ad623422ebc037074a0d7c66d8d651b1e013403a8e21047255dc3c787911ad2359c35f85d7161e28946bd8d311ae618bca4952cfa59e08e457983a51a86336c6b4804d026e09746c5856710d94b3ea958af2a59b5364a4b459b8dfe1c242cd52c385720a8c793865d1ec14aee2b783c5192d4abe24c83cea547108c20a46db8db61b5c6d7527f91e210a2616c209185a5a1428883cea4f701344d186872622277a93bc6eb191149961b8807b27e54926241978ea47b46cc20491d6a44b18640649552a42b032450a5135a542497489a51b983f24a228d7c6191fad019e064802b0f1a1e5caa4806686230c4464351978b8a3f422c5c36f0b1546461fd96dca30b18141375171860e57a49225165809e45928b7d32d2b9945062ac89070b9a1c726d6c075091913062609271002a005c6d6513189e65c92814ce1f25020a32811c5e9016137c600d90289bab1d148114acd8aa237c24ebc32513ad175e1b98acc87b715a41ed458d8bae1632587c0311b7d007e00f8b0e94cb17fc47b42df8e8a3752100c2ed05bd03ae532851904010226075808896fb1d0c5be4bef840e2fba2d1c6570b450c4eadd92c2859b0c4c166504f8902626a5e3d291178d407e2b997829c5f15cc7174f85ac9a3e12081c1032c3537eec26901e91c7238c912421d843a37ea4a3c0b7128d40be1af959aa05b15ec9675029803e4502811c747226137c62ab8df0a03b124c8274b0f80262c3a80cc0b7237118ee10f863a8a9f153cc134827904e55ca80bcf3d2a563dca1f8c4f507e1403e1ba97b69fff57f4a074a2785de289a7edc0b7041246e27e4c30b0d75280e0219248923f16f448f41f583ea07dc0fc8a029f7348ac2ac822f05193cd610e946b1b6a56c2747c6d10619166623d84790b320ee24eec54d13b9373e30c8d2a9b8b2b3c502843715a12feea91852e97d32f9c21b8be897ef30ec6218be50a162c9a3a9c7530ec21d5c644475397ee1d4c5fd4d098826308a60bc2b923d92f8639a88da915f05e41ef840f18fe105468488548c2f013401885672c2a161c4098def1bbe21b46e7924d0c2e07f44579538972f158436241919f720644a959016832345bc5f08e8f03220f0480c804f078a408c7ff813d1f722e5c6b69398972f2e5c12f8f34972f2f840c883c120323ffc1e290231d1e3ee40178dc50d7e1f04bca916d205d295e017922d2b261efc21a976283233ee45f08e8f0322408c52b8d6d22de3ffc09e82352b5e3f2252bce8f0322408c8168d95080e45c479a90291a36032428d8a5683233a3c8168b9707fe3cd406483fb20520ff47dc8d6d0a7e594c7ed8191049e403a5cbcbe10aea461480c8b97083645bc747901d23223cd401580c922da305a8c8d7b117c146165f08e8f0aea013c8c2901d22ca568c79a51859d1e40b41ff8f3501920ff4817804f2ff21afc3e097951f7145c65f08e8f0aea17042c89019009e40b46ca83fd1e6a459480e516f84722f82816cda717c1305e93f902e8f1321643c44be197c23a3a1edc0772f2a0f6c2e2891d09ba224a5f0d02d182e40bc5f082ed22db0974577516580ee00ac06483a32c592f865f08ffe982f40b460b8f351f72457eada915d8f8249746f451578d1a04f498a4c17a2ae305c8164be184662f847dc5157a2ae365481782511fb63ee42e38d2aa2af40b48ab9019077e408c12f8fb918f656d45f087c124ba5ff41198ffea2af40b44938fb88d8b377c00586c484f34edc954401184f2004289ec04f005e4e6491688ad038e249c0fe87bf0eb24d4cc084df98aea4a126f4c5630c32499c4d04c178c32527c8174be19f9201345f08c171e692f867e4858717c240bcad9929a97c354aca4f90168f330a5435b41d58a0a14041fd889103aa1e645f04dc7819257226e1c075235d358e6f490b29a9b07940ef81bc87b3054cb0e810526de536a1d1d273103e013c20e83d90745340647d8eca959b0864a7a42e3a9922b32096c12d05c516b6409881d102a49343c685ac99ff06d438f44b38e6e1cfc3a284b296131cf4680432584b602441928e1d01220c9467f8d6316121adc14d8df8961302441928cff05460ad46e143258e7a07846a6832502a62c2429581b508125f9a584cd4d1b8e0c940a99739074a088c0f681ef0e8e00fc25884ab077e017c23f80e522ae2bda192cdc71ac607b43a1874b03de1cf40f087470a5a44f490e82d11a9610ac9669145064a2c246fc513d83c21cf4296915d001e44f41d28223007e02bc05197350d9d45760f0873d0a5a44f46988dc703da1d1c01f97392eae11ecb0d847d01ca0ebc8abc0a3004d44f639e81e10a5a34c46e3874303ce1d1c01f87e52bde0e4cbc5854507fe1024b3c4dc79a9a358c39e87471b8e08e435a4dc78e9607bc01f8d4d061604146e383bf085a078439e81b50a5637fe05786ce9b8f02bc1c94d4d9ac6371c6a683972e21371e1d28223047607b439e81e10e8e0e5c698852d02be5e1c90a97569b63363c72a8dc11a1600bc2e393f09ac7358c77c8cd89adf49947264d63874a088c39e81e119b2) (q (ReplayFast.packedGroup 6 0x2034402809501a2200c3ed93651136014445943a5a8ce29b453d95d314e61b1c1d28a7101b629421d2ca77144618141ae946714f65e4453c875109f2285c04c866310ee20149b88a4286bf010c01f8418864b24bc4d941ef88c6383483841e78b0e1f2a0f0ce110255060e05b8251015a1002065d3bb079501961d2822300ca08ec06581ef0ad6060c77c81e103ce0c94689835f1b16526cc4a81bd11ba28521afc3251a2615ac0c18ef919b6537c1af436180ee17149f9435f80ca361c2ae8cdb074a23746ed43258ad6060c62841ef83de032c704856b03063be466b82a119c507be0658e090ad615ec0c195a30d2a07bcada87c124ba1f1c3c587e5002a0e940268ef906be0c942038361134634c4356951b07b7098c9ea824c86c30d8468743258ad615ec0c195a30d2a07bcada87c70f2a00bc77c83251a1e355c29f8d4f07b635d46ae825d1a9114feada87c124ba15ac1fe83619bd23572192c56b0af6060cad181ef2b6a1f1c3ca8563005e0d7c1508dd11a3a06346a2891d1b5636d46e541ef8ad6060c77c80651ab20a846e940cb864a032c68581ef06c239520f7c1ef030615ac1298d951b821f9c69f436180ca3944ada87c124ba5df41d240cb864a07bc065806506c2340c017853f1c9a35bc91681ef030615ac1c987c325421f1c3ca80650ad617bc3758e4708120fec69b94b51c5914fe03281830ad6094c6ca85c31b7214fc69b45c380ca060c2b58d95019234da1b0c3250b860d846e494ce87b70f6c687473d90c61514a4945d799d2578a2e1c5c306490b3604c82cc8b87233c1d243618572335a192c325030615ac6ca8d8b1b1e1d0c39e88c70e2e4a346c143259a26363c0328d87074a032c66d83251b1600ac1b04325830631642b541ef80ca158ca6840cb8ad6010c020802900ca0e9410a81ef064a04ac0658da30bae170c6898cdb1a86362c6bb8d8f1b0e325ca7e8d6706e201dc2e2862327e5170e6d185c30e970ae43a3c2a10d6d175e2b5873d03c20fec29545c38ad6010c0148065074a35646ae858717ba559a065c56b0256010c014801500ca0e9410a835f019635646a98d43032235746b685872ace0dcc31087bf0f7631e42e1824d1a8d032e2b58041064a04ac2eb83fb0e8e032c15c8d3e8197032c3a582b91c691d2e1d2804d16d11d1e2b58041005201946898cdb1b1635dc6c38c972449175e58481ee86c318646e341ef864a15ac3a5873d06c2061c020874306be1d1c09581ef1b6a0fec62f826283df060c3a581ef1e2916ae2e5926486c315ac021804103061d2c0f7832506c236ec1fd8f1486c315ac1b0874b0e7a005c4d680430082060c12192150bad0c960c18c228197032c2b540658b561dbc03288848197032c67b406580ca0c943b78d0f0b560ab411c8d1e80cb16ac0328569074a01343be40658eee0c940328d3a8eef1ddc0c1949b0ad501961d285ab009a1ddc3b7856b01921fb420383fb1aba019471847ed830629323bbc56b0306369c19281e10ede079c0de873d0a56003c2b5857503061d0c1af874b03de293c216842b0f360f842c88db507fa403c1aa826287b7355c1ed8d4e8edf060cbc3856a8b5716ac19281830ad60d7c0f081e71a26362c46e825d1ad651443f693292aae07022d5c3250ad615d40c183a5042a1d2c0f7873d03c216ac29683970fca1ddc6a1921b1a26336c009842b1aee53f4026876f116610746b948b386e201dcab245ab83de1d2c2d5842b0eef0d7c6da83250ad615d40c183a503c2079c4318da71a26237466d8d651a86486c1fd804d29fa06f4c4a88e119f916ae0c18a4e864b15ac2ba81832b4507b65888aa515c5060e0c185ab03da361c1928d430ad60d7c0f081e710ea096c1288d8b1ad61ddc30c8bb7228a0adc6be8db083db060c2d583250ad607b40f083c502b208e44688d68910b335c156823919c9060e0f0856b030616ac19281ed078a05646988747078211f451789168eef15ac3a1873d26d238f20c1c3a5044608ec2d583252a121ddc2b583a506c222142b189c30d020c340c18135077e56bc57948858b56096c1928d59056637d23bbc5ab293e15aa2d5c8750b560e9469d87771a6e161c2ae8619253622149509543255254823bbc5ab0ad60f1411c8d1f291623422d5c5ab074a01340158875116608e406480690f1a1afc44587c10eee3934bca8d868eef0e9402685870eee4a6c6c548b3945e15ac0f687471b660f041e285bf08fa34c4a4597568b5715ac1d2835f11660f04681858710ea341c2ae86190b56165c4428ce1254236d4aa18cf29167334c1af88b31b6a094c1d28cef19e624ac68348b399de33840f7874b085a15ac1d2951319e622cc1e28d03161e547c6834b0f8ad615e41fe8d0d2ac522ce0f687471a6211f41e78a2f047216fc459975695e7336c6818d0719de5424aac4a2f8e7a15ac0f0852d078a0e941118a2f047505c62c38170945f0d8439e81e12c6e14b2512c04d130527fe22e92cc83eb07d4b9889fe9167520c2b544c187f613023c7c33d145d175e68e8d13054634fa2b5c56b0bae340c57983a521ea2f146c345d78ad60e94111823b15e615841d283610bae0c34a9581352762336a2ebcaf329da0e942c3868127cd15ae2b583a50bae336c02682391ad21e3c579836111ba5b9c70588751b1515ae2eb82391ad2) (ReplayFast.packedGroup 6 0x3c707857f0d820cd4ae782110dca26142da82ce930b2de427a87670e2e1c7caf48747861a00669cf80190e8e064200cc2a30031186e2b4861a90c34dbc08247dfab6a411a311c62309ea1d9c078800f1c1e164c996852b03ba08e4174462389ea1d9c078800f1c1e573c99686230a4a0efc8e6462389ea1d9c38b871f26de1b5c078800f1c1e15fc36083352b9e084437282cf83ea04143f28be5164e26145dd8ac9187e261c00b82fb01ee25b40c887df1a46417c167862318f621824c0ce5b1cea0634752461b8aca41e2229cf8125863cf21c7d19b0632059c5a140f199c617e427a87670af61c5c36b871f066a573c9968211071e0e242ba85450a82003c9b7825b0a4a272c295841503ea076c0ee81df08a6186c49b80f115a609c43efcbe518761f7c5dd461b895a0c1c87844538902003c14580f11712417c5f28b27187e2b2430d96b081e326042168453076603c4a2249819922006c01083b9130211fa671d36f28ce0412670c0f701d9336e31f871e80cb01948b84c2d80ca30b266cc0652281335e032978c896701942594cd380ca5c6a4b2c06512c932060328c80937301944dc4cc380ca5102658c06527d114560328514995f01949874ca180ca4eba4cec06513390ca60328328992701949ec4c8d80ca4e0a641c0652ded1c0e032870298f30194be74c5f80ca45da594c06516512fce0328bf2927f019449f432180ca0c82624c06530792dee0328b7a8ba301942e84c2f80ca5f925fbc06530b1114e032845295db01945764bdd80ca61525e1c06531052ede032980497430194877421d80ca08725c9c065301d2da6032902c91fb019447e483180ca20c233fc0650cfd2d26032901e963b0194ba04b1180ca500a2edc0650bb52c3e032970096130194b1e41a780ca069a520c0651481175603285d48bb301942ec4b0580ca3e72579c0652ba92b8e032955e955b0194a134aa580ca42fa551c065246d29ce032925a94af01949e44a4d80ca492a517c065248927ae0328fe2939b01947cb49ad80ca27aa49cc065127114460328510932f01944cb499180ca26422e6c0650b992606032898092f701944bd46af80ca1aba4bac06512e925c6032897092db01944b6496b80ca25aa4b3c06512cd25860328d3c92b701944b0495380ca256a424c065109125460328952928701944a8490f80ca243a4a0c0651285245e03289408e9b01943a641f180ca07c2074c06501d123be1e795a291c30efc207486790ce51549f28cb08c670194b5f863291bb0a541568fe691a30ab480948b7855e0642459c0652e520084b9348858ad2357a42dc06513720932414ce8526651ae600a9268861308d46c2417da6760c243398769094605f435c8ced050631223f8c06529de0304b8d429f853a0a7c0c847eda11254ac8d947cb99062f0c5c9478185de2a8a3bec2fb19950aae34182aa8eef01941048e448557195c155476f81ee2b5a29ac7f10a691d0e00b82812d0d17be0328d508b8727b49bf981e8ad70c3c982453f8dca2ab2285ca79197210dc65a4463ae8a62821d2c0650e6e1cfc3a2833130090e56a649281267d09be927984715e903b61d2900b046a03b208fc575242d03b61d2900b023e400423180ed201a3eac2b48fc11cfe09bc1ca900304a23f3c2e384bd94ae34aa137cfc1074a402c08f90011cfe01347d5802f200a12f41e090032b1620a43c0878d04de01aa25ec3a52016047c80097b108c73ca473f8fab01da4034bca87c70f2a03b48068fab256a002c2b4877c874b3eac73f95b501da403473f8fab22be3ca423190090c3215a408f90010f861f04950925d1a4e4a6cac490030a6e3f042f383a50dd60efc628819088c739fc7d580ed201a118c8af8f2888c703b4806861908c639fc7d5802f023e400402094a90322559caac87c12006497429786871a72401a231cfab023e4004076900d07f610248028d331e510e9680380ed201a08cc7f686192ff909be11c82351fda4e747e041d98aea49c2076c1d904a6097c07641d9a2d221d473f82351f8201346ca8f291f5600bc06480690f0e1e4c7be82531f9d0516a288580823f54ac7d540d7854e0a4c1548fa681a30c04ba340bb985e10d461f4051a8ce13e406b8a1714f629dc4778a23074a181420d80bb264623e4521971f09ae13a49b88a73101a20142858d250f6a1f6ca1d826d04de00cc068805119f9035ebc8946709f2026423188f909ae13a406b8b49168e2c745808b4b168618143638cc90f622c1206bc11b0132035c6078cbb16ee32c421a811f12164d5a08fcc9501b632a40b480b503ee20340ec811d0f622e8206bd2d10e9e5e4406b8cad180e32bc21a9371191a202440380db115621fc65086630289035e08d92d10e9e05a406b8b73181602d41a38e3f0a1603cc086989e82370d5c1ae8b5c81af10d436381f725a21d3cbc8809901ae2dd45b58b5d01b60d1c9b887f716da201430a952481af242c05a816903ee035c64989cd181a036c9ab8d250fee38fc2858ca7101a0254068811b100622cc9b240d78d8e05a40fb813501ae22dc98440d78c0a02d436387db10b61dfc43b92ed11364d9425e86630cca538402880d7105e047a231d79128ce13e46218b61164e31044c28c3f016a18140fb8751264610d4ae9985f187605a45f28bf72ee24d5c69287f71c7e))) (q (ReplayFast.packedGroup 6 0x2bb446b86ce966b4ef4592857b04a20112042c177277a2c942b981990c622ddc59a80ff010a0d6402a823a96ef09449214b75a7de55dc0e14b25a85e015e047835300ad290692880172a0d20fe009801b032653ba2cfc98525f9015e3b2805727de13ec36b80b726de2dd402b81310331015e52080570b3e2c940cc459f80ae290405b86510332098c10480ff0b3e1a6c4ac824b0325167e52081990412015c13180bf0eca193c3289147029626e4b7c883f0e99015e52080b70c9e19443b28b77036a067c9dc93e3017e0664051914705862a8c49280570b3d2dde5208b73816e5efc0cc4a41861602dc9b78b7304c6290412689db038630a45bb4b738d5a1aac5b94b778dfe2dd6526894f0d9d2dce057817b257d026604c8cc896e302649fb47e381321f8a3d2c0990f491dfe04c877e90f7026443d4877813221da5b7c70b0e021d325b6d1312cc223125b5c3592d0d16b602685870b592d9ec12938096c303fc3bb4b5d824a1dda5adc1b319fd2d668d29073054644da5abc41918452d56478817d149d2c7632b936f09612c0661e929d1885275e0a4814f13ad25965df93fd2ee10ca619488a8925f15cc4b085588a6b063429a45cf877e4e6a2a9c5530e26259405b892e8aa7154c9ac85ce92cb259437e89408b9f24bc2b997d10b9e15624f5c9eb01fe23c21a8c8c302fa53ba137d5770c62493c1378af506a204c432b4abd933a11b43a64a9d89da05e410581bc949714542248ddc8b9f173c4a04967816205240a7896694473204811473d877e1cf24d4c81f110254da4bec4950ed203d2477c94d1639016602c822d16f5218676a878faa563a5a2d1c28929ba0a2a27cd7e110c230e20bec17d094213e461144318946195a0ddc24f04a25bbc0dd4365afc206420bec5a3069a05f49b784f90f621e3c16b939102ba048c176843127f213b41b248bd84720f3a3c7c78f0b451fae78d90b7150647f2366c209001e4cac62745a38b46389c00785a30152028c47f82d68b47072427c817d10ea098c10480ff2fde068c2d19271297e150445e87eb0d9a26e23f5c17d09f2082407f97ef0346168ca5f800f185a252a2d1c7eb02fa13e49b794ad0b451fae0be84f926de21d413197ef03461fac4778247157923be07f817d0412003c4a5892504721444c4047eb841205f427c887504c65fbc0d180ff24e2150445e80fd271e151422c855b297e4944aad80ff01fa13e40be936f10ea082400781350f623f2411d865d029226e410e8925008e5f7435b88ef05363aac85490a51ea24274821802b0c5203743f548efa17a4e6478f48bd8f62256a3c7c1b72fdd1b360a4823a8b334384035417d82fa0824293417d89da05f409385990d991d66185865682fb2f9427684d726de310c61c8a511876080c363817d18822d9491197e1183105f65f28a5104064dbc621813102fa2eeca3c8b868d9b11f49528bdf05f11666093800f04120b5c5f980fd01fe068c02b88f1172616642a6931e8c0321d42ff86008a1b1e3c509411b8a1a2d841768759153a046c5ae82f516b219cc45e897c8a1b2d745b0897d14461d6454e81fd11de0d8c40688030236127c4d48b010a1a346c3668b6709d210fc9498b6f16ae2dda286c97d14461d6454e81fd11de0d8c40687b5100a0d5c28649a9823656545b3450d8eb22a745b681150a1a046c24f8a2303fa2afc68d8b0109ae03143bf816916de13a45b3497d94462dc421b8b7291df288c3ac8a9d03fa046c19a88ef101a21cc5ad8343068a2c045bb808f0eca4dbca1a86d70332449c95993ef16e218c4b9286ad09ae1d8c81484372cea147a477c759153a26a45b947f792d24bfa3accb61023616fc08d8613894a52e4185870d079e0f449a7838b12fa2d94927933a89bb23bc1e6411b96e6288c619811b09ba2a7427c8b6689bb2d9c08d8a2316e62d745ba843716e24dbc5bb8b612f42124c5b6969100f1046e5b98a2318662c046318a4b02362ddc5b98b5d14464af44048c7b0b422d9c5b08b75015637ac2498b5516d9046e5b98b5d14464af4402820302362dd43ac8b61086e0d1c5b88b6718f610d45b580db2ba62db45b7850d0cc601e426e86130fed31ee5b98b5d14464af440488ab16ea1d645b084352f922dac06d8b6c94972a745b98b5d1446318c95e880710fe2c045b08c7b16ee292c6194c7b96ba2dcc5b08a23086e5a445b88b67119623e42748b6e98c72d845ae8b7316ea288c18082f7153a2d643d88c33886e2dc260cc34518652e26b638ae8930f009c2268dbc930b0bec1778aa6912b58c465c4747867a3062167c75d19f246e2055cdeb0ece13d416780ab0e8e462a078cbfd086a290a055c2cf01e2003c27a876701564a4c32795a30fca005400b88951c86541c6f584b3130a175429581db03be042c1fc894f2d36265caf0823a930b17fc6314895859e02ac3568dea8a8f15a42a3922c907f1b4c38093b48b3f4ee42cf8cd8815713d42ff82cf0ece03c4292852b03ba272c9b7800f0a321b9432c8631096620fc055830c907f196431882e7153e19643188961020a494cb8386190bda225441f84390836324a430cbe514a25ccc62042cfa8ce0b3a3a3c3c50a490b3e2ff82ce8c47004cc2742cf89ea1d9c38f87170c4657a443082cf252627b43a342cf90c213d43b387170e3e188c9b786d701e2) (q (ReplayFast.packedGroup 6 0xe7c56c41818dda31c2099c17b09f903a614880e9037213b40da92850a9201049288c1902661b3c213927f0e82552c07788a882670104148813300fa03a40dc8251106a069427681af036a4a142a48543250e494460c84c507ea13042118b3903020a2ca2784ab145e2bba155cc89086e32120c0cc65051504ce099829101d213b49c586030d9d04ce148928701d22e840dc804104a220d40d781b5250a152492880831206335c45440e985224a142a49287008249449c582511446531405882d11a96096c0c0807d106a110461780e9203a24a4250849f091604cc15582d911510aae58382aa8883148c49493170936083a148c0410522288c14893510a9215142a08d9f18324e2caa2934f008205e45ad81a90366094441a80a308824c6c07280e90926331a220c17901e61204b0184cf0e7e1cd43a093bf08822ae41ac89250b4e43c417693430da211360758bf114420d8c40487a9140e2e44af1429184b602dc9c5804118320a4422694c50162352c0c095b109a601f439f8637262e03a4b688493041d113660c829110aa096c28386ce8523094412d88350082306404182d12226485c92885430a8a279c3a096032d8202dc4c3844d1be20a444544887910e477a2d5c2170b5530ce15b8fb6910f221c0764c2d85660ad40c84c29842a4fca60cc3bf07192f7e8ae97948f330abc3cc488785724222357d47d0d5d20f64438490907720f495445e78ad22472221d50f2a75047e5ef8f270bce20ec7f78443023e3fca221c83b1fde179c2ba8bdf1e4e01041e98c191ff2527c6cc8f1d2b463ff473e815d1fee0f0428d8ff1083a30a42df8c8f1bd6325437581912b76521c7ee8ff501ba12d42214c29a466582c21384690852003c013893503ca07aca329421291a5d5a60cc83b1fde179c2ba8bdf250a3c9a2f3cbdf1e4e20ec7f7949f10763fbc2f3857b17be3c9c12d8aee8bcf2f7c793883b1fde366441d8fef1ff62f7c79383ff0812179a5efce7d17be3ff44568fa897bf20ec7f78bdf1ff603247d48875046a51447df8581009a3fcc5f9d7f91d0e356a5efcfa90ac62f7c7fe87e704a63f325efd15f1f5120eea958fa88bcf3fcc20a8ffd1cfa09447e685cb1f510f562e2883b105e4a8421c83d509b2179a4bfc00f0a82152c4bf49a995b21074aa088228b97172c6e7472d93521cb25ddd3f511512e4e34c85d5125d00de01b8031007a396a5bdcb7b0cfa5f7a5bdce972bfe39d25bbc3c317f122b606485692af622b43e3800b2a152dd629584a896e7023c9dc4b6f8dfe1c243a6412d845a04b207ac76500ae03d25b6d47d25fd2cd622b96671121294e0228a5302092c963b3938495cf21d413149ff8b0a27fa444c4d1021633ec44444c9a69e010c318924f09f636ba0f4c1e909912a4e33e8fb3056242da383c70704752a3603e89d713b5299e5498c7088fb10b40f5847c93cb05a439849cb82764f0a4b3c03f12ce5f9a4d2c02f2ed522de05480448cfb0ab445b460b80aa016220bd72513c9101607b834301d90ebe01082810499087e32c8673060e10148a341298e260ebc318821f025210141e84129843e04a432889a50c6219cc1a7828f01ce0c1c3058235228d04a64d2942f0ae604a45b782e105b608ea094c713075e096c33e86312cb21c5422b810b069e0a3c0108129082e308a33ec67d16de087ca079281118a1c5431880ef08b24d7420f87010e1629cc00d96df0e2619642bd92d491731944258421f934a087c18287131172308c389821f04721ab4385834f0e02328431895a5051e22e4073801d010a269431f80cb1396083c584842515cd272e2498ad718de2fc403c8c66843f1c4c12d83af069e18c414788b91396087c5848085041e308c24f8a610d062184064901693971c4c1d78715069e22e472b8085134a1c2c19a89cb1846120453e956d075a590c9938bf0843f0d3cabb89a503be5eac385871503be14ac318834f051e039c00e80210e260ebc4d2821f14ce1d1417480c1046a10944a7924694cf1c2c38a81df0a562694380895f2a062dba529caa3008926961a78d928cff11b433f48b9875e096c38a8418875f096c38a8631043e15ec1a7828f0516395c00b80210cb249441d784148a272a6417e8a8c88d729bc17e87fa880b16fc9e843af8e161c044af894f14cd02161a98084825318c410f88b92bf215ec49a4085875e066404288c50a2655dc09487350dfe2dd42358539080925ce240985288d7021409486ff0e6a2dd43a0936f2aee444c057980c82532c940428631051e008446285132aee150c9b7812927c6070c88980af07ee6032094c3af164a15ec04280570c620a2c16d828f0252008446285130a864dbc27d87090e9a11ac5d093b488d7007401080c1084a25cc1f9c3c918450ebe3188085051655dc1828b72810b4ef40bb8085075e0c1491f8b76875f4ef41f98247075d0fce0428b250af615cc1f9846a91af16b41c2446ba6de30249de82511bb230da1f9d36f00ae5d5c25580eb05da18fc5e3880911560fcc9b7922f07a25c0ca248c4487e71d8c91783d12892311c21b8a52875f0ebc02b8b25010a0c34140863108b25a345b682db134a44c49b793bd0af615cc128841907e6308c2358cf0875f021402b8b25061a0b6414081770dae15ec9b7821f2502513c25883a7075e009cb6d8b352b52) (ReplayFast.packedGroup 6 0x161c31488751c6e3d3c2e293ec888f10940078961121e196a222c0372436001477c802907660f041d583a91c2e10ac0f580bd06b230449f543b3a43600dc002808b1e92396c77c802924a2106c00086811e860f3c3558f3d027a0e4c7a3845d074220944118859105e123cbb3955707f63d3c3e98f4487274f041d9948081173be40149251083600bc04583931cd24f04a4083a707675ed40f59754872700bc77c83930b7e39ba1c9c02f0836022c014857b0d020ecc73383931ce2497c3018e6d1cba0f5e31483d6876739acc0483991ce2346c736837f8c325662045c02f1df21a041cb83bf1cde39942b19220804f188422e8444800b001401385bf000a009c017802b1ea200dc20d921b01163d3caa2955707fa3d2c7a284470aae3d1a045c005005e00ac7a686810c320ecc59c8005004e00bc0158f4d0c3200dc20d921b0052207c939953b0fa63d0c7a283ab077e0e9c20f84211e921aecb3a8149029e003c48b808a804f00bc015803700525ebc62c8f4d258a3d3a002cb39006e106c90d8029000a0dfc01a8e6d2aae598c01382572f5e0fec73782771ccd009eaab9663006a106c0148681004e39bc30c83931cce0fec42b83b3103e498c73283bf074e108473586bb2cea1cf60a4814f03e10ece440852e872718645fd87d2804f07642ba83c107f6582c2139233001e009c1ac80e52d890dfe0028b39006e486c72d8ea506fe16fcaab8ea908363a9c30c8393111a49cca9f8e9f07f631b21c9d5571d523a9c30c8eab254e3a640db85ed2a861b9474f83fb0a090dfe01b921b000a3a94aab8ea9083600a412b97af07f63a9c74f827799821f4a002c03724360014014868104ee00d4755873d1d520e4c75086212b2e22844518843254211141d997af06fd0ece01a83b306ff0dfc75343b3872e0f04aae4393a43600dc13b80350e7a135c01480e507260ecc1cb81d92f0e0f8c1ef931f2c1e22921d9c0e51d523a9c30c800f18da0f8c1ef8027114a0ecc9578c3e872710540ec844707251cf675584d7083600a4aa28c5907fa3a7c2ab8ea101ca111c1e0863b801e49fa223c4470e7a0e9c4dd96ed27fe2292223d2af10aa229213bce5b006e486c014827703b25514737953d2cc509de7398e5b09ae00dc20d921b005209dc7338d9b0712111c73485578c420f5a223c63b07b909de014868130120f8c1ef966304ee39a498f88a50a8a155c47d88c90fc909de00286212b2e22844218445088e39bc1cb9787078209dc7354447ab2e228c950837f8c320dfa1ebc005000612d4223925907ad2ce6bc8921b1672127c55f810496735e443b480372436095c9b68104806f00dca3a8e9b00563d02589d3a713ce4bfa208c411082617fc280408b91e2009c045842a95730cbc9da4a2f820a015c6aa4a238a821534337914693cf16d45a449878822308a499c11f126600e479e444d889a2d624b6c2b305423b4c3138ec0925351b4045c08b03e112be98184af028918ce319845892071aa49a6436186e20d82477c7571a2250e219fc6c904e60cfc18c483782ce504a3a8c1df2fd51b0e264826e8d2f51747c2467b8af61a5a334c3e1183d198630e8deb12c236ba31bc0ed2e5a0ab414b905a8c4f18c4094865a86c300ac2ae83608c07555c021956104dd169e35483c51b4e2fe42c8858f2a5202acbb945539c3658522a4c1c3265e2cca291d6c519a9141e43a94c7028106060a9818089db16fc4ec44d3a886315a267c1052b7a047a262c4b12bde051225ec1052bba047a245cbef12762c7a226c2ed0f324b92220c7370e7e1d1464e896c87ab0f544114145828a3b721cfd791149d08862a98e150c9e34d20a2c145044246741cf97b116250e7e589839f233e051412891010b8e08848ce90710ad20f0411a918d097a43321cfc25f028b110443a8441044246748388f79046a43341cf8bc5028a460a220d0711ef222b48cf439f9ef241c4064804d17e64652110c441233e168422683d1044241c48af95b51ef21f0c9509543073d1136220919f044241c4017915f2b6a3de43e387c310364a849749543230619a48ca4441a562032412990712eba440221cc58725364e34aa143a58cc21b0c320875110ee53ca1cfd21723290ca68348e9685230f7c42341b98b7e33b20d7c03d30ad00ee01d80392c450696b1c810501d90606071943c826738a483a40e98d621daa03ec04124a201f2058c28925060a3203ec07d01d2010460c8d99293e150c2a292ad016204cc98f8b5b035206cc128818127fa48a454682332452054c17680f309021fc423490fb18e611320c0c1b3033e610caf58af5074a0b0c9bb4133a71601f46cc854501d2150c95680b104b6444c301911324ae22a4477820b0d9d02c6099825b016104ce0208a22816301f4a4f80e91b32150c956938b1b3e306438f890b0cf6221c16e8627093e5f740d2407d81d204cc27f85210a46140c0208a2327be494412d804122f202c403e832915dd04ce0748133037206d407492850a864f7c02092512716367c60c8519093e4dbc0d7819101da060415a8fb6835f4ab4bee81af217a0acc8ef41af834a06bc15990ba835f18640d78291073e429449391f4873f1074159909c85233c4420e8f08835f186421c88371072207c44781af2a76550c78841afaa8647d20d2d1c923ba46fc77b841d0c32)))) (q (q (ReplayFast.packedGroup 6 0x52c0c982c3025a195c02c9228859308243058c8c80b303f407f817d0412003c53788f115ce01643bb4267935a608a0afc05d0146082496583cf059103660c9822302fa082413386fb0f1a2d940af92cb028a0434920888b040a21246538c051732539c33280d89093120c6068849173d222e6048b9b1946080c424d62528fd1e3637d84810f1a20fe0be8209187a32d46048a752eca60823c6c1930586120437d826700ba04b432b80a3026a1ccc3c686ed0dd64a5a3c6d1931dca46a47c0804f005601ac3c6888b1a4d1cce5218c0d0c8e263237dc12d181e04b40be8cb7025a05f410486fb09024b2c39946fb825a099c2f081930cae03fc104800f028a052c39e883f058603fc104800f00aa24940438849036e105437d4849af26406241fc97b0eee253411685f28e7b05140a58193025a03f407f8209001e23c43bb894d045a60b497042678326607c00780fd01fe08b45ae88f102fa11aa02ec0a304120174bb282f3047501760c9826701fe0824092859d001e01744b1895a84cf03f407f800f00ba099c99f42c982fa129cbc58b6505910bce3d0812701fa03fc007805d2fd2099e4788b60825b04b40c9c0a3047504b6096923b04ce03f407f817d001e3b34253822d12c632344f593bd137d04b607e80ff02fa003c0c982f3094e04b439e89eb149d1cf6253800f12c604bc527412d82fa129c16194c90e7a07940d181a102f22dccbb99481025a1c7a39ed4c9029608240078aa3135a256c49285410a9615340438ecb2d1a4c7a179c19302fa0824965978b0593488c0a241938146064c11d82678586052c104887506a62b9c6468055135a1cec9ea96ee8327028c0bd83d0814702fc133820904725d9416487d901fe064c5b2817d0b7e028c27e82f3282255441a68247114513f61f6814485e7195c92082f300120324194445587c6104a1f6c2f328650b260a58267046a0fb407e80ff001e23c4164877687db0e5c0be83ed036e4b6c36743ed84ce16fc0a5839709360fb411a83c30b7a16dc0be8209017e2b9c3b5858d137232345fb805f03ca48d44a3824d274636d42e9954c87db05f46ff426781fa03fc0be800f04ce23c4527426788aa02fc13380ff02fa0824551873d1092064c41f8b1101463f6c527960b08520fb427e445584ba06cc0db80ff2f5e2d5a133c1e302ee06840be8209047208d40af8ecd231617ca096c209001e03fc0ba894b12c605e40bb81a1298e03f4b3f8455025a1274233898714be10b413392232fc22efc8bf49b79da645d487e917b135245ca345c5450d150dfeaca837e906f28bc9ea433d867a20da1ebc59307ad23661a488d889db0c1c27649a58ad24aa22c5c2150b151e0639f878082c315040b046758cea2b324bfc59116ed02160478084921f00f44d2474380421d0a00fc01d003d23ee182897e915f17642ac48a3993a05dc31c832a8437086c7dc48a1842e3dea42cc7451679215e27888ae904b0cd45d5431b8e8a0c6a411c79913e51f4e2b98cc28f031cdc658477d80622112062c1f701891de63b28d80880302dc20041618a9a05823b7c03f19011c0e0a7870285330a641588fa68e53047c83a82b923510a5e0c886b7052e0062355c9b7093a0eda345c5510c62535a33bcf6f20ed0096215874126d50026012879900123d42337c7db2981188659981050c410ece09c811e85cf308c173849f2d590b9e1d986bb269e05743378a07157e33b459982e70c4119be1d986bb269e057433782e719da2b6c17d8c368cdf33ac35d934f028a047c4e581392a7a3b82310c76f023d180e3948a688bf7495c491968e8beb15ec34545a985620abc7db459b97d60d0c5974557970e0bbc5f2453f944e28f2179cba7086e0bca1d0c4a5074111761c980ff08ba14fcaca8557086e166c17d8ae88b375654604455794860bec504453f981614c617d8aea891f514c17d82fd15f9110e21b8af887270e4c221845d81fe27b2222d3310cee55d2179cba905e5110e1c98105303e110c5d742f397060bcc60d44438f62606a1ebc66f0b365bf21d9c5bf18450e4e1c983b3093e308a1d9cc23072612941d982fb140d0ece6118c37094a2b6a1d4c5f50bf625621c9c04307420e4c33c43a18b7e0f421c9cabf06ff5e4408242e799961df43c0427795320bec59142759a8a14fca7b408b9a5e041201ac9612a2100a63b4914c80130a6479d40078e7e4eb45db82e6800b5b6c5e1400387120f1a000d21b00521a0420d8037000a15ec77c8003005600d40038ea300020f041d38ea727823a840048e9f30120e647548d1b06fe3a92004c035005600a413b8ea924be180c75283d71d290006001803500561a0490d8005006e3be40149251000e3a8c20d80011d3a0e4c750845d074220944118779105e0024aab83fb1d521f4c74f400984de570c74a4007806a00ac01b841b072e0efc7538e9d0b0a498c411881f105e220400398091d5215742d4400788363a7ca9f94e11d52094c7494003800a486c01b802924a23be420d80030d02022c72d8007072e0efc7a68f432a76207c44095370a6238dc22183fd1e89001e01b921b000a3be4014808b0af60ecc1e08f4d000e60241cc8f4f1a365d9c30c8cb2800f486c01b800501163be41d983a727823d1c1e08f4d07560ea4014857b0012001c3408f45088a4d0c13a8f371e76) (q (ReplayFast.packedGroup 6 0x2a4573832d0122259c5e097e3019a03b411f8666859f298408d80b518da06e41768bf1257a20143ed9185044e089440487e9285226544cc833504b60b3c5e0834f2ef231c43638c68859f1724aec823f0d96486493a41498c92191c321868711065d62050c1b905da29845f88c6d257a20243f782cd023650a430280990b9202d440287db230a089c33288ab0406308c43a89951332264c05089f1086e16943218c6b110612840a442cd83720c145c78a6105da308c1388891280e319c24d92a5074e61920ffc34f263106e608d8bf114c2080c0ff8c6d0c0a5d6c40287db1136088c0dc889f0b4208ea0dccbf103fe06e456b8a610406308c636975b101e1d841ab953d2d5a4b44bc886cd0f621d9c6378b33171e31c433284d3059d07fe0dc8ad72d5a308c3d884a1041a592c7b141b997e25ab40ff8357184631b43b085fb090206e45c782f502260dac404880d100a1fbc3ed86150b7e1da44d592ff14c2319ca2d940704e2046c30280b525da0b343984615984631b409a8c3501b6316c21a8a60859b08f4166816306662f020dcc5fb090207fc09a8c23037231bc61a83012512036cb33880518b619bc08d45fb984604d42fd8c6f060205142498c6700f218840cc97dc8bf7308c24f82fb028917be02c93f88b9b01649c844d38c2a1b9c43d4449841a125ca37441189a6296a110c25d0441097e02c815c844321d439e85b90d461a642e686a90b6a08e42b98c01046a094c17282212f221494a4d87ea844321d439e85b90d461aa42da86990b9a08e42b980b70bde25a412992f504be18bc4978c0104421ddc2248c7d241233748e984111df217ec583863688231044022845d22cd1dde43a873d0b721a8c35485b50d32173411c8573016e17bc4b4825325ea08d4172862f18021ddc3c680a90fd72de44b28ac28f1b2c1c56187eb0f1a2c046d081728fd7523c461815d16f11e365bc87d908511dde2b980b704420ff477c949b1b5214e44338b0702e51cf62ff82208e77144421283bc8e6731dc531843718e91c661ff84268e07044c5b846fb89b2114236ec1ff10a24a2236cd649121210d4c36830117f919b605a811a8c7b19b431e46cd82fa2b5a35ad24f00b22bd2319c55105060932305c14f041d0b5e02c82d683db2804b23843503d914ae27485248a0f1b6436e87f688f3161c2c290e288c715a4bbd43b7aeae05121dac3b5076e15346f144458b225f42219c49b08ad0ea653a95c1142d0cee071943d00b20422179c6c906750b26105958085871d9402b9336853f118cb4d429984722bea14bca650e31006600c8297055e0a6213dc5870b2d099e9b8885d26cd08de02b876509f61ad413d932c843b0164bdf41e1801e1eb467d8c7e83830164a5c41a982fa30220cfc2370d663a3a0c9c19f032602bc9a784cb1845067e0c981a900b200fca4481071c3e06cc1838af51c4e06d40cf82ed01d62cfc763967525fa146cbad8c611736328c40485bf0fde5bb4b6a832f179d06a60d48059007e52220d4c03f00b22bd40c98e27036606d4546830d12e606a405b8b7304661b420d4c657167d064e0c981b50352016401f81c10956016418680590a561cdc11988e2838307043568b5b0326120402c80f305da02bc1838ad70ea62e442eb8bf08383064c0da81a900b20704358887516e9070643a84ac83471cdc2954193832602bc6114193807e57ac24c849300b208cc4744179804261aa0bad1b121a2233c7734149a2c60a8c85740ff841251bcbc540fd853e0a9407640a980b208240ac86cd01525a3a051d41926ed016600780fd01fe01640a4817515da23c40d194a503260c140a9830b014605f4104817904c608740e084fb09e2529413193ab0cae1dac319847908260f3c431978b0a8a2c620e0c17501fe03f402c814902fa2bb40078cc682f3528c095417580b20c2c13381750c0207820bac267032601640a48305061603f407f817d0412003c0ba8cc713ad05d6176930b246a07040ba817907b61cea0bcc1790f965f745f88a6718d1099e0c9820904ce506c05788b084cf141c02c419380b2082400781b70366068438181930a22249404382670a0e1052133c17d00b2003c07e80ff198e1c0a0c9c05901fa03fc381800f11e2054c051817d079e293a0afc36f0abe5682096c44505d103663f5920e80b30824051805901b2288c0988fc92aee4cec02e823a81b3028c02c80d902621a0409a84a5025a531c12f823b05e6097401b8bbf0326057c8b98ed322f6317498a4193a0f6421c74c934920f9057e0518059094a531c07f823b029604c407e817d001e0a5452788f10eee54acbfd913e825b04b402c84a50412003c07e80ff16aa25ea096c15f014648a411d82c90259057e02c81310412052c05180d91aaa216c096c0a304760b0c13140d9801e015cb7e83a916cd0176979895a80b304b406c8c0f02fa04b40af848103260b0c02c805d01b232dc32b80a305fa1cf4133972108663252133c2fd026a464c77291a91f02013c015806b0f06207c95c949881b303640af8481107d036602c80d902be1204133817d025a064c161865701fa03fc0078733303e08b45ae88f10ff5099e103872680b3310443a815f04ce016407e80ff02fa0824007897b11e2312a133c19302be0b0c07f8209001e01640db81a112f6099c20a405982be) (ReplayFast.packedGroup 6 0x26425d8ca30236080c0988b4506864d5440287db10121fbc406876106ae181405a889b25da088c11e8d8517360bbc08e866b280e1cc443b827103a502562d992fe812704141124025981600942398a7705de072c5ce402594ee024c6528095018a32e40b7880d10e60094336810e804b29dc0128b4703ee32cc241924909ae134a087c0c5197205bc40487ef101a024c652809506ae29dc0128b4703ee30fc3d88b9d023a501c398827102ce05a45e897791959031604a830b0126329453b8025168e07dc1a180c5187e52e42528a7d0e1a4bcc91f8b9d03fe04745e88aa906c503160ac8095812632940128b4715d6025465c819d0522242ca058cbb018a511c3ab8cb3101a018c3de87690f6a120446c852b195902565758093194a00942848b468127049c0fd80930dca009444a8657020a502c0c8409383f632e40b788090f5220143ae812715d60d5c53b8025168e07dc4e289c919760674095810528160d0c33681a5069e2f440b396e50efe024c04a810f0222018c3b68813111a0e042f69015015658cc064814283f7049c01281fb19760ed4148caeb004a2d1c183810528162e741a1832d01da0d3c5e841fb804a2d1c3729657018a201c659887f0ed2125461f85bf126e18fc4658cad0a56018a0cec0250769049e00781270142056606297911965031601280c5168d0286185849d2bee16fc0504127997205bc4068127041a0562093ccb902de20340938cb902b332cc0ac8cad0522018a0acca77004a2d1c0fb84db02d207ec21f8c3e824f125c09394711975049e09380f3197205bc40487e9184e09c40798025168e29dc0fb87b7195a125c9658305173a03ecbbc8bd0824f049c0ac849b187d05be01291b9168d036e2548144804b0c5465d8c0b01b632cc5788063187e05bc5758301004a32941a0958309ae06720b7c0db196630fc03182d315e2302c18a8cbb041201641a380af09e24d1c0e48cad17a212940b7402581b632cc61f806305a62bc46058315197604542428025060227f4079958309ae1364889837b19590c0617d8c0a804b29dc3d387a9109a21c401286fb1959036e18a8cbb02fa2bac61f84cd1972036c6528c0b06021d5c53b8203138a272446a8809101e1ea442788ab0dba4dcc027832081b7124c06d97a12e9d0c560318c3f09f602bc43a817b08310b4e169835319750b4e61f80630a322bc460582d315d60d1c2788cad069a2f440e0816e85a7302c61f80630a322bc41a0834d062a2f4426b82fb05a50c56057835310ea0d346058cbb082a2f441e983df062a32b20e4c05903910d1e605806308c232ec0be8cb304122bc461f8347038232b40b7941b17a105be26c8cb914ee08140b7843f101a23321a3c059015e392a0cec4d906ce32b2062ccbb09be061c3aa8a7700c630fc28c8af1040a067457584bb194a031428083df2e5e48cc1d0800f07160e24c47814129710676a2393cb033a0bec40481cf01921ea494540c5868e1d5453b80630a322bc42988b9d267609c422f880d100a03143fa8cad28be4d7c5e8445f971a29da062c34710e61ed499c80c508bd14c61a3835714ee018c28c8af1040a273ca3c811d101a2f443da935f018a279465644bb824e232221fc87310064ce49248481194a0e9c42392a507a610fc25d446189f61182148c29115e1134e659800f15e230fc031887509a632b41ef92332e5e103c20a804107124952269ca770df61d6c65d8461168d11ce17e8cb888c30164228c0af0b6107ee28c8af0804b21c453b820507be046c1ae80b50f4a058c9b18cbb03f611445a384d7004a0d9c42a84611949119623686a0876b0414a05811e86f70f7c0124367874e0f7c42a4291852230fa1a0c4810a3204d4b199675187e0d9c2df834115e219c42df88c92d6a35c423943678b7e14644dd87b315e10d0602b91e8865b059c17d81f90686044c13988f306ce1c8c39294bb0679072e29882ed139204946c2811b044602d45078cb30ec60cb465d8349168e4dc41a38805100e072c3ed887f0e5618241a082688693016498e434189be1bdc37a88bb0c8a2282196ca7d187d0c863ab83572f92119403c86630abe54742c286411102497440f87bb06f6217c303887a85eb0c8444842cfa0763a8c8568dc7216104ae43a812a844f016492741418b5e0164501412b825615dc0a086010b02089c34a949b1df2003ca888cfb1c7218c46d4825304ba4bd429c8b0710ce0d02166c467076908fe34389de844f34a40a0812b10ea526c2ff857729b6346cbf785270a4a56ec18681dd0e6e5e62112c34919c105262ba83c12f45045e3b28bf5272903d602b979b184502e60828e3b023d02863b2830b093a4c1c6f080f513a657dc317865113ce24d4af988c302b90266bc88af080c706e41768bf106ae29841018c6d02361d8495e80b50c0a50a4404880d100a08f43f7806306160c1c56b8b8f02261cc40b180990cd6501cb6a887704e202e45e0409998ce308c5308c6d086a316c06d96ac80c7298408d8c6d03722fc46118995133231bc04c8b8f060a2b5c21b8c6b00c6319c06d8bd480c71424031409998de298408d80b518da06e41768bf1257a20143ed91851016226440488ab0fde50a411e86050ec2308c4ca8999058a199404c8225044e0c3408b86c10b9204d416680a10902052434785a5059e))) (q (ReplayFast.packedGroup 6 0x42c11c80530ae605743ec816f1846293c3cd85730b6a088402c8ef9001e056420c83df07c2561a0b7c0532f2252bc2dc4159af7610a4610410b801e08e4029857302b216fc08583c1269e010c97987d9285e05bc12882210b6e08d499881790cae15cc483819f033905e602982390fb2003c2b984e102f2092c54b419da782388c0ce419f9b6e10a20cec58d275610543848b050fa5060e7a780c91d5105be08583c102b24d3c11c805325e605bc0c1929f2fde15cc2df942f046a4cc43ec819d242e10a4578419d846a15cca17823900a613f4920981f023a03247b08f771eaa24047ba4183801e15cc3179481123e0f940f0416f8b7e042c97894a915cd042e085816f0b7e056402c800f0472014c2b994a7030608842db8907285e4f5498c94d717ba0674131850f2f964ed20cec7d900b22ca410684fd303e1ffc56183432d05060e11c805325e5042e11c805325e608e42df8573285e08d4998805325e205bc385938502160fb41d6410b8b7e056402c825b02de4bc4a53810b00a61c2c9c28713083255b20b7c5bf0cad05a632a8b070c5a0cba0acc239017f014c0ae40ada83e532c9444099a90e292a029c57300c6003c4bf918b015a04fc315863102d2169c11086a9090218fc2d081590cae02fc9fa810511864dfc25083ed00a605bc12d8183013105be20c901709ae0324b4e409995862ed4b708bef086e02620acd18b02b215cc031800f12fe02b409f960b02d2169c11c8adf264208d482288ff034905662b98063001e25fc8c580ad027e18c42a8960b02d2169c11086a9208a4d6c680842d0cae12ac27a92db27c504fe334891e815b1aa49e8806302b202bc0ce80ad014e003c35485730c6218ac0cf8105027e05ba0d9c7090cad0696a108a9682b305640b485a70442018c354841925e2098a0cec5a10c7e1204354918b094212dc05f846b14de1fecae386932e065b0a068c0d114dd05be53795c725de03dc17f811e81a31fec07580d125dd05660ac86a90ae605bc32985d90a421daa0b7c159231616dc0b485a7001e018c2b98709115e09442e94159a31605a42d3822100c615cc0ac8419081e18c412a96ba82db5ecc54f416b840607e450d41698d52529a01dc03b1f5905662db9324827f1874641411d80a6043c43a8ee3027e0f141e18ed51dae159c08e8813102e207c95082351d5e562cab98ed9083617c475a85c729ee162c372861f120504fe0a2813f10c1050e61a8144827f043c1e08ed700a64d3c08f88751dc608d47578e970ad2593c3df881f0f0a234c22d8a411db50476a488e96821f014c34a886080a72184087805307822182029c8751dc61e3c76a83c5071605140a18edf0a36014c76986f1023a047c29c818f168a02ac5a5411d9dbe3b8c74b8569027e0ffc08e8ed8827f3a5c769826f05363b02029c78f1daa0f140a28ed70ae6189c7608053023e050476d8901027d014e2b986271d82050c76f8ed706de034c11a8eaf00a603cc12d824f1cbe24cc29a8eb482871e3c76a8ed710ea3b8c1fd94a91db2397c495813f846a3aba093cec105363a5a08ec25b04a23b4c75a82b30de20c44643811f02233b3c760410f8aea03e477c811f12da3a5a07cc57510c62dea062c10502a2245a04cc50d2e8e2872049cabb15620ce4548406181322f3c0628cab0126018407a8057004a302453a8203066e4d5440287f5282a13b45cd40c580c21d94049805701ea02645e78a751812080c01282c309e61b5419a871726aa13b42df812b10122e6cbf687ef05de5b546514061812601840e08c3c80c30264b108093179e2ba403080c50366064cad480e301be27ec6088b9a818b2ba40308c0914ea02645e78cb7119a201c43f88050fea588404980250ec2018c06284d709e206dca398cab0bc24dec11e8262818b2ba403089db29de302404c8cb7179e29d40078025119a20143fa872f187a21d420a841906be043c1f083891956256447a8b9b060e2daa030cc0914ea02645e78cb7119a20143fa9621012600940628063015e018407c87b9195613c412e810f8a661cba07cc06101f20bec466880710fe20143fa88090fd21b240c387610de61bd42f284d72bf6043c8cd82bd09c63734434410f84e209cc7ef8b9a80c30bec46688050fea20243f487a90406047c03095d9021d018608f89bd1382192c08894630576073c0b5816d027e486c916806129990446139810f860e2e6a062c8cd100e21fc40287f50d9203b406287b91956018c2788538818b1d8437a84d70a72018a049c099179e30240128b451afe20143fa810f196e0d54062809315d1043e012800f181202645e78b451afe20243f788050fea043c5cd811104e24cec574810505f603dc183811e82232d140128099179e2ed403185ff0eca003c6048d7f10121fbc40287f5021e2e6c0b3831923361b04655895f0422253c578410f82ce0cb4177833f15d25b5465b80a1194503160b3945f067e09c499d8b9a8133009453a8c090ec2026409a82fb28f620143ed811b25da08f46fd880d0f6a03145a2810501ee047c076834f196e236465586e1060e2d140128c090ec204d417d947b101a1ed465b88d91956041407b80ed1122348457840c5987a21d40128a7518121d8404c813505f651ec40287db02364bb411e834d00c602bc1314099987a29d4604802515d2) (q (ReplayFast.packedGroup 6 0x94c12e896520b50256052814f02a2025477c97870d7504fe50a8a3d14ba099c52a4095814a05440a780430412077c0ed819f177a003c0de857b269e493c0a08de11112088404a832f066604fc1288415275617740b0837511b5088600d88c3269e15ec0078e17079e288c1de842b053e0b44c04864f10ce0d5458390851de2475c8ea915f1f0d06f60528151029e1c32052c30b014a52e405281c10086254c05284a50fb1029605281bd0026010c110933b02ba2b7c112849d073e32fc21642258e821ce43834221837a010c0ae80a500a600620ded7af014a4cec3f2939b0a8226cc1cf88bf04750296085830b136a12940cf800f02ae4c8411081bd014a394a110cadf2f56055c091819f136a127422b9321044e092c1108225094a12045de800f197e308c1cf960b309e23fc1ff8f13090e2a4c06492ea8443055c0918adf16125eac11289b5093a12940cf876504424cf467583fd133a10a41cf424b961208940cf8bbd2ada219c2ff8220844f1344a35863919ad08964da849d094a003c2fa939b0af618c40098adf073e32fcb4d42218e3e2df4bdb421f8ada118a0cfc30b033e16fc10f419f843e129435d8e17295215ec1108043033e0e641e787d9085608ec4e3933e8443363410fc21f04421aec77c815c8443087c2ba886302b9087e24e821f072e2b7cbd780131b4e0fecc27839e843f12741cf822115be089410f842d07f63062112c9b30d2a4e6c1fd86228443218c12b8ef90a820fec4d997a6843f10acbd38f8d15bd0846bc584a7028907feade80ec83f70d3c7b341ed820a2e2408f41e192ca5dc45df8a891299074e1c1886b1cbd073e6768673003651a20e5d6fb028906960428656833f010c361419d83fe4ed20bcc55d24ce4fc20b6c0e52b7e4c5a0acc1870bcd050e2ba85930b8104fe43a8ef88217010c11340d18c66597414740ad8dd60742050c0af00fa02a204cc5250ea2149a045c5250a4e1cdcb654083a4c241da040c2ad052a3fa203fc3bf059901c62bc887510c501a60348191056a39d2034c2b3056e3aaa011c51305fe09da00dc0630102088403f840f00360f8402980231bd62bc200dc0ad00fe0204011805300c637ac110800f003615cc0458235014208e448f8069028a0474bab80710cea0d7c085407f81160524011805300c637ac00780a10b4202640568083170201fa056c08b22850266045914301160524011805300c637ac007801b047215cc1c5813f0aa212fc03f84fc8103008c02980631bd6003c2b9808b046a028411c86ff0e1225ac040838b013201a40a240998116052400d80a100a65d5c33d8d60810718fc0684081804615cc02982390142022c11a800f0dfe1c244b580631bd601a4045800f014208e402981452eae01c45784069953e087c9ea806880ff022c05080530ae6247c31785152ead01c604580530ae601c41e48c312d66145c23e40718b220e9c2e040238116195a00dc0710142006c011808b047215cca178235170205b2038c08b044215ccb598c310036028401180152f5e16e43e98ac5081e020c20c401b8036022c050823900a615cc0a2807100fe170470a96fb0b72163c4aa968080ff014c038801b002a022c1e481d91bd6195a038c2390142014c0a2808b00e25d5c041807f0102028400d80230042005404580530ae60264af783c9293e07642ef87ad1c3211da038c0530472051400d80230042005404580a10ae601c4bab8099015a386428a83e9049609f2056c6d507cd01c600d801500a649441f9401b8472022c0a48591044201c42b9801b0b820e9c05080530286026e053845480e3022c2b985910036028411c802307de08d42ac80698c6205b200dc08b0036241414c823504420524050823900a618fc2d081ed028a04740348a6f25de1fec0758489015a19945d28b95086a28aa034c10b00e2056401b90170192026c3c886bf00d20134865848d219d05660108e272d55043e29285270e6e5c4a045c10f011616fc0878ef9044202846118159015e04120acc26326961062087c5bf021e056411a80a1033a2de411a85bf047215cca00862702f106762da85bf0d3208e42b982e516f1022e0078221014215cc2ed824f04a225a44ed93b50c62022a0b9d4b31a8a3f420acc23900a60562087c10f0a3216fc0508dc4821f043c0b941798bb608e42b98d892802078c9d08e2e821f043c11a85bf014208e402985732c9607746c48b78821f08e42df80a100a6043c55f8ad1140a10d40648ac715ae37acae98a8e82e702842df8ace82df18342154159821e0ecc0a2410b828a047c09c8908814308e4029815d02160564351800f0472014c2da80a102de25045c9850729023784bcf416f8142042c0ac85b50472014c97987d9241205bc49c820d149d05be3a086a300b2003c02985730c1a20c4461984e814305bc0ac810b014208d42da8d85247e094412d823900a64bcc0078573199a1f6402c9791149e10a44a78b0713d22c040b9416f82b2042c2da823900a6003c3ec86a3172610bc1cf4159821615cc007823900a630c42e08e152d6616e42c887d90fa62c94007969b149d02862b9810b02b2164402982390b82057402c80a11bc2230c65f40a180a608e42b98159021616442e0815d046a361491f822100b24bcc007862f29024f044b485070142176c46d826282b3) (ReplayFast.packedGroup 6 0x8e4769416d80f605b410082251dea09445ef8e6082db05b4100d52b1dcd05b60b681d9844a3bd20b6ceb70b8e076403d85630c3217ac44b87c902da5464b2780411dd203b42e780b683b33bdc15c82a301da099c761416d8ac656d4abd8e60816f3be4021857b00f602dca549561242e13740b6800d040a07640c98105249e230c47c95b104020adc77591c32b6a219c372829c856f550c446889710861f24ada8ef11dda534c7614201a3ae47448e395b72395076603d9561016e15eca54921700863be426e816d03b245f477a91d723a2471c8e5851b027a1a3425a849110a649cc12894b722210766a54807b2ac20814006857b242e186415b81d9040247048e1813d0d1a5ff428d883c840301ec2bd92172ac2003415b81d90c3208142e582510402442c3e0925d2ff90ade76991750b96094487e429d8c321f0c89a87c0840301ecab081d92b6a00320ecc1431de9056674c83971dde0564778851b0bc25e1c0ec801b020a3bdc38f88f90ff10766bc383c1008607641cb8eef1de2146c2ba85e1016e580402c8201196e2bc403086eb10ae5d5c77b94811495056602185751bf20e6414e8e6102b23baa14ec295249e3b0a13ed1ab054644ea132c21d03310936138972a81ff120402c80fe840b158c2ae908883ef08140fe81f717ce05f455a4219b00e30f20ffc10503fd070e00d8e42826f4f5432b93190499040e00d823a81cb0d6c381407f930a2aec1788b7e80ef08541b0402d8c3237ba013ca15086e2cb2006c07700fe009c00d807b001a040c1c6400da10a01fc013801b00f6157477c80ed01ca420400690831d32186428d826520fa5b8c74c802d00f60034841827d2069009e03f800d21063a6409b807b0aea070c4918863004e6174076814902720a720e1c07f056d04de03f8137056e01fc0818256826f168409b41038c32039403f800d1d3210241fd8f3f30ba41fc4328c9f206a5b8c83e40e580fe003474c8219038603b4021825710c6039477c97af0a8a4c5c5598471056e57d4081819f0812617452d42b7a116178415d41c380fe070c84585e1056e0aee15d9084856f0034841807f0432070c74c813901e604dc564819f0291070e00690831d3204e42bd86952b464e6c00b8e1903864214277985d290e0a760cf8a04838715ecad18f3f01e6135c0e1421980fe086407682b700824e6c83e829d00f60034841855d1d320864076802d22ae41ac84582a524f6416c4f19034843341f414e807b0432421403f85e11df2422c15dc71f25190ade79f907d053a01ec10c908500fe03cc0e1c18d03862c9a14ec07f001a420c74c85750036218c84580ed02720a7479f82b7004e421215bc5e109ae1bac0c6871f03862cc214ec07f0036422c2ba800d2106581c49092dd210a146c3758c552fde2b5210cce99098241fc03184091e7e617430c8c9e82db18bc0b6407f80fe01ec0a1c619004904de845807b001a420c74c80ed15de49ec119903480ff0f0403f90851bf2009e83e800d21063a6479f813707f61304a5f908101da035400d81392116019c4258026826f41f48b2907e80ff3a6403f985d026e135c2f0863f0dd61c7c53d407f9b3a0034841851b07820ffc792807f026f006c845407f87fe135c31f86eb25ba32dc2348c94801b3a640068f3f00fa102c20483ff2112421409b83bf078a01fc03d4137801a3cfc03e8409210a3144845840b21124b74946407f8c32157483f907d1e4a0f5456c400d801a01de1129088801b003474c809130ba01fc83e83bf00ed01fe048800d00f63a6430c855d30ba0a7203bc07b0c322962006d457072e024474c8077080e003203bc05321160e5c0488e99211201dc1fd985d210a070cc17871f0dd6287a03bc053211642242b2839701da15d41e28e990056024483f807f06e201dc2e29081026e17040a181490afe40d481c82151d6504de029908b0d660ac4835407fa11241fc2e28f3f026e54fc20d807f21ad04de10c8f3f20fe01dc015882d105e208409b80d320b6115c22d846720fa526403d823504722cd210cc04d009e40d44fc907c826f41fc1b88775042a086481a905b13f2115c83e845b293208d403d400db05e070c076812b20d604dc112907b15ba03b4006805315dd0036835813700f61584006899a853b00acb0f40a188ce229425484c3154501ee03d91db044a0ada03dcef3057601ec11d8ef321aa013415b90870ad200bc91687c70f1602841ff82d100fa064c8e789a301d90286843856900f63bcc017922d0f864a848e292ab0f7e49cc86a9593086a5384128910e80f73bcc15d8251210e15a4779802f245a1f0c95087c70f161efc15d82b7221e49cc779823322f602848e2807b29c24aac1d18435053a46ec03683bf027a473a050c23322f63bcc1ff82d100fa02848e7813d15ad0aee84388ad1f110ade15b91b0801b003443642b7aa56421a14ec41b083a5fa48dd4299a10e476c7c488ad1de50a5e27d84508523380c0de428f8252195a13ec139262509de42282738a6e14720f9c57b00861ab40a993f50966195c0f982c684cf010c19d42558ece0a5a125c9db0fe107de0fb8203162d089e2a6822f0cb908963b9857900e24a5443a94c7025645b2110c4ab076d035e095823a80e304ac03880d704ba18da0dec63701af035c08f82b3053a41620b0c87514ca))))) (q (q (q (ReplayFast.packedGroup 6 0x11c419e838f04e2122424386ad0a52077411783e489135b245534487977a04140de42c38dae1c0402b82c3020a114423a80ed090b38ec23dc43700491146082845088e32ac407b8b0c85871b5436b86c100ae11ec23882c288f75a0c5d88c07067a466c8648b7e880b30246558bcf176a2d14a0a919b173609c499d8105080a2ba2238c0570dfe2ef436a86fd0dae1c0411c802500c211c423ac33706862c32238c07b08e218648eb4471886e0ea219ec33d282a2d0a161c73f0eca0b0c28c84a50905049619b834305f62a2a051c125014500160ef800483d31d040f4444580b22a9221fc1e50e7510360948e8a881704ac13140078e6a001a143c059050d07de10181f6801f0d4c00741b38d4a06ca203c5e12241047611c811c81fb18fc07e41218a860482047c08f16b5100602c860e87e701643b74381811e4aca1b8c08f253105860b0906686df1294355432983fe49e2192cbbb245107a639f81e8864719fc3a642f98e821032003c741000d0aae1558a6a85af5f6c19441218aa2102a07fc2ed00b20b5c17c85ef024a13ec278812101fe04c44c440ff824217bc27d823902fa03fcbf082331e2e42c490588cf21c9048611c830b0bde13ec0be876b041217bc278805926f20be44b884fb05ae5a3c091812502420f3c1e8838907f60e2c1b78c5f07e611d49c9970b0e9a0c8c3714319918e314438f42e3868a2a1a12ad2f51051094e0648b9683ff23dc2ff80e6835f24ec5f781af0915039e43a80e703fe11dc0128253068a23dc112812b04ba2b0c0b682fb0206371421f831883ff039c02e82550ed2128c5b1936d2ee207fa12ac65701cf039cc1b82e317ca04ac12a42e38256076212acac905f6133a073ca51004a60cc02e85e101ce2f940be848104aa297452d95f114090956621820309021c9c62041ff84ba07fa129d69318a9039e0f5805d025656543b484950946082c9ac8d35277e039c19280290ba25e9a0f5c875264600920f0c1510356083a0e5c2e114ad06e62008b0681cf1a7c47e405d825600d402e8b8481af3e3c84691e71da2436a01aca650cae006c06b8253006a21d412e805d02562594112816d158500d60958e170ed200d206bc8f700ba04ac415857710ea17dc1c094e30f4207740f5865710ea04acb25801b1c2e121202ec12b01ae039c14682892e0a18d412a81b910ea51a402e825305c6097411281e503b64bcc0f08a9f158501760dc825501ae039c146854d0256072c106805c837321d406b80e72e0a04ac1468255046a1aec144837103724bcc171c5450a9a0b8a1b8c25501ae5324120425581ae101c43a8b790256035c073828d0a9a151412a8253051209742038875112218d45a681e308f6036a12ac0d701ce0a3431a854d2e0a04ac22241cb81ae039c14697050c7204ac31a946904aa21d42a28551112227d43b381dd06e2072a12acd3504ba0952222c87528d25f4411d440781ae039c14682890a8a153409592f305c7094c12e8b4c83732a7c25740e781c604ac07380d7037223dc43a815d003a08c4a7496cf05c615342c982530bfe09747b88735080e2ab435d81ca8373038c09580e710ea057400e80d7112208ec2228241037211c40a284cf01b614ecb7d447181ae038c095815d00fd11162228e01291d11666c8867d1f61035e43a8c2308b2035a18cc22f06311166095847119da11642749725250228340e54459890e04ac2388ced2fde12247ff8e251bca4a04a02828308b1122609581ca890f04ac2388ced0a4a37cc27497252502072a238c12b039e5f4409588fb088a09040e5c9ed0395035e24388f7025617f406b82351b12599c0f181dd03d62c44238948d090911c647b85fd08e1035e47b85ff04ba121c09586bb01ae08bc18c8283177e1a24208448791ee04ac00d863114160c62242c42d149d0dd61ef837489070094528847d886e018223bcbe9147911ce33e8e4905623eb2238c79b149d119e006907a88c718b4b084461871641120b6c16d0a7d019e0648067108210f222fc059007e010c93c886f0a0a195cbee897723b10d6602c835928b20384a6a445b882624a4a934455aee207fa0d7c203143100ee0d7890f00751146aee968301d9099644e81fe801f003c13241f3801e07ca068c00f01a110fe007868a846f003c11b442f801e2a5a214c00f0d2d10360078b128817003c3344407801e2db21fec00f0d5d0fce007852287df003cbec421d801e08721f4c00f2da50a7e007829e864b003c19243e7801e247a1f2c00f293905fe007817e87ab003c42b43b7801e34021d1c00f0da10e8600793cc8733003c2064381801e5eca1bdc00f2e7d0dd600795b08627003c1894371801e31f21b7c00f14890d9e007851686c3003cba2435f801e602a1adc00f183d0d1e007969a8683003cac3433f801e535a19dc00f18390c8600789cc8633003c4c54315801e258a180c00f12b90bfe007895885e3003cb4f42e5801e24d20e2c00f03890b4e0078906859b003c2ac42c79f020ae479e42c380361af206dcc6101b50af61339228857713dc26742b7878a08ea0e1c1c312f9020e24f86568103494c0408082840b409c1028e888403080432b4205a04a3cbc8af8fb284031ab417341d980a206e20b6c02517d210dc1778b8a82b33a6410081d902da006c77b8159057203b20acc16d02b2) (q (ReplayFast.packedGroup 6 0x29e204949f014e4f8c38c8af0814f2bc41c4943f014e09441ff840900821c64b9788550c760d6c919874110ce3e6416a8231011b1c6c8694031806209cc3be4027804e2caa00fc01f07f60f44046840309de10e437f87090e2a1c4401a86e524122dbc4b0832308da384c01b826309564eac09a841b060a040c17081cb03be094c1c2952b102a205c41c92a1087a17b40c14253806e0e041298e631d362f7c77e4381a1260a6c8aa42538bda019c4478f911e8249740bc41df82b2077c0338f8283bf54acc2e92d88397072c0ef807b02b218647c582532365084675386191d51077e153829302c2186483241cb9c26026433b90170192229a046c01f07f60f2c01284fb080613bc21c86ff0e121c54388803504c6384c01b93ab0dbe106c20b808d2ee64f1cbc590c722b20a9c1088233245a54ac3df881f23c1023601a93d50cbe1d140e2842d03ca077c98c81cb011a1014081408d806a104431f84811172129ca27923f15be0bb40d7938908ed007e00d801f295202341e58c22811b006c384871508a2007ca54803527aa4b044f484c7087248242108b6f257e0e046a5846d095625d4a0e8290803f308c01a8451098e1c541ed93190e221c2437f83810036023413193d507ea18c432c857b13de0f44065801f06461084529893c87b700d4388871507b60236046826288a300d49ea955b0e2a1c44956826288731c5438884eb09ea556c13184f509d600d49ea92ac880b0b6c1208dd487ef1d6408243e583ca10ba1d4c6ed00f50e665f2855705f6361456440c78706205c950881d0f2e204c9358565289a564468b8d4529ee031c9fd4337822e0cdc50840938416502203ccbd3012601e45e68b408723249caac8bff1e150e3e226826715265d321bbce891d4a0ae478d43678db2009219ec29b0d6d0cb6743809c86234d3c0a082ed03ae385c04a8d550cb619844ed81c5312e5a1c2cf4301849e3e9217fc67d0b5242f2178c15100862f0a177c03522dd059e0b38bb285d738ac0ac42e589ca4a0214fd09720a226a485042799e8a3cdc21c8f4e84df3d4c1508f2284b347ec8f885cb2239092613c92e6845f08c4915937e83f3461ca959074831b06ac125418b835e097c0754087810e25e2093c36705e104769a7819f0829044615c811e8133044412780988223044472f825b0131044674b878f1daa08947718eb50b8e062c088811d1dca5e0444941119d2e1e3c76a82251dc63ad42e38ee10c322682019c18d0066351204cc0991dca09240ac409982b202640fc811e81331e3c76a8225031602640938ee3023a3b842ae8ed91dbe056437882511d6a0c440888c86824f10549a78548813305640c5878f1daa08bc08f804301320ffc1248ee504de049a124c2b51d2d02660c58edf0f1e3b541128ee302b21bc4173934f1dca1c7c535927705560e4430c8ee1072e052404c422f82b207e61598e9683171e3c76a82251dc607e4a54811d1cbe3b842ae8619045e047c019824902b2062c41d82591d6a3b6404685dd07f60fdc1738b332de2195a124c78f1daa07e42bd86271d8208bc08f82a11d2d08be0fc878f1daa08bc0ac934b033f067c978422f8f1e3b540fc84c9024d07e65bd878f1daa010c0f6c6b505ad07ae3b08e3e83af00d435d416391b60cba08bca13163e10dc59040f79e9a3d447908e5b24f63cda078c0350eca1c5c180877881bb23b421b938681770d4c047c0bb006a0c1c0958caf115200d406e808f017604ac18589db224e1b5c36993b481bb00d405d812b060e4e045fa95cd195e0c9205dc03503fe045a05cc5472c8a465a02bd0211f6222147e94021802a00849288399273500d632880570eca08bc05c80dd0e2a00d405d82492d0500d606e8715045e1d9405c8997006a2504526895f01e2489c01240f180fe067c1e8855681bb03c411787650172257c06e94e505de28a423d8b9a81bb194411780b9149a265c3b2874d00ae257c33880f1006a1c74094814501ee058c327931b118607ac4a081d7234644dc8cc80dd0c521f6476f89ff231e5904703829f00c507ae97984d083af015c07883a908fa00920b1c057045e1d9405c895f149a1d3433880f1132e00d438e814502ba03de19a8105097a07b4b54811f102203dc244880915ca1fbcb6a834f08e103c611780b9132e075c27a80628177092423a40b98c9e1944172802501e2015c0b184d703f22ef40fa86510c9e0b940f5822f0eca1c740948335004a046c3a2876106d220143ed80bb142e29b450492b7251e0bec111823d01721ab429481db03ba5f541758a33065a28a205dc1f90ca2193c1728063252602ea0fcc6510c9e0b9457841638c9e19441728af10c9e194401282e501e20cf417f864f0ca2009408d82e500ae07e49ab880d100a1ed43ed837714da4a3c11e9791020a38ec0768197266a04a40b197d514650dde19e82ff0c9e19440129357101a1ed4172843500c64f5c1bb8bc90e8e2b8219ec64f0ca20b9402b95aa85ff193c328802505ca015c662864f0ca20094172834301e109264af874d205e092417f422f8dae015c11782c388ea5a0a117c057058606bc11787f5100a0094030935529410b0e11787f5100a1b5c38086ff00ae2ef40fa8451004a11d49aa422f8ca20b4c36986d50dae1c0437f86c100ae1d941618405177a0414228847501da) (ReplayFast.packedGroup 6 0xadc21b83cb14790b5627b8062856f0f2c5f341f5825607d20fdc12b03f50a4e5df942b17cd08be1718a4683f700940fa8a212616082c1e5983483eb009403d86190fd9063e0038104830b003c08240cba27a54ac8f2404f9c2607e4a95913d2301001e0c280cb000e016402788c30d72129425088750296054c09a823b020616f4166856f07e204b418f8aa301820ca4090834f06be0fb404c90171586309406482b525b241b20c2c007009e0f2c02784a1094a001c00d86cf08360fcc43a8153026a12041f886b5030a0e4c22f8099202e1c7c5249793166d061602784a1000e032c0a5815300b204b435a834f072621bc28283ac826f0d3c27781848197013c00383ea80ab02640ac82a705263a52003c059009e1ae4252887502a601f413383db03ca001c914813704c5001e02c804f00aa0bc40a9826710b2109c03e8043078a230c35c84a5094221d40a58481049e063c9bf82d5000e1cdc06583590e2e07b400484d707f60324a1b8a3f05fa30dcc0c418f84620fb42a6891901325e1422988ad026503361a1833680ab054c15b804f82a6013c0218863072e4e6c133809507b61504914823b03ca052c0a9805900aa20ac00388db00f2129a027c0cd046a03340a980591186013c25181ff045e15f40c781fb03ea0f5c4ec823083f70b3458081fa859b096c01f83b683f707fc35c8355059a098c2f980e3044e03420c7c153019a013c25181ff045e01640fd8b01059a038c35a921d031d0b369148b15089908be25181ff02a6016446186b90d3600d467d823126762dacabb803f031f0c7c55184052db5013e02782d3306d013e012804f00f260d2027c18f04ba15f43ce81532fc2309403197e1049e016446186b9019a052c0a9813506aa488c47d800706b208bc17082d706721e64436804f213908be0a9822f26fe0b34b2c8aa302425b6a0c7c059031e01e4c39418f80b2054c91480e3243a1ae406681ff0afa098c0c793812ee6089c0688890831f0164c3940ab806e02aa066c0cd285a0ff470a865d031e054c76643fda85a006c0a9814b025a038c02c84a31b0a0ff40ff921d0cba07ecb5f8405865219e2096c12d282103360a9823b0036054c09a82d724520ce412e856f0199100eb6b83ff8842104a066d52b207221b2055ce13013202ac066886b230d0fd691693990f86013c95091152c8a478a055c0ab01310fc62b782d70012621c19c437b808605041fd837a87b701640a88c7886ff0dfc0314169ab7605a21dbc6b524510e7632b82130e510e46616983e870316ac851437d9e3e0e74746436789ee10621adc0c9042109fe7b6826704fd0a16a6d8c96825f0e9cb058121025e0a141e5838907160b341db844f28b10d5e21b87ca81bb037455542138cfa084a19dc0d50ee10ce6bce882320b90cce13284b084fb1e6413e4323a11245f418cc2ad01d90bfe6118329149d0ba617f9077022246aa041c07901050b4e03c8430853f082c19d405580aa08c2043c421010d09ce7ec94e12035099603c865684b3135c66d4131866a023c5a981312c4108ae979931883eb00d43bc4125852a54ac541914e819b02ac1c2906d15064602055c81d102e1f2495080ab29ee469cada907681571f7c881407980c602ac27a92db011e018ca338deb09ea4dbc06685ff0e3e4ecc31f810501da5a0c08280ed04ca124c03c40cd80c60fc403193d70ece018c05584f5011e0964048946726de577471d940b020a4f3c0ee86e504e6156c2fc871d27720a7c6c980cd05d2088c08d876103ea181444d87db100a0dac0928b8c819b0b1436095dd06ae502c3b08e3b020a0bb495e880502361f6c30280b52852461443b80cd009a00ec2c4822b0fa21f3c926881b25421efc1c294f7245a424a14fcded037909ce047891905a65cda12cca650831094e53c8a17148628242848a7083d72f640f542139f6a0ac485d417f82fe0cca0efd2ef05f61fea0e5caf1031f01440314183aea6424a0afcc172025029e02c927c811b461444d96a280fb096c020808d2f5e01f4057815f27ea527c03e8041011a029c1ff80af04a24e6c0c180ab2ee1060e006815900f6221c5188dce82bf0234020939b057a2bba053c041011a4e6c12d80a7072e08e457740a780fa023412d80af293e0c6458082512ee2060a046d49f008201f420483ff04b609441c4943f014e057c1df8af10e325cbc42a863b0e824f8c11988671f3202320afc3bf078a02ac23484a10926072c0af818f001a01ec01795b50ac61efc3e387c30f82207c3c592a124ba375c8de9543236d063ec34818f0de247fc902912d083a2cec0ef87d6831f063c1098253214626a484d4253805e56d42b187bf0f8e1f04935881f24e61e2c92e8dd723e655e4a5b915b096a115c8fb4213a0aa448c88f841d089507ce109821720a9057e0ac81f3031e057c10b8ebc83e73aec7868f052a2608cc758415f831e3c3c0af8f06831f1bc4c34415f883a2cec0c781df0fae39e475e8af715ea07cc37885c51292057c75f41df861e0ce458d41cb83be072c78c8f031d4a18641c841cb83960a7a0efd1f9240644a4a89823321cd072e12c8927089610d4b34418387fe1024a4f837d0395029e03e838904b60efc1e283ff0812029c05584a1093e060a0e5c00d02b201ec88691c30b9648f20c1c469287e09444858367136d))) (q (ReplayFast.packedGroup 6 0x6c1668aee80ff006c11c80252f0e01fc0ae80a101f2027455a8761141207dc577833506d220243f7801904e202246e281c3039e2b2c5508b79280d0286044807f2f0e08e40ae804f0289027609e83b2811308e4bc3807f0112024622c814481135e1c00c807f029209040ae96fa80ff08e4029978715de093c0ff82e916f601f411a807f0cfa022415890431ea2415c06492e71d0e37f2044cfa306022894790407f80fa047c03f82b920663cf4512904680ff41e430d91070fce3e0202ac08f0eca0d3c4c8404f8b7e08e40128b79039e11dc17d8a09086e2b3a00fc43714f5001e02a807f003e0d4400380a1009e4d2c24b8cbe809f007c03c800706fe195c073807f0a42013c031936d020a027404880888143007c03f84a105aa041202ac01f00fe0b549fa401f80fe001c00f8105035a0154576891708de4d84255830700fe007c082800700aa2bb423784ab036a4d2c0d68cd3021a013c24080f308ba02ec04c8ac3202e0324504822f14861a442eb405580aa01fc00f8105036a276c027800701e625e40ff848108420e9c209811480ab01fc00f8105000e12a42378aed009e06d402a8421149d01560ff8d08803f001c0a98055003e00fc16686b500361f3411d401f80aa018c00f8059118607fc0278007080616542ce859101420ffc1b740a1894e0ec4527405580c6007c0ff804f000e0154048c0870825015600383c3094a018c00f81e5016601fc02c88c302a604d426b804f090203cc048825b007e094416686b5065606cc25b86ff00aa06bc57184ef083608ec11180a1022e059c0ca87af0fb60b0c06282610ebe304a062cc15230a2d7a050c0cd15864c9c17e89f7199e07ac5a8401f80c601fc0a8805916522a8c4a981ff009e001c05083c30826131c280801f026e0222050c15100b22ca455188c3029607fc027800701420ee42a5845a8143054402c8b2903fe013c003976d00fe001c0508aa300b205444a988c303fe031404481b303d22af2062c1371a421402044c15100b22ca45518953018a052c0a98263064a0c9c044812d2aea153c2a2801480ff07fc0278113031a061408281510d7201fc0ff800716524df4470842115e106360c2810502a201fc0ff804f000e308c5278419081e1084594418583fe013c0e68c23009e01fc0ff81cd000e326402c807f090203cc08ac4ab01762b5c524875305f6175c08a873280ff01e4073804f00fe0274089c41900c5027603c837f0cae4fd4166407f809e01e407381cd00c5013e003807d18320efc11288630a82013c03f83510776125c082943d082a082c682891680ff013c00383bf10c6150460c822504ce010c2e7807d149e10541ef8d0507b6334c08281e12f360864763404f800e099c02185cf077e306424080f309ae1f3402782ed02a611949fa89db074613dc6e284772b062e2cbcd811305ad013e00383bf04ce1f341cb823a800f001c027810480e700dc2b78c2503f606140398d1920d901ce1d68bcb2311013e027835300fe536c11982390356061c003825d2696093c12d80730086099ca1e818d01be106c04e86810002030c072821f010a244c3e0925d0f7e207c13f97c717b655cc7ac40e5a072032c13f8f4d1e72547c7a140cb81920cb46a040c387ba300c626855d17be1864056c83b1d25027611988e9034637b2039c007009e0d4c03f94db046608e41a6818704ba4d2c127825b090203cc03988c528220c1ca2794f080e700dc03983dd189a26bc8b08eab1d36513474940738ade0bb404e80cb207202b41c28ddf10da20743cb80731e6e16b47a6407383fa2754a8280c300e6414c81880e50aa502b6825908f212602b47a040cbaa56021415190f317da3d9204ec56f013a54ac06591ec813b410c84a90bb0c2e42f203fc04f069a06840d58353000e0974079807f020618fc00d865719f655dc4d689db0d021a6c0fa823080ff013c1a98187000e4d2c12d8335090203cc03f804304ce05041c794ef031a07b4004841b0192282404e87910d7e20e46a0843b087a012c96b920106ea2fc2042c21f245901fe027834d030e001c12e934b049e096c079856f006e01fc612808504e255d430f83ad03f606140c791891ee6191c0e841fba1fe54ac823418f830a23948c44185813200dca959077018e3cf2042c009067254ac4ea8075208d01fe003845d0d6a041c06f807f182227b2027c085009e48a413380e3000e061407381fb046a063c05882510d6a117415b42d788ee3714ac187ab0bae1d5c66842b7813208d42b78c25202e2b0c15a80c906f241b2058c263016211044ab41fb810a013c914823b044e099c071800701ce15f40fd8a952d56005413141fb810a013c914826701ce15f411d822701c61c8413186b5002b004c00a80d10461013e042800701e618fc00d810513b653bc0cc865719f6039c340869b020608c40fd8b6b04ce117402741fb81e607d6b43845d0086013e04c81f9009e41bc9ed906c810b001c119818f03ea536c1ec86ad0106021447441f5831e08cc00381f500f2023c1b8988b061907d6095818f0326098c00381f50086099c0a0943d13b653bc06f81fb246a60047638f35041618946d28415071217741f483f883f7001ca1e80e104ce010c0d6919104961b7c5d1842683eb063c0c9823903f607d401282b7068a0f2c62142b785aa) (q (ReplayFast.packedGroup 6 0x3ac3a78605011a160c3ee87db0fc61fa440282bf06d60d2c3748f7f2c2e462201ec48100a6024201cc0390026012491f803d0072012491f80e304765324003828d0d760f344618d2c809300e40098049003600f611a8073007a001c02e856f012248b43e3804b054e0ad4612404b90361e2c0ac961321b236fc8bf4049807202a4003823b0092283408240498072088c16280e30236041490e8135035e001c02e8e132aee0c3c31f80f306ba004c138947504c648b411e87c50f82200492e80db054e02640fc9399114e012402582690fc21f6c398880501f6195c5e386e50696062480b40fb8d0204c421b852e81b7384ca3a922d0f8249743e287f302b201ec9cc91ad009209a43ee87db0fd2201415f868d2ffa4d5418140a9802654ac039d26f246246d201cc013003b03ec08f82b312dd005630c81788027007400a9411247e001c009823905da03cc19a8271069a0d3c0828fc907a25f8415f87e9101202a45f24015803a001c00984cb00260c1c182823305da0074003810506a60d3417296fb09f1004e00e824f0026001c01c9411061e017400a40398026007435a803901c608d4b33800700ba01cc051830f002901ce003810508ba0884027d7a100c5005600d952b04b60052009c01d000e0f44009401581ae0abc8f78f9317c6446a009c039051e007435a80130476089c118823b003a001c02e8e1304b651d491687bf24d61ad400980250afa089c01c80e305c20054027830f04360d3c1a697e1020a309409a8a0d18a61dac21b85d52a56229c3ea404f803a08ec11380e30d6a001c02e857d002a51d47098271118a5b8c039952b009d01ce07981b708ba01ca027c0071bca01740828355026a2834372978b07ea3bea01cc01d000e00e40279411061e0c74a95825b0b7e001c02e82350732035e87f918917c63dca027c5bf046a599c0e78d85009e036a01cc01d000e1aecabb923f039e096c1a683d1000e075c0828c2306520e7a00ec1110252195c09682330222093c11c81270c62563c34083070d4e5c146c988912bd2508c00e830f07a22674a95825b0076384c91687bf24d604dc06b80391a2e445488b8eb90e5a4462096c25b0222049c00d83d10222563c12781270252195c01d801b1c2648b43df926b02ba04b46768d9316f20c3ca9590ff2312345c7b9412d82ba3714a95812c824f044409494db024d04de7c88e63119e3d5a093d52b0222563c0298025024e23440fc412d825a026477d813b1d010446a958111026e08e40af88cf0466437c15c8fc2826f3a0415c8f00822354ac33e81111c9104b696f9010824f18648c482ad2029045e33d80351ae1045635b868722a500e680a91eb21ba00e44e1410faaee24f491f410da2a63d9476890c481fb3cbc8138be31fa903ee153831881f32374b8340cd81da0a8486140a986c63a0c0b540a7986e305204ec3cf2eae0e9c578406f823618141ae817d00b208242e68c6500de50cc5218761013a2a1453f8a2d252219ac40488050fde21dcb6a94070d82093451c409d841201646328a290412016463294330b9a05f453a80592522202445580a7013a530c54089f101f612041438a34813b0d4c05484810139029e94888090fde1dec95c940701fa0d4c53d406f80de10dc0d4406f80b201bc14b806280df046c06682ed285208f4104805902fa01bc0bb834d1c8206fc41a891a80df046c3028761019a0bb446a88050fb6226c4068873285208f4101820900b231940be806f15ce02bc1ab406f819a195c0be876b04720bb4104805918ca17340c3887504b603e414589912db2312449f82890846029c9bc806f09ae120428f983081f3486c7af8243080e0134ad7806b11ce1e1c03a956e819b082402c8c65001e0d2456f8657080224fc00c40bb8ce60c1ca97874307dd02860ed964a813b081c0ff866505ee4e2412c958280070e9c1e3812100060e2c09340919c66001c577408980a20c240289791073e106c611805d0fb2097c09a807f0036096ca468413085a2b041e983e10b2216ec1908025027e05b421b809080a3014400d8e1500ba04d403f825b07e2097c0ae95750cba0d3c50682fe80a316f403f83c90b221f640ae8135011214649a297ef1be62834aa38739083610ac4f480511ec6024604c8b37202d022612d809d00fe0f2404883a7011208d41af83ed028a026480b80c90c05027603f83c9012202241f3805d04be04d496d92f104b6104c194841f0e1e25441f8409180fe0574079825f066a04d4048408980fe057407987d904be0cd409a8089012311ac3fd8a6f0d9e571c0c580992e1e20343da809109ae4b6a048c19703360594064802b13c102260b783e100c501fe2ba807f07820f1411c85bf046a02243ec815d0142027423583ed068e15441af408980fe16fc11a808904b6006c11c83c5078202449a5809d091e2a7cb248437021e2be204ec01b00fe022411c8235049e21d41e08099013a02ec82380c5a072260a05dc0c9115a4414bb491aa813b010c044825b003608e435a800881232dec048809d1412032405982c7023d02ce2478a9f0cfa10d41628f37104e3d0a050c25f0d720e82044c23900fe0f1400d8aef2452038c04487d92879022600d823924522bbc03f88750112098c11a83c10142091c36f81cb13b62bba050c0e3008610bc08340898472) (ReplayFast.packedGroup 6 0x3da487b93012421005e11c82330026053c0038527002d015e0098059029e0c2c09a8141000e010c1aa86e500f2015c3828c791786106c032825709fe1bbc1e740658256087c00583fb00ca300c01780850f7e49cc90382a31ed645ac4cf90f880cb04ac0058065189a2f7c1ee4065825656d446788a701920a747ad4057802601641aa8079029e0504003812b00164cb497d8c7903ca237c00b956d2c6a2f5a00bc013029e016463c80070256105404383cf306d004e005874b0486417c0c882a3119e3ef2005c0650026015c009800b0082019400b86b515dd005e03280130016010403f82330d6a005a032c25b0017002c31880530025015e2bd801c80a736bc01a93ba8017002c009807f00e608cc1338016808f04ac7ca80532419005e61680ed02b201ec15c88cf21b1002e0098267002e093c0398233002601fc095921b010a1efc3e3924d0f16002c16280470172015a023c0470025014e87288651e2d011e095807f2436021415c87c70f2a01fc0238bad1e624b9c7eb404785721f0492e87c3254204ac029892d0119002e039812b002601fc90d80850f8249743e3878b0016005c119830d0d02011c02b89c30a5e186487640578322482c5d6883321d5011e03f921b010a1f0492e82b901b65f1c046400b8026042c0398305026a005c12782330256004c03f921b26f202143df87c724d61e2c02b8079008e0c3c04f819100ca02a45f18245314a3e5400589a2815323ac5ef912e813f04ac90d80850f82497415c80db00a602345f18f23047e3cb2046c2b91f8e08fc810405780e604ac009807f243602143e192a10f8e1e2c00b9379060a04d41278233011a0a2c023861f0dca015c054806480af486c04287c510fa0ae402b8bb901b50236009830f069e0d340ea831710ce03f415c912b24222f8c7cd406586fa243487640539f76233c029404786aa082449f401780e60bb40098181002e0c2c02384a1089201e424084f8808f01cc00b814d060a5b640aa81f111220c2c09a812b002601fc0c0921b010a1f0c95087c70f16093c119821f008e0194046809f015203a4077834d03aa039c06c40ef826a0d54624899100de108c4d292ab224902a6009807f0dca59142f68619225d027e0098891030204ac03f82b9013e02a41a681d501ce0812054c13506aa01bc012409f802601fc3729645235e17b2046c59906f901960098073008e0534b6c815503e2224409a8181049e04ac03f97730e6e1d1416f89912d120c3c1a7834d03aa348443380d9057203f2023c14d2db205540f895e902560efc60c87810a22021c02391090829011e53984250e99005e039812b002601fc0c0921b010a1efc9268481049e08cc19a801700f2019418682db05b2023404f8493008e0ae405480db975a02f679888ad205502a615c810f28961a143238ca90f7a303a023c013058a01e403f921b010a1f1c3ca87bf24e6493410f819101520d5402380b91f3e02f45d6920f126244ba05ec20b153a061c009807f0a42069c45980bd08362c3c08140b981b62f7c07d4047830e01fc1c584f70172011c14f40a9858a004c03f830f05020a0c054409f858a01e40098181025601fc256944f2d5e03bc462830f2fc202a2046c2c500f204ac0098181077e5f8400983bf00fe486c04287c70f2a1efc92681912b7a061c05c800b013e03ec7cf40658256004c03f81810d02019418386b1126e127cb6c812d011a0ae41c6868100f2486c095936d06aa0c3c0878126811b486c04287c70f2a0644ade8187011904b63a08c1924122bcc9648414824f3cc47eb8be3205502e690d80850f8e1e543df924d01722eb4aaa8f9e8173486c07d91a11a8a4302054c0a91f3e484c5f1912e8153064406d80fb17c61554a9c90c0802f01cc009824f046602a400b830d096212ac16c83bf289e5abc46297972cd60d3c1a6876b041e0bd40f8842315e1005e095801300fe060490d80850f8e1e543408065060e573c18b80b9030e0d34144828b002e15143f283bf011a0ae40878f311a8a3f5a087c9c3275216147e2408d811a3e7c6a2912e817304ac1aa8867061e0ddc07e82b92422483c05c8f9a8207486c90380fb123a351489240fbb14a54e47ae40e786aa51ac43340db86fa54e487640b990ca43a2054c073002601fc1278233259202a418684b109560b6c16c83bf08fe23141a7834d00961412054c013025601fc0c0921b010a1f1c3ca87bf24e61a0403283070d6202e40ea81871c8222cc49f841b0846109405482b902e662947958f308173004c03f80850f864a843df92730dca0d3c459893f0836108c21280a9057202e413940a9a40e023623c93a880e7004c039826715dd01ce009825d04ce01fc5bd82e90cfa047c15c8f8122be46a2029cebf057239e2025c4ab025e2bc201cc43714790076a17808f2529004e00e8239046600e400982b5009648fca9580488097004c15a801d007208e411983072a5601240d28305020901268f68f01119e437a009c01d047208cc009952b02e900e600e82390466004ca95817505663f0c80988cf1d01007601c811b00260074054923f002608740cc80e70036384c00e80e302061c84a3a922d0f8249743e288010f8e206c3c58263047a55dc18782230c7e001c079818704e208b4170810f08ba069404c81f90d02073c35e852f2752)))) (q (q (ReplayFast.packedGroup 6 0x409a889101b6486c28c8065016e01b4248837d1d563a447498ea102e2214a032c00100ca3d22036c00101ee02dc06484910f1201b206dc00124363a9c7da903f20a63d348538215009a01d41b9833a808f00044da921f0466011c006871f1215011e000825b049e011c03c932d019a224497d802501b601248ac4077a15e40ec7518f4900ee427a06dc001215a358c3ff40cd8002325c82f8f5f0486239c7e586190491012605b850a808f0004023889100925fbc0738ea5207a42ac7d9927b216d012600090b91ac603345a5404780020d5497b80470dc2219c024906281b3045c32b807912e50106000804103720032060ce130181032e000804d00fa032c7a740d78c3201ea069c0011e9a3a9c81f8a2520a50336000974a8063186401840c1818203340008f4d1d4e55f481f40c38002030a066c61904ed030e7a78ea9208255f484940c180023a6c81b909110ca3d0205cc00124360efc10880bd1e9e3edc0f9905502c2426c04f80b8817b000430c8f4d00023a9c06290528173034c6e140b780022c2c3438eab2086219485e40a9800242e41d490ba813f00041ad409781920172042c00101090236000807302723c82042c09d207642b48578ea310ca3d22040c00100e640ec8568865215d01ce0009239027201cc7db405d80020172039c8651f4501c60008a0906b62bf2032c00122b20b3a02ecea71d461a1c7554049800242dc1528fb2805f03245044015841a1e8c296400b8a0601e427f400986c20f8c25f400180020054004800b00ca006c0fc829500e500560048001001600540de800700ba00bc0ac82a7013100be017829b052a2b0a017c02f2b6a1f1c40d800b00920a9c89f92e922950126005952b2265005600085630012002c12d94752ace1f1c40d801501320a541c28ec4802b00040048049000e017412d94752ace1f0c95087c710361e541278563002a0a54a3a886b202e43fc06b82752311005600080090b4208ec0248007002a1a040e38b4f00161f34a95914e802b000400485a104760124003825b28ea559c3e3881b0ac6002c00a83d100162b4c3e6813502490196005952b06710126000804900120192024c049001602641568e7a80cb00ecab387c71036012401d85630016005415696151fc100561c2913280130004005807f0012005403d82a7053644e200ac00b00fe000400480f9002a15ec0218007000201fc032823a802b002c3cc97168013000403f823b0012002c914857b037a010c003807f002a023c0384015801648a42bd81bd0cae24649ea800f020a230c19f8230801301fc000800b00120264bed8295055a15ec73d800700863b2418893d5038a170a004c0150086001c000807f0476096c004857b00cb01940eb8071812a288c6aa94ef13b607145b5823080cb002c32b93bb0e16003c42c89608013002c038800922be09f2024c2950542047a00ac00b00e2000404095b50f82497400a86812f8d0056005801900e20204ada87c124ba00bc32b86e500290006119823900160004032825b009101960328159053654ac76240658016019403d829b00e754ac8a94065919e54ac005817505364312024c001046608e4024952b1dfa04aca95813717be3bfa024c23904660004024812b2a5604dc45691ea809308e4000812b28ea384c91687c71036585411c812b000208cc4678137115a437200bc1b70e2a0fda000c001046608e4005804900fa019400b819304a202dc1fb93330585019612d8049800208e41198049002e15ec095800b00ca041441b89db1a5e4ed2032c12b00160c2c0a7805927764f5463c86b90c5a079455c40178016452400b88cf00160194159811880cb002c0664049800215ec095800b00924d3c021846300ca4d2ca1e8105106e037c0d58943038a01cc5268dec80e74a8c12540658092010c000934f02560c2c0a78059033e195c4a988c30d721c2c06092a316d1012611982390256002c032804900e6021404697951cb20a8472e408d8ac6337a042c00b2ca101ce0058ead1ced019611982390256019400580bd05423dac456916a80cb04ac00588cf04de457c7d0405780f2015cb258abf03b636bc97c835480af01e42bd92f119ea0c4a024c00b028d011e03c8be12709005e005815905660a6c73d4013a4121052000c013046608e40058017025608e40008111000e51d411980850f8e206c023952b0016012415181150219011e095821f0016263c43591508003004c11982390016000400bc25b05d6005c03d4001802604ac11c82330016000414c82eb002f233c25c401380160ad419e4001847208cc00980430016093c00b934b00ae0194039818700264d2c0218b030282001c095800b2c021b3c61182ab19360f3c1d580472dda0c1c00084d1088a021406180870f8e18943ca8f690192135404b4047802605040039437011a191c023920a80e7004c0d581872696010c0a080070256087c20a97a100e602340838cd31c3e021c1e78c60811b027482740738016263c489894480cb2c0c00382390202236c06f873f2dda37b202bc00702560d4c177932d0bd20e8c1864017849e08e41198013000e010c005814f00b2015cbbc834f002e14041a8817f0e6a14b200bc2390466093c02b834f00165de4187801300b2053c18580070256005c0058527286e0aac16e8647135e) (q (ReplayFast.packedGroup 6 0x168c1a6800d01520d1400b80a6803b004c18682c5000a08cc1df8003030e5d3c20d803f004a005e00086190422032c8204015800e22a4127801480270014003921b0006018c14b94db002600040028007243604d41df82332576018c25280030412061c0e5812103760394037837d015a6292009c233002d00160018005015e000c002819307a2000412d95c500660032002c3d10006018cbd0838b071200141198085046e0f3c009814115ea53bc08380df1c3e007467d86a70d3a196c1de8961083e111c5768414803b00040a0838b020e387ca77831513b608dc1c496ed0c7a00ac9a5801c80571054b0183611c09004e1e7806300065e840028233010a08dc1c4802b0c7e33ec6aa81170d4e4a5432d861f0c5a258400984f107f600bc18d802c805f000494a800d1a5e2882016c00109ae0bb419a81b1087e069c0dd83072e56034c02d80cf00ee03acb3a92fd25a623bc0ad82f3086e28da015c08d004a000404f82110102282200ec00d065e2882002c1c9038217bc97880fe800700140018233005e096c000800700fa00ec709802b003a3e8c7db8fb5005a3eb2015c007007601e4485802a805f0014001807d000e08cc09a84a104b600bca6d8305000200ec7098251081a09546f3969700822ed4b70843725b20842020c001211200b481a402f8006001412d800700fa00ec7098233004a00ac1c88619005d00fe000903f104e4262015c00100f6015c23340058466000c00380052436005e7098016800b00040018007000a003401585f500670e440a1802f800230cc85e402b8002000c0038005001a0efc11988a91bce1ab42bd94db0106014c4ee806311d218b41c5814d02aa102c4dc802b0c323cca015d6e11f320f9498c4005800a384c0018007243608cc00bc0c101850016000824f0006001c11983bf000a005c00e8e751e4203147d2401d890a2e2200bc0010466093c00180d3000a127c249802504a6186404f8f4e800b000400180050bea4aec1df824f046604d42508433060a034cb6c8975002e0004372800724360d3c14582890b46187c0679689083600741fd802b1d5241041c090548057000493680651b2e3d0a00ec001243600cc4c087fc802f07540244005800608cc0028017049e001c90d801d0d5a00ac03c88e88057001c90d94db003b00044738c8b1ebe3f2c02383830dca204c1aa926b0451005e0018005000e486c12780170dca011ca8d8112802f000400384b706aa239c187802e800b000400180070466001400b88e720be3d7c1218865019238ec7d140178d5a52ac04193d2800b000400184a5026a0efc003921b0466093c0698005002a546c2bd870b1906106c0198ea91d223a4c2c380bd0b2d005600080072576239c7af82431f9602e412440058002001c25b835511ce3d7c1218fcb061e4c02001c01d000600fc35a800304a2096c00293330996002e00082c30019001600e800304a2096c26588c30081000e265800100060074021800d000a1ad408480e100d6010c35a8105160e058c68a873525a21402002c01d00861ad4001801d020a053c04a80050e3e1ae463c93d503ca0672002c001001a5c7c7f2865716160324727400389960074082801d0086005403c860b026a025401580170e0a230c4a988bd00ba002c1fd824f0002325c00e86b9002a08cc002841b0006034c13c800100f21b940328ea9215e0324920406580021864a9880671d3d01760a0837b0dde1b3a015c01d0086005403c860b117a00ac08e808712a500ae00e88bd012a0504021801500f2182c084895301c2237c0008c97010e1054a1b956d00ba2c2c85990b5214200ac9124015803a041400e801504ce0f4200ac4cb06aa093c370801d028200542808048802b010c00a401d803a132a02bc15911ae40d2023cc8b1ebe5c547e5402f99163d7c1c38fca803b011c017801d04a2096c02b8079006a50c404e962a80af0004006857b160e4bd432d401d8002015c006802f0af6011c1198065003a58ac034803501b20c32034c57b003a2c1c32b8cfb1aaa1b6cbbc832f01420d02032c06900f20192034c001001a045c2bd971f160e51ac0348b5310ce5d9c0648ea480d3149c68d81dd0625015e017857b008e08cc127805700d21c5494a8b1480d3045c0248065806a0212024c00106aa039c1878ea5216a3d2c9809050805f0004024800d00d21e7c023802f04a20194204897700f2023c04e406580021e7c38f971f160e01945a9874902725eb2032c52710f21492017c00100920034034879f008e08cc0468073005d0126023823304b6093c90d8071011a0124042806514124bbc4dd87b3013e59d2046c00101ee3d22038c0012436325c03c806501ee0124504806d013e0324c30868115fe244448a8bad06fa3aac74885c70c8a35e2024c00124360194046804906fa3a44108827b1d2501b6504809700e1012600092392159011e00080470af64bdc4da8049001a05a4a17806ba6320b0a024c0470af64bdc4da825b049e4bc402487010e1622f49ea81c50e9a482420a80628067000481c806b0f061e1c40f87932a76425c7d7904d00663d0a024d6cd06a9011e97b89b5243e08cc023806d1152012412884091a965f5c1444049800200341c889b52436012403c890a80db04d412d824f2436033444880db00da0126024806480db) (ReplayFast.packedGroup 6 0x8d408d8013153e48a407185bd0b6e098c4ed80d0802748a4138856f013200fc0208049006a00cc00997f12c761bb4b0980b52c4e22d440988190c0a14dc29e85c7249a21f4136864d284a0b2c3ee40178012006c006800b15dd0046005800d001200f49798011026a01fc43a801b0ade48a407185bd046a004c00b80a327ba0d7a00bc0090b7e607a009c09900924ec401a4011817e2bba006c009003600340798009001601fc43a824f04b608d40098011001216fc0068007005e0414bd08682802300dc2b78099007e012401980450076074c01a836d042e0e1c0638075103a0134008401380120034003800b0b7e0142006c0090036002400585bf00fe21d42b78b7b049e096c11a800d08e6004cb24801707860324059401780aa600a009c13502ba21b41e1804a801b026401f8049007636b4022400b8472002600588750012023c001800d0476004c00386bb13b633eca7782310ce62dac02183d0802721d4001823b001600240478aef037a18c400f849900a6355467d84571c264f141168013030e22dc007801704c602ec5104017802e06f2007c04102b203b4007839b0055004e004849f0902023c009401f90ea00240018aef037a18c411d800b011e003417c80550046007c5578c9d1b5e0f349a088b7127a5322011c15900f6003c0188322803f5bcc1a283431535004e00f802500c210dcb8f400d8c26002e43a800b13da21d4001800b001a0664004801310ea000c005800d028a013c04e40138902195c048400d90ea002c004800300ca123c0118a9f0d060034240809104ca00ba006c3d1002600341c5834325c62a5408b928080cb01741da40018002060a02fc00104210036000800c80bb000433b405b800207ba02bc0011edd015600089a68097000481c4049800241b2023c00120e501160008f3c80830004835403f800241da01dc001208d00d600090328067000483c402b80024202010c001058100560009082801f0004233400b8002000c004800b043a1284240800f026a08ec003801501222b7c99081bd1c2600ec25b93d5123218c437293c5045a0084128930d00560aa45da96e11cea3eb421b92d88057000419184672e2a4122010c007037a2b9c5298017875e24f4148400b87a20024001825f02ba010c15e86570d6a08ac005400f8012003c0108003002d00860018015800e120404894310379003e1e8800325e61f640ae8009043a04d4000814100060264004906b04760f3c33b83952dc2106c007825105a25744198400f8002019c79e4009802a000c0048007001e03c46fb80350e8a19cc02a8018801f000c00a825b049e00240168079005e001c56f802d001e008438a8112804311cc5bd82e90062084a007c00700f20efc23583ed085a1d149bf94310055002600a8003049e096c03c81d70066000c00a800f049e096c1e88001047605740eb80790086050401081ef079e15c41ca943707121ad40048428804304a4385885916d10056001825b049e00540108007094a127c24c803f008a08ec4e883cb156e28ec11680630652106404d8413062a4b242108cbc807f001c24f84a500060efc01681df0056080402984612c1612fc06e402b80560ba2010c3d10006005435d8e17022e08ec1e78571072a19cc2bd929500425a1c1c582e6802b093c12d8015000e000c32b82e9005a00ae0a18212802b0f4400a824f04b6000c0158033805a00be24784432c9100b6000809920ea41dc8238f3d1ede1574124402b802a093c12d800302ba097c0a0804902162c5200ac24f000600ac00384a10cae0e7400a89ed002d005600382e9077e005430c848e80570f4412d80030ae22834016802b2696010c35a808a805b50c4978808a805700044d381ef05d22bf40368fea803f01843fe8025297a4c9c26f801e804f000472d8f4d1e9e00c47a0401d8002269c4d88a08802f000404c907520ee00c48364015800204ca009c00122b10016003906100c5000e0018025306a001400982d50591004e00080790026001400186572fc2422c00a84f71181005603c8c430a320d145df82930326024a009c003004a60d400a8007000a004c001849504b60d3454e80f505da1be200ac005157e004e0098233061a00140018015069a12c4000802505ca4c0c8ac40158002000c0128013061a0b14119800505da01e4621825b049e005c08d8481000e0a141ae860524362a7458e97e10c225c9400a90bb1d56410c85e8f5120ae42a40f385e300ea0dcc06a83a51851005e0008079002608cc186800500060d3417286572fc25bec8584013800600140be9836800b001408280010006009400295bd0025005632b8364800b000c0028015004e005c1a18476802f000401280d72111005603c830b00025dc432b97e12115001600a8005000601e412d824f061600041aa830f0cae5f8485e909520ae0e1c7a84005800a0056001983680273edc30c8fb4800b0004001802500f2083405286572fc242ec30c90bc8007001400180af00c5001600280070902000c1768013002a018c1b38297083213c400e806306ce5c24578401580260014003848100060bb41df8233002a0a5c1c4838b002e012c57883d5003b009403094bd086e4b5cac1401789ee57ec6a6805f053d0056002800302f6536c0008003000a05ec1198187003a127c1558307002a))) (q (ReplayFast.packedGroup 4 0x6f431880531c26004403c800b0386115c94a8455000a003c963823a801f061c00480bb177e003a000c007001207fc0088079004a002c001800100fe005432b8ad300ae0ba200ac00100fe093c12d800903fe004403c800b000600b45bc802900c615ec6aa959508c64a54a7181e311b5000612d8011001207fc012800b000600040ff80791886308c5648be505f60aec00640018036384c013800100be032436240138082011c378803e8023002c001800900222b4c262400b8006076400580118012120a005c00303b2002c0048235003638540018013000e00442738e332cce5e2a008c0130012002c00380030111002e0098007001207fc0018011141a002a008c009004a046c30280030476088c009800725e60164079801700225dc444e88250b364c34138805b047a18fc13587dd0fd2005401040178026002400380030822016c77c824f04b608ec0ff81350cae1b9409487cd015600560128c53002a10dc52d40138012004cc1b4015804a314c17e80388027000c0ae8adf00120b4c10698150032055caa881231a59004603d8041002a1a34208400d807e00cc375804680170094911805c800704ac11c800280130044006800b001221d400d8017245208d4071801304a202c4b5540138022002400585bf10ea01fc006801b002e) (q (ReplayFast.packedGroup 2 0xfc2f285e30002096c127804500760014024807f001a3be400e400d83fe01e4621805b001a0aec615400f800200240ff801100f2310c0058003039e2de400a80078082004c15d88c0800b01d41c189d51026061c935856b06a90006004800b000612040008091066600240ff8003000200f42408091000e) (ReplayFast.packedGroup 1 0x2c0018009002201e462181ff001e2b4c0038009004a004403c8c43000607fc005800f15a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39469 : (runProg 6 (evenMask 217) (s39469,get4 s39469 0) p39469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h42 h68 h82 h84 h86 h88 h90 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,Z7118,(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R Z4738 u72 72),Z7795,(R u15 Z765 15)⟩,⟨Z1958,(R Z5730 u96 96),Z1958,Z1958⟩,⟨(R Z2800 u120 120),Z6539,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R Z7242 u82 82),(R u65 Z226 65)⟩,⟨Z1273,(R Z4893 u72 72),Z1273,Z1273⟩,⟨Z2242,(R (R Z5811 u38 38) u120 120),Z2242,Z2242⟩,⟨Z3071,(R Z6738 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z506 u90 90),Z4070,Z7429,(R Z506 u90 90)⟩,⟨Z1413,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1413,Z1413⟩,⟨(R Z2397 u106 106),(R Z6015 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3210,(R Z6847 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R Z4546 u96 96),Z7643,(R u79 Z659 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5604 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2595 49),(R Z6215 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z7165,(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z4803 u36 36) u72 72) u87 87),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2016,(R (R Z5753 u36 36) u38 38),Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6598,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3842,(R Z7268 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1296 26),(R Z4981 u36 36),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2286,(R (R Z5838 u42 42) u106 106),Z2286,Z2286⟩,⟨Z3107,(R (R Z6758 u68 68) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z539 79),(R Z4150 u36 36),Z7464,(R u79 Z539 79)⟩,⟨Z1480,(R (R Z5145 u96 96) u120 120),Z1480,Z1480⟩,⟨Z2492,Z6059,Z2492,Z2492⟩,⟨Z3229,(R Z6884 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z703,(R Z4608 u38 38),Z7681,Z703⟩,⟨(R Z1787 u36 36),(R (R Z5637 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6282,Z2647,Z2647⟩,⟨Z3418,Z7036,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R Z7186 u82 82),(R u65 Z68 65)⟩,⟨Z1038,(R (R Z4851 u72 72) u96 96),Z1038,Z1038⟩,⟨(R Z2104 u42 42),(R (R (R Z5772 u36 36) u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,Z6683,Z2966,Z2966⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3880,Z7306,(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1312 26),(R Z5010 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2326,(R Z5854 u120 120),Z2326,Z2326⟩,⟨Z3124,(R Z6806 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z588,(R Z4430 u36 36),Z7579,Z588⟩,⟨Z1510,(R (R Z5172 u42 42) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6099,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z6907 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z721,(R (R Z4659 u42 42) u106 106),Z7707,Z721⟩,⟨Z1847,(R (R (R Z5673 u38 38) u42 42) u106 106),Z1847,Z1847⟩,⟨(R Z2694 u120 120),Z6346,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3489,Z7057,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z146,Z3741,(R Z7222 u82 82),Z146⟩,⟨(R u86 Z1122 86),(R (R (R (R Z4869 u38 38) u42 42) u72 72) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2211,(R (R Z5793 u38 38) u120 120),Z2211,Z2211⟩,⟨(R u63 Z3019 63),(R Z6720 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3979 u72 72),Z7368,(R u65 Z437 65)⟩,⟨Z1382,(R (R Z5029 u42 42) u106 106),Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5970 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6826 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z4488 u42 42) u106 106),Z7623,(R Z617 u68 68)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5466 u36 36) u42 42) u87 87) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6167,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z6959,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4690,Z7736,(R u79 Z745 79)⟩,⟨Z1900,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1900,Z1900⟩,⟨Z2753,Z6487,Z2753,Z2753⟩,⟨Z3542,Z7097,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7124,(R u1 Z7 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4744 u42 42) u72 72) u106 106),Z7845,(R u79 Z785 79)⟩,⟨Z1968,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1968,Z1968⟩,⟨(R u63 Z2824 63),Z6558,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R Z7246 u82 82),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R (R Z4901 u72 72) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2261,(R (R Z5815 u38 38) u120 120),Z2261,Z2261⟩,⟨Z3086,(R Z6744 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4094 u42 42) u106 106),Z7436,(R (R Z510 u90 90) u106 106)⟩,⟨Z1430,(R Z5128 u36 36),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6023 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R Z6855 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z679,(R (R (R Z4564 u36 36) u42 42) u106 106),Z7650,Z679⟩,⟨Z1750,(R Z5611 u36 36),Z1750,Z1750⟩,⟨(R u49 Z2609 49),(R Z6223 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3355,Z6989,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7169,Z35⟩,⟨Z936,(R (R (R Z4831 u42 42) u72 72) u106 106),Z936,Z936⟩,⟨(R Z2025 u104 104),(R (R (R Z5758 u36 36) u38 38) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z6611,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3858,(R Z7282 u82 82),(R u86 Z290 86)⟩,⟨(R u26 Z1300 26),Z4987,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2290 u106 106),(R (R Z5842 u42 42) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3111,(R (R Z6762 u68 68) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4164 u42 42) u106 106),Z7483,(R u79 Z550 79)⟩,⟨Z1492,(R Z5152 u36 36),Z1492,Z1492⟩,⟨Z2503,Z6067,Z2503,Z2503⟩,⟨(R u63 Z3237 63),Z6890,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R Z4616 u38 38),Z7686,Z708⟩,⟨Z1797,(R Z5650 u120 120),Z1797,Z1797⟩,⟨(R Z2669 u20 20),Z6291,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3434,(R Z7041 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R Z7191 u82 82),(R u1 Z89 1)⟩,⟨(R u86 Z1058 86),(R (R Z4857 u72 72) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2109,(R Z5777 u36 36),Z2109,Z2109⟩,⟨(R u26 Z2980 26),Z6691,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u40 Z366 40),Z3886,Z7331,(R u40 Z366 40)⟩,⟨Z1349,(R (R (R Z5014 u36 36) u42 42) u106 106),Z1349,Z1349⟩,⟨Z2331,(R Z5863 u120 120),Z2331,Z2331⟩,⟨(R u63 Z3128 63),(R Z6813 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z594,(R (R Z4444 u42 42) u106 106),Z7585,Z594⟩,⟨(R u26 Z1519 26),(R (R Z5176 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2529 113),Z6126,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z6912 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4663 u42 42) u106 106) u120 120),Z7711,(R u15 Z727 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5680 u42 42) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2718 49),Z6414,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3496,Z7067,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3749,(R Z7226 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R (R Z4874 u38 38) u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2218,(R (R (R Z5797 u38 38) u42 42) u106 106),Z2218,Z2218⟩,⟨(R u63 Z3031 63),(R Z6725 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4010 u36 36) u72 72),Z7394,(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5038 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2376,(R Z5987 u68 68),Z2376,Z2376⟩,⟨Z3186,(R Z6830 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z622 15),(R Z4502 u120 120),Z7629,(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R (R Z5477 u38 38) u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2548 49),(R Z6186 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z6967,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4704,Z7762,(R u79 Z750 79)⟩,⟨Z1907,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1907,Z1907⟩,⟨(R Z2775 u22 22),Z6499,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,Z7105,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7132,(R u1 Z18 1)⟩,⟨Z811,(R Z4756 u72 72),Z7851,Z811⟩,⟨(R Z1972 u104 104),(R Z5743 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6566,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z247,Z3813,(R Z7254 u82 82),Z247⟩,⟨Z1287,(R (R Z4914 u42 42) u106 106),Z1287,Z1287⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R (R Z5820 u42 42) u106 106) u120 120),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3094,(R (R Z6748 u68 68) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z517 15),(R Z4109 u120 120),Z7442,(R u15 Z517 15)⟩,⟨Z1452,(R Z5135 u120 120),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6031,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,(R Z6862 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z691,(R Z4582 u36 36),Z7657,Z691⟩,⟨(R Z1759 u106 106),(R Z5619 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2623 113),(R Z6231 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3373,Z6998,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R Z7173 u82 82),(R u1 Z39 1)⟩,⟨(R Z969 u87 87),(R (R Z4839 u36 36) u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z2038 40),(R Z5763 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2947 113),Z6622,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3864,(R Z7286 u82 82),(R Z295 u72 72)⟩,⟨(R u26 Z1304 26),(R (R Z4995 u42 42) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2294 u106 106),(R (R Z5846 u42 42) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3116,(R Z6776 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z557 79),(R Z4178 u120 120),Z7567,(R u79 Z557 79)⟩,⟨Z1497,(R Z5156 u36 36),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6082,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z6898,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z713,Z4634,Z7694,Z713⟩,⟨Z1808,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1808,Z1808⟩,⟨(R (R Z2673 u20 20) u36 36),Z6311,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3452,(R Z7048 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R Z7198 u82 82),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2128,(R (R Z5783 u36 36) u120 120),Z2128,Z2128⟩,⟨Z3002,Z6706,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z408 1),Z3923,Z7343,(R u1 Z408 1)⟩,⟨Z1363,(R (R Z5018 u36 36) u120 120),Z1363,Z1363⟩,⟨Z2344,(R Z5870 u120 120),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6817 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z604,(R Z4458 u120 120),Z7592,Z604⟩,⟨Z1536,Z5188,Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6139,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z6916 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4668 u42 42) u106 106),Z7725,(R u15 Z732 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R (R Z5690 u42 42) u106 106) u120 120),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2732 113),Z6434,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,Z7074,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3760,(R Z7233 u82 82),Z194⟩,⟨Z1235,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1235,Z1235⟩,⟨Z2229,(R (R (R Z5801 u38 38) u42 42) u106 106),Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R Z6729 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R (R (R Z4024 u42 42) u72 72) u106 106),Z7412,Z455⟩,⟨(R u26 Z1397 26),(R Z5044 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2383,(R Z5995 u68 68),Z2383,Z2383⟩,⟨Z3197,(R Z6835 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z643,(R (R Z4518 u38 38) u96 96),Z7633,Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6195 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),Z4716,Z7772,(R u79 Z757 79)⟩,⟨Z1918,(R (R (R (R Z5718 u38 38) u42 42) u96 96) u106 106),Z1918,Z1918⟩,⟨(R (R Z2779 u22 22) u38 38),Z6515,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3579,Z7109,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z7144,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4764 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1976 u104 104),(R Z5749 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u40 Z2871 40),Z6587,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z7262 u82 82),(R Z269 u38 38)⟩,⟨(R u26 Z1292 26),Z4919,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2276,Z5828,Z2276,Z2276⟩,⟨Z3099,(R (R Z6753 u68 68) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z529 15),Z4118,Z7450,(R u15 Z529 15)⟩,⟨Z1470,(R (R Z5139 u38 38) u96 96),Z1470,Z1470⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨Z3225,(R Z6879 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z695,(R (R (R Z4595 u38 38) u42 42) u106 106),Z7674,Z695⟩,⟨(R Z1763 u106 106),(R (R Z5632 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2634 113),Z6250,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,Z7032,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R Z7179 u82 82),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4847 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R (R Z5768 u36 36) u42 42) u106 106),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2956 113),Z6663,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3874,(R Z7290 u82 82),(R u15 Z317 15)⟩,⟨(R u26 Z1308 26),(R Z5004 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2314,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2314,Z2314⟩,⟨Z3120,(R Z6783 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z580,(R (R (R Z4342 u42 42) u87 87) u106 106),Z7575,Z580⟩,⟨Z1503,(R Z5164 u38 38),Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z6091,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z6902 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z717,(R (R Z4654 u42 42) u106 106),Z7701,Z717⟩,⟨Z1814,(R Z5661 u96 96),Z1814,Z1814⟩,⟨Z2687,Z6338,Z2687,Z2687⟩,⟨Z3460,(R Z7052 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R Z7215 u82 82),(R u65 Z128 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2134 u106 106),(R (R Z5787 u36 36) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6713 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3963 u120 120),Z7352,(R u1 Z423 1)⟩,⟨Z1370,(R Z5023 u38 38),Z1370,Z1370⟩,⟨Z2351,(R Z5959 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z6821 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4474 u36 36),Z7602,(R Z613 u68 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6158,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z6929,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4676,Z7729,(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),Z5700,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z6443,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z7080,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3767,(R Z7237 u82 82),(R u1 Z211 1)⟩,⟨(R u26 Z1241 26),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2237,(R Z5805 u38 38),Z2237,Z2237⟩,⟨(R u127 Z3061 127),(R Z6733 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4038 u72 72) u120 120),Z7420,(R u26 Z473 26)⟩,⟨Z1404,Z5052,Z1404,Z1404⟩,⟨Z2390,(R Z6007 u68 68),Z2390,Z2390⟩,⟨Z3202,(R Z6840 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z648 79),(R Z4530 u96 96),Z7639,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5598 u36 36) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6203 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z6977,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),(R Z4726 u120 120),Z7791,(R u15 Z761 15)⟩,⟨Z1923,(R (R Z5723 u38 38) u96 96),Z1923,Z1923⟩,⟨Z2796,Z6530,Z2796,Z2796⟩,⟨Z3593,Z7114,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7119,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z4740 u72 72) u96 96),Z7812,(R u15 Z766 15)⟩,⟨Z1959,(R Z5731 u96 96),Z1959,Z1959⟩,⟨Z2806,Z6547,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R Z7243 u82 82),(R u65 Z227 65)⟩,⟨Z1274,(R Z4894 u72 72),Z1274,Z1274⟩,⟨Z2248,(R Z5812 u38 38),Z2248,Z2248⟩,⟨Z3079,(R Z6739 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R Z507 u106 106),Z4074,Z7431,(R Z507 u106 106)⟩,⟨(R Z1419 u20 20),(R Z5118 u38 38),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2399 u106 106),(R Z6018 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3211,(R Z6852 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R Z4550 u96 96),Z7647,(R u79 Z660 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5605 u96 96) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),(R Z6218 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,Z6982,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z7166,(R u65 Z29 65)⟩,⟨Z917,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z917,Z917⟩,⟨Z2019,(R (R (R (R Z5754 u36 36) u38 38) u42 42) u106 106),Z2019,Z2019⟩,⟨(R u49 Z2921 49),Z6599,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3845,(R Z7270 u82 82),(R u86 Z281 86)⟩,⟨(R u26 Z1297 26),(R Z4982 u38 38),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2287,(R (R Z5839 u42 42) u106 106),Z2287,Z2287⟩,⟨Z3108,(R (R Z6759 u68 68) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z543 79),(R Z4154 u38 38),Z7466,(R u79 Z543 79)⟩,⟨Z1482,(R Z5146 u96 96),Z1482,Z1482⟩,⟨Z2493,Z6062,Z2493,Z2493⟩,⟨(R u63 Z3232 63),Z6885,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,(R (R Z4610 u38 38) u120 120),Z7682,Z704⟩,⟨(R Z1788 u36 36),Z5643,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z6286,Z2652,Z2652⟩,⟨Z3420,(R Z7037 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R Z7187 u82 82),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u42 42),(R (R (R Z5773 u36 36) u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u26 Z2969 26),Z6686,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z354,Z3881,Z7321,Z354⟩,⟨(R u26 Z1314 26),(R Z5011 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2328,Z5855,Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z6807 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z589,(R Z4434 u38 38),Z7582,Z589⟩,⟨(R u26 Z1512 26),(R (R Z5173 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2526 113),(R Z6102 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z6908 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z722,(R (R Z4660 u42 42) u106 106),Z7708,Z722⟩,⟨Z1852,(R Z5676 u38 38),Z1852,Z1852⟩,⟨Z2700,Z6406,Z2700,Z2700⟩,⟨Z3491,Z7058,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3745,(R Z7223 u82 82),Z152⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4870 u38 38) u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2212,(R Z5794 u38 38),Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R Z6721 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3998 u72 72),Z7369,(R u65 Z440 65)⟩,⟨Z1388,Z5034,Z1388,Z1388⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5978 u68 68),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3175,(R Z6827 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z618,Z4490,Z7625,Z618⟩,⟨(R Z1627 u24 24),(R (R Z5469 u36 36) u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2545 49),(R Z6170 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z6960,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4694,Z7739,(R u79 Z747 79)⟩,⟨Z1901,(R (R Z5709 u36 36) u96 96),Z1901,Z1901⟩,⟨Z2755,Z6491,Z2755,Z2755⟩,⟨Z3543,Z7098,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7125,(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R Z4745 u72 72),Z7847,(R u79 Z788 79)⟩,⟨Z1969,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1969,Z1969⟩,⟨(R u63 Z2826 63),Z6559,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,(R Z7247 u82 82),(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),Z4909,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5817 u42 42) u106 106),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3087,(R Z6745 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4096 u42 42) u106 106),Z7439,(R (R Z511 u90 90) u106 106)⟩,⟨(R u84 Z1440 84),(R Z5129 u38 38),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3216,(R Z6859 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z688,(R Z4570 u36 36),Z7651,Z688⟩,⟨Z1751,(R Z5613 u36 36),Z1751,Z1751⟩,⟨(R u49 Z2610 49),(R Z6226 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7170,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z4834 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z5759 u36 36) u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z6615,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z291,Z3860,(R Z7283 u82 82),Z291⟩,⟨(R u26 Z1301 26),(R Z4988 u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2291 u106 106),(R (R Z5843 u42 42) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3112,(R (R Z6763 u68 68) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),Z4166,Z7485,(R u79 Z551 79)⟩,⟨Z1494,(R Z5153 u36 36),Z1494,Z1494⟩,⟨(R Z2504 u104 104),Z6070,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3238 63),Z6892,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z709,(R Z4618 u38 38),Z7687,Z709⟩,⟨Z1798,(R (R Z5653 u36 36) u96 96),Z1798,Z1798⟩,⟨(R (R Z2670 u20 20) u36 36),Z6298,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3437,(R Z7042 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R Z7192 u82 82),(R u1 Z90 1)⟩,⟨(R u86 Z1059 86),(R (R Z4858 u72 72) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2121,(R Z5779 u36 36),Z2121,Z2121⟩,⟨(R u26 Z2983 26),Z6695,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u40 Z368 40),(R Z3895 u72 72),Z7333,(R u40 Z368 40)⟩,⟨Z1355,(R Z5015 u36 36),Z1355,Z1355⟩,⟨Z2338,Z5864,Z2338,Z2338⟩,⟨(R u63 Z3137 63),(R Z6814 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z595,Z4446,Z7586,Z595⟩,⟨(R Z1524 u22 22),(R (R Z5177 u42 42) u106 106),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2530 113),Z6130,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z6913 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4664 u42 42) u106 106) u120 120),Z7721,(R u15 Z728 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5684 u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2719 49),Z6418,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,Z7069,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3756,(R Z7227 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R (R Z4875 u38 38) u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2219,(R (R (R Z5798 u38 38) u42 42) u106 106),Z2219,Z2219⟩,⟨(R u63 Z3037 63),(R Z6726 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4014 u38 38) u72 72),Z7396,(R u65 Z449 65)⟩,⟨Z1393,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1393,Z1393⟩,⟨Z2377,(R Z5990 u68 68),Z2377,Z2377⟩,⟨Z3194,(R Z6831 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),Z4506,Z7630,(R u15 Z630 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5481 u42 42) u87 87) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6190 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6968,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z751 79),Z4706,Z7766,(R u79 Z751 79)⟩,⟨Z1911,(R (R Z5715 u36 36) u96 96),Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),Z6503,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,Z7106,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7134,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4757 u72 72) u96 96),Z7852,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1973 u104 104),(R (R Z5744 u96 96) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2860,Z6567,Z2860,Z2860⟩⟩,⟨⟨Z249,Z3814,(R Z7255 u82 82),Z249⟩,⟨(R u26 Z1289 26),Z4916,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2273,(R (R Z5821 u42 42) u106 106),Z2273,Z2273⟩,⟨Z3095,(R (R Z6749 u68 68) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z518 15),(R Z4110 u120 120),Z7443,(R u15 Z518 15)⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,(R Z6870 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z692,(R Z4586 u36 36),Z7659,Z692⟩,⟨(R Z1760 u106 106),(R Z5621 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2624 113),Z6234,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,Z7000,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z7176 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z2039 40),(R Z5764 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2952 113),Z6623,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z3866,(R Z7287 u82 82),Z300⟩,⟨(R u26 Z1305 26),Z5001,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2295,Z2295⟩,⟨Z3117,(R Z6778 u68 68),Z3117,Z3117⟩⟩,⟨⟨Z562,Z4182,Z7568,Z562⟩,⟨Z1499,(R (R (R Z5158 u38 38) u42 42) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6083,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6899,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z714,Z4646,Z7695,Z714⟩,⟨Z1809,(R Z5658 u96 96),Z1809,Z1809⟩,⟨Z2681,Z6314,Z2681,Z2681⟩,⟨Z3455,(R Z7049 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,(R Z7199 u82 82),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4862 u36 36) u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5784 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),Z6707,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3931 u96 96),Z7349,(R u1 Z414 1)⟩,⟨Z1364,(R Z5019 u36 36),Z1364,Z1364⟩,⟨Z2345,(R Z5954 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6818 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z607,Z4462,Z7594,Z607⟩,⟨(R u86 Z1546 86),Z5189,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2536 113),Z6146,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z6919,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4670 u42 42) u106 106),Z7726,(R u15 Z734 15)⟩,⟨Z1871,(R (R Z5691 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6438,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,Z7077,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3762,(R Z7234 u82 82),(R u1 Z199 1)⟩,⟨(R u26 Z1236 26),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2230,(R Z5802 u38 38),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R Z6730 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R Z4026 u72 72),Z7413,Z459⟩,⟨(R u26 Z1398 26),Z5047,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2384,(R Z5998 u68 68),Z2384,Z2384⟩,⟨Z3199,(R Z6836 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4520 u38 38) u96 96),Z7634,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6198 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩,⟨⟨Z758,Z4718,Z7774,Z758⟩,⟨Z1919,(R (R Z5719 u38 38) u96 96),Z1919,Z1919⟩,⟨Z2787,Z6519,Z2787,Z2787⟩,⟨Z3585,Z7110,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7150,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4765 u72 72) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R (R Z5750 u96 96) u120 120),Z1977,Z1977⟩,⟨(R u40 Z2876 40),Z6590,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3829,(R Z7263 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1293 26),Z4920,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2277,(R Z5832 u120 120),Z2277,Z2277⟩,⟨Z3100,(R (R Z6754 u68 68) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z530 15),Z4138,Z7452,(R u15 Z530 15)⟩,⟨Z1471,(R Z5140 u96 96),Z1471,Z1471⟩,⟨(R u40 Z2465 40),Z6043,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3226,(R Z6880 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z696,(R (R (R Z4596 u38 38) u42 42) u106 106),Z7678,Z696⟩,⟨Z1765,(R (R Z5634 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6254,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z7033,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R Z7183 u82 82),(R u1 Z44 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4848 u72 72),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R (R Z5769 u36 36) u42 42) u106 106),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2958 113),Z6667,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R Z7291 u82 82),(R u15 Z320 15)⟩,⟨(R u26 Z1309 26),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2317,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2317,Z2317⟩,⟨Z3121,(R Z6790 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z581,(R (R (R Z4344 u42 42) u87 87) u106 106),Z7576,Z581⟩,⟨Z1504,(R (R Z5165 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2516 49),Z6094,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),(R Z6904 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z718,(R (R Z4656 u42 42) u106 106),Z7702,Z718⟩,⟨Z1815,(R (R (R Z5665 u36 36) u42 42) u106 106),Z1815,Z1815⟩,⟨(R u84 Z2688 84),Z6339,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3463,Z7053,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7216 u82 82),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4866 u36 36) u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2189,(R (R (R Z5789 u38 38) u42 42) u106 106),Z2189,Z2189⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6714 u68 68) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3967,Z7357,(R u1 Z424 1)⟩,⟨Z1371,(R Z5025 u38 38),Z1371,Z1371⟩,⟨Z2352,(R (R Z5962 u68 68) u82 82),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z6823 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z614,(R Z4478 u38 38),Z7603,Z614⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6159,Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z6930,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4678,Z7730,(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),Z5704,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6446,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z7081,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3769,(R Z7238 u82 82),(R u1 Z213 1)⟩,⟨(R u26 Z1245 26),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2238,(R Z5806 u38 38),Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R Z6735 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4042 u72 72),Z7422,(R Z481 u42 42)⟩,⟨(R u26 Z1406 26),Z5053,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2394,(R Z6010 u68 68),Z2394,Z2394⟩,⟨Z3203,(R Z6843 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),(R Z4534 u96 96),Z7640,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5599 u38 38) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6210 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),Z4730,Z7792,(R u15 Z762 15)⟩,⟨Z1955,(R (R Z5724 u38 38) u96 96),Z1955,Z1955⟩,⟨(R u86 Z2797 86),Z6531,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3594,Z7115,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7120,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R Z4741 u36 36) u72 72),Z7815,(R u15 Z767 15)⟩,⟨Z1960,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1960,Z1960⟩,⟨(R u63 Z2815 63),Z6551,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R Z7244 u82 82),(R u65 Z232 65)⟩,⟨Z1277,(R Z4899 u72 72),Z1277,Z1277⟩,⟨Z2249,(R Z5813 u38 38),Z2249,Z2249⟩,⟨Z3082,(R Z6740 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4078 u96 96),Z7432,(R (R Z508 u90 90) u106 106)⟩,⟨(R u84 Z1428 84),(R (R Z5120 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2400 u106 106),(R Z6019 u68 68),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3213,(R Z6853 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z669,(R (R (R Z4561 u36 36) u42 42) u106 106),Z7648,Z669⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5606 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2597 49),(R Z6219 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,Z6987,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7167,(R u65 Z31 65)⟩,⟨Z934,(R (R Z4827 u72 72) u96 96),Z934,Z934⟩,⟨Z2022,(R (R Z5756 u36 36) u38 38),Z2022,Z2022⟩,⟨(R u49 Z2927 49),Z6607,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z282,Z3847,(R Z7271 u82 82),Z282⟩,⟨(R u26 Z1298 26),Z4983,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2288,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2288,Z2288⟩,⟨Z3109,(R (R Z6760 u68 68) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z544 79),Z4158,Z7467,(R u79 Z544 79)⟩,⟨Z1483,(R Z5147 u96 96),Z1483,Z1483⟩,⟨(R Z2501 u104 104),Z6063,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3233 63),Z6886,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,(R (R Z4611 u38 38) u120 120),Z7684,Z706⟩,⟨(R Z1789 u36 36),(R Z5647 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,Z6287,Z2658,Z2658⟩,⟨Z3425,(R Z7038 u82 82),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3699,(R Z7189 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1048 u22 22),(R (R Z4853 u72 72) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2107 u42 42),(R Z5775 u36 36),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u26 Z2972 26),Z6687,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u40 Z357 40),Z3884,Z7322,(R u40 Z357 40)⟩,⟨Z1341,(R (R Z5012 u36 36) u38 38),Z1341,Z1341⟩,⟨Z2329,(R Z5857 u120 120),Z2329,Z2329⟩,⟨(R u63 Z3126 63),(R Z6808 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z590,Z4438,Z7583,Z590⟩,⟨(R u26 Z1513 26),(R (R Z5174 u42 42) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2527 113),Z6106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z6909 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z723,(R (R (R Z4661 u42 42) u106 106) u120 120),Z7709,Z723⟩,⟨Z1858,(R (R Z5677 u38 38) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z7059,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3746,(R Z7224 u82 82),(R Z162 u20 20)⟩,⟨Z1141,(R (R Z4872 u38 38) u72 72),Z1141,Z1141⟩,⟨Z2214,(R Z5795 u38 38),Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R Z6722 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4002 u72 72),Z7391,(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5036 u42 42) u106 106),Z1389,Z1389⟩,⟨(R Z2372 u38 38),(R Z5982 u68 68),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3177,(R Z6828 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),Z4494,Z7626,(R u15 Z620 15)⟩,⟨(R Z1628 u24 24),(R (R Z5471 u36 36) u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),(R Z6174 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z6961,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4698 u120 120),Z7740,(R u79 Z748 79)⟩,⟨Z1905,(R (R (R (R Z5710 u36 36) u42 42) u96 96) u106 106),Z1905,Z1905⟩,⟨Z2764,Z6494,Z2764,Z2764⟩,⟨Z3555,Z7102,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,Z7126,(R u1 Z9 1)⟩,⟨(R u79 Z791 79),(R Z4747 u72 72),Z7848,(R u79 Z791 79)⟩,⟨Z1970,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1970,Z1970⟩,⟨(R u127 Z2846 127),Z6562,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R Z7252 u82 82),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R Z4910 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5818 u42 42) u106 106),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3091,(R Z6746 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z512,Z4102,Z7440,Z512⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5131 u42 42) u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,(R Z6860 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z689,(R Z4574 u36 36),Z7655,Z689⟩,⟨Z1754,(R Z5615 u36 36),Z1754,Z1754⟩,⟨(R u113 Z2621 113),(R Z6227 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,Z6991,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7171,(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R Z4836 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2028 u104 104),(R (R Z5760 u36 36) u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),Z6618,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3861,(R Z7284 u82 82),(R u86 Z292 86)⟩,⟨(R u26 Z1302 26),Z4989,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2292 u106 106),(R (R (R Z5844 u42 42) u106 106) u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3113,(R Z6766 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z555 79),Z4170,Z7486,(R u79 Z555 79)⟩,⟨Z1495,(R (R Z5154 u36 36) u120 120),Z1495,Z1495⟩,⟨(R Z2505 u104 104),Z6071,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3239 63),Z6896,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z710,(R (R Z4622 u42 42) u106 106),Z7692,Z710⟩,⟨Z1799,(R (R Z5654 u38 38) u96 96),Z1799,Z1799⟩,⟨(R (R Z2671 u20 20) u36 36),Z6307,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3445,(R Z7043 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7193 u82 82),(R u1 Z91 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z4859 u36 36) u38 38) u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2122,(R (R Z5780 u36 36) u120 120),Z2122,Z2122⟩,⟨(R Z2986 u42 42),Z6702,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z3899,Z7338,(R Z374 u24 24)⟩,⟨Z1356,(R Z5016 u36 36),Z1356,Z1356⟩,⟨Z2342,(R Z5867 u120 120),Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R Z6815 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z601,Z4450,Z7587,Z601⟩,⟨(R u86 Z1534 86),(R Z5184 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),Z6131,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z6914 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4665 u42 42) u106 106),Z7723,(R u15 Z730 15)⟩,⟨(R Z1868 u68 68),(R (R Z5687 u42 42) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2727 113),Z6426,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,Z7070,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3758,(R Z7228 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R (R (R Z4876 u42 42) u72 72) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2223,(R (R (R (R Z5799 u38 38) u42 42) u106 106) u120 120),Z2223,Z2223⟩,⟨(R u127 Z3045 127),(R Z6727 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4022 u42 42) u72 72) u106 106),Z7397,(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5040 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2378,(R Z5991 u68 68),Z2378,Z2378⟩,⟨Z3195,(R Z6833 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z632 15),Z4510,Z7631,(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6191 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,Z6969,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4710 u120 120),Z7767,(R u79 Z752 79)⟩,⟨Z1912,(R (R Z5716 u36 36) u96 96),Z1912,Z1912⟩,⟨(R (R Z2777 u22 22) u38 38),Z6511,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3574,Z7107,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7135,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4758 u36 36) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1974 u104 104),(R (R Z5747 u96 96) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2862 40),Z6570,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z258,Z3816,(R Z7256 u82 82),Z258⟩,⟨(R u26 Z1290 26),Z4917,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2274,(R (R Z5822 u42 42) u106 106),Z2274,Z2274⟩,⟨Z3096,(R (R Z6751 u68 68) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z519 15),(R Z4111 u120 120),Z7444,(R u15 Z519 15)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,(R Z6873 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z693,(R (R (R Z4593 u38 38) u42 42) u106 106),Z7662,Z693⟩,⟨Z1761,Z5628,Z1761,Z1761⟩,⟨(R u113 Z2632 113),Z6242,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z7030,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R Z7177 u82 82),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4843 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 Z2040 40),(R (R Z5765 u36 36) u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2953 113),Z6626,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7288 u82 82),(R u15 Z308 15)⟩,⟨(R u26 Z1306 26),(R (R Z5002 u36 36) u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,(R (R Z5848 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3118,(R Z6781 u68 68),Z3118,Z3118⟩⟩,⟨⟨Z565,Z4184,Z7573,Z565⟩,⟨Z1500,(R Z5160 u38 38),Z1500,Z1500⟩,⟨(R u49 Z2512 49),Z6087,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3248 127),Z6900,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,(R (R Z4650 u42 42) u106 106),Z7696,Z715⟩,⟨Z1812,(R Z5659 u96 96),Z1812,Z1812⟩,⟨(R u84 Z2682 84),Z6318,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3456,(R Z7050 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R Z7200 u82 82),(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),(R (R Z4863 u36 36) u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2131 u106 106),(R Z5785 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3013 u90 90),Z6710,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3939 u38 38),Z7350,(R u1 Z415 1)⟩,⟨Z1366,(R Z5020 u36 36),Z1366,Z1366⟩,⟨Z2347,(R Z5955 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6819 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z610,Z4466,Z7595,Z610⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5191 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6150,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z6920,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4672 u42 42) u106 106),Z7727,(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),(R (R Z5692 u42 42) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6439,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,Z7078,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,(R Z7235 u82 82),(R u1 Z200 1)⟩,⟨(R u26 Z1238 26),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2235,(R Z5803 u38 38),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4030 u72 72),Z7418,(R u26 Z462 26)⟩,⟨Z1400,Z5050,Z1400,Z1400⟩,⟨Z2388,(R Z5999 u68 68),Z2388,Z2388⟩,⟨Z3200,(R Z6837 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4526 u42 42) u96 96) u106 106),Z7635,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5492 u42 42) u87 87) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6199 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,Z6973,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z759 15),(R Z4722 u120 120),Z7775,(R u15 Z759 15)⟩,⟨Z1920,(R (R Z5721 u38 38) u96 96),Z1920,Z1920⟩,⟨(R u86 Z2788 86),Z6522,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7151,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4766 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1978 40),(R (R Z5751 u96 96) u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),Z6594,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3830,(R Z7264 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1294 26),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2278,Z5833,Z2278,Z2278⟩,⟨Z3101,(R (R Z6755 u68 68) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),Z4142,Z7457,(R u15 Z531 15)⟩,⟨Z1478,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1478,Z1478⟩,⟨(R u40 Z2468 40),Z6050,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3227,(R Z6882 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z697,(R Z4602 u38 38),Z7679,Z697⟩,⟨Z1785,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6258,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7034,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R Z7184 u82 82),(R u1 Z45 1)⟩,⟨Z1023,(R (R (R Z4849 u36 36) u72 72) u96 96),Z1023,Z1023⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R (R Z5770 u36 36) u42 42) u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2961,Z6670,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z3876,(R Z7292 u82 82),(R u79 Z341 79)⟩,⟨(R u26 Z1310 26),(R Z5008 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2318,(R (R Z5852 u42 42) u106 106),Z2318,Z2318⟩,⟨Z3122,(R Z6791 u68 68),Z3122,Z3122⟩⟩,⟨⟨Z585,Z4422,Z7577,Z585⟩,⟨(R u26 Z1506 26),Z5168,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2518 49),Z6095,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z6905 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,(R (R Z4657 u42 42) u106 106),Z7703,Z719⟩,⟨Z1817,(R Z5670 u36 36),Z1817,Z1817⟩,⟨(R u84 Z2689 84),Z6342,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3465,Z7055,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7217 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4867 u36 36) u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2191,(R Z5791 u38 38),Z2191,Z2191⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6718 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3974 u72 72),Z7360,(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5026 u38 38) u120 120),Z1376,Z1376⟩,⟨Z2358,(R (R Z5963 u68 68) u82 82),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z6824 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z615 u68 68),Z4482,Z7604,(R Z615 u68 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z6162,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z6931,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4682 u120 120),Z7731,(R u79 Z743 79)⟩,⟨Z1897,(R Z5706 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6454,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,Z7095,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R Z7239 u82 82),(R u65 Z221 65)⟩,⟨Z1247,(R Z4890 u72 72),Z1247,Z1247⟩,⟨Z2240,(R Z5807 u38 38),Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R Z6736 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,(R Z4044 u72 72),Z7423,Z486⟩,⟨(R u26 Z1407 26),(R Z5054 u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2395 u106 106),(R Z6011 u68 68),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3208,(R Z6845 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R Z4538 u96 96),Z7641,(R u79 Z657 79)⟩,⟨Z1712,(R Z5600 u96 96),Z1712,Z1712⟩,⟨(R Z2593 u82 82),(R Z6211 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z763 15),Z4732,Z7793,(R u15 Z763 15)⟩,⟨Z1956,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1956,Z1956⟩,⟨(R u86 Z2798 86),Z6534,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3595,Z7116,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7123,(R u1 Z6 1)⟩,⟨(R u15 Z768 15),(R (R Z4742 u38 38) u72 72),Z7816,(R u15 Z768 15)⟩,⟨Z1967,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1967,Z1967⟩,⟨(R u63 Z2820 63),Z6555,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R Z7245 u82 82),(R u65 Z233 65)⟩,⟨Z1280,(R Z4900 u72 72),Z1280,Z1280⟩,⟨Z2252,(R (R Z5814 u38 38) u120 120),Z2252,Z2252⟩,⟨Z3085,(R Z6743 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4082 u36 36),Z7433,(R (R Z509 u90 90) u106 106)⟩,⟨(R u84 Z1429 84),(R Z5127 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z6022 u68 68),Z2401,Z2401⟩,⟨Z3214,(R Z6854 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z671,(R (R (R Z4563 u36 36) u42 42) u106 106),Z7649,Z671⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5610 u36 36) u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R Z6222 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7168,(R u65 Z34 65)⟩,⟨Z935,(R (R Z4828 u36 36) u72 72),Z935,Z935⟩,⟨(R Z2024 u104 104),(R (R Z5757 u36 36) u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2930 49),Z6610,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z283 86),Z3854,(R Z7280 u82 82),(R u86 Z283 86)⟩,⟨(R u26 Z1299 26),(R (R Z4984 u42 42) u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2289 u106 106),(R (R Z5841 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3110,(R (R Z6761 u68 68) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4162 u42 42) u106 106),Z7482,(R u79 Z545 79)⟩,⟨Z1490,(R (R (R Z5150 u36 36) u42 42) u106 106),Z1490,Z1490⟩,⟨(R Z2502 u104 104),Z6066,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3235 63),Z6889,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z707,(R Z4614 u38 38),Z7685,Z707⟩,⟨Z1796,Z5648,Z1796,Z1796⟩,⟨(R Z2668 u36 36),Z6290,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3432,(R Z7040 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R Z7190 u82 82),Z88⟩,⟨(R u86 Z1057 86),(R (R Z4855 u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2108 u42 42),(R (R Z5776 u36 36) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u26 Z2978 26),Z6690,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z364,Z3885,Z7330,Z364⟩,⟨Z1343,(R Z5013 u36 36),Z1343,Z1343⟩,⟨Z2330,(R Z5860 u120 120),Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z6812 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z591,(R (R Z4442 u42 42) u106 106),Z7584,Z591⟩,⟨Z1516,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6911 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4662 u42 42) u106 106) u120 120),Z7710,(R u15 Z726 15)⟩,⟨(R Z1865 u104 104),(R Z5679 u38 38),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2707 49),Z6411,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z7066,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3747,(R Z7225 u82 82),(R Z163 u36 36)⟩,⟨Z1142,(R (R (R Z4873 u38 38) u72 72) u120 120),Z1142,Z1142⟩,⟨Z2217,(R (R (R Z5796 u38 38) u42 42) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3030 63),(R Z6723 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4006 u72 72) u96 96),Z7392,(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5037 u42 42) u106 106),Z1390,Z1390⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5986 u68 68),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3182,(R Z6829 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),Z4498,Z7627,(R u15 Z621 15)⟩,⟨Z1629,(R (R (R (R Z5474 u38 38) u42 42) u87 87) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R Z6182 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z6966,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4702,Z7760,(R u79 Z749 79)⟩,⟨Z1906,(R (R Z5713 u36 36) u96 96),Z1906,Z1906⟩,⟨(R Z2774 u38 38),Z6495,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,Z7127,(R u1 Z11 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4749 u72 72),Z7850,(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1971 u104 104),(R (R (R Z5737 u42 42) u96 96) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2849 127),Z6563,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3811,(R Z7253 u82 82),Z244⟩,⟨(R Z1286 u90 90),(R Z4911 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2267 u36 36),(R (R Z5819 u42 42) u106 106),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3093,(R Z6747 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z513 15),Z4106,Z7441,(R u15 Z513 15)⟩,⟨Z1447,Z5134,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6030,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3219,(R Z6861 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z690,(R (R Z4578 u36 36) u120 120),Z7656,Z690⟩,⟨Z1757,(R (R (R Z5618 u38 38) u42 42) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2622 113),(R Z6230 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,Z6996,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7172,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R Z4838 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,(R (R (R Z5761 u36 36) u42 42) u106 106),Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z6619,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3863,(R Z7285 u82 82),(R u86 Z293 86)⟩,⟨(R u26 Z1303 26),(R Z4991 u96 96),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2293,(R (R Z5845 u42 42) u106 106),Z2293,Z2293⟩,⟨Z3114,(R Z6767 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z556 79),Z4174,Z7487,(R u79 Z556 79)⟩,⟨Z1496,(R Z5155 u36 36),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6079,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),Z6897,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z712,(R (R Z4624 u42 42) u106 106),Z7693,Z712⟩,⟨Z1800,(R Z5655 u96 96),Z1800,Z1800⟩,⟨(R (R Z2672 u20 20) u36 36),Z6310,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3451,(R Z7044 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7194 u82 82),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4860 u36 36) u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2125,(R Z5781 u36 36),Z2125,Z2125⟩,⟨Z2992,Z6703,Z2992,Z2992⟩⟩,⟨⟨Z406,Z3903,Z7341,Z406⟩,⟨Z1361,(R Z5017 u36 36),Z1361,Z1361⟩,⟨Z2343,(R Z5869 u120 120),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6816 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z603,Z4454,Z7588,Z603⟩,⟨(R u86 Z1535 86),(R Z5187 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2533 113),Z6138,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R Z6915 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4666 u42 42) u106 106),Z7724,(R u15 Z731 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5689 u42 42) u106 106),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2731 113),Z6430,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,Z7071,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3759,(R Z7229 u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R Z4881 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,(R (R (R Z5800 u38 38) u42 42) u106 106),Z2224,Z2224⟩,⟨(R u127 Z3049 127),(R Z6728 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4023 u42 42) u72 72) u106 106),Z7411,(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),(R (R Z5041 u42 42) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2382,(R Z5994 u68 68),Z2382,Z2382⟩,⟨Z3196,(R Z6834 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4514 u36 36) u96 96),Z7632,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6194 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,Z6970,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4714,Z7768,(R u79 Z754 79)⟩,⟨Z1913,(R (R Z5717 u38 38) u96 96),Z1913,Z1913⟩,⟨(R (R Z2778 u22 22) u38 38),Z6514,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,Z7108,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7136,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1975,(R Z5748 u96 96),Z1975,Z1975⟩,⟨Z2870,Z6571,Z2870,Z2870⟩⟩,⟨⟨(R Z268 u22 22),Z3817,(R Z7261 u82 82),(R Z268 u22 22)⟩,⟨(R u26 Z1291 26),(R Z4918 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2275,Z5823,Z2275,Z2275⟩,⟨Z3097,(R (R Z6752 u68 68) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z524 15),Z4114,Z7447,(R u15 Z524 15)⟩,⟨Z1467,(R (R Z5138 u36 36) u96 96),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R Z6877 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z694,(R (R (R Z4594 u38 38) u42 42) u106 106),Z7664,Z694⟩,⟨(R Z1762 u106 106),Z5630,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),Z6246,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z7031,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R Z7178 u82 82),(R u1 Z42 1)⟩,⟨(R u84 Z1005 84),(R Z4844 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u40 Z2050 40),(R Z5766 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2955 113),Z6627,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3873,(R Z7289 u82 82),(R u15 Z314 15)⟩,⟨(R u26 Z1307 26),(R (R Z5003 u38 38) u96 96),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2301,(R (R Z5849 u42 42) u106 106),Z2301,Z2301⟩,⟨Z3119,(R Z6782 u68 68),Z3119,Z3119⟩⟩,⟨⟨Z579,Z4186,Z7574,Z579⟩,⟨(R u26 Z1501 26),(R Z5161 u38 38),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2514 49),Z6090,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6901 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z716,(R (R Z4652 u42 42) u106 106),Z7697,Z716⟩,⟨Z1813,(R (R Z5660 u96 96) u120 120),Z1813,Z1813⟩,⟨(R u84 Z2683 84),Z6330,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3458,(R Z7051 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,(R Z7201 u82 82),(R u65 Z127 65)⟩,⟨(R u86 Z1111 86),(R (R Z4864 u36 36) u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2133 u106 106),(R (R Z5786 u36 36) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6711,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z421 1),Z3959,Z7351,(R u1 Z421 1)⟩,⟨Z1369,(R (R (R Z5022 u38 38) u42 42) u106 106),Z1369,Z1369⟩,⟨Z2348,(R Z5958 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6820 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4470 u96 96),Z7596,(R Z612 u68 68)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6154,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),Z6922,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4674,Z7728,(R u15 Z739 15)⟩,⟨(R Z1893 u38 38),Z5698,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6442,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7079,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,(R Z7236 u82 82),(R u1 Z201 1)⟩,⟨(R u26 Z1239 26),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2236,(R (R Z5804 u38 38) u120 120),Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R Z6732 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4034 u72 72),Z7419,(R u26 Z471 26)⟩,⟨Z1401,(R Z5051 u120 120),Z1401,Z1401⟩,⟨Z2389,(R Z6006 u68 68),Z2389,Z2389⟩,⟨Z3201,(R Z6838 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7638,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6202 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z760 15),(R Z4724 u120 120),Z7785,(R u15 Z760 15)⟩,⟨Z1922,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1922,Z1922⟩,⟨(R u86 Z2789 86),Z6523,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3591,Z7113,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7163,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4767 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R Z5752 u96 96),Z2015,Z2015⟩,⟨Z2912,Z6595,Z2912,Z2912⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3832,(R Z7267 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1295 26),(R Z4980 u96 96),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2285,(R Z5835 u120 120),Z2285,Z2285⟩,⟨Z3105,(R (R Z6756 u68 68) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z536,(R Z4146 u96 96),Z7459,Z536⟩,⟨Z1479,(R Z5144 u96 96),Z1479,Z1479⟩,⟨Z2477,Z6054,Z2477,Z2477⟩,⟨Z3228,(R Z6883 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z702,(R Z4606 u38 38),Z7680,Z702⟩,⟨(R Z1786 u36 36),(R (R Z5636 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6262,Z2645,Z2645⟩,⟨Z3417,Z7035,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R Z7185 u82 82),(R u65 Z66 65)⟩,⟨Z1037,(R (R (R Z4850 u38 38) u72 72) u96 96),Z1037,Z1037⟩,⟨Z2083,(R (R (R (R Z5771 u36 36) u42 42) u106 106) u120 120),Z2083,Z2083⟩,⟨Z2965,Z6682,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z3879,Z7296,(R u79 Z344 79)⟩,⟨(R u26 Z1311 26),(R (R Z5009 u96 96) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨Z3123,(R Z6792 u68 68),Z3123,Z3123⟩⟩,⟨⟨Z586,(R Z4426 u96 96),Z7578,Z586⟩,⟨(R u26 Z1507 26),(R Z5169 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2524 49),Z6098,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z6906 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z720,(R (R Z4658 u42 42) u106 106),Z7704,Z720⟩,⟨Z1846,(R Z5671 u36 36),Z1846,Z1846⟩,⟨(R u84 Z2693 84),Z6343,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3488,Z7056,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3739,(R Z7218 u82 82),(R Z139 u68 68)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4868 u38 38) u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2193,(R Z5792 u38 38),Z2193,Z2193⟩,⟨Z3018,(R Z6719 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z3978 u72 72),Z7361,(R u65 Z434 65)⟩,⟨Z1381,(R Z5027 u38 38),Z1381,Z1381⟩,⟨Z2364,(R Z5966 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z6825 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4486 u42 42) u106 106),Z7611,(R Z616 u68 68)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5460 u87 87) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6163,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z6945,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4686,Z7732,(R u79 Z744 79)⟩,⟨Z1899,Z5707,Z1899,Z1899⟩,⟨Z2750,Z6486,Z2750,Z2750⟩,⟨Z3540,Z7096,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R Z7240 u82 82),(R u65 Z225 65)⟩,⟨Z1261,(R Z4892 u72 72),Z1261,Z1261⟩,⟨Z2241,(R Z5810 u38 38),Z2241,Z2241⟩,⟨Z3068,(R Z6737 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z496,(R Z4046 u72 72),Z7424,Z496⟩,⟨(R u26 Z1410 26),(R Z5055 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2396 u106 106),(R Z6014 u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3209,(R Z6846 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4542 u96 96) u120 120),Z7642,(R u79 Z658 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5601 u42 42) u96 96) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2594,(R Z6214 u82 82),Z2594,Z2594⟩,⟨Z3327,Z6980,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z764 15),(R Z4733 u72 72),Z7794,(R u15 Z764 15)⟩,⟨Z1957,(R (R Z5729 u96 96) u120 120),Z1957,Z1957⟩,⟨(R u86 Z2799 86),Z6535,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3596,Z7117,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39469 ok39469)
