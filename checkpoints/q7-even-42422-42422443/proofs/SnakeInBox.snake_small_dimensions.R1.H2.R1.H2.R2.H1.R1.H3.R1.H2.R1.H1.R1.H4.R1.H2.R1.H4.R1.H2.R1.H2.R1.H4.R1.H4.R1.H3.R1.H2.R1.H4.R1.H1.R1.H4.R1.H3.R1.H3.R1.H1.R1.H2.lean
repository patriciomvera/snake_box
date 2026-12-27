import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s27157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 7453367402570055188518) (lf 57349)) (node (lf 30239724199943) (lf 9150404799263056248856) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 860278797688422412) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 1098971775351734280) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 1134996726496591896) (lf 8707773031077955321912) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 98960341893164) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007189) (lf 12818546724) (lf 2007189) (lf 2007189)) (node (lf 8389615675) (lf 1044912086343516172) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626131) (lf 119857706909760) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 1135006070465888308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 909832140437930040) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 747678904554389524) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 819754091852234768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429913244) (lf 9150548940839411433544) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 66527500755017) (lf 1044950575089516626) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506479) (lf 828755793682972708) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3359103) (lf 9002839863767970807850) (lf 1335443)) (node (lf 58827831894059) (lf 8265123213309972791320) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241738765) (lf 105012756447244) (lf 6241738765) (lf 6241738765)) (node (lf 139104933028083) (lf 1062952873400696840) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9463480452) (lf 100066497314860) (lf 945859282015502396) (lf 9463480452)) (node (lf 64325524332597) (lf 1116994970222805036) (lf 64325524332597) (lf 64325524332597)) (node (lf 2040023) (lf 882810541465698342) (lf 2040023) (lf 2040023)) (node (lf 70926889558125) (lf 765688908641288204) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838659591) (lf 981897979403911246) (lf 5838659591) (lf 5838659591)) (node (lf 16711622837) (lf 7600959378354602573878) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 1062954528037240892) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 6567806583544469602324) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 113254932676624) (lf 270363) (lf 270363)) (node (lf 565315) (lf 9150593986731289870426) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 1099005865245966440) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 846777889042399268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 107214463729680) (lf 9003056036550084984874) (lf 13221666949)) (node (lf 33538124849165) (lf 6862999529118679597084) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 860288693830090772) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986667575) (lf 1098989367538040840) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 138549404860460) (lf 9003056050843736145988) (lf 1140973577)) (node (lf 134702591025301) (lf 1117015860944044076) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 860290894329774122) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 8560117989505461846028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416393367) (lf 702645106632753168) (lf 12416393367) (lf 12416393367)) (node (lf 7010609527555859234970) (lf 8265042167208377647162) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 1062957271447494724) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 9002839851673342902292) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 1008923970718318608) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 12818087944) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590572) (lf 81366276538376) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195219) (lf 1044942872669356068) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271621) (lf 136352529055760) (lf 945853784457363506) (lf 13745036271621)) (node (lf 32439284441139) (lf 8043681221830785957916) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 1098983322371915796) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 7453151215494289850380) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 1099008059235991644) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1008923970718318638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 860290894866645042) (lf 8389369947) (lf 8389369947)) (node (lf 909407) (lf 891789698207891468) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 1116978477548142608) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 1117005965339246656) (lf 35738221977645) (lf 35738221977645)) (node (lf 7986815079) (lf 1099000917913403462) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 8707809040083765051412) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 927825091356885016) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 12818546696) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958125) (lf 107756703219720) (lf 1958125) (lf 1958125)) (node (lf 3514795) (lf 1062977062656868388) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 945847187387596838) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 927825091357048856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 860285394758287372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 97862709297160) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 1098979471933538360) (lf 11476885643)) (node (lf 1482805) (lf 1008905279020367916) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 129755190755364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 6936723446222775697420) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537345173) (lf 138549404860480) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 9150485879449511854132) (lf 66524279136281) (lf 66524279136281)) (node (lf 140752589668512) (lf 1044940129259290680) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657838145) (lf 846758097832935444) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386186389) (lf 1008905279020367888) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 9298140907827865796680) (lf 532543) (lf 532543)) (node (lf 1621361843598295112) (lf 1098993765584724050) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3309875) (lf 93464662720548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3473791) (lf 8707709972986590625834) (lf 872488965)) (node (lf 129205167022219) (lf 810733698323677212) (lf 129205167022219) (lf 129205167022219)) (node (lf 565261) (lf 1044912086343999500) (lf 565261) (lf 565261)) (node (lf 16980582645) (lf 107758314094600) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 10939269164) (lf 1098981670956793916) (lf 1171471)) (node (lf 33538661720085) (lf 123151745286188) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868617) (lf 945860936248999974) (lf 16711868617) (lf 16711868617)) (node (lf 68726792364093) (lf 6789203536828359393292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 1135020366734786638) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9298059833138968330294) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 1004411581708681284) (lf 1892547) (lf 1892547)) (node (lf 3457287) (lf 9002776801278559600660) (lf 3457287) (lf 3457287))) (node (node (lf 86441664369572614215221262) (lf 138546787123216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 122606687084582) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1099008066416705644) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 101161244229668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 13086752784) (lf 7231970451485188653106) (lf 1543577607)) (node (lf 11068316684945203691532) (lf 8043591149838238384156) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1071978770998018190) (lf 891794096455729172) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 1098993765584617480) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 837768497676632116) (lf 8707908146763358076998) (lf 1204243)) (node (lf 1098979476296319124) (lf 1008905279020367918) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357895706) (lf 891817740988891178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910140) (lf 7305757406889440149516) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12416458905) (lf 83567178874896) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 8043744288718243676218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 8560136008302017871892) (lf 3490073) (lf 3490073))) (node (node (lf 4362346525) (lf 1117012562409111568) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 105015306240008) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 882786895388639240) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 1062958370958917668) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 83567380365336) (lf 7231970454783723536440) (lf 9740205143286557491204)) (node (lf 63225878470707) (lf 8043744272225569259548) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668770955282) (lf 105014769303588) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775554745) (lf 8707529812508821061644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 900822190994817082) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 819754092523339828) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 1004411580500721714) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 909804096717406220) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 4295327760) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 1008926169741606976) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986798631) (lf 111057050501194) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 8707908119275567382548) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 900803493190025240) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 127550328922120) (lf 7047028805) (lf 7047028805)) (node (lf 2105581) (lf 127550328438792) (lf 2105581) (lf 2105581)) (node (lf 3342691) (lf 6789167522324991524902) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 6789203553321033809962) (lf 1335429)) (node (lf 1035927981061849222) (lf 7896107267041817853976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614469) (lf 882810539720867852) (lf 614469) (lf 614469)) (node (lf 68727597867123) (lf 882806686598234120) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946263563) (lf 981874339434151964) (lf 882808887232200764) (lf 1946263563)) (node (lf 33538661834789) (lf 963870381587218476) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134423) (lf 765703202493775910) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 8560036924712169029644) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 1008916274136809507) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023577) (lf 9298122882434240004148) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 891817742196850748) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 945837291111481364) (lf 2105593) (lf 2105593))) (node (node (lf 103914654638221) (lf 1116992771199516688) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 8265105228598277226574) (lf 1564859) (lf 1564859)) (node (lf 15638241481) (lf 129755190755420) (lf 15638241481) (lf 15638241481)) (node (lf 3211577) (lf 828760191729549348) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 10939293740) (lf 8560172049193664806954) (lf 1409392645)) (node (lf 1053944578863022218) (lf 900805692213264412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315628101) (lf 1062972117002059788) (lf 7315628101) (lf 7315628101)) (node (lf 16980549813) (lf 909835981346619400) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154239499) (lf 113260637044780) (lf 909834883042984004) (lf 3154239499)) (node (lf 103916265447603) (lf 1008916274136809516) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843353) (lf 1044940128051331110) (lf 1843353) (lf 1843353)) (node (lf 114852565098911132447113276) (lf 801717705660317708) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1253401) (lf 1008926174237950042) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 9150593966940080570422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 945863686705791044) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 7305712375291212873748) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 1008916274136809488) (lf 1564833) (lf 1564833)) (node (lf 11953940559313576148996) (lf 12818571356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 828739301008310280) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 882808885621522468) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 113260637044752) (lf 7453367409167124955186) (lf 4765048839)) (node (lf 25841409253391) (lf 7379535384781250838556) (lf 25841409253391) (lf 25841409253391)) (node (lf 647185) (lf 81370034987028) (lf 647185) (lf 647185)) (node (lf 16577650871) (lf 1062977062656868360) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 927840490224205876) (lf 1044950569250947154) (lf 5570207763)) (node (lf 31339772796967) (lf 109955995140142) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868874) (lf 945849386612178986) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056887) (lf 8560136003903971360780) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 1008889885857349648) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 9298167921729048674362) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 108858027245638) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 882786896999645204) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 1135043453861691408) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 108864469516296) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 1044916484389896200) (lf 7449731119) (lf 7449731119)) (node (lf 3539287) (lf 1062960569982205988) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2885787659) (lf 837759151089598488) (lf 846777891189915704) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 9298167905236374257692) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 107764957872164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 801717702841630732) (lf 16712114409) (lf 16712114409))) (node (node (lf 29139004497941) (lf 981886984287633466) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 7379535397975390371892) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1044940128856637490) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 8707809035685718540300) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025421) (lf 119852807585808) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 1135043453861691456) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 1062960575552520266) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 801731996492808228) (lf 3162411) (lf 3162411))) (node (node (lf 29140078338053) (lf 7600869289869380583448) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490512069) (lf 134153237331976) (lf 13490512069) (lf 13490512069)) (node (lf 7852679251) (lf 1098969576328445960) (lf 7852679251) (lf 7852679251)) (node (lf 3342697) (lf 6936777503711955402790) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 6936804527508742930474) (lf 1335431)) (node (lf 15570763942) (lf 8265069170114444247064) (lf 15570763942) (lf 15570763942)) (node (lf 6241738821) (lf 1004413776973873164) (lf 6241738821) (lf 6241738821)) (node (lf 112434676557187077582389300) (lf 882808885621522440) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3020136461) (lf 1134996726765027356) (lf 8560181066288524214332) (lf 3020136461)) (node (lf 64324987412517) (lf 102258876825644) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 860288695038050342) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 6936741460621285212172) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1117002669690388552) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 9298167918430513791028) (lf 101717107974297) (lf 101717107974297)) (node (lf 106994141370981130044981282) (lf 105015977672764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 1098959680723779604) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 981886979388424208) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11806492703664705601592) (lf 9150566962934502342742) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908937) (lf 134148203995228) (lf 1908937) (lf 1908937)) (node (lf 3440955) (lf 945853783786012708) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 89620666875920) (lf 945849386410852394) (lf 4630683653)) (node (lf 59926403964965) (lf 1134992876326191132) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 860278798225293332) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 1062958370958917640) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 123158389325868) (lf 1044942872669552708) (lf 5301985295)) (node (lf 134702859460787) (lf 1117005965339246636) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950537) (lf 1099000915765919782) (lf 16711950537) (lf 16711950537)) (node (lf 139105067180221) (lf 7305739392490930634764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330428900450345598996) (lf 1117015863829921888) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 1008908577555349562) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 122608700588100) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 6936804515414115024916) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 1008919572671741968) (lf 1826971) (lf 1826971)) (node (lf 1026930679425286276) (lf 81368088477704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 945832893064773640) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 1098981670956531748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 119859854393360) (lf 9002893911361545863218) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1008892084880932892) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 794697) (lf 1044940126843371540) (lf 794697) (lf 794697)) (node (lf 70926621122665) (lf 6272559594774731063308) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 1135006073083625524) (lf 9003056058540317540434) (lf 5570453523)) (node (lf 65424633258023) (lf 1008916274136809518) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 1062954526829281322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 7453367388276404027404) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 85766202163216) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 1008916274136809536) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 1062958370959122502) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 9002902902068126203924) (lf 3473695) (lf 3473695))) (node (node (lf 10805813401) (lf 819738698689380376) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 122609103093768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958095) (lf 93461307228168) (lf 1958095) (lf 1958095)) (node (lf 3375457) (lf 1098993765584617508) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885902347) (lf 981891931351760920) (lf 882806688208945208) (lf 2885902347)) (node (lf 102816485367955) (lf 4295344172) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400389) (lf 122608834625572) (lf 16443400389) (lf 16443400389)) (node (lf 2056315) (lf 891789696731217932) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 1135009371618508858) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 900818886352961588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 860290895269298232) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1098955282677727244) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 4295344144) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 9150512912042392404040) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 115454895603775) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 91265639432228) (lf 3457325) (lf 3457325))) (node (node (lf 10773348923200854310916) (lf 9297969744653746339864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127556839325892) (lf 666609717040283660) (lf 127556839325892) (lf 127556839325892)) (node (lf 7718199347) (lf 891806189405683720) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 7453331373773036159014) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 8707745999584586399782) (lf 155653)) (node (lf 56628540203047) (lf 7379535382582227583000) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 1004393985764278284) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 846774590507466760) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 89620667007004) (lf 945857082992246840) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 900818886352863276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134154513055892) (lf 6376095780) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255135803) (lf 1062926485121433612) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 123156241842240) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 7600959377255090946100) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 945860937456959544) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 765693303332306964) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 98960341893136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 9298122893429356281928) (lf 138551150198940) (lf 138551150198940)) (node (lf 1621353597059760200) (lf 1062964968028889170) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162419) (lf 846770192460890148) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7231970447087142141994) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 9298140881439586730008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315480589) (lf 76972190040076) (lf 7315480589) (lf 7315480589)) (node (lf 16712114419) (lf 1098981670956531720) (lf 16712114419) (lf 16712114419))) (node (node (lf 10470137994) (lf 100060054863916) (lf 8707809062073997606972) (lf 10470137994)) (node (lf 31339638464533) (lf 1135009369000722476) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761433) (lf 882796792805621798) (lf 1761433) (lf 1761433)) (node (lf 68727329366109) (lf 8560054939110678544396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 1008919577168183374) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 7896107283534492270646) (lf 16711622809) (lf 16711622809)) (node (lf 1876131) (lf 1098983325056270396) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 6936741465019331723284) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 117653516058640) (lf 778273) (lf 778273)) (node (lf 581699) (lf 9298167939321234718810) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 1099005860212703327) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 882806686598234148) (lf 3440961) (lf 3440961)))) (node (node (node (lf 107762072780933) (lf 100066497314832) (lf 6936804531906789441586) (lf 107762072780933)) (node (lf 59927477723173) (lf 810733699129049116) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998051014) (lf 860290892853379092) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 115454895603720) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957193) (lf 109962102112302) (lf 8560235114981610897478) (lf 1140957193)) (node (lf 134702859460757) (lf 1135030259721961516) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278219) (lf 846770194809847850) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975724) (lf 8707691942095406694412) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 101715631349909) (lf 83565836697616) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150620029098) (lf 9150485882748046737466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 1098986074036666436) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 7231970434992514236436) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 1117010363385823248) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 105014500835336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484331) (lf 765693303332175880) (lf 16980484331) (lf 16980484331)) (node (lf 3277139) (lf 1062957271447273508) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 138549404860432) (lf 1098976173398655026) (lf 40133852274697)) (node (lf 30240126951443) (lf 8265042150715703230492) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512453668972421186) (lf 1098959680724262932) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710259417144) (lf 7748299120674179547148) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 1116992774085738550) (lf 9003074085033454960744) (lf 14161207443)) (node (lf 101717107957927) (lf 1117015860944044078) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 882810542271004722) (lf 6241869853) (lf 6241869853)) (node (lf 115457138689183988937637950) (lf 8560181039900245147660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 98959536521232) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 1135020364117164096) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 945866985240674378) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 1044916484390486036) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 1008889885857513496) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 6376095752) (lf 7047028807) (lf 7047028807)) (node (lf 1958121) (lf 108856349065224) (lf 1958121) (lf 1958121)) (node (lf 3162467) (lf 1099005860212703268) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 8707809049979369701414) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1008889885857677336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053955576127045770) (lf 860288693293219852) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 1044932977064558600) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 89620667170844) (lf 8707908139066776682552) (lf 13624369291)) (node (lf 33538930286643) (lf 1135006070465789996) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248573974) (lf 129749620613156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 7231871351402665394188) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268876933) (lf 927851487487967304) (lf 10268876933) (lf 10268876933)) (node (lf 35737953542169) (lf 9298059832039456702516) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 1098983324787834936) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 882786895388770324) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186381) (lf 1116991671687872528) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 9150593976835685220424) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 127556167467100) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 1044928579017981988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 9002857878166480322602) (lf 1409359877)) (node (lf 102266058326154) (lf 819740897712635932) (lf 102266058326154) (lf 102266058326154)) (node (lf 893021) (lf 1044957718492545036) (lf 893021) (lf 893021)) (node (lf 139104933028021) (lf 1044942872669356040) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140973579) (lf 4496818220) (lf 9003056046445689634876) (lf 1140973579)) (node (lf 64325524299813) (lf 136347495432236) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430052505) (lf 1004418176765280294) (lf 14430052505) (lf 14430052505)) (node (lf 114852675792889672658419772) (lf 6936777489418304241676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 8265069186607118663734) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 909834889686761540) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 6789203541226405904404) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 927851479636181008) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 105015977697340) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 666609712007053320) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 1044936275599491108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 109962102112272) (lf 846774592655032370) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 8264952078723155656732) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8781650092016033906830) (lf 1004411578487455764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 127550328897544) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 98966985769012) (lf 1044946171204436042) (lf 1543675923)) (node (lf 1098981675319574676) (lf 981884780365135918) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855819) (lf 1004411579963850794) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054703804) (lf 7453331359479384997900) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 828750302635278484) (lf 900803493189845008) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548349) (lf 8265105217603160948794) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 945864786217418822) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 8707709960891962720276) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 1135026961187029008) (lf 6509830173) (lf 6509830173)) (node (lf 113812943986823) (lf 105015977410568) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960527) (lf 891794094777597960) (lf 7449960527) (lf 7449960527)) (node (lf 3408215) (lf 1098987168514752548) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205143287027277830) (lf 107212584615960) (lf 7305757431078695960632) (lf 9740205143287027277830)) (node (lf 92484965266054652776169490) (lf 8265105201110486532124) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14698602707) (lf 105015306240036) (lf 14698602707) (lf 14698602707)) (node (lf 16712130745) (lf 9002677717688710758412) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 900822184887869498) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 7379517383576880857140) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057693) (lf 945860937054306354) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 8707773006888699510796) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 109955994976272) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1135026961187029056) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 122609103241290) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 9003056024455457079316) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 6715425574329711493144) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 129755190755336) (lf 4899512329) (lf 4899512329)) (node (lf 2105577) (lf 129749620129800) (lf 2105577) (lf 2105577)) (node (lf 3178857) (lf 6936741474914936373286) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 6936777505910978658346) (lf 1597573)) (node (lf 1515687) (lf 8265042148516679974936) (lf 1515687) (lf 1515687)) (node (lf 761931) (lf 882782499154460684) (lf 761931) (lf 761931)) (node (lf 66528306159669) (lf 101161244229640) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 24740957921293) (lf 1008895937198424092) (lf 8560172059089269456956) (lf 24740957921293)) (node (lf 33538661834773) (lf 981884780365135916) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650887) (lf 1004396186532397094) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 8707610877302113878028) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 1008916278633300040) (lf 12147990677) (lf 12147990677)) (node (lf 11511056563710617616408) (lf 8265123228703135580212) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 843843) (lf 1004411581171810364) (lf 843843) (lf 843843)) (node (lf 17249018081) (lf 81370034765844) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386137229) (lf 102258876825616) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 8265123242996786741326) (lf 1564855) (lf 1564855)) (node (lf 1908965) (lf 129749620613212) (lf 1908965) (lf 1908965)) (node (lf 3277113) (lf 846774590507466788) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 138549404860483) (lf 8707746001783609655338) (lf 2483134469)) (node (lf 1053944578863022218) (lf 963856087935975452) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241689613) (lf 1098983321835044876) (lf 6241689613) (lf 6241689613)) (node (lf 16443547829) (lf 945864778902454280) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301723147) (lf 117658683621420) (lf 8560199085085080240196) (lf 5301723147)) (node (lf 101716973740181) (lf 1117002666804314156) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040009) (lf 1062954526560845862) (lf 2040009) (lf 2040009)) (node (lf 114852675792886373586534460) (lf 9002812825677532119052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13745439023113) (lf 1008926176385433690) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 9298167919530025418806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 945863680263340100) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 801722103706828820) (lf 3375377) (lf 3375377))) (node (node (lf 1269911) (lf 1117002666804314128) (lf 1269911) (lf 1269911)) (node (lf 15369576645) (lf 127556167467103) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 846753699786227720) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 103360267517988) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79187223900077411688054791) (lf 117658683621392) (lf 7748515314347014651954) (lf 79187223900077411688054791)) (node (lf 61026049810471) (lf 8264979100320919928860) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510207049) (lf 105013293318164) (lf 6510207049) (lf 6510207049)) (node (lf 9150697582724241866934) (lf 1099005860212703240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422740499) (lf 981883685752750132) (lf 1062964968028864594) (lf 3422740499)) (node (lf 31339772796951) (lf 123151745286190) (lf 31339772796951) (lf 31339772796951)) (node (lf 999919527894007962) (lf 105014769713194) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056879) (lf 8707709956493916209164) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 1116976278524854288) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 9298276008120105762874) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 122608834805830) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8560172037099036901396) (lf 3359007) (lf 3359007))) (node (node (lf 4362346513) (lf 702645107706527768) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 108858027065352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13503516619794991923246) (lf 1062930883167813640) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3490139) (lf 115454895603748) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033271307) (lf 89620398735384) (lf 8707709980683172020280) (lf 5033271307)) (node (lf 102816619602099) (lf 98959536537644) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728709) (lf 107758515421220) (lf 1728709) (lf 1728709)) (node (lf 16712114361) (lf 828739301008506892) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182728842672787832836) (lf 1008908582051905594) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 7600896326860307644468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 1062954527366152242) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 9002956940865608237068) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 123151745122320) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570745373) (lf 7896134315027861192776) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 1062960569982378058) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 846767993437601828) (lf 3309867) (lf 3309867))) (node (node (lf 55528894341157) (lf 7896017195049270280216) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 134148203995144) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679219) (lf 828755793682972680) (lf 7852679219) (lf 7852679219)) (node (lf 3244397) (lf 9002812839971183280166) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 7231952432688632627242) (lf 1204363)) (node (lf 1400875) (lf 9150512885654113337368) (lf 1400875) (lf 1400875)) (node (lf 7315480645) (lf 945860934504169484) (lf 7315480645) (lf 7315480645)) (node (lf 13724918087124272316468) (lf 891816085010481160) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 80999653353768227677749252) (lf 4496670764) (lf 909830484996472892) (lf 80999653353768227677749252)) (node (lf 64324987412501) (lf 900822184887795756) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 1004403883113906214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 7231889365801174908940) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691192343) (lf 1117002671837872200) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 900819985864589366) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 103360469106748) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 6936723450620822208532) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228684) (lf 1116994970222805008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788228421268288241696) (lf 9298140915524447191126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 134155384815708) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 97862709297188) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 10939105296) (lf 1062942977796309034) (lf 4630814725)) (node (lf 33538124898317) (lf 819740897712652316) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 1004393986301149204) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 1098987168514752520) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 136350381572140) (lf 1062957271447470148) (lf 13892706443)) (node (lf 134702322573461) (lf 1135020364117164076) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101141145) (lf 860285396771553322) (lf 15101141145) (lf 15101141145)) (node (lf 141304224719085) (lf 7453313345080875483148) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598984) (lf 1117015865977405536) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393267) (lf 1135009369000771642) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315726437) (lf 1044942878508122180) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 7231952420594004721684) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 1117005965339246608) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 105013292728328) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 76971988058120) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 909834881834975268) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 123156241842192) (lf 7748524321546269409330) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1134992876326354972) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 598033) (lf 1062954525352886292) (lf 598033) (lf 598033)) (node (lf 66528306077753) (lf 6789068428839538032652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 837769597188259894) (lf 9003074072938827055186) (lf 10134659219)) (node (lf 65424633159703) (lf 1117002666804314158) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321755) (lf 1062972119015325738) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 882782498953134092) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 900805692213133328) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 1117002666804314176) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611204) (lf 1062972120894373958) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490079) (lf 909808494763917332) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 837753097467297816) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 115461539381256) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 97859890610184) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 127550328897572) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033517067) (lf 1008913529116033048) (lf 8560172056890246201400) (lf 5033517067)) (node (lf 102816619585683) (lf 109955994992684) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400341) (lf 111063492804644) (lf 16443400341) (lf 16443400341)) (node (lf 8389615731) (lf 909804095509135372) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931263069331460) (lf 109962102112320) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653868811560468630) (lf 927840484519837748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 882810542673657912) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 8707908114877520871436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237020685) (lf 109955994992656) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971869) (lf 9298086864632337252424) (lf 139100905971869) (lf 139100905971869)) (node (lf 15503777959) (lf 115461539463250) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 1062940778772611108) (lf 3359023) (lf 3359023))) (node (node (lf 10773348927598900822020) (lf 819738699360550936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1004384090159480844) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 93464662720520) (lf 16577896691) (lf 16577896691)) (node (lf 3178869) (lf 846767995585265702) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 8707755006783841157158) (lf 155655)) (node (lf 56628003266567) (lf 9297996766251510611992) (lf 56628003266567) (lf 56628003266567)) (node (lf 129206509461643) (lf 860280996711710732) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 882803388063301640) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 810737553593761820) (lf 1044936275599786040) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 927840484519739436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 14966030372) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 1098955282677268492) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147925139) (lf 136350381572160) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558553) (lf 8043681235024925491252) (lf 35737953558553) (lf 35737953558553)) (node (lf 8657838173) (lf 105015709237304) (lf 8657838173) (lf 8657838173)) (node (lf 8658034785) (lf 801722100888141844) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 900818886352863248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150149788) (lf 8265123239698251857992) (lf 138551150149788) (lf 138551150149788)) (node (lf 13282196222757368004680) (lf 1062972121699680338) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 882798990016725028) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 846770194608521258) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 9150593950447406153752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 761925) (lf 122604942491660) (lf 761925) (lf 761925)) (node (lf 16980549875) (lf 891820483057057800) (lf 16980549875) (lf 16980549875))) (node (node (lf 85771370446980) (lf 102265520603180) (lf 1044938474623041596) (lf 85771370446980)) (node (lf 64325255864357) (lf 109955995140140) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255881) (lf 1004410480183771174) (lf 15101255881) (lf 15101255881)) (node (lf 68727329366077) (lf 8707628891700623392780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282175639) (lf 1008919579315667022) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628740248) (lf 8265042165009354391606) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925351) (lf 891820491177246788) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 765693306687799316) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 123151745286160) (lf 188431) (lf 188431)) (node (lf 614467) (lf 9298276029010826690656) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1099008064269221996) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 891813885987192868) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 102265520603152) (lf 7453313365971596410930) (lf 1105927)) (node (lf 59926403915789) (lf 7379508363183486566428) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 882810540257738772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130791) (lf 1044950569250865160) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 123156241842222) (lf 8707809067571555745862) (lf 2214731785)) (node (lf 846777897163571348) (lf 1135043453861691436) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51133398278171) (lf 882810541734133802) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131196) (lf 9002839847275296391180) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805780629) (lf 810731499300257808) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 9298059835337991585850) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1098986069003329604) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 7453331363877431509012) (lf 3375385) (lf 3375385))) (node (node (lf 2214830105) (lf 1135024762163740688) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 122606686879752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 801722100888010760) (lf 16980484325) (lf 16980484325)) (node (lf 3293523) (lf 1098986069003108388) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9739988966106397196292) (lf 878287699444989976) (lf 9003056040948131495986) (lf 9739988966106397196292)) (node (lf 32439150206995) (lf 9150485866255372320796) (lf 32439150206995) (lf 32439150206995)) (node (lf 12470404365078690807826) (lf 105014500835364) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710125199416) (lf 666609716838957068) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1135043453861691438) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 882803389875388466) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 8707754992490189996044) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 100059182366736) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 981902372551442496) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 1004418179181199434) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1062930883168403476) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 1116976278525018136) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 14966030344) (lf 4899528713) (lf 4899528713)) (node (lf 17248919785) (lf 111055640756232) (lf 17248919785) (lf 17248919785)) (node (lf 3195235) (lf 1099008059235991588) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1062940778773053478) (lf 1138821)) (node (lf 12282290311) (lf 1116976278525181976) (lf 12282290311) (lf 12282290311)) (node (lf 1053962173196812426) (lf 860290892316508172) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224480056519836713138) (lf 1098976173398310920) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 900809546141335580) (lf 9003074058645175894072) (lf 13624500363)) (node (lf 31339638579237) (lf 837769590141796396) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 129757338239012) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 7305658327697637818380) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147957909) (lf 963880284506996808) (lf 12147957909) (lf 12147957909)) (node (lf 66524816023605) (lf 8265069185507607035956) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 882810542942093372) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 891794094777729044) (lf 2105597) (lf 2105597))) (node (node (lf 88521223348365) (lf 100059853537296) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 9298167929425630068808) (lf 516151) (lf 516151)) (node (lf 15638257865) (lf 127550328922204) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 1062942977795899428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 7453367404769078444074) (lf 2483101701)) (node (lf 128655344099490) (lf 837755296490553372) (lf 128655344099490) (lf 128655344099490)) (node (lf 761869) (lf 1062954524816015372) (lf 761869) (lf 761869)) (node (lf 16712114405) (lf 1062957271447273480) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 109962102112300) (lf 9003074060844199149628) (lf 3154255887)) (node (lf 64325524299797) (lf 138546787123244) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843401) (lf 105014501277734) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658288700) (lf 7231925394598193938444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 1008923977362178134) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 8043744286519220420662) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 909834883244310596) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 6936777493816350752788) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 963880277192015888) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 107764958093380) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 76968229961736) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 1062950674377408548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 109955995164688) (lf 8560136024794692288562) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 9297969746852769595420) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 647241) (lf 909832138022010900) (lf 647241) (lf 647241)) (node (lf 16577781975) (lf 129749620588552) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 107214463828020) (lf 1062960569982353482) (lf 1812111379)) (node (lf 1098981675520925844) (lf 1008906378532012078) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 120410684874907) (lf 1004413778987139114) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204256956) (lf 7748479264659274694668) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1269787) (lf 927825091356721168) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 8265123232001670463546) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 1004418178912763974) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 9002857866071852417044) (lf 3391773) (lf 3391773))) (node (node (lf 2214797329) (lf 1117015860944044048) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 107764957872136) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960495) (lf 909808493555515400) (lf 7449960495) (lf 7449960495)) (node (lf 3424599) (lf 111056849027108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277828) (lf 878300893584719896) (lf 7453331383668640809016) (lf 9740205143287027277828)) (node (lf 92487031319406406334308386) (lf 8265123215508996046876) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16309248211) (lf 105015708942372) (lf 16309248211) (lf 16309248211)) (node (lf 17249018101) (lf 747674506507878412) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220629) (lf 927843788759089210) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9150404814656219037748) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 105015306584114) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 945832893736435724) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 113254932512784) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 1117015860944044096) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577798375) (lf 1044946177043005514) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 9003074038853966594068) (lf 3211559) (lf 3211559))) (node (node (lf 1400995) (lf 810731500105793560) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 129749620613128) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753462198504) (lf 134148203511816) (lf 140753462198504) (lf 140753462198504)) (node (lf 3211625) (lf 7231889380094826070054) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 801734198334734378) (lf 1138823)) (node (lf 1908903) (lf 9150485864056349065240) (lf 1908903) (lf 1908903)) (node (lf 893003) (lf 1004411577950584844) (lf 893003) (lf 893003)) (node (lf 68727597867061) (lf 1044936275599491080) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946296333) (lf 1008913529384468508) (lf 8707746011679214305340) (lf 1946296333)) (node (lf 64325524299827) (lf 1008906378532012076) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430036119) (lf 860285396503117862) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 6567806579146423091212) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 1008916274136809539) (lf 12147925125) (lf 12147925125)) (node (lf 11511308765289750364184) (lf 9298140896832749518900) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 843811) (lf 1004413780195098684) (lf 843811) (lf 843811)) (node (lf 2105569) (lf 1044916484390027284) (lf 2105569) (lf 2105569))) (node (node (lf 6936696433977169445004) (lf 900822184887795728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 70922862534689) (lf 9150593980134220103758) (lf 70922862534689) (lf 70922862534689)) (node (lf 16712016073) (lf 129757338239068) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 882803388063301668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 89620398407696) (lf 8707755008982864412714) (lf 4630618117)) (node (lf 33538124898341) (lf 1008892084880769052) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315431437) (lf 1098955282677751820) (lf 7315431437) (lf 7315431437)) (node (lf 9298276040563618513076) (lf 108857825738760) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154239495) (lf 119857706909740) (lf 8707773037675025088580) (lf 3154239495)) (node (lf 134702591025331) (lf 1135017065582231596) (lf 134702591025331) (lf 134702591025331)) (node (lf 1646745) (lf 1062972118746890278) (lf 1646745) (lf 1646745)) (node (lf 139105067245805) (lf 6936804511016068513804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 18143619751945) (lf 1117012567442522202) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 900822184887844922) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 107764958068804) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 8560090972305744085012) (lf 3408145) (lf 3408145))) (node (node (lf 1269903) (lf 1135017065582231568) (lf 1269903) (lf 1269903)) (node (lf 13490495621) (lf 105012755791880) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 882782497342062600) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 1044938474622779428) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 117660831105040) (lf 882803389674061874) (lf 11208351879)) (node (lf 61026049777679) (lf 9297996768450533867548) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302198289) (lf 81370236551188) (lf 5302198289) (lf 5302198289)) (node (lf 2039929) (lf 1099008059235991560) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 1008905283517022260) (lf 1098993765584699474) (lf 5570224147)) (node (lf 31339772698647) (lf 138546787123246) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967331868826) (lf 122606955757610) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056863) (lf 9002857861673805905932) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 85764859985936) (lf 3959644171) (lf 3959644171)) (node (lf 33539064504365) (lf 927851479636181056) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 1044943978019749958) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 8707745989688981749780) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 702645109048705048) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 122608834625544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958123) (lf 1098959680723648520) (lf 1958123) (lf 1958123)) (node (lf 3293533) (lf 1044950569250865188) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2885804043) (lf 107212584779800) (lf 9002857885863061717048) (lf 2885804043)) (node (lf 100617462112403) (lf 100059182383148) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007251) (lf 108864469516324) (lf 2007251) (lf 2007251)) (node (lf 17249018041) (lf 846753699786424332) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182836931263069331474) (lf 1008913531397734458) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9076653869361651925158) (lf 8264979113515059462196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 1062972119552196658) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1044912086343974924) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 136347495268368) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399665309) (lf 8043708267617806041160) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911015) (lf 1062972121162809418) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 882796790993436708) (lf 3375405) (lf 3375405))) (node (node (lf 10773132750418740527108) (lf 8264952076524132401176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638012103) (lf 134155384815624) (lf 15638012103) (lf 15638012103)) (node (lf 7986896947) (lf 846770192460890120) (lf 7986896947) (lf 7986896947)) (node (lf 3211631) (lf 7231970444888118886438) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 828755796099006506) (lf 1335435)) (node (lf 32438747504683) (lf 8043744270026546003992) (lf 32438747504683) (lf 32438747504683)) (node (lf 5033730061) (lf 945832893937762316) (lf 5033730061) (lf 5033730061)) (node (lf 13724936101522781798452) (lf 103360267517960) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85771370446980) (lf 98966985670700) (lf 8560199080687033729084) (lf 85771370446980)) (node (lf 33538930286629) (lf 927843783054671916) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843415) (lf 860290894061338662) (lf 1843415) (lf 1843415)) (node (lf 68727732084829) (lf 7305676342096147333132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838675991) (lf 1135017068199903304) (lf 5838675991) (lf 5838675991)) (node (lf 16711622839) (lf 1008906378532094006) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 122608163717180) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 747678908178284564) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 1135009369000722448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601568) (lf 9150593984532266614870) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449976939) (lf 1062977068226936936) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 1044932977064558628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 10939121680) (lf 1098971775352143914) (lf 10000375941)) (node (lf 59927477723179) (lf 900805692213280796) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717255) (lf 860280997248581652) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 111056849027080) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 136347495456812) (lf 1098986069003305028) (lf 13892706439)) (node (lf 103916265447573) (lf 1008923970718318636) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711753881) (lf 801734198536060970) (lf 16711753881) (lf 16711753881)) (node (lf 141304224719037) (lf 7748461250260765179916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715094462613) (lf 1135030262339436640) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399583387) (lf 7600959380553625829434) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 1044942872669577284) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 7453313349478921994260) (lf 3195157) (lf 3195157))) (node (node (lf 1564823) (lf 1135020364117164048) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 81370235961352) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501035) (lf 1044912086343319560) (lf 8389501035) (lf 8389501035)) (node (lf 3293511) (lf 945863679390810148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 123158389325840) (lf 9002902918560800620594) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 7600959364060951412764) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794641) (lf 1062930883168428052) (lf 794641) (lf 794641)) (node (lf 113643749955258445950943288) (lf 6936642381429482881036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 100066497396790) (lf 1062977062656868444) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1135017065582231598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 1098983323848310826) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 8560172032700990390284) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 927827290380009488) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 1135017065582231616) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 1098987173548294214) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 9002920916466635718676) (lf 3522847) (lf 3522847))) (node (node (lf 15100813465) (lf 83567179038744) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 115455096930312) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 101158828146696) (lf 16040911055) (lf 16040911055)) (node (lf 3440993) (lf 129749620588580) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597722763) (lf 1116982327987077144) (lf 8707746009480191049784) (lf 9597722763)) (node (lf 133603213631667) (lf 819754091852234796) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007237) (lf 122609103093796) (lf 2007237) (lf 2007237)) (node (lf 8389615723) (lf 945832893064970252) (lf 8389615723) (lf 8389615723))) (node (node (lf 86321931657363) (lf 113260637044800) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 1008905279020466228) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 882806688410271800) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 9003056020057410568204) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 119852807602192) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332548252) (lf 8043744296414825070664) (lf 103916332548252) (lf 103916332548252)) (node (lf 9076870068535266164902) (lf 115455097012306) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 1098969576328445988) (lf 3408175) (lf 3408175))) (node (node (lf 88255274414894044026257412) (lf 7379517368183718068248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6107553867) (lf 105012755988492) (lf 6107553867) (lf 6107553867)) (node (lf 16846332147) (lf 1044928579017981960) (lf 16846332147) (lf 16846332147)) (node (lf 3195253) (lf 8707709970787567370278) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 9002902911963730853926) (lf 155659)) (node (lf 10847144912193109418018) (lf 900803493190172696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053962173398212802) (lf 765688908842614796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 945853783786012680) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 878300893853155356) (lf 1062950674377703480) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 963869282075574316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672326) (lf 127556167467044) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599019) (lf 6272640659568023879692) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339658901) (lf 136352529055808) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023607) (lf 8265042163909842763828) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 122607895281720) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 828743699055018004) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 927840484519739408) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 9150566955237920948296) (lf 1564735) (lf 1564735)) (node (lf 1621361843598311496) (lf 1098993770618060882) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3277107) (lf 891806189405683748) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3441023) (lf 8560136020396645777450) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 9298167903037351002136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 892997) (lf 1044940126306500620) (lf 892997) (lf 892997)) (node (lf 16443662517) (lf 909834881834975240) (lf 16443662517) (lf 16443662517))) (node (node (lf 10470137988) (lf 102259078152236) (lf 1062952873400959036) (lf 10470137988)) (node (lf 64325255864341) (lf 113254932676652) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950551) (lf 1004413778718703654) (lf 16711950551) (lf 16711950551)) (node (lf 68727329235005) (lf 9002776796880513089548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429659287) (lf 1117005970372755534) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 9150485880549023481910) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 891820484734795844) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8707628896098669903892) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 136347495432208) (lf 778263) (lf 778263)) (node (lf 680003) (lf 105012756471820) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1099008059235991647) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 909828284765110308) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 10939269136) (lf 9002839868166017318962) (lf 1006706695)) (node (lf 59927477723149) (lf 7600869292068403839004) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 882786897200971796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130743) (lf 1062964968028782600) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 123158389325870) (lf 1062958370959097926) (lf 10035172900632860393480)) (node (lf 1098981675520925874) (lf 900818886352863278) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626072694811) (lf 882798991828877354) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 7231970430594467725324) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393365) (lf 819738698689216528) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 9298086856935755857978) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 909835989198389318) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 846758099980615700) (lf 3424537) (lf 3424537))) (node (node (lf 2214830097) (lf 1008926169741606928) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 105014769303560) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554371817700) (lf 846758097832804360) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342675) (lf 1044943972181000228) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205138888510980100) (lf 89620398571544) (lf 9003074055346641010738) (lf 9740205138888510980100)) (node (lf 32439284424723) (lf 9298059818845317169180) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 122606686879780) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130805) (lf 8559955859918876213260) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161240211) (lf 102265520652346) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 6863008549512073887796) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389402717) (lf 891817741525762098) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 7748542315054057996300) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 102258474057744) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 1008923970718318656) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927719) (lf 111063492952138) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 1098959680724238356) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 1134990677302935576) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 127556167467016) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941737) (lf 6174310408) (lf 1941737) (lf 1941737)) (node (lf 3309923) (lf 6567806593440074252326) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 9003074048749571244070) (lf 1204357)) (node (lf 15503646887) (lf 7600959361861928157208) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 846753702135431180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 846777889042399240) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 927831143905607708) (lf 7453367414664683094076) (lf 1155085)) (node (lf 64325255864371) (lf 100059853537324) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650899) (lf 134153237332004) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 747674510131773452) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 981894680869027912) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119897) (lf 8265105214304626065460) (lf 66524279119897) (lf 66524279119897)) (node (lf 827459) (lf 882808887433527356) (lf 827459) (lf 827459)) (node (lf 17249050849) (lf 909808493555646484) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914654638229) (lf 900819985864507408) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 9298276015816687157320) (lf 516143) (lf 516143)) (node (lf 1908967) (lf 127558314950748) (lf 1908967) (lf 1908967)) (node (lf 3506487) (lf 1098971775351734308) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 10939293712) (lf 882798991627550762) (lf 4630585349)) (node (lf 128654337392778) (lf 85766202294300) (lf 128654337392778) (lf 128654337392778)) (node (lf 892941) (lf 1062926485121916940) (lf 892941) (lf 892941)) (node (lf 16980549861) (lf 1098986069003108360) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 109964249595948) (lf 8560181070686570725444) (lf 5301739535)) (node (lf 64324987297813) (lf 927851479636181036) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040033) (lf 122606687322150) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672121417788) (lf 7748434228663000907788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7896026202252887867526) (lf 1117010368419266646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94902964506261946789871642) (lf 8265123229802647207990) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925315) (lf 1004413780731969604) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 7231925398996240449556) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 981894675969933328) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 122608834625599) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 765688905285599240) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 1098979471933243428) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 109964249595920) (lf 9002857882564526833714) (lf 4764852231)) (node (lf 11068532865973856010252) (lf 837755296893321244) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 794703) (lf 1004413777510744084) (lf 794703) (lf 794703)) (node (lf 16577781943) (lf 134148203970568) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 900827139937992756) (lf 8707908148962381332554) (lf 3422724115)) (node (lf 1499191) (lf 900822184887795758) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 945860936517435434) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 846753701934104588) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 963853888912556048) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 9150593969139103825978) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 108864469696582) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 7453367392674450538516) (lf 3490077) (lf 3490077))) (node (node (lf 4362346521) (lf 1135030259721961488) (lf 4362346521) (lf 4362346521)) (node (lf 118211393151111) (lf 107758515421192) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 81370034634760) (lf 7449927727) (lf 7449927727)) (node (lf 3490135) (lf 1044946171204288548) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 819744752580083736) (lf 7748479288848530505784) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 9298140883638609985564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698569875) (lf 105015977410596) (lf 14698569875) (lf 14698569875)) (node (lf 141303956283577) (lf 765688905285795852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29138736029715) (lf 963872585778118714) (lf 29138736029715) (lf 29138736029715)) (node (lf 135801968418983) (lf 837768491032854580) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861148) (lf 122607492628530) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 8560235083095773691916) (lf 2056431) (lf 2056431))) (node (node (lf 33537051025429) (lf 117653515894800) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 1135030259721961536) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 1044957722653294666) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 765703198936973348) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 7379508360984463310872) (lf 1466531) (lf 1466531)) (node (lf 7047028745) (lf 134148203733000) (lf 7047028745) (lf 7047028745)) (node (lf 1990771) (lf 846767993437601800) (lf 1990771) (lf 1990771)) (node (lf 3309929) (lf 8707628905994274553894) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 9002812842170206535722) (lf 1204359)) (node (lf 1908921) (lf 9298059816646293913624) (lf 1908921) (lf 1908921)) (node (lf 614413) (lf 909832137485139980) (lf 614413) (lf 614413)) (node (lf 13724936103172250681444) (lf 1062950674377408520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3020038157) (lf 1116982328255512604) (lf 9002893916859104002108) (lf 3020038157)) (node (lf 29140480991253) (lf 1116992771199516716) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 1004400584578973734) (lf 16577650839) (lf 16577650839)) (node (lf 9298289549712696230074) (lf 6789167508031340363788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6641530511650192507012) (lf 1008916280780783688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 9150593965840568942644) (lf 12416639157) (lf 12416639157)) (node (lf 942187) (lf 945860937725395004) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 1062930883167944724) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 963872580610506768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238779568160) (lf 8265123247394833252438) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2040041) (lf 134153237332060) (lf 2040041) (lf 2040041)) (node (lf 3391803) (lf 891810587452260388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 107212584452112) (lf 8707773023381373927466) (lf 2483200005)) (node (lf 24741897609229) (lf 1116978477548273692) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315628045) (lf 105013292859412) (lf 7315628045) (lf 7315628045)) (node (lf 2023543) (lf 1044943972181000200) (lf 2023543) (lf 2023543))) (node (node (lf 5301723143) (lf 123156241842220) (lf 945863680062013508) (lf 5301723143)) (node (lf 103915996995733) (lf 1008919572671741996) (lf 103915996995733) (lf 103915996995733)) (node (lf 2039961) (lf 1098983323579875366) (lf 2039961) (lf 2039961)) (node (lf 139105067245757) (lf 7231952416195958210572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31337759285257) (lf 1135026963804553306) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 927843783054721082) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 107758515617860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 9002812830075578630164) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 963883575726948368) (lf 1564827) (lf 1564827)) (node (lf 15369543813) (lf 76972189384712) (lf 15369543813) (lf 15369543813)) (node (lf 15772246187) (lf 891789696731021320) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1062952873400696868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 119857706909712) (lf 8560172053591711318066) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 900805692213428252) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510206993) (lf 122605479362580) (lf 6510206993) (lf 6510206993)) (node (lf 66528440393833) (lf 666609713080860684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570256915) (lf 1008913530995081268) (lf 8707908153360427843666) (lf 5570256915)) (node (lf 30239992635415) (lf 927851479636181038) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331803290) (lf 1044940128319766570) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007735) (lf 7305793435686459179020) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 810733698323546128) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 963880277192015936) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676933) (lf 1062958376529264710) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 9002893894868871446548) (lf 3440927) (lf 3440927))) (node (node (lf 6510092321) (lf 810731499300421656) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 111063492804616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958119) (lf 91262015537160) (lf 1958119) (lf 1958119)) (node (lf 3318163) (lf 1062964968028782628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 900827138058944536) (lf 7453367412465659838520) (lf 5033287691)) (node (lf 133602945179827) (lf 102258474074156) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728661) (lf 108858027065380) (lf 1728661) (lf 1728661)) (node (lf 9445854497302812360888) (lf 882782497342259212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836929063844724740) (lf 1116994973108994106) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 9297996781644673400884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 1098983324385181746) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1062926485121892364) (lf 1958111) (lf 1958111))) (node (node (lf 33537319477261) (lf 138546786959376) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 8265069196502723313736) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 891803990382395428) (lf 3391789) (lf 3391789))) (node (node (lf 10773348927599370608674) (lf 9150395792063801491480) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15638012101) (lf 860268902083624972) (lf 15638012101) (lf 15638012101)) (node (lf 8255332435) (lf 882798990016725000) (lf 8255332435) (lf 8255332435)) (node (lf 3285391) (lf 7305757421183091310630) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 8707691958588081111082) (lf 1597579)) (node (lf 25841543503883) (lf 8265105198911463276568) (lf 25841543503883) (lf 25841543503883)) (node (lf 7315628107) (lf 76971988475916) (lf 7315628107) (lf 7315628107)) (node (lf 13724936103172250566708) (lf 1044938474622779400) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 85771370446980) (lf 98960543219756) (lf 9002920938456868274236) (lf 85771370446980)) (node (lf 33538930286613) (lf 1008908577555300396) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761481) (lf 1004406082137194534) (lf 1761481) (lf 1761481)) (node (lf 68727732084797) (lf 7453250294686092181516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691175955) (lf 963883583041880142) (lf 3691175955) (lf 3691175955)) (node (lf 12416622745) (lf 1116992771199598646) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 1044940129527726140) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 9002758786880050085908) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413179532) (lf 109955995140112) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11806492703664705568800) (lf 9298167937122211463254) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 1062977070374420584) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 1098976173398310948) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 98966985670672) (lf 8707908131370195288106) (lf 13221601413)) (node (lf 59926403964941) (lf 6715425576528734748700) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 860285395295158292) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798679) (lf 1062960569982205960) (lf 7986798679) (lf 7986798679))) (node (node (lf 113259295359110) (lf 136352529055788) (lf 8707908145663846449220) (lf 113259295359110)) (node (lf 134702859493557) (lf 1135026961187029036) (lf 134702859493557) (lf 134702859493557)) (node (lf 1117015867253129368) (lf 828755796300333098) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224653501) (lf 828739303424589836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893333) (lf 1135043456478969976) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 7896107285733515526202) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 1062957277017636932) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 828743701471100948) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 981902372551442448) (lf 1564815) (lf 1564815)) (node (lf 56630687883271) (lf 122605478772744) (lf 56630687883271) (lf 56630687883271)) (node (lf 8389500973) (lf 1062926485121237000) (lf 8389500973) (lf 8389500973)) (node (lf 3162451) (lf 107758314094628) (lf 3162451) (lf 3162451)))) (node (node (node (lf 891803995751956615) (lf 136350381572112) (lf 9002920932959310135346) (lf 891803995751956615)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 6510157841) (lf 1062972117538930708) (lf 6510157841) (lf 6510157841)) (node (lf 13872528070710259515448) (lf 7231790286609372577804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013707411) (lf 900819991971561526) (lf 1099005860212703324) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1008919572671741998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 860288695843356722) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 8707745985290935238668) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 963856087935844368) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1008919572671742016) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 1098987168514957382) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 945837291782946836) (lf 3178789) (lf 3178789))) (node (node (lf 123156108116120) (lf 900803493190008856) (lf 123156108116120) (lf 123156108116120)) (node (lf 57729259987013) (lf 6174531592) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960233) (lf 103358119837704) (lf 16040960233) (lf 16040960233)) (node (lf 3490145) (lf 134148203970596) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10403029131) (lf 1116999920173121560) (lf 8707755016679445807160) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 837768490630152236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1613973) (lf 115461539381284) (lf 1613973) (lf 1613973)) (node (lf 8389615707) (lf 76971988254732) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876947) (lf 113262784528448) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558581) (lf 1116991671687970868) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 9003074034455920082956) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 136347495284752) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198964) (lf 8265105225299742343240) (lf 138551150198964) (lf 138551150198964)) (node (lf 1908841) (lf 122609640112210) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 801734195516096548) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 8264961083723387158552) (lf 1368103) (lf 1368103)) (node (lf 7181393995) (lf 76972189581324) (lf 7181393995) (lf 7181393995)) (node (lf 16443662547) (lf 1062942977795899400) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 9002857875967457067046) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p27157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dda3f1c8230fc51c9641187248f93208c3e4479590461e523c5c8230f151fde3fb87fe8f271fdc3c94731900a1cc22e9c8130ba51e4640987908ebb20443ae471790221c5a3dfc8110f7d1b8e41486e28feb20b437147e9904a1b8a3f3c82b0dc51f9641386e28fc7208437145d38fea174a28cc7e50a311d763f185188eb71fa428c47598fce14620d4c75b03511d5e3ac81a88ea71d740d447298eae06a2392c7530351014e394805280131c9400447238e46002238fc71f00111c6e38d80088e2f1c5c004432f87160cba199c38b06650cd61c58334890f13dc243448989ee1222245c4f7091511a61d384688a0f13cc283518783da461a8bfc4fd22fd45e60eb9178a2e70e448b9510589fa44128b0c39122c144f6384913ca2bf16948af5149875a45228a5c3ad2295453e305914ea2870eb48a1511f8a8e447a88dc1ef223544ee1c5913aa28b0eb48a25133875244ca887c3a9221d450627e914088971404225422b83da08aa117c1ed045d46760f6822c87730ea41dc44d189fa1342207c3ad081d10261d68408880f0eb420344458a021112221c50108851126280844885eb0e4c17a42f987260be217dc39305f50d261c8834886870e441a1434187220d02108c1eb042109fe0f7827e850707bc1414471875e11c21ebc3ab07ad126e27f849a85e70e4c17942f787260bda143c1ef050d0a060f78280850b07bc142423383da08ca1ecc3ab07b10f561d583d487a30eac1e843d387560f4a205c3ad081510361d6840c89b313f426c44d589fa1352269c4fd09a5135e27e84d6a1f30eb487c450989f614228bec3ab22f908c60f68230833f07bc0cf45e5872617928a8c0cf04de454407c519b8fba1d1e40587468eab1d540d4519980720ec28cbc0f9232b455c1d851938a4e18d23c7c78f0f9f1f843e7478d90161e328c8c15d0329463e30d918d8762462e3d98800a313033c8b45187810a08ba8c2c7411001460e2bc85710ced46062e185c50a6d45fe0b39104a2fb01742bd83d8a2f707bc3458685050d0ec61d083b0a2f313cc3848506a2ef1a24363517583920d440a781828ea31eac3a84f1d83ae3c728b9c68b068545c62eb85d50a6d45be1c9812505e545b63ee8809901620228b5d16b22da05f40bf8daaa2db373c0bc8dbaa2d7371c6d9817b1c3945a61d0803901ee455c1d84f1d89e61c24283913f07393a3e78e8e8f02f23fea1a2c3910689459e0d581b3029545968b181d9036606622bac5790aea1bea137c1e904dd458e0ec814aa2c31a2c1a251378e1a44da858c0690e5b1fbc393c7d70e5917d6056825c8ad315a42fa82d90a32082c39387e8868f0e441a34aff87221a2c1a342318b6e02341184aed8dfe1854356422383ce01c411149fb83ce01c411349f787da14fc1d849ed885a10a420b90b093d727ec4f589ed15d20c4457649ed860a0c2457f49eb93f627dc4f5830713d9457e0f3807b044d1ece3eb87b2a2bb034401b82af222e444407b47418fae1d028adc5eb0bc61bea8acc5550d8218d28abc7b50e871e743a151558e060e6a8a9c5470b42079c038911f044a1dc43af51518e761e0e4088782a29f03a423842df871a0b7a8a6c72b0f5d44f61c4913ca297020c204514982be056c20451478f3e1dee411877a8e9b20643a640a78d0e1a1429b40a38146003405351458106102a8a1c08308194506346846d09a944fe3d387df8fc21f7a89ec1d7073d44ee3418157066544e61c88693226f175437d513589fa0e4434a86faa26701041dc419f8c1603a4141419d833a06ac0cf51318536033c07c512f8a8207ea896c1f92257019c894c7610e57204c39551278f5a0ec2892c68b0df5448e38686c2a2431a8c30e511f83c600cc12281fc8fe720143f9511d85561a9430e47218e421ffc30e45e58ca204b417b45df8bca177c37d511b8c121a54142511981a203e288bc54b055e07f288ac3a70be20344234511381f244463b2873f8fee1cfa887c03f0771443608e863b221704ec33191098e921f844065107871a046c31e82e10cc61e2c4118806a20b1a2426a4143875a441209ec13d0286045a09ec0db038204f408b51058b6e023420540dd810208ba06dc0dd01b607023f6c5850ed71fb43b546cd847a3e22365c6cb0dca1b3287ec05b00491ef60f782bb21f91dbe09283190295111e28084468e4f1c9c3b747b78fae1ef238cc7190f6d440e3db87ed90221faa3b8c8110ee11f0e39087c28f73158c1e1471d8e3a1fb23c3c7210f0d1e1638e87b88edb1db44098784a203204c3b650ff90221daa39bc7f90e6d2c7e095812900492836344815f09a90e761c4839c9403024c06349fb94022834187830313f528365008b1f06022832500c30d05fe0c2c50050fd81be180414150fb835a06cc0cd50f982b6057c20650f7835e06d40cd50f1a1120aac7d450efa1de3b4c21990a6a1df10d42188ece83f3078c0fc427d83d6149c13e82109f233e4487890eea1eb3aac73a82991da943c68788fb9051a413a7c8cf9105420a2c14e8f9ea1e71bac372815d068943c614782a51f2543be8778f91a1e20a541558f90a1e33ebc1489046a1df3e84821829920e943b622c845b089a26e2875c30b061a21fa874c05500b20702873d0e721d200a40168e56a1d3439c6e080331b55439e0158031006e36b2872c1d70735) (q (ReplayFast.packedGroup 6 0x11cc23e847f195232dc61c80d10a96498e01b80f7222207ea92fc54d007607ec3b387b317860fac8dec03b237949762b783d68ce332641c989eb24ba19c410c525d993232dc92e8c3924be00ec930c47f1941497e64c8cb7072627ac9288c950be6152c32a925aa4bb0e4c4f59251192a17cc2a58655006e496e92b81faa4a30e441c9828104fe486430080c9187232dc15780370a9607ec3b387650e821fdc07b92510262195419289eb193149660fe92578c3649563fb8764a4a71b041bf525187220e4c14085ef0c02186c65b524f87220e4c06480cf04fe3252926c3651015492e1c586810fc549263c5879ea3d318248f452479306117457e52458d021aba921c03703e9490631d811d091548fe0349129a25207ea87ec1c101c643f23a4c63b023a1c140e881390e8a1d243e4880d0916198c1dd857f07f148f60b4869509a9468e8d1839ea477053c3408332a473193c17d46418c82048c1705237823a18ec2444b1f89da2c7a91ac7690eb548ce12f860f059546f62a683b0963f0d7c8de4275963e009413a82f6a4630c2408d863d05c148be096849aa1df074409d40e78c76197a071c0e701c60702537c4e709d2136c53750e5a1de42424e6c1cf06ca1c0c185839a8d07439434189cca1cb1174872522d8e0619fc27091d4a4570e440ae81c0a3ff02f42ec91fea45305741a351f380c647d213ec27d23e52c5e58b87a2a40b08bc2ed9204a3770d3c10e91ba81b7063c06d51f1851248647c851b78f2e1e828d0c081139316b4117499ba28e096a4bfc37923e11de60eb91a082171de4915810b0d07113c4dd410b8ef248ac4d3870d0bb2042c2f6859908b226ca085c5d90a02075c4bf89750e1a16ec2e1810b233a266c10e834f049646843d387a10f3a1ddc126808f085a105c916922913921a0c8db522d86f61ae4360898b19a640f437d82af05323c9480a80df0c0a0a12915c45d0ef148a62808a0d22ee11ec0ce410b8d160de40854779961227345b6845b171616643bc90e588a22e523bccb0915c602b40e98ac10e1a17642f685bb0b86025c3bc8775169e1a2c085c15d15fe042c872822e8eeb08741a787748ef30d2c1bc8b4f043a1dd612687750ef21dec3d2825b0da60e72913d227139a2e5422a8b8aa44f489c4dd84531365489e22f845716f14896227845d08b226aa911c15d22c1488617f8990821706d48c3834681ff03fc08580248307060c0b1827ea43f155431a521b8096082a0c1c19f24360a02078c0f1038a060a90ec67f0d5d486e30484d4a433037c13f521788e2120a90ac46b0dda1352909c6e50dd2484626b920f836a111a3a8c751030946f60a78681237a0612906c04b0aca2802905c71d0f5d47ae1c891eaa4131d1c903c7a3073d48162db8446a4071c3c28452018f9a1f728ffc3cb089147f60ed91daa3f71e7426451f9873a06148fbc74f0f4d47268e483b082b705640ad8024a3eb046c09d51f385da0a0a8f8c15d15fd47be37386ed0d9147b632486faa3d71a3c1a291e98c0a1bea8f3c5d104b547962c291e38e3a1d82349c693068d478634486c8a3bf1c5c3af81fca35f0dac8d751dd829e1a0419a51db8e2a14228ecc5ad2339475e38191d5873a474e35791d18ffe1e828e7c21d066947363f28b178f9a122a584c70f226d262e8e68b171316116c58451cd88ba262a8e5c599105547263b487b4a38f06ec0a551c5873644c409d51c38c82048c24551c1824a0bda8dfc03d013d1d563a68754a37b1abc3a8c751103d46ee0ab8683066946963bd8795234a096a8dcc6250d8546de0ab84c8a36b049417c51b3879214da8d8c11d027546be381839ca35b057c26b51ab8af60f5a584c4ad161146a60ec8109032d469e0b4869509ad469636c8334a3471ce43d3424b83ae1c241ce87a10eee0924217824a849f0e7412787790f494686384839ca33f05440c2518f829e06128aec0830149455634484d6a2a71b3c1ce513783b61422898c7490f4d44be24e83d6a25b174412e51278f861ec238fc7f70e3d448628386af0ffe1f6a88ec7ff0d5d445e3d98758a20f0214872c08d088d280639187588fcf06a43f349f78bb21122416c549231d20ae2ec85ec90531c042758506904f03a43058284904b1524893456983ca15a2411c02d2259208618491069033150c89048178a964472409c1c71401204601789f68d0f1a1c89b422d83d608b22fac38f0be9202e1c49154900b078c8ae47f9848a454a3dcc3a30f711f8601b91168faf078c89747d3807244c206ec1ed01b909ae0f4826a83eb078c0fa439f87120e7a12dc38f04b5089e0f38226844b079c11243c187460f021e2c3a307890b861c682e084170794105420783ca081a104c1e5041109761c7825c84af0e3c12b42dd871a0b72198c38b066109661c7825883f7078c0fd41f783c607da0fec1e303f909c60f4827084db07a413647ab871243921cdc38907350e661c48398872f0e241cb4467874e119a1e1c3a30785118e1d3846288cb0e9c23244c989ea13223a9c7ab0ea51ea63d587a883531f840d4474f8fc21d3a3cec7e10fa51ce63f087388e931f843a440098f3a00223b4c79d0ed11cbe3ce872e8e471f5c39147d58fae1f523e2c7d70f89014e3fc80528eff1fe43bf47798ff21de23e6c80b0f991ffe40c88168f2f20643cb47779032) (ReplayFast.packedGroup 6 0xf7c8e445bda52a16f414492b319923254643829919e1325614492b324c2339c63a8c8918d617cc64a4ce785124acc14c82a50426337a664cc710532338a2ded29524c216f46928d3b18e2158c5e683e7005a07ec3b0871d0b0a196c1098cfa8b7b4a5493085bd0be64a6c6738c751aae4a749308d5708364a845eb85a11ae23322673d29b19ce322492a8bea99cf4a6c2f992ab192b2f042b181e90742106c63d8d7118d2168494b87588b7b4a5493085bd1aaa321c01d92a703f516f61d09261192a31d46738d5703c600ec3058d4b0be207ec3af87670eca1ecc3fb88110c3a4a8c2de875c992b0f7c95c8c951912445e01d92a8992b182c1ef856307420e441c992ab18fe17c464a82110a4a149c143801b01be08cc61b8c690072079c2d09117076132561ef83a107220e4c0228015002e0a1c5e0852d102208cc3d68c6903ce3252955c03b07be4aa68e481faa52b49841c88393252a4aa495592b9255a005c14386011a864ade2138da4a55b4adc14492b924c20e441c982110a4e0a1c06f92bb1a86349463892ad188a0ad40fb803719f61d9c3938bcd009a04dc03452bb87220e4c1088527050e037c06482892576323c61b82b522d231b409b8bc0a57700ec8e487d6a5734ad467152b7a5624acc95ac42719e54ace1c88393050209fc293801704214ac61c883931a86326467152af87220e4c6738c991ab94ab61c883931a8631c469f8ce30486180414082b91a194aae9308bd197a234941f38bcc97a349841ef83ed17a14aa61c883931a7635546438da11b3a33c401d860105020a2415c8d1f048607f4953c7670f660f741d85295a52a4a9669d929ba536367294fc08104654a6e2188d8aa52b4a5494f8bcd17d6106c5eb8d71007649845e88bc707be4a6a950c03b07424a8c0f483910eb61da40fc8239254208c45e352a3a4c2158c5e852a18de20e4437c8393254214942dc8211002a08aa950c391047246745e3529f97824a5693092951a4a31d46ab929da53a106c6a3529d87da00ec9308d7119924a6e11c9299a39207e294ad29518e232242188c80a52f00bc1f387b307614a562b183e7005a495469f928f07221f5c0fc8289052e0a446228d0d06fa09140c98c10a527158c1f392918f5e1c742c15255805a0f9c91ac04d074620443d687b50e321cbc3dc845100cd35c61c882309a9f0e4c3da87af0e5e1da438e80690fae16140988289061e19541928d0a99b300b414c87d6992b158c1d18d70904319c49308c950a72154c2ac85570726146c10883910a3a0054119851f002e0a1c9488045104233646ab8d631a9e103420f8d469043321c6d08d9d19ae33c4239847f04720a646c0882118b133661c88233246a31a466e8cbb19b200b4949829919a61f5c92a8818a46b158c1d181e7246a323c6448c6b252611fc2d0875d186e32043fd829b103148d60f383e70ac60e8c016929519ee369423985a10472361c0fc85f924694a560f3856307464a4c94a82990fae1d7c6b8c7190eba1ee42d285a10872102c6b85295a526079c679847f0b4230fc676875d055e1fec40c52938be617c42398ceaa5232fc45f58bd117ce2f045e38bc90b420e8c2b181e3047217cc14c875d0ebe07da947d1e30b054a362d0875ca517002c1dc5289805a00ac61b52878caa0c9466f52858ebe07ea64acc950ce14a0e3e187baa3cb15048f287d6a5030ccc8af527f928e0c1c4a45267819e0a5c933527d8a963682912c75f0ece1c5c3a0809101f132ce3918766992b06fc37c926108921bac0d88c95076a1424654d22521da2ddc22889b0992b0ee464a8cb31ac632a2939c6f1036e11e426a4d638de206dc680c47309a932ce23f8cb30826313410a8d6d08e6358c5eb80d1042634046568c7aa4c30e4c65bc57b00ba0842659cc531902085465980d1019e35ec3058cec99672f846c58cad04263412656c037054604dc9334ca98726101c2048ca18a4a00541084c958df206fc1c9844907920f2c1084c398b56450a338c671187232549304c9d802a027a64ac425195931963b481fa8783158c1e04671995a319401b86710512327465b854b03f6327465b8c9518ca152c65480370ce20a243b387650e821fdc93e4c9d98ca00dc338828908fa32842a68c9d0ece07ea64ecc65195200dc33882890e8203e40be8431193a32cc3609272a4fb03e430e869924e549ee1f483b0a4ef05ac93b527986be2a62939c16b072205f41c18c9c992b17cc9398c94995303440678ca90c163252410c5f3006e07f43af8783019e09bc3b287f7100a187430d86ff1041182e1c8839301d303a43058286a4ef1a641c152758aa60fdc887527387220e4c2f785f1050e03a465452718fe61702928c39124d92a5e5558305152d493e1c891d89963064c1be4c998c020a02338c67118c91cc639887628ce3494464a8671052e30e41468c99053232dc600c393028e2f0e33983248ce319c410b8cb10a823004650803b0fae1d9c3d983b107da2f0a600cc01196219c41c9847f1872493c01b87d70ece1d0407b813109660c92937c19706f949ae1c8837e980332c45e1802d0fae1d9c3a0925f0aae44cc8878c39180249ac656526d810208aa935d24f006e49a60bd80f8a4cf03dc88887d6a4cb195419243c587ce158c02683c4a4bf1be437585ec8ce319c492f8ca10262))) (q (q (ReplayFast.packedGroup 6 0xdc3de4787806e0a5c067880d1a8611d46988d350bf209bc3c487870e821f143b280f9258207ec0be84c30a8e343469592c91a7d20362a585f303f609bc3b6c7830ebd081e406875f03f61434285826f0eda081a406d0ff0f062032969c0370a964b340fd52d1a35e4b3e392879ea3f307248fc52cd87221d9c3b287410fee03e493b861ca55b153495652cb85320a5c63052c98d824432960c0d925814b1e2188ceca58317e423452bd82fa3082101c28b03ca0e4410182010eb61c5c2cd806f04654a9e11a8243180a493c6164cbb846a494465d529f884a314a886c5551b0f16ac2e34d8186a62a026aec7a9101d342e0e7839e9a131c1c32f880f0f520e7a63fc707073d2f2e1b58aa295d32f2c6384a3f87220e4c5738ae906a228fa5e5c42519012036103851104dd170631883828a1f0e441c985c117fa20342878c8f0576180415c8287001e006c04e81b1036e0662287c5c10c1631fc2f8850f17fa20341448c711796353c61b839107260a1c00780c9003600e46ae8d0b191230e426084690f8e1d0c6844d0b8b82182c63f85f10a1e2ff4406828918e22f2c6a78c3707220e4c143800f0192006c6858819190135762088c7a9a1700e440087411a1303e40b580a498d31c5c39d4bcb884e3224305852d18fe17c414483a11796187434c92aa97971fec94f8c690de206dc5e585a518f6135461c4bcb851607943ae85650bce321a406c60b07220e4c90c92a68a1f1704287854918e1143e2e0860b07220e4c6388c8f0c020a1c14082bb019231fc61b80390a8a1434287828b03ca0e441c9860105020a2415c8c6f17fa32249508c69101a1cec3df8469098230e463d807b0e2e012c5e0480d81f205f464045c184be17042a6854b0a8e30449588d431a7e0a2415c82bb254234346228cc5006e361c11a92430f7b1d9c3a080f902fa34d22e0c60b1aba17043de803b101a306c5fb80d11a1230cc5e58c0b1a1607ec3b3874101ee04dc5da4d098b824432406c60b257a4b046c08d09055e03445d9803b03f64b1c4064d098c163604068803b1b422f2c6848d0b03f64b1e3b3874101ee04dc5f352c5801e006c05052c18076182c10b92c1055e07ec3b38741014605ac88c80fb1a0604dc5ed52c3802a0282960c03b1b0e342c0fd87670e8203e495fc16b0145342e1c8839305120a8c14086011a154af695e8c589883085c62052bd8bce4aee2138c5a9b0f03246c3510d8c1e182c241480d855e20325e5c3910726180415a82808f7b17046ae825f1a7631145e587bc901b07ec2f880d1074e0a2c0f283870ebe1d9c3b287bf0e821fdc2338469223203dc30d861d0c76047433f84e502a2071437f8663221a2034025879d03521c5c03b84c897970a243f9c2af25611ef601b828b179a085c02581fb19f61d9c09b8c010e4e116c03245c19aba0e441c987bd1a9e48642968289056e2f2c69d8c111a1a4a7c662823503ee1d8c3f98d0d046a350c2f385c11a7d4ae610182210eb9170635285a10b812f2e1c9839124320a2401d8bcb2567319440152ab8a3e14b42e3529f87224a7a5e5c39307224864144803b03f61d9c3d982b71a9e17bc3de83b107d62f9c5f88bcb102e179c5f5527b809601a26aec3910726357401d92ab24320a2493d52af8cb6186a955cd5d25564ab601d927b8fae1d9c3d9927aa557182c1c8839305124a9e14086010905357612f839107263574144921925620abc6224d5d8c1634c41d38c11051615940f283910726357413f92190502032400d8c450bde14b401b82330fae33143af87bf0eba11a42d085a5098234fc61c8d2a9abb304495387d703ee00dc6229251056e3572953cbcd0ec21c74145856525470fbc2c152a1872216b494f529d8ec21c7494dc3ef24c14a5e3b481f6a4d701349354c9587ce325294ac06725271cb42c15291982208dc662526b88760f0a932cc051ae2305a930c5630b0519c601b928917750a2e3388215051547260c980a4a29b2c6c1848b5a9b0f03441c883930c160a1c3008d8698d7033c0688c6b0c1631fa6aac07100e633146b88d2a99430a940fd47b7805e0ec48a680668eb31edc3ac4c7586120c445474c6d8a4a171a5e8c39107264674650822a90431c9c64a428b90420a2c2dec5bd0a8214fc63845bd9a761534643428b904219c42de828b18ea2f4469d803b24c231b46aa4bd18ce220849308bd10ce2208463a85bd0516445c3389261104234942b1928f1aae07ea6aeccc5046a34326abc02d1799353e1c883931a97037c1434d11a21204e263acc7118ea321a664c5ab228931d69308c751782158c1ef83a125222042636c1fb0ece1ecc63683b0992b01340344c6d87c22f9a600c037026e48fa30bc52d0c690a2e1c8828925660a2c6388ce319920a446a192531a190a2e14492b324c20e4c64a8c8718ea31ac1ef828b18da2f04017804d1802323c2f9829518de49ac34c83b10f6a1ec439787f700d2185c673c13124c9300664a8289256631ac1458c6d180230dc1498c6f0d8249aa145c28907220a3c1458c8f24a631ba64ac28919ce32541488d4b1a9e49ac01d92611a21353e01d92610d82344668f8d1107be0ec49498bca9a9700ec9308d5d1b42158c1ef8bf1009a353c1d84c95a566498467b92af19e2352c01d8c9503f1352e1c8924f197608d49298ce0992b) (ReplayFast.packedGroup 6 0x372a06bc3bf084638c2029c5ab0c0a048412f800b001e009c02083b50a2e16dc2d5859b0be20e9c0f1854b00a62b5406880d70ebe1d945de8bb91ba6370c3b8875d0fee091440b87f913f6187430d85cf0d021bfc31c87e90f2e0cca090c0410ee6014c06c80d11b89014e2a5800b001e009c02083b50a2e17c42d585b715aa1d943fb861b0c3a1bfc0f1859b074e1d7c3ae87bf0a4a11a423384f5090a19fc1eb8bef086e37ec31f81e300e21fe438b838f0b9e048405a8205077e014c3714bef9bfe38e403883bf0e2d2b5688f81fd0f8b08dc6ff47738b5618166f584371bcd145e28b85f78bee0a6414d8dc08bef37141578dda8a2f0a242db85ab0a5a14942f883a7050a0a0c19385171b8237ac6ec80d1054e079c0388ad51bba1dcc17187c50e46375c2338051090a0f5c6f145178b6e16ac157854b1ba6370c1228ad50ee215c2112c0271bda089472a82450a8e145c2b8c75f03f1145e01380411baa03446f682251caa151c6698e231c763904007800d0ee21efc28b8289052e38342b8840d098211a42f7915e8ae314b42db82851c020c9c56a4517804e01046ea80d11bda089472a8df11b95089671d8e411bda078c0208dd501a22fbc5f983b7004e0044007800d07520e9c23085ab081a130430287710f7e11a496084650a2e14342f78e0d19a614dc7118d0524a6380403889fb044a1c5c19380b50ae204841428e530512337c3b3874101f205cc0b681a90f3617da302c00d1c7639042d5840d098237b40f180411baa03445f88bf5076e009c008800f07520e9c230875f1c9e0a2414b82a91c1a388c929911b1a0a337c0fc8e011ca6143403884690f8e00242b885370c0a177a727c73b1be203e271dc4211c9d17de2fb85f9066537c60bd8e4e8ae315c42b78df100a238ea8afc285064e0cdc8af5253848a08dc72a8e010b5a340a8afcad51c01334e1208cd2a20314b41194dcba226447a6cbc3d71b95348e3e287889a331bcc2f64d17855609040fe4d058b5a48f41194d03866e08ca67cc2ad02f24462679c68909a133b62d685c699d7193429b4cdf8a8207e2669c2a902f2444c0fe4ccf8b56102a65dc2af03c617c4068817b22321cec39f87bf0eca11a43f084c1098608dc71f8dff188316dc206478785c61e1a61fc5650096082261ec56307ce01341e14bc38ac60f9c9354ad58b4208fc4fd4a938aca486a51fc56307ce16123ded1010e351e1e15882828edb1944917461f806600b46da426b81b20a44138876d03f9081e3b681fa84072ba4287878700761534103861f040630245fb8c0d254e0a5c06781fd0ece1d0495e80f8840728fc1018291052e310a101ca3f0a9a00ec1018c4303f6033c3af87670f7e1d0407c84751a2e09ac68c4203947e153401d828b072607ec3af87670f7e1d0410187bd05a22b5406780f901ee04c45e18a9295ab00ec2a681fb0ebe1dc456a4203807615340fd87670e821d7c3b88769147e080c56ad251187a08d4194915f189a1bc40db847509aa30e495d42038c621e0c1d080cf01f205f423a8d7b0bf209c4137832906be0d44669820315a928fe2a6803b187e338415481fb0ece1d0466f8cea8f7b06c40db8a3e8c3f153401d81b1036e0b2c9638ccf0f7a338465d8cf703f61d9c3b287410fee187c51fc199147d187e6208ce1187e187c66fc17d19d9187e6708c3f036206dc07d861f0332290a30fc13107260d4c30f4c41872229fa30fc305250e187a3dec54d00761ef46308d23019e07ec3b3874101f205f46cb47bd85160e441c987bd1886494461e92ad0652316457382d118811ef62f9854d00760a2c1c980cf0f7a07ec3af87670eca1e0c3a087f704de03dc30d82d1026219541928cf88f7b033c2f9854d00761ef40fd4ccfa58e153401d8c0917ee30349538c33019e07f42f987bd8ebe1d9c3b287830e8217063fb82710fa60d7c30e42078f0e2ba428787bd040e0b249638ccf0eca1fdc3b387410a9a00ec1c88393253e0df41bf816b0d3203e407d80cf026233dc66f89eb0caa187a103c54d00760e4495a82070512494c6794207840e314c95d841925923132103c03b199e1d9c3a092510722081c675816b0b820df2675c0f901a211d46754ccf8a9a00ec0fd4207819e00ec145875f0ece1e0c3df874101f22a4c168820704dd2a4e23a8d031a0a09ae27192c0840f17e4067828b040e09ac37881b7072611d426a8d7b199e138c10e8a92a56b0a2c6048bf71816033c14b82d103f61d7c3c1826f0bf211d460d47bd95d21e1c28787bd25424b1c94f92b5084a33b295ad2a125964ad2969c707259b0e6c95bcd5d0cbd4ad62128d968f7b4aec3de92c7256a4adc965c0cf25a54b1e9658c3f055e33da3dec7bd19e74b1c62d829719e54b1e95d8297258d1ef62a6803b03f61d9c3a092bb0f7a033c95a47bd857e0e441c980f901ee05ac09892d88f0f2ba4287828b07220e4c6718c11188a00dc14b80cf0f0e0b4467d87bd24a2331496a92d71a7e08e40fe87670e8203e407b816b02624b346a182bf25b30e043148324a59b00dc2878ce3019e0a5c6089251198a08e40fe85f325994b5e06782972542350c969c5f325a54a861c892a0a5ab0e442a585471a8634fc950c2bf24a51ef66718c45052e00dc68687bd03f6151c69f92a1198a08d492147bd9a1a338c62280cf052e)) (q (ReplayFast.packedGroup 6 0x30ea2c0c5630aca15fc2c08c03178a186c65ac47f13f5186e2b18565196a2fbc2c08c03175215842af850b0a2213c40158c3b03f61d7c3b387650f7e1d043fb861b08e632aa30dc0d108ce03dc234861b0c3a047432c867f239918fe0be86a70c7d32d62c0847d180516062c080390a160fa41d887b50ed232d25d7c03907621eb43c180cf04de48c48b44ba989fe14045d7917d175116062b185650a1615fc4fd8c3b090200ec5f792a90a1614442c0925a992f33a48be8c96995713fc2808cab22fa353265ac1fb18752f562858511255d2f1627f850117aa45f45e24c9f807a13fc280917d07a2327c0c984b5022d326e27f850119fe45f464d4ca7857a32c21dbc4ff0a020eda652c0810141324e30e803b231930ee27f85011875317e016804b247d313e24089fa97f7155c88749fb89fa15c45fd8c4f18be30e44fd4c4f8ae22fec27e8501082a313a646c4fd0a02452a627d14b189d31e60f3853b251931b6141834895ab0c2c09c9131073527ee62b8413189d15c656a838b13f615c421b8c5693f727ec2b84c65999645f464949fb88fe10d421b8d388ae315c464647f98be2186a2b8cad5016e31b4652842f18be27ec2b887f91b0927ee27f85010aca158c632457189fa14040f185410f3a31e42b889fb0b36101a2b8c79d18f200cc2a0857093f70e9c3b8875d13f617e42f8832719ea206c6d448238096208a652cad518da1e7466d843719a931e6122823719b531b61c58ad498cf482c1d84c659ab645f465a4c4b857a0e1261dc5650ac6319c8be8c7897eb075c384839f227e45e25dfc04b17e92b565df8ad4982b13fc28085650ac630ec8be8c4a977f11fc5df8433182930ae27f85010aca158c653917d1a9130562108d2e980713fc28085650ac632948be8d2897eb030c3db4bef89fe140465c917d1ac12f7e06f8284977f35ac23f841d1a712ef627f85010aca158c657917d1aa52ee63608d1c95ab315c2108c4e93371b041c2481b8c02037c15d82848c7f17c431f9118816f206c05b8c2a903713f4280914b1ade104c6c7481783a21c14283916d0cc520563e687288f63195425f47218e421ec2402c51b18d902de05b84171add1fe627f84fd0a021024203801b0a5a11c205bc4fd0a0202dc8a58c2a8f3b13f4280808d0b6e103a3b9c601050902de05b838b1b3d02de21b8d8e816702cc05b87168dc70cdc1bf464189fe13f4264463fa30a187213bc2f705f209dc10785368c7302e48f346058992120a2e7c0b90ba2266a2e0c1d70e1219fc26e8365249a159e8e886ac8a2f17cc06783b10f5a1ed43d887830e861702264c3af229d0efe15781fa876f30548be8c02871713f428082258b56101a104c7010d65081631d811d0e0e0c441cf87a30e8e1f34404813b02e7122c1f3866282431a540b4834681af1c0c33f91d4812301748d540538e1a4492027c04f085a379a027c053044a17c401381e30a96035c04882af19a6048412f8173009e08dc3f0875f0ece1d943b887bf0e821fdc23491190c3a186c0b6817b0dfe19fc357881d102a1e743ca9281099105ce15785f1004e003488f8dcb0ebe05ec3df8469098210342118e3c809f009c06b82250a96024466982af03c617c41d382050fc220143af87670eca1efc3a087f708d2119c88c861d0c3613d408e817302da05ec37f867f0c761abc40d881d0f9a1e7424584c900e61c8c0278bdf03510816090802701ae08942a5809119a60abc02985f1076e00fc020800d041208143a091191bf608cc19b916a840b152c3b388010c3a1a642e38ad51a063882090c02701ae08942a58091055e014c2f883b7001a04841228237040a082612282af0a9617c40bd8cbb01f2171c3a0869910021872102ce091bf608cc19382710f061fec30e86990b8e3932090c0270a96334c15781e30be21f84402875f0ece1d9487f87830f7e1d043fb846908ce446430e861b09ea04740b9816d02f619fc37f863b1c1209c4137838b061204ec3a2878b0f2a1f2439287e30c82477424582510ace0144104409181ae08942a580530be20104013800d012217dc0908237045e370a090c12103f90246006804100a6024406b82250a9617c401381f902431d7c3df8469098210346e684c31b9d035e02080d101ae374c02084371b9d035e0688041044a014c06b82ab1b8e0a2400680d91b8a2efc5dd800f08c2048435f8dcf08423734205840d247a0a142ec91e882430edc2e340d78be2152c013800d0082034406c8dc5012207f43b287f7076e152c30e86990b8e374c3518dce8123090411b8dc71a06370a029c2250082014c04880d11b9a10846e74091844a014c29685f1076a0104013800f001602446e08dcd03c6152c03981210ebe035c14485f705560a146e383371b8608dc0fc41218a4a166c1d387bf0eba1c5c2338485077e365a06bd11f03fa374c11b85ad1b85024611282050242152c157809101ae166c2f88027074e1f1c3ad84670a2e0efc91281fa8a2f0ed40058525090a0f5c0298e31084238d2102c0270242152c1578c648243014c09040d783c6079c6f585ad1bb10246029809103c60482048c5430b3617c41d380d701221d7206bc0530ebe035c090cde50842379a06bc2450fc1024601380530a4a17c41da800b074e1efc233848507ae024406b8716812301cc6f282af0122) (ReplayFast.packedGroup 6 0x4ad67a284131e8d291e523844d14894abe37f84e70a0d05ce18881728fb7185438287daa55b16c48ce47cf8f9e1e9a688cd110cc538ee08d863d1c754a9e22f9248a54705341a44173823a18ec0e7870706d6202c7e887a30f9a20240b9529f8616262a542c44f150928b65168a2906a229fa516c363069a28b2946c6351f21447e0b2822e8e53447c39452878622273430a92b6a50300f408b527182ba0dd41398344a4d707ac0f782f4a4cf16c406e47db8fb6141a5d4c5dd1751496e009801f0149372e1b88a2e88db11b465d4a9798ea2a5a45fc86710d614da45cc8bb117e14da368c8b7117214da332c3071b95198633286d10cc1494e05f81c0a49325b4229896a8fb71f743ed88090ffe197c36b8aeca3f720243ff861523f5487690e84bea47f48fc188830d13ad48fe4ee830f150148ee068861aa45f11cc24d522586d628d290ec46b0ed92076317881ca4170c5c7984adf88ba114456f51f3812a28c2798c2730bc93c3609682fa987730ec78691f31fc517de2fb8f30a3f71aac36b865e84131ffc10451f385360abc7ce51dd89d60dac6eb51d5862e0b328e2c11d238947360d982fa8e57046c669471b80ce1cac38d518f83960d6c8c751c5877a18ec2454f0d98763c52627cc4f1e1944a68be83f8a113202c8e8921c80cb44a40324dcf809a373c9304279859209e41c146338c7a0c24331455b876618cc2ad46a98d521a9484451af88d612fa8d5c02d1a9a0f9c026912aa31b1c9c03351098276442432f5185825a0be28b6cdaf1d3a0f9c751516987d639428afc3790d911d8e9388762a29f072489fc36b10151d460a88751243917de2fb8dd5052e3832892c03703f1447e3c68cd2a2370cdc1c15113931a0c0c4c14fd1839e47127cbc29b1e053c367e58f0d05363e5a20ecfc31d0610747e850af82d20d2279acdc51fa23f0c20c8fdc987f159461f876b8ed6160a798c5f71bd9382638381cf1c1139ee0e78e4f873639066ae86629c7b016c24a83d69c771d1c3c6880919a604e414d865e9c6f1bfc30a865e9c5718f408d87e6993b002c64e4dcd807a3732712cab306222a92704d23124920e6a700c30713b137ee19e82329be31ea41cd4ddb81be0a0a6ebd179227e1eaa6e7c72d00cd37360c98117003602726e5c63d0cc537166e28fbf083e3eea6e2c41b08623f326e1c2b30329370630a830d20e936a66d48365069a2a8a6d4ca9906b22ab221ac4351f76108c73b4435886a106c73d4d9f98d203e26cbc5f3019e09c23dac0cf0f6920961d0882483431c0c0d0426b8bf209aa6c7c5af0819361629e92ae9857074c6154d6f8a764a8a406c2991019358601b926698030a8c600427d80b209f26adc1cd23e5205626f88148a2b00dc28a40538722014a67cc03119f1326e0958c9a978b19445e24d4d805a337a30fc03b0c3d34a61af923a9a2707248d74811874220423f0c1e30fc11eae38487aa941b13f45064d0583de07b4681c37f19ff0e1467ac15d069133a601f915c99b7154c8874cd38c7a0b7a665c46b1977057c26a4cb98de61bbc3069170996b016c1e94cab836606b40cb440f8b5e103a64fc0570381326e10682f898570e5c8a385f487bb30ac64d83dd07c638aa64dcc9b18570fac6154c9b87ba389264bc3e51f8d3196067861a989f313c14c82971eb1313e79882af20b930ee61d9065055e3cd261dc299052e3daa615c3ef07ca42ba1eec3e907ba38da60ad1e90509300e0e7813897df07ac1d5857b014d2f1623a922e977b07240e981cf12812ea62ed8536933714240d581af09ae1bbc223481d8dd21bbc36141a189c219fc90e922d103a06848fd481582a2072c0c247c9860e0c1451247b78e0a039a3dac5f304dd0e2e1c5842f1b291d0e15f899a8e5f0344931463f8c0218d230dc037222607ea2c0c0e70ac31f244034515854607ea289c01b001e0272263c2ad0c7d13162a082a3195a001460043bfa51e07ea1dbc03719a503ce0c991be81df00dc1df40ab8aca158c5e285810512158c2b2855d0afe313c2628bef015615c44fd83b71876051c01e82990556144c06f81170326327c68940ab8ac615942628bef0c36300c1f6802f0b022ea42b0850b0a2213c414d83b10f5a1ed43df87430e5e144c3208cab0156034423380f308d2054440a40ab8aca158c2628bef0b020a6c28986411956186c60183ed005e142c1d887ad0f7e14440778469026a158c2b2861b180613145f7858101de02ac5d4813309e2158428883ed005e142c1d887ad0f7e0a6c28986411956119c24587d10ea61f343d7871d0abe131c3f286590b11144e27f8501192d02ae1f6802f0a160ec43d685130a2a011c38b80ab0f6d13162b185650c36300c1f6802f1752158428585110a26145427f84f10a02120460a847507622ef465587ad01a21efc233846909861314615879d193604d4099848b0fa21d4c023871700ea319264dc5650ac611d46558bbd0a22120460a80d10c36300c1f6802f0a160ec43d687bf08d2131423387b50e5e1d0c5d4856109e203cc40ac06d00d2071c0248047102a122a627c5630aca15fc64d8cb517de313c2b18565193632d45f7861b18060fb4017850b0a2204dc23a83b1177a32ac3d687b501a21efc3a1846909c603ca65ac581054a30ea30dc57f196a158c2b2861b08fa2fba30dc581055e)))) (q (q (ReplayFast.packedGroup 6 0x3394889c193028e444a09ecbad09e24c7c66c828905560abc6728d0f188e037c1428339007a064c09e535581064d4e01e80a0a553020c0505127a24e0f12941c4271b25449e61a8425190614e401d8d891afa11dc62a82af2551209601d8d5107821c644124da389ea13dc2798da29b4f0abc98f4da396fa12b45cb4d9989f213dc2798b73095a2e42136c5f3053209b26c4c3b1224e118a61acc351b120fac1f48be89b1330d469e8d5f87de2f3a61ac54f186a35046a2c42b1a6d118e2f884f509ee118a631c5f109ea13dc3df8462986b153c1f5842717d90f161e293551a890f161e2927518690f161e28c630aae369c2158d9898c7443c61acc35085a36621e2cda326a6318c2398d89078a4a0c2324bf380fa020c22343c189f213dc1e0446589ea13dc0688464878b13dc1f88bf3078a357a9abc71510554d4e9aa9352a2bb064c8ae5355884a36629a9c47f1a8901e63b88079044e054c38b51078bf209ba033c02900cd1ca62ec91071391032e06680cb019e1ca29a8d2ad269f08c4223534d8726191c37d4c41811a31029a4c05d26914d2e38a85d90a1206bc22453478022007405050e9a1d20842797d347055e0a6479751f3812e47ca758ce7f05323ac29a4c57b07a94d1e785829b1f2949668f482808c0f152c92c46038c0e180c37d53458aae0ee29a1c5fd0bf61bea073c1d30e0e039c1cf5341838e0dcc0498184a67f1a2c1a4533d83a64cee1b4839ca25b074c1a7839c932f27141a98996a20702e489646458f461f34920845724c2440c3dc46438c8a190c29b5209a41204e2331c63b0cc53e5e188913c9eff3e5c7bf5339803a1032036c70d0d0e1bec344914280d7065c0478202800301b4000806aa66f0dd4914490787a2241c99ac5770df54cce109814aa663074c1ce532f824a052a996d32d15062a941b28ab4a65b4cb457c836916154cb61b0836f16b94cae0848198915f22b445780249f6b08f47da53298ca61bea02bc3d700ae111a6c0ca7f1b022a2a720ce41073d1d460e3837301261d42993c5b3080d4c9637786e50bd916462c68591014d1b2e31886caa647084c17d48598d12215c42c86ef0dca17b407dc58f0b26029a07ac0fb000603d2990c1e300964b7665981f4a0a70344067905294a7294c96e427d81c209f22a2c54d0a891bfe38286fea5d71a2c975527f839a49fa395c3090e554c7e01687d688db1a34236531d8d1246b28c2c6512309488e1bc9222a1fb0eac87e530d858a1b041644ebb885e105475d4eeb9dd6109c986531b848a3e0298cc7050a0d4c3e20a9076a5d34bec974530d882a10bc76c52fba61e4c3285acfe125f63bea775ceeb082e10a485a4eeb9dbe1044775530f848e08f41218e6ea61b4c3473a82391d314c36122930ea2633ed47688237204d04ee09d9131072d3a6e986823504823a6a989d31326214c5e31e865ca62b11cc30653139f0208fc73953119f5a3b0c11b901ea61f08fc1238f829b5f36bc11f82451bb10f7e6db83df1b794c2e9858de6840b073c102530d9f0a08ec73b517fa2fe333a985cde1086636b2634c07103ce31a2984c5491fc54c1e16682e305954c162a090e29c7f10442138e3e8a8b151429f8fe0a60715042a3854d217d381e2f885f31c0d4c062f9861ca5ff17c430e50319ea60fac6e84df7a06237dc1f48dfca0630fbc81852fda5fa387c1f48e18a5fb0fbc1f590929b5f36bc11c8daca5f708dc81f47c59b7e1f146f552f9809644ae016912b03f54bde7e19033046a4252416c03910594bd639881f4a5e7151c0fd4df39be608e46ee52f1a5de295c552835b16692a5e0a7821d065d277654b89dca5df4bbc1b3835115354bbe518834f14a1380654b8e0113c94bb6761841721014bae1bb8346a45f48bc25f4faba11609147d552e99da640a411b8fb68cc31c1c330839e93ff004400e80a4930f087431c47c98f92261c18889fe9c4b38944ef42dd8c7a0b721f0c3e11dc540c61f59030a5cf0c44183886ea4d715948f24277862e49ac13b511fa2e6447c8b052e5a0f2426e2148ebe890f18ec2434d5d9aba1094209908e9abb426c208909094a735741a9836b14a535765a8835114e12cc63d487aa930f1f245984453930e114c4c246619aba198271bcd5d1c6d4b86089819ca37302542718ece8dff1c1c37f481d903a46e48b840e79aba039a93fc1cf038a2562910c11905c1444e06f928092a74b845034945928a254c4d3830f1291254e185830d12a525164c58983062225124c0c9812226269a4c0d221061a0c1c4c05221a442262a4c8c63d060e393a4c6c99124fe0c44184898c9323269c4a9830513214b8e0d58508a5c30c3c57c51b98dde1ba48dc52b7a56e113c22c890a8dff1bfc5b74dc382ba370c1a24233811208ca96fc70707354b7652c8b3906be2dba875c57307b139ee87f8a929c9f1c1c7274c9b8c764a1a591c7071cf52c160eb81cb03a2275213acc9b04e9284e5858b0709ba2c12119c5b10465241e2b983d0919b284c1888b8a90eb047408d8b2290db21d4875898b062221b243ac8cd120e0c3c43a52db86220c344f752d9822e120a96bc30d164d4ade492844d122d37061b28dc08def1be437786f70dd24ada96ac07f00fa0702965c03f01394b1e02b83d4a57b0fe425583d8a57702240e04df19be21f4295bc5750421) (q (ReplayFast.packedGroup 6 0x17ee34685370802135a2c5c5250b16171c4154371932e13cc27b85fb06e211e693b84ed1a350dc627984f700da265c27a8b970d3217640b58371122624ac496923d234e11e42008537100a04f22fdc37315790dc627b84f314d62e7c27a8b9709e2189c2fd9343161e44d41b883811755265e24e850903ba01b430786df09ea068c0d386d509ee265c4df8b65143a368c257806313462e624cbc50903ba06ac52f899693470c44884499780da183c36f81a3034e1b5427b89a3129e12b42578475135a270c882923d0622265c50f4a5f8a1206ac0ed8a5f012a116c03681a30daa13dc23e84ad08ea04f4882923d0b762e0c58f8b3e94bf13dc4af84ad08b6297a5a5c4f509ee2d941888a1c903f207c3d4839c922715542a885ec904b0fac1f28d268a9f2d2c2a78d3c893706fc0dd84f10df6126c1d583cd087e0f1c2798913104a1a3224dc49b0996110a5a5c3e91abd2c8e1849108827b04f49418d36943f44241f78b22827b109409e499b8bba0f342244465875a1554232482580da15542ac88251ae610446a04825882a109c696416382c6009226cc1b5087e1362348d1d30735192699c8536878b110c22286f30376126a071c4d109a61bbc907406d933601b427a84f3104a127c0718b85094612845108ba109e613d44e380630c91038e4cd8825093e13e427980e316ee266c87640e381c60f144cd8825093e13cc50f844307561a44489c91308b6216a50fc3c5104a1bbc23584d0904b13dc279899b143e13dc2798825133712b44cd4a0d8e1e28324cdc49d09ea13dc4cd8b7d08b626fa4cdc3c51696484c4cd4b4b893a2b8627c84f717662dca506d2e322a91a462218447091a0f340da84d90d1b1a34348853688c7176422343c580da0f146c68463084a34f2231c3c5141a01b407184631852127c887446380da0f142168d8c878b283407183c509e22d2c212842b085a2d5c93a8bad1a8230e45708d3308c61efc3fd848318e62e048ae8d0e9703152c35382ab25fd2d5e1d684f1182630bc5d383f7077216ac006801116ad2d2e50683ad01c613c45d88b4b24ea0fdc1dc8c23001a00442178d930b562d5e6678bcf08192d2e1e28d370a92109c2148d9318462d2c641803b1b120fac5f14b4b941a35f461c8bb109e22b8624784cb0bbd28365a58a0d09e613dc5a58a1f80da12d42598a1f173a13dc2798b670dbe068c36a8ae0969701b436f81a30daa13dc2568b4b16ae12bc2588b8115c228425a5c06d17a60eb407186df09ea068c27b845b0e2a14240d581dd03b626fc42989a3129e45044af84af2696100429b89c30ade0c446c68b4b02fa393a5e9cd99176713dc27c845b136d2d2e36f81a3034e1b546884ae186223902506c4f709e620965bf845b13811f56278856f0aee2ecc37d47c181161032324c6490f770c445b446498dbe068c0d386d5221510f6379843d0935153e1f58be889df15b432485368783030c895406d878201b407184ef07e210ac217910f184513be03684271a890f0603684271a8a0f0403680e3078a10ac21784ef007e308a1e0c06d07c610ac6a8406d8faa01b41e0854e8f0b16a42d584d088cb16ac29b43c181c60f141e084ef008211cc62a8be3190635f42328da689df0ee41f884731aa21eec6be43c1878a038c27a84f709e620941dc83f1095a11fc239849f172e10b491e8b4b141a118c3e387c10ed21e141e084ef1892369c63b4a0d89ee13cc5708c1d2342334410e8abc904b0f1401f882508c610b42398c1c904b010401f80e3078a1f043c283c109de20942168bf889df13bc1f88bd2904b1f1c3b48da7085a2ffa2a7c06d0faa038c1e28bed0a9e1f1c3e087690f0a0f046ac83f1226631746d38c8a8a9f153c1e2406d8faa283403684251b2501b61e280e3085210942088c231ad214f427883ad0b5645142e385d90e1a4aa40088027007a3624101806d1afa180c64185370aee20925dbc5e10df528366a08bb7141a304c2168d36941b2eb42bf80e309e212b462385c70e1a028c65185d9268e318c1d68c39141a180c8d983f898c74c746318442994713e427a84f3228a4c745c94c478b56311c6964c6389f213d427b84f3172e0f1c5c94c47882634da5e7c5c70bb21c3434486fb0c9233aa5dbcbad1a821f541e284f118e62f3c5db8d4d263e336414482ab055e33946878c4701be2f746098237198e0cdc2f085e918292f760c980a2976f0f1429e875f0ec21c6438e83c11a4e1194699848d0122328c3e1c5650b051eee1e087bb0f86118a3eac3e901c60f6c1f78bcf09df0ee48878bb7009e11cc5ee40e381c60f1427787d5082a10ac01f92a91ad130d638885ec8fab155c645853908fe3174077875f0f7e153e23184731b0513be2778557185e10ac61144ef8aae10bc2168d92899b10fc963446598c61d7a071d1271a6e038c69e854f027b10ac6a040e3a24e34dc1e28c350a7210ac21684131a82304c69680e31a4e0f0438c87eb24c1038e6398c350a722f3c01680e319fa196c15291e50fae144492b40e38a3e31cc28e9145087e13d4279813d0ebe1d9c3df87410faa038c68786a7257e13ba071cc7326b214748a2843f18722eb429c84f122ba311c2328d33099a1234051816b0322186c07a80e30382033c098805b025e0b94672515d807a45729acc28905560abc14c8d0f188e) (ReplayFast.packedGroup 6 0x31c41c88a7f052e1fca08fc00318e20a2c0f28391072609b453b88a704020b046aa8033023e486453f8ce304c60a3438b8cfb0ebe085c2de81f8823f000c1c8826d1532047c182830713b612dc550411f80060a2c1c8826d14ee08041608d5503ca31c401988a7051207d43af8717023e2a640768cfb063e0c844ed8aa1039e1c1c90442c18722000c136828b18e21bc43758c110a1e338c1688cfb08f634341488a7f0582350c69a86c70d4e2a8a23dc391194d09b614583910ae2081c6868c110a1e064c671837d05a20af467d400387220e4c54682070a1e080c0018ce2840f31c404782452522493c69f400380060e4c1c88a8d0ae2343463882070586350c6ab880c840f0e4c1c88a8d0ae234346388ae706fa0a3414c819319f6350c60892a1048a34fa001c39307222a342b88d0d18e2081c67180d9019e000c6988c4519f60af4573829908f6350a103c0c907220e4c074827f056e34c40688c44800731c400183910726033c1468c4515ce0b0c6a1854b040e09b22b8cc71048608d469f924f198915461c8823124a234ac2118c1089e30e441c982b304fd1366608915d0405126e21484251ded11e60e781d312a111b622f87a310121f343a383110e0a490408e86630f6e43bc29e804d0c8911ae2b282d10b0a1fac87f878304160014137422d845a32121c5c1e700e21c5a116c479016e15041c583db04590e2e1c5846b1a7232346b58bfb08d911e61c584791b2a323420a8d6a88f311ac69c838b07ee2fea236c4151b2908b611680ab0b061fc43b48d4d17c911ae1c584fd0a02452c236438b984a0e2c20b8d6a845b11ac69c822d0936335411c84791b2a4434236449b88d634e43ce846d882235aa235c47d045b366c1168cd5047208d411b8d951a3a30942358289055e0a641528c5719de444c683446b99aa13f461c8d6b00f6366c27f850108da32bc8be8d5317ca013427e8c391ad60e942a5802d03c607ec3af8717014611ac0c98c5688db335427e8c391ad616941d28d9b08da152c0f184111a722f9401681fb0ebe1d742ae84f0845b366c3ce8d6b093613642a88c25048a01cc6ca85ad055e00dc235846d0a96078c942879d1ad60e943c187170ae208b4657804b17c915c6193833704e233ba2a8cd9b09b20abc235849b08da02042a78cef0aa21e0c13883270455154615780370a964a122a7c081066e08aa278c4ff0a0202ac2b580b71aa60fcc1e844d98936136427885e7016d13e62a592b325fd136624d8c571b2a091426c44f198ae15fc2b884d9984a0204079449b9a3a09041218c252342365223cc239046a2ee46ca446b81a2033c235446d8be617c4235ccef0c8235fa220c6c11d9d0dc6381830d10161e8c8fd87a0834f15046a691e3147d068e0af81db0331059e31686230a6d058e15c85e481c715bc1e8406d80da127425680e315c101b607184f909e613dc5c8849f00d904f60b3816280db01b409e84f709e613e40718b9116ee110424684930a9e13e427a84f31726249449184f10ade1a3426a81b722b501b627980e309f213dc5c884a309e6038c27c837116ee13dc5c8806d0c1e1b7c0d181a70daa28642358b9508fa2f144128b23165511ae27980e309f213dc2508b9086e313cc07184f906e1110623e806c887b1b042e34381903e1aaa09ec0e3027a13e4279837189ee127c5c8413d80da15442ac80e309f213cc2a78b7681c701b4071866d08d610f41c086e90dca1b9c30786db03461b54279847d08ea0dc491e84d5197604f41d68401036606d42aa86bb14a611b4251899b0a6e07ac0f78939120624f444982fb25ce13b4220446d89e611ac52984f714d611e45cf443d887a11b424d849d09622d2a24dc4f309ea10f423684f7172e128c3dd8a2088db11ac07184f509e611b43868ba288db10f424d880f0f52201c3c5846b01c61b9427a81a3034e13cc5b4846d25bd126e036860f0dbe1b5432f446da49a0d2c1b58353162629b45a690f324e2097c6698b2e88d71c54071443d81c610f427a84f709e62e5c3898b98887b1274071806d09ea13cc3368ba08703038c036860f0c020e0421e87130e1e127437386df09ea068c36a84f717362d945cc846b259a13dc27a8b6505fa2d2c18391c1165911ae27a84f706960dac1a98a6921e62d22220c6ad23a24b7a21ec4f3070213d4071806d09ee2e5c36f86d50cda2e843868ba316d2128c51092870c4e2c4a1c0c06d0bfe038c372923d19761c5403686250c4e13cc23e838114a6343c2128d1a86e3110c26c844681c7265c07184f509e6271c1b8845b17090dc624f837081c70dc421e846b01c510f61b88997087a06d42209215093510f6200837100da266c21e86ef0bfa1a2422483c708da004429183b90b8e04f2236c3ad00da14dc2328559027910f61b884f108d613540d981b7087a1bec249844886e3265c03684f509e213dc2798b97125a24ac1b88b9f0c4a1a243178ba92422100429b846d08920f242bb87d516fe1bec1f49273175911b627984f7132e01b41b88b9f09ea2e5c34481b508ea13521b8c699132e13cc27b892b125a13d45cb806d0bb2244c1b88a6b08da057c2fd858b0226268c0cb852500da176448985c7027a20ac2c6910e9347176427984f7035e11244e083c908b62dfa2c5c92d12561764489846d02be17ec34c858b0c69))) (q (q (ReplayFast.packedGroup 6 0x7e0098861003e115c49d401f80262184011887f003e202c49a83ab075a1274256892f1236018c1de89511c61008e00984b1127612d449540138026127c1d58013075a0ebc1e283a9256d004e1d48023002617fc45343a980261274256890d0bfe215422a891e87370ea41d583dc8047004c00f892d094621ec1d583af0eda2384184811b101624cc42e81cd00461d146ad849f122d008e42e88c709ea22ac3c587250736334c0ab825f244623d2009c0130962008c42e84b1100d008e22c8013096a208442740138026008c00984ad10ee116c41b439b912a22ac42e8151118e1c92009c0130e8e1e8c489881f0e0e342a009c01f002618c408e83a9075e244c40f89251805045e8cd93188027004c08b88870c7604740e2801f0736235c4e184ad0c1e207c4368841119e1c1c0319108822f004c00f81171612235c1cdc45d1081045e1d483af0c621fca009c39b0026008e43d845d106d004e0098b09003d004e1cd801f101621e414480230752004c1d683af022e2194241852110d60db492d84e308823baa290c5330a4214bc2948099117d0e6e08e830f0c76207c38381cf0736481c4cdc30f0e8e202409c82ad0cbd0e6e0e78707061e0ea41d7839b15aa1e8c07688091336197a4e1c0230752004c1d78b0925b127067818f2105323ca24dfd015053240f24d1c1d1255d208622b88209337183c24148078bfe201a00fc521003e14bc1d48013075a171c0508eea932f07fc881495187560ebc71a84c31c65231e05688c69257116448d492581da120a489c311103d23fe2cb8218917b0dac23d48ab871e231a078c36b01e247dc4e648a7889e247a451cfaf204208dc76246ad8cfe1c0c356489fa36e34a20dcc1b90df5226e32382f490d305741a0484983c600cc03991de904b4a5c40148218bfe242a40fc8490bfe114447f45ff87560eb43ea45fd8bfe17f2147cfdf1f360a3c7d4480d9d623be2405c3ad075e33ca403c45d08a224923f9c11309051f960d981ad03311f8636690a7204a08e47d946cd8fc21b347ee47e1846a090c81d47d58bb2110a3b9d1b7227515863b9882701ca441221ac63b062248dc2b0865e883b10d420e47bd9e963edc15790ac8f771eec15585fc8f771eec78c82951e091eee14982ad1f3d1ede24684828f3b1ae4402474b86a64912265c4cb0905081e7978206841313ac89f836b04121e822d3c5a70b521bea398d2d524a51c4e2a687128c2f147430b4405817610122a2d3030a8a3f0c29d8fc08e2700ec94c46df8e3a1f0a160c2c11df60b042138edc8db711445af46d58be609c20b7c16f019a03e2202c405088d1aae2a691168ca31764875446b8be60a3c2354645a32a03d2320c6511e19081e1038fc48c5b15ec10985e50421189e8f9896a8b6f02342db822e8c4720843b346198e3230f22ffc29905560abc79645fd8bfa0a5c154904e8bfb3d341488f368b1708ac05d93508ae30c148fa456984c2410a2a8c4ff23d914fe8f48286893312641ec44d986720a1a24dc54b1a2d12261c6811b0ea511ee381815109ca47e21cac6d706650e1e115808525750cae7769039046e3f4a194c42d08563b7a161c0d9220d0b06214842f217d0aee2d5840c84df14c429185c684db3a0c11a8ea484cb109c24d4263848e39ca105ce0113b9081e7979059052e3d5a0fbc53f261107d601981fd0e62026a08fc3fd0341000e638800303ea047c0fb8d550066098c622820719c64ac415782c0840f0a2c1c98297040e082c53e426398e207dc0198d5503ea047c001828b03ca0e441c9921919c6081c10588a314fa09941468cfb042e34ec5e6804b0f7a2a4a105c1e504ce0984100889f25b9081e1c98a7304c229d20fbc1f5023e000c1c88c110a1e080c9288ce3198a0ca46588d0c83eb000c37886eb036206dc1c98571040e34346088203032649441368cc5043a28ec26c8d3509ae142456584df1599047e144800318e22eb414583870726098c671847b14ea2a3c08f8c11040649440768cc506520cac1288d0d0586064c6a18a2b0a9617cc0e481f703021d7c3a587830e4a034c137411f851231c401981f504c6338c001875f21fe047c002815301a6033c06c8c45057634c41c9847b151e228c53a826319c6000c6388bad05160e1c194832d04a609441108d0d057a0b0c67d8d430a96082c2b4856b1a4a123454884890fa21f343a983950fc9047e63880331aaa0e4c23d88a30512047a23dc26319c60a240018c71175a0a2c1c3826705a233ec23d8d0d057a0afc62282031a8600dc6aa87e10ebe15442c583a5113634ac6b88cc5063e0c84195832d04a6094443488bd039e1c1c715458b98e2047e08f828a8aa30a2c0f288ab14f2080438b447b80060ca415dccc5249e154469f42638512000c638828b03ca0e441c980e90a1e34c401983a704c6311415982b71a9e0aec67d8d0d0bde14b46a1919d0a9607d4662875f0eca1fdc23d858b257229e22c5c353060e186223dc28907262a3c1a88353145618640838c7513b1098e1c9839101d234c41d38c710a1e00cc6aa828904c60a2a160c393072203a469883a718e20a2c28780331aaa098e068811fa6422f32001cc71051607941c883930006047c6228203006e35541038a77114e0804131828903ea1d7c38b80cf01a2338c0748d3084c7047c1018207188a) (ReplayFast.packedGroup 6 0x3aac7448c0d0bc20b4437d85091d6a19a40ee863106490b6e1d58879029e1abc4038755038e02b41c781ef003a07ac008809d114202547558e89181e0b4416d4879803a004404e88908d5f0eac3aa81c700f207bc0f6806122e6201c00e81eb0022190404e86af10f621e427b8cc311de0874459487b90f62244459811d112b12c44334891838e201c05681ed01264bec3ba487b80c207bc0f6917311de047425888708d5f018438781ef03da45cc0a6814f11e21a24357910490f3201c056838f03de07ac39281a90f3e1e0499883970da61c1c17e825b113621ec47b484188223b2a418c70f23c1208648288c511b90eae0f781ed00c245cc4738807003a004404e88a9043a0eaa3aac75506a20d6c454475583de07b40309173107a239a279d16f10e50cb63bc914704b90b66473814f111501e63aa807903de07b40309173107a22a203cc755116e220c0e581ef03da01848b988a5029e01e400e80111076027441082d9012a3aaa16cc80704a620ec05684f3071e0cb441888a105b21c24454483189e6201c1c781ef03d6190445988a90e121de4462879f114e22ea410c011003a027441d888303d60254744475580f207bc0f6806122e6201c359c21d11e611744224201853217cc303407980f222dc100807903de07b40309173100e22a4441883b107a053c0568779234a1e7a100c07903de07b40309173114901e60f781ed00c245cc03c820111cd1abe23a86c680f30074008809d04020eac03c43bd83da025c74c43ab83da0d6c74c8093108d0806008801d013a07bc0f6806122e620f474c809900f3224c22e883880c30184100807903da27fc43c42619206211c22b88fc80c3201c03c8061043a08040f6826f075640a2030c3bd04c2080403083ab04de138427388f111e6068c23f8569884a42521dec06100f216fc100826f214d0eae03c85bf00c1098603c826100c21c0c0f781ed068206ac1a186e50cf205740b48201003a004404e80f125f61e843ff86af0a120eac44884dd11250eae35783bd09ca24c2130c1ef03da0d040a6815d112a05a4100806100f2201c1c7801d03d6004448088dd111613d42728847013a146404983ab1d120b5c755420180c201e40f781ed06d20dcc4108869111501864318079100e24240f780ad0ad223e41a7821d00c22394462893f0e0e44b43cf877b0f2a096c36c8335029e226410083170ea90806403807903da24242b488f9069e087403088e5118a3e0c0f790130a6a148c31a88d9053240aa030c80700f207b4484856911f20d3c10e8cc31f0607bc80981eb1fd6074c0568833071e0784168820105ae09841338397203223643d38217063e06a46fa9027110205540308cb3263d15a648481d3100e02b403c838f03de00740f581ed002205a41a0889502ba24dc0a688e5013a226427a836701263a2475582d105ae0b6e9678396858b1de4998885a84431e7c3bd87a7071e02b40e985f505b606a2078c7032662344c41c407983de22a446088410442220c68987a70f421d3c3ff807901e2227416282c701da183c35988b502d22294276917481e322a446088410442220c03c8d130f421ffc0f781eb1f22233c307889b0d66228445a856902d2229203ccd130f421ffc3cf87950f460724381853503de148c298852b03da085c418889d00f222940b48343068222d433c814d09ca03c457688bf096e22e2418c2fd062e0c7c19088a110ce197c45d422191822104454870311ae229447082fd042e0e643d1879f0f2a01e444e8317063e0c8445088671176073c32f40798d021c0c41881ef03d601e44508641118a0c6c45988bb1936219a03cc80703de07840f581ed04c2404c7c98ff1209a0ccc70182210402353401680790ebd238646b88a51182210445481ef03d6238444e88cf0ad2226c45048e183de1d522b4c2ff0ad1235e0f781ed10d1210645481ef03da21041b5834102ba220a467c53503de148c144928c918f0c7c16248c583de07ac18e889a9083210445448c382be46a2455c1d92655229e31d87e2912b07bc0f581ed06860d0437691cc910f3fac7b982391ff921fe1638481058921ee10e88ba90f309bc9744877869e20ea436c31705e50b6619682d705b21f9a40fc74b01ae207a435d33f06f92196381933c90c323cc0b4893090bb211c4228351107121560898196909f07bc0f68cf490830d4c452483d907a220c1a888a4907b0d3c1b38888906f07b41e24821915224241ae88e688f7024c1b9847a903f215c0b4884490170d4c9984807900e231422e883c900f20f422d84ad118516562ca882a8fe71a048eb47c5a1523ecc14c904a8eab044c16246b389ca1ab2358c113059514860f78f2b05323c1a1cac39505bd05a60b485208cfb07bc0f6837722e519ee35986cf0d6109ee13d83488cbf18f408d87470f1a202409c872b0cbe03b4919466d891a02422ffc345068216d406e45678cce19b437d4533971a298c2728b848a5f1c0c2b383988a53381c70685f91c9114860f781ed0d2a0d2228cc1c9038e211a1dec4eb0d5d0e6e2a483b08027004c2cb839b077a17fc4858451109d141e6f98e1688831c442cb8676878b36bc3e243bd8966004a1d7c38902a24b421d6c7010a0d0eae056875526810ea633e867b0a31008e31e83070cbd007e37686c68027004c00f85ff124d)) (q (ReplayFast.packedGroup 6 0x173e04b88b6849708841d7828900c20d2c40381ef03da20ec42385150b9e09bc1bc8b09108a216c10e824b085a26fa28ac6e50e1a14522e7c8471166211c41d80f10bb20ebc144806106960e5c3cf87950b9e218c28a837f0cf205a442588568b9f201c0308379108a46ec42c86c284430a24030838506fa14c400e80f102d207b40f7933f036a1764110447b88f61c3a290c87305fe21ba28cc8e305fe2412253c1ef03d622848b7886684ef3534016875f0ece1d8487f87270e3a2a4c167827688f70ebc23d806103de0074008823705320abc75491c90a4111ee0f781ed20223e0414c9020875f0ebc07880610e22165c41586c104dd0ebe307828901e2018429a81ef0032148c0f5852b03da456431a86b70d7a0ebc2ec85ed0afe166410b847b0c82129c28c884708be23ea28cc28900c20d2c38487790f46202428c891911be0c3498b451983ae117c42f89810cc1129e42d89391206074c186866088f714041eb8449037606fc1799328875f2c2490181ab10d5098622184b9094e0f5a110c40d088d03c611080f10a3207b40f7828900c20e141be933f0356480c228847a81e31464078845111a103c64038519015a018400e801101e219f41bd809d04c2223c47e88ed1162071c049821d0eea007429881ed0816105474f42618a32115c22a85cf0efa098428c845703a60eba3bec8f3095a23a22e7c0210032007400888b7095a22ba1d7c0610696201c1d7821d0d9e1c1c31c877d0f2e473c0a78893095e225a078c0f10443146411091fd08f71174491422188a21462078c51901e2223c22b8455112612b444640f18a3203c4494845708aa24f4256891c81e3146423d845508ae01841a585cf02d208843d380f10a321154130c261095a23ea110c1c700c20d2c3a782211152240404984e5233d08861108093117a243c25689308b9f0e0c030447b8a3201841c181691162223c49488fd08f6248228cc519108e173c4318851109e22ce0eb81cf10b612c441a484f9076211c3818061075e21140b48375109e215c41f86790dca1bbc425c84b09ba47f442d484b908e1c0c030834b073a1e843ff881f15da16ec42f85970bd9146642385cf10c62144030834b100e20e428c883b070605a407888570f3e139445e88b301ad173e42885cf089e216a2e7c061069612c49018835095a12bc24e81c3108e212c42f88530e0e47141888df0875f01841a58807043a173c1ce42778b0a339c034422180c20e0c0b48807015a0e3c2918531116a220c46088b1115213d433f8151038e344c2e88703075e1e7c08c87e30c6e088413b88a09177025445e48b38ef608fc31c406b836e06c403548ab80b6327a3a8c4e50ea1229e0ad8196913707648b38194912b013450048919f720a6c7c9487b817a009243cc15f1155177e38185bf06d24222277c5ab0aae15bc1f983b9001600341eb840d09de1a342ef48258a960a944128d8490ef020c3acc03f01411a1e3ac83c28b131a1c29b458783c64b72237c46f0049142e2c4850b0b0d15ce2b9933482cf0c3471b924c8027004c0b34649802619222fdc0130bf51a36009868c89df004c277413d802604f20adc01302b503ee00980fa8c87004c32145918026164213bc01304ed2076009881c84eb004c13a487180262ea242ec013197103fe00980fe907b004c8c04831802645c2053c013014d009600980248a6f004c29b43958f461e7c3c68795072913ce0f781eb09e623722cac7110b29202e64b8de88f7708e41228e868eab39b411f8f6e8e973fbc11b8e928277073c09d470f83da4c4a358c5e10bd206e60db81b88d5f074c1cf46658e06202a316c7030e9518ae1a587ba8bb7017431645159a0a018213dc16104f512662bb849889b3039426c449b8066126a0fbc54d03ed13ee2a0851488f3075c23c44058bb61012278c0df09e10ef61c68e2a87570c0c71d42db86ea370a0abc3db254d041e381928681cf0c1470440798e0e1992030c807020e018410e81ed01ce4d1c74c842d2049018603c8061161222dc22e883a820f07bc0f6806122e6211403c8b0908ba23ca073c0e707560ef41a7834d09f613d40ab81d3100e02b41c781ef03d6227408382db10ce22ec3838311073e1e9c0d4811b023a228432088b289f7039c1de834d069e018438688b522ee18c444e43bd87560ef422e8902877b018458480788757039c43b884681cf07bc0f6806122e6039c47b88e7114a0d8416d88c881cf07bc0f6806122e6039c43888e7020e0eaa073c07903de07b4030917301ce1c1458488f281cf13ec0f781ed00c245cc42283bd01ce236a27dc1ef03da01848b9831111cd039e0f781ed00c245cc0f5864111de18ec08e807909f6232447380e70c1e1ac227dc1cd03de07b4030917313361e8c1cf88e6877b07bc0f6806122e621140e6830911ce0e7c3d18e3b0cbe23221d5c8c906c2229216dc06103de18ac19082c6820f01e40f78107118d01e616d8079107207bc0f6806122e62224403801d0022220c04e821d07790b6e0f781ed00c245cc03c883d111501e603c81ef03da01848b98807003a004441d885d108a027410e80991d3101e63aa801d002201e404e91b880f30eac3aa8079003a0044357809d09f6224416d88a10236225227dc0610e1e13ec0f781ed22e607ac46d88f1114a1a2441880930d8e) (ReplayFast.packedGroup 6 0x36a16ac0ab24550b4e05591ea85a302ac2ba42c5815644e20e0c0ab0df505b605581c0819b03340b680f884d316b48ce85b7234d07d60bc824103e909862b5875c80c717c4031424b8ec21c74930422d805a47920f6c54903d902ae055822c844300b493d41ed853646220f0c0151391077601c8644834b15040258276830300cc30341698a960a649804167805a13e20a8c01b08e103fe0eb863b02cd02e605c85d1065902de31d8106815713f428080ff080e05440b484130a0213f407f8407085a109460c8d2f0a0213f42038557234233342e38bfb07b6028c63e8bd9016e150405585830fe21da46a682351a2a1b040c98d771b4e27ea0b4c50109fa03fc20385e702a103fe20980ff0b5a16ac292852d0b3613fc280842d084a3064697803f0bce05a46a492c307b105a666681e7074602dc055803f09fe13f496280a108e201bc6b2847d08fe35dc4fd8bd90a7a17c401580d11129058e00592c282a72b642738adc81ff03fc0a8c42b082635d207fc4fd0a02452c215842d186103c605791e681a70afc0b140b18bd22eda03cc0bb017a03fa031c54d1925008627384e11625007601080610696201c110806310c620fc33e837b108e211441c883b0392053c00e879b0f4e454c8e7401d900e01e405880b500c6008441f80610442218c1bd88390cfa21140a7883b043a211c0e4801d00220274417834b03de07840f6874f01e2034c7378e95030203b401b80cf261a1c5c752875f25e503c64038079016202d40d2802100c620fc030822110c620ec1bd88390cfa21140a7821d108e072400e8011013a20bc1a581e103da0bf415f8317072e210c3d083950eee099c13480d31cde06140c08ea7049a00dc38f881881a7018c010883f0442218c030883b06f6026441c40798042018c41f80610442218c41d837b107219f4422814f100e087442381c906960e3c162807905fa0c7c18b8397106a210c3cf811b0ef606a4370825a80f3018c010883f00c20884431837b107219f4422814f10760b14403821d108e07241c781ef03d607b403c884301a63f9c65e901105aa06a2069c807071e07ac0f680d303520b5c1698fe881a707ac0f68c9105a232fa03cc063004220fc030822110c60dec41c867d108a053c41d82c5108e0724403838f03de07ac32082f310a6046427b81a880c7088401080f100c62364465806100320074298852b00f21c1c384898b11aa1764584837d04c205a42064079913a01841a581ef03da4cc43d3874f00f222141be809302d24cfc46981ab102a480c46a40799612117446a4063900e02b40788061003a0044031867d06f602740a8815300f2220c444870d012e116c3ba888d0b76472a03cc06100c619f41bd801d002202740a98151100e02b41a585350a4614c429580d3114a053c03c87810f361e9c99883970d9e1b4c383833304ba22e416888c5114101e633e88a5029e01841bd81510a6a148c298852b00f21c3404a87390e9e201c056806106960e3c0c080c700da06a4284813303ba219a069c0630cfa034c22d845d0ef9034e049802100c2018c33e837b003a004404e815302a2201c056834b071e07bc0f6821d029e1dd47378e95180e0b142a3874f0e7206a40c0881301a604cc931415382a2201c056838f03de07ac0f688a905b2222c4738093043a0b146038e951d0e06a416b811910da23720a8c1d3038e222a031c22100c6074c48440638442018403188f902d20dd449b889902a2230404984f51212201c056806106960e3c0a9881304961e9c3a781a903022054099893d09622202125c061069607ac99883970e0e0bf447f893e82a724dc44c88c101262424030834b0e6a1cdc3a687a5102a4cc449e8707095e24fa031c2211182008440380ad043a092c0a7815502a6226448480630e661cdc3bd87a504b61b4c896406380c22424403821d106602b41a581e123fa24f43bc879f0f421dec3bb8257012e1dd40638249005a012c031424b900e087405682c500da201c1c781ef03d606a408c824b10da2392125c1eb03da092c08d82d305ae220418f8fe8858b201c10e806106961e043cd826f84b61b648e7424b80c20d2c403838f03de07ac0f6832f1fce1e6c0d4811b05aa220418f90108443088434c80f104de4d1c125426f908e1c0c030834b10b60b1427381d70f421ffc40f85bf1075088634c80f1268e0884125c26f00c2148c00e853100221c54415859907723bac206816923fa0e0a110c69904de01841a5880703da117445b85cf120616fc75281d3245a087443040638e461d9c979402183de07ac01082fd00c6088412584f3061a21f48b788e284970b3c18185188443018c46284b70a41018e187830106162082010c2890a2a008411080f10bb201841a588070a6a148c298852b049620ec45480ad03a60e5c3d187a710121ce406380630bda171c584807988ba1b42031c5350a4614c4295857f0b2e085c2cc88b9115a018c03c84a684970a2428a8021044203c42ec80610a4614c41258379268e171c1d782170bd90ebe1d7847b1d89092e4038289044201841bf8b090d660a2428a8021075e4d1c0f781ed1d2a3a9c14c8e6e8043092c11080f10c6a47f4283808f0bb2008400c801d002217b42cc80c308be20dc45745078bb207b445b85ed042e030c2834635849608841378b0908ba))))) (q (q (q (ReplayFast.packedGroup 6 0x192c2be42d185160b42162c5250a5a194c16249518a02223a207c5ed1056103a49fc08b0049162629e870e8a6727b476d41e183c20f5226fc5330b12299c26f8b888f6312143d8413d827a134a49ece7f04763e2249dc241046a3a8249cc8d314860da45264923a49e248a1adc35b148524de21284131f7608d4816493584e60d02499cbf307b124c697e87d3046a37da497caf5089e2bca496c34f06ce2902495ceb51f4208dc80c4343899630e20b0c34702c219141a14929a04a3b3c11b8fb2924f120410140639d8e3b5476680631ce9249673a842d1f65248e6378c0d046e3302490c13d0f811c063809120923f10b420984251db124761c28383063309cc18c491b8e52272448cc01507b11936326857c922f109484d4913a0363adc11b8fa29207240c12189030472409a47cc8f91bd501960168064912f064c44b838491e323c47bd476b8aca1dac54948f591ea08e41218fea921f1504387490992120fbc1f5907a91f323e46ff490da0323e8411c90728e971d2c7bd490b8dce3462484ce1107d23852483c239048a3a8a480c541120124164828dd9047a377a482c239048637d2481cfb51f1524060168dce912f0adc44b426da5d209b411d82411f1923fe1f78de291fb0f8c1f28de891f723ec86483ef1c7123ee1f183e51ca123e611a8e2091ef0e141c182b1114123d67b7823d1ee523ce80f823520e523c67f782351ff923be6f182391bf1236e2da919c91b3236446d8a4f06ba296a476cebb25d923a66d88ddd048a385a473c2411d85239612182451d69238e5838f1d15f12386740823f1f15237e1e883d30a364a2a46ed31111ba08fc98d48dd9ce608e474b456d8ada194a46dc34f06d2295246cc36706e60d6c59d48d780be056a46ac20f119d1b1638686c4860b0c1450a89fd060e281a199c33305b20b2a469c36106da0dbc52d48d18c120b1a467c5c30b8a029c43948cb8d7216a42e348c9948a13a45834305a29a0c141888b2686630874198479d83fe0a2c108879d0da5231e5058b6d24822d9a462c1bb088d230630f84f8917f267c4d980e7131d22e62d48696916f02246fd48b58946194c431c33310c506f60d881bd029522b61c288ad070522ce139838291630ac415e80ea915f0e440e0886f858a21ba082c105004916e637685b890a30af4192438790a20e1a456c2b1069122ae2088ee89153460c33b8647042116e62dc864a914b03a424148a18d2a42ba44ec4f30d2d123e24784be90b7064442d48998666487a429c01510a513d60c583af09ea002c050489786920e0a44acafd0c2a2db2449c44f15f51f6e0e887da912310fc27a488f81560f5a446c6ed06760bea445c2d10659222625984b5064922165e881af230e149419648838b861c342e286b910e7192c0e043e18dda0cec17b43df90e60f7c1f683e091030cdc2f243198632470243ed201246d21ce76b8edd07ce36d2437c68f0a6d21b62a8864d0a6d081e61d820718ce142a247c48f0905212e58e884b16d9219e0e8894890c70e5424148619cce36ac1f68e5e8c9f14041ea464b8c9e192c29b485f9ca237f411c8de890b74b14050812f075d21662d981c090af0afc1c24855840e17dc1f68c3a90a7006c097478183820d2416c865281b7036c0c781890f01214619e816c909f1ae435f81c08ceb19ac33a81c086072c6c1818b5a90970c245054847a30a12fa422c65b212d210e0ed87b78f6e12fa1e7c3cf097d20fe2e386850a6d20ee41f883b1c3d20fe41d83e5213120ee1f183ef1c35051604c809712b504fe09f814502d920e6834841120d920de4c9835d135111ae32d853d08d520d636386ed0afa029a40acdef1fea3fc478d88151ffd20ce24a83f8905f02042ff822a904301fc04e481f996e41aa40cc1ff05160b6417784f30a6d20560178506902706d40d78198900f1bb437286768fa71f4c6f083ef1f811f4e1f483eb1bd11cc62bc873114ad15e61b4836714cd125e24b857905e204bc25e86528f6b0f9c6e747a58546498a3c0c12f02d91df62b28ff68e9b0abc3554737a0ea0abc79c47358d760cca399c02b098d1cc61b98b5c8e4739741578ed48e3f0abc27c42e385c632da387c04b0aca4a52153c2a71f711bee56889e906222b6a370c3af01411b4e16882108d67263c4d98307133d055e0ab86b28da30e1488d82c88cfb04f426a415782ae19f4557415782ae115455b46b3a49225ca33ec457156103be2a580ee8cc32d641838b2488a7114c4c4464585b20a0a31ac37f10aa0e0a2e7c5cf0c6a3b9411b90348c6b08e41228e9c8c07263c22b8b208bfb209c8d384c88b9f39e47e4823f1f0d169e7c48e7f047e3f722c4c4eb09ba29822bac16502c200922b9c1af238d15ae67f83428acf030c711453f8bfa2244784453580b201540b6452b809a0f9c2954531806205ec88c452b826e00ac0344521a47204a423845198a92466228ac29b0f69141e3e991570735102e5378bf484eb0c5c13a4409881610242d984d4815702ac4554501815615ca27fc0ab0b1113be05584ee816302ac05844fd8156159a27bc0ab24b113d6055873089e702ac2d3438781560e1a253c0ab0a7d11ee0558c14875f02ac96a43958156180a199c0ab26850cbe0558906865b02ac874430181564d32029c0ab00a50b6605591e885af02ac87e40db8156) (q (ReplayFast.packedGroup 6 0x22948d38604928f251c8e1894e917f22fc4a54b6f859e0c92585cb0b09da2912290c527099214825b2cb0b15f22c1c8ee8a44969b12348be433983660ce417d4087810e333a5a4cb49169a10a47d84b4d8c3e2cb45a64b5f9c5e0fbc8604b5d8c2a2e2a5abc6a709f121ee05d887a96a301542244b4d83f21c4c3af90931fea39ec70c4b4b889202ec15d4b499cea1c4c76346058c0a0b2a00fc6e7003d19368bf8224879b0f343264b2b9656377a59fce6f01863762297c3530a5d2cde7d890490532425a304c60924512c9e140853e94d345ac5938a6907da3d8c597c1791de92cb60fb854b0a824302430c17d02fe2182595c0c31ce92c9e70e909107da42923e7c7cf248127067d9871321210ca64e0832906ca0d345a849c193822bf2529c02116311f160af84d285230a443e24a4d8596120c52988a4852329347ef829120c52bee37686f30dea21b23e0c5ab0f812aee0849162953b2aec5538353153927c64c589f106222bea0c6c18d0dc119863308b8a964747f45764b219d8e10947674b1f8b6e135a58dca6308ae2972579c04b0aca2a8a535c0c30e1d21064208a6a95233c7438089a8940f2a445034aed88c632a2093c12704312a465488b6f06e62962548c36906ce29c23a8c6ff0ea122ce41091bf0c4f01f409f41278c4e12c409342ff87060adc45041bd85fe2a42093c5e704ca028c31381090c4e178c45985990296459c2b981bd024d2a46183898a824f049c5488aeb889232a248cc45908b625ca183caeb060e2be2479c2d311e522ce45985e704c922ce31381d901450ebe1d791be8f93037c23d4405880a2462398c7311165189e3e48218828b051431347c98bce1f2207dc0fb22451f2613287c915cf47f40514ad1836249ba3e4c7c904312416051885b8142005442d477d8ac61df2354c6a9211a1a9c84343818e060e0247ccac316de0d3c5a848d1920a23e23e4c5970f91038e46880e292a7128443192168607254c96d8303131523364668b58931b26cc188894a92a7254c5ad4847810e10323e4cae715a2211c4c687c908be0c12573c2190bce245a570c44319512b564a2845d13392b364b489750622250a4fac08702d91cd639a86b50a02297a4cec9f5133a2b34505499d861e0c2c5b64837906e0da44ce4ad18b3208624fac98b15fa0c444fa4acd861a28924cec9a9069e2672565c98d08ba1f22486c35d06d22cda472c01d115e1bb4914426384c623944864aab836a017a551d0b10b051896312862f0a6d038e1638d4b0599015e02b80e28ec71d8c0fc4a4394864c3c83e4aa19f563b021e8d34907a12a7e3899068937f20341478237137d2a462b7888e951f192c17c43d1a30a0f4465a857705f123ce349853691cf0704280865291cb08f41218f8084c723cc7d64115822a2a3c4738fac822b2a3c4728262820b045408247378e6e3e82070c0e105092a3e75a8fa1048a41ca546c5fd0b6e04824e0caf506a62c6242cc9c110b20a5c157901686b345ec363432996720d645b7426584ca0ca236dc6db08ba113c4d046db8db62692194c329217610bc76d4a8588ba2fd44b44a778a820efe2b283be927f29dc7df427b869209ec49f4a7f882e433253cc54b21c509b697d826c94ef42f414c905494eb397420b8f448c9319442f644078b5e19241e4840694e70b9419c816c852b0a54155829120b10a567e282951f2918ae5618a01155114fe315853e94d7423c20b8ec694d329a476d817d1cbd29a60bf81791ea11aee35d86b510e129860c8818b02d928e699b82868b731bcc2dc4a2d8a36464a072c039232d038607080e490b33dfc7c744078b5e101a385c70b0ced16be2d7885893b33404206466f86e60d9c58040138cde004a4e6c42f082a3ba2459c9db154921ce38586c690e30e4c4394669859a22cc164449788921bcc377860d10e1004e33484f30025016602c849683eb0aa40fa45df89c2177a496c92d1459234e46989cc92030f9c480492d86c224b2283c5ab13b1033601c8506806300c406640238e0e008a21ac707086920a63048a388397072c414449980b6126252fc5c50b86007429b42d183fe0b42424c3a51091296e0e78ad481970e3406542098396082252ac2a905563d02521c4270822420248bc9171485294e09084c8949b0aac14a8f9a85874b0469182c2923f10b42128ec68a67247c2994917884a10ac83e4895912a2dba449c89315f90c0e1858a1485ff0c0c17f92d69097245c972842d1d6d1f263e4884a9487421c213907881cb03940b641658036059463649ed8e2219da348c7030d21229645282ca93cb14b42da856d038122ae27384e914b514ce29989ed115520f691f89e5253e2aaa2a8c5c50e1a20f405385509483278c56083111551235638681ff051607ac46a486d90da070251fc63d2441266e4e6899a94332a2c50c8a80947736a46c049cd939a372c556437186ca0dc24cdc99b1511281e5038aa894730cec1404a2b882a389a50fca851511287619d82b108f522760af889c86a30d445e54a1986d628a2362c68b0d89279e27389e6940f48945614a0186a62a7a080c101021e00924fdc7070e062b124eec05325e122760db81b902ba22724edcab506d628c24ecc5570b8e0ee4344800d057527361b283631471270e383839893372a0454591dd145121ae4358384931f) (ReplayFast.packedGroup 6 0x282a1b2c5990d22044c05b865f02c64b140b584b5093e0a241ed925f07f20c5c09781f70c0a0ac40c884f514c210fc4a383650d563cd2302c6050b6e2932348c0a30cbd19be11c90228cbf02dc132465392e6205c4ba45fd945638b226dc5c50b86263c4674407885210944064295852a2cda1cfc66f12710d967a88fbf18ca4152133c429084a308205bc0b70b8a170c2cc83f90bd2178410982fd07b6007425a84b3093e12b4133888907261aec46788830c9621c429383c900a61a248ec8521080e120c0768bdf05f6046413482910db61a0c23c8707073e1e8c3a3813914e224dc6ae4269925e1d24449834f1ab9099e14483170c622c140c48113057a1b1c05181df0d122e9c299418983121ae443188e6831318c4452412984d223da08ec37f164d035e5d08a2124822e5a05bc4b32556099c90f88050b320fe41dd85e90bc2084c2dd82fd003a12d424f84ad1112246c1c9812901da0a8408e8479016e035c1a5837f070a063c0c4839713aa044408180ab0f46008415383d90e8e1f3443d82d5023204e422e886706e22892194c9e713c5035e06b891f084a3a6a06bc2cf05fa0f6c3a48b4906de0d944ea8ac309b62afa05bc2fd016e24a41a5837f13aa035a08ec2fd023a1e3c194448789ce269a194c65312520d2c19442a1803a028c0b18933175904a6402891b2556487c1dd85e90bc2197c23c848706fe275424185fd0251035e17e83970f461f345fa80b70542219c1b880d71741121e955921f05fa1a4424184610bfa14fc4c586ff073e1e8c3e684871622139c58745fd89060e4c17385fd0992132c058469187264aac90f85e90bc216ec17e8bf5016e0a8429f836105ce0e5c05887a30cf21f343488867974a2e7c9208a2685430bf45fa82a1163227542ef8b12816f2fd456089e3157a2b0c05b8aaa8cbf4aac90f865f06fe275424184c9025311c42b5812911190ca6194845d1305197e17e83bb023a4aac90f84830ca6219c455865f0339219e494865fa58a11c409082850a7e491a329c45d12d10ca622e8328823b22545058b6d16ce1bfc08e4267863e0c5c14492ab100a16641fc83bb0bd20f6c24f84ad0ca6246c58284f30b8e197c2aa82668cbf0bf408982bd0146219c503865f123e24a2433c0a31352219c45549a992522a12133c59903ee20149558317093e194c1ed8289160a02c433c83f9123612b418f83bb0b760bf44fd80a3068605ac526834b05620dd41338947884a104c7dd905118ca3d3a433d13d0f461f3422e84e7128e274492089c48f1f117427389a884cf219c1338479072e475c3d187cd1665099e59c8aa90f1e2c74569821d04ce3c9430d8f8890cf2fd422e886715211e3e3c78b6c83ab07544334a85950a197e55484790cbd27ee2f4880525560c5c24f865307b60a2458284f30162120c29984cb02a3054420648c786d21a423c7ca0b163a231c3c7872a8cbf2aa456089fb15520e7c32f87a2960b000c3558ae89337234c4cd4645970219120c6c0a3007a06323a4c98b13ae2a1c3a48a88881310242694aab95022fd454446518de6190417d812b0ca1229619988e70d162292538c9e308ba250a537c46307b102fe03e80be82b305642414605893e1812536ce9b1f61294e0218cab032e2aac45349d591420b9c89a494f977a2752010c02114a516362c6894e94970b4410849cb9492292a270c4e116d1269e26d8b6a8043008426d8b1489d313a45378a7109c229b23edc1d32346031a153c2a7138e13844e743299bae25244d387db13510a9e27384db13950a865fa8328853b2e7415382a1053a3f7a527c54104ed28a62a0861a943b1c9c00280688fe70a7c5ef8f9086532c6457e8af506521fca467c393119d1f6e18787da939b47c414f44e989d22dca4afc42b13991776372895e86df0dbc6d443cd8bba0f324f2c703267522160da88848b6316c48c348b58dce22d23c0c3910f01210e0ec88428d0f0e8c34349db8b622792467c70d119d20660f7881892bf1bbc50e45798af2276a49ed023046e3b1a1e5c3cb12bd24ee5829318925324ec49e892886ab0db44968355149d13ae5458a2909d62a224cdc99b175224e21b7c36106aa0dbc59d4bad8222040c0124bab8a264a020acc19902b2057c2384ba98cde266a54acf3920e205ec75a40df81be376c304827e908b211484945ad8b5a447c8ec465f93c6197c54a4ba793ea214c15d4ba383fe08621adc92d15de0d6c5404957812e255a5cdceb70d5639ca4fac7c113ea0aea52ac31b265d24ee49d892894470854894473789b6288a153cfb3054a42a214fc73717360a7c1538f08853f0a8414f8f188e6f1cdc52a8faf055a3c1a57dc6e715f52a7e54f8fa0973b43c48384b9b85460a741528f4c85f3083c17c4b999eba105c7354b9587f232dc10c4b7389da2dca5c9cecf018638725c8c1bf0df2111a5c4cf471f660abc8544b8387260b9c27945678ace3b52524c4db09d22922596c447088a17741eb45819026027a245c443088a015437b411d8c7604742c0848a80f301e422441f7965a07dc7e2853d1f812586173833b0381257e43d844892b33d0c15790969283257c4ac8941040a25825c0c39104fd2df62a083b696bf12743024a6996be0fa41f58e5290c321845344b77893a485a5b9c4e317452cce59991c3173d253e1e483f88c0b))) (q (q (ReplayFast.packedGroup 6 0x41942a08e0d005a0fbc0288a6b1d6501460288f371f3e004483280011fe6159470683ef0a822f7482785830fe21da46a68243046a03f483340519f3e004483280011fe6159470683ef0a820144949822080a300047f98e0d00963e7c008906507de1504600904700a20a242b282770262160c3f587ef21fe1ecc90d8811059e41641928711030e2fec83385ed0472499c80b4187802241947cf80011fe6383402885410aca0fbc2c187ef0f66204482c803f00963004823813101da14fc14487eb21fe486c167832519ee12a4482405187de15042b2928f263d0046008805120b1004623f801080a31094831401180a2004482f8e0d030e41642a983f3221e105c759401180a233dc706818720b2154c1f9910f07723acc00884ef085e419a0c3c0011fe6012c7cf8f370a9a0fac600818680a341747cf8f370bce419c2a380011fe601447cf8217208e38341f28c00830f085c82340fda342405a024c541253a3532000c0011d663e7c0248237202e16dc82f842120c5012670680011d6603f47cf821520ca46ac02440fd8002289c75940f384260b22024d05d0852176c04883f120b10006000804904260b1a024c0491c1a08548328f9f000203f40c3931f0ec21c743b28793209e15045d58f3701e64a6c82e8213196e411c167813713ae0d9c189418785122eac29f40fd800203f41098f9081fb05ac10a90651f3e01247068001209e03cc0c3882f0bfe405c11a8213208e0b1c07e8cb714fa41740d3830913ad03f641e8a3b0c8e1c2a079ce0d042a419479b80f3026e084c823404980020854832813100923cdc29f80a302d63834079cf9f14424c7a024ccf7007a22cc024803d03d633dc0ec81870a6a189c012404981fa144a000ccf7000201240c9803d01e6208431340498002084c8238e0d042a41940f58f9f1e6e0b2427d87670e4e14ac82e857b196e0cb48e081910dce1bcc1c288cf0bd900061099047042a41947cf8e0d069615045ee8f37059213ec15181370ece1d9439387930a5641742bd805d196e176c16783d713e60c4c18a83db0c761c1c600800100922c5c9984a2781863832510d11101e928665418a8908be258a508c2a90c35282e79e9045052e3e9a4fec70d0bd927ee0e980c6873f0e7c6ae47638a8e1d8a4a8c68b22bd10662498950873f3cd41cf86cd046a090c20c903693cf3fb411c900293c74c8c192476d869e2bc21e8c3d10ed911b64b189d708da2a024e9cfff1ee60a647f849d189d622843e0410f821e010a4e2c0971309067e10b89c48307067c91e818292ab0fbc61f4205840a274c4aa84b5096228c422f8a34938b08540934205840a27124e5c1cf0c760c446844205895a28c410284af146d081624e8a33040a28ba4e2c9c5146911b62368f96938b11744aa411783a2045c09c45b58b6a07024d4c5a1044d269e72c8e690472395a44fc89f1a25026e01992f50135194692e86509337110c22481bb13e913de0e082e709ed07e601981f8931f26cc0498a64872b0e544368470892b0a6c6cb412f892a04ba4c1ccb716a208421acc3590595135e0d584d692b320141084947893a2d7c0a18a4c92730f342a849379c86013c6dd48f385960ccc14388f315fe2012499cdbb1dea0f9c77045b58b6a08ba496c47f07f1246e2a983b88e471c8c4924827850a209c00793450905241e97e89311475239e4ac8fb091c3020490248df8daa1aea469cee31d023a446de8051225522ae1f78e28914b29945ad8b87117a2e3a097c05b025d22560ce887312521a2419c4357893a237a044c2e5011205b21aac92d06aa0d5c1ad489180561622446d27915591c6e1d1804d0e3521d674985651df5048e43a8a11024627f232ec6d70cb908ce0da8233269d21ae28083d68b23151c2c848178896133e04584cf037120363268cf28e930db429f87488f1f40747d48239210d1d268b9835a8ad310ac2b444eb90d60d02196c1ff05164cbc8b3832c899f133c206433f86da2a242758f1d15010226044833f22020382390c2a924c517f671f85fc873f08d4121903286db234c1cf436386da28c41b18aa48d874bc48b0873086db0d841b68a568d771aec70583e91c091aee1f783eb20ad197e85f83ef1c590e7e1cf8a1886af2a641ab8a2e8ca71524390435586aa0d6a0a5c109195611fc0a54651812208622c8c58d1fc2150c7f1458d8a8214f429d8fe48673292419c456ba16a238448390b48a4307ec9798a7889eb3f8420a8fce86cb3ecc8258f471ac2429219cc9cb09c62c4a0eac47903a90a8623c84f5039a2692075c1bb01d621ea134c0b7003a148419c84b506ca02dc1348dcd04c909a61b28599016e222413482e524be0ce40c6826484d3166405b932506ca2224485821305f606cc1a2833908ee13541fc8651095a12cc25a849f01da0bf42b582a1007a02842c68083052209a22b5d0fb0ca50a46148842505290ce605b801d0672148638686c30b224c9219cc4ad093e0d9405b83db0b32084c44483f924be4c9448582fd0cbe0e141bf8339090614848d685b70ad60b9434882648a4314842648d0305f616dc0dd812b14dd1a460b181911122298232fc2cf264a242c241869105f606cc3f280a30ca6197c58f826c8d23132454688268cbf028c4cd8b488ca713a44cd90e48c0b25944ba863d0ca6250a27ac47903aa) (ReplayFast.packedGroup 6 0x17142e1870d0bce007407185e10426018c091810d0d720df4438839100a6190c19284b102c204ec29b4161828e218a09dc3910a4e140457085b713a205940c182ba821b17142e1870d0c4a04ec0a28b2125e20e443458533021a16dc0b0413b87ba4bf42bb805306a9048e2e285c30e1a048c312819d21f6149c08481030312376c192813b0b5a195431487d314d224c430f82010d750626293801d0c9648e40298284827704245848ddb064a18a4148845e824717142e1870d003a1ae44388267109e190c192810903b2294c35c8675109e140419281091169018e035806306f64b82031c5e700d60d6c071863104ce07dc1908317063e0a2410985e10e1a1a64197849d00c61f4c1ee8a690c3e07ec0c4876505661fdc0b486ba80c7127438685090356070c318826703ee0a242f082fd0d3216ec0a281230782018c23b90e70312251c1a58377027611442208aae8277252c45f899f11a61c3c09d444188a22b5c59e8b55083302b43ba40638512120c15982bd0d86018a1e0c145093a1c3428481ab0c620a242f0869926961ca40c492eb057a11dc9788062865f179c035835b01c6099c190831f0426178465484bf05a3007449c40e98b8a170c386805306fa15f431240e38b8617140de80e907821784035884b065e0b4402984190d721ad4071845b13011066058826784ce000a168c70d07821784376812705a2260a197c35b0bce1c342e185c501d201ac00e84190dda1bd457d832f07b91066386841901621a249938532883306c428490ec878317841e040e980d60d6c42585c30b8a06f42f080e90783235409341bd803a190c3148440821b17142e1801d0726220c32589dd164103a618281bd021a18c416482cd09060ddc074435b86b602dc09385e1016e179c46a8b9486b711fc03fc07f0c6212d41ed806b0e1a0fc423984ad06b607fc14582130bc203cc46a82cd05b213641bd86b903be222a1adc5c50e1a1a642f3801d0bc220d41bb91d90135069e061858881370a2487382190562026c1ad81a70be217cc294905b1f323abc061890086b7439c1ad8e8109f23bba1adc35b1e2a3e2c7ea8de91f8e3f6c29880d1074e0134634435b8a9613e472290c3009a0f0204dd0e7000210641ad90411dfa394c107839500e2030c04d441983d23f647428ded1f1e3f2c06c80c300e21c6a1cad0df1dfa05ec7b5435b8fae15043b0871d0b0649842b29006841f410477e82371fc5069e29e861d10061ff43b4871d03f6160c93085651eed01fe2f3801d096a12cc1f8807f0432178426d832480ff01ac873847d095a11cc1f884b3093e12d403f83db00d617142e1870d003a178410988d513d6069c29b82d10d721a2c46d89cd033a0d6a0d3c5c50b861c3434c85270bde0b6434282110c4a260c3068045002a0d2c32686371392113c34186db114611e4727853d034e313c42c8a0b0ac6079c2d28552834f14f430e88030ffa1da438e81fb24c23e920acc70d003a45f402e8bef0bb221c4369407f8bce0a2c0ff839311120862035c5e7014601fc37a86f9051617fc0ff806b17f605641f8857c82b301fc2ff80a3036e06c40cc837b00d61be43868393258a191436086f10dea4c5452f407f8bc2028c96285c50b861c342f3801d073e056425a849f09660e543ac83f110ee11f4239803f00fe020420c88350332084c10781a68833028c00e888310b5083e4bf84431612023c34c85bb0386064441a820f11e60a7c4f5898b11260f944978707069e093c83a8f391c1e0044837439582b2127c1cf92c50b8a170c386801d10c602dc29b841908e2120c35a839488331c34344839585a2049a0acc39f01462c2496285c50b861c342f3801d17f61c7c29b855d08aa05641bd884f03161ae43608379104e190c20c8483091e07dc1ca8131235a4aa401383dd0896117e4c2845d160d112e61d8c4f0bee160c3968c9482b3115438680a30e3e2fec1cf8b090b86066440990f902b21cd422541598332204c5848483003e05642468817195111565fd839f01464b14386819108aa18a48bb895288ab028c0ec81af003a170c2e2870d17f60e7c58484bf10da1ad41a188430897112c654445388a6115422f8b0c8e6f06d40d781968c4b007431281a68e3f2fec1cf88628d1b263c45241b98d1a06e48a0470b8bca20648c2439f814600f4050839f010617fc0c681bb16450e7e08484b3007a02840418ca50226064c240847f0e1609a41cf470b82c617fc0c681bb093e00f4050808308fe02dc23185e7125a049c2bd83d88dcf40fc11a8fe0873f290c1cf883c8d5320dc4bb46a38e2222a2343c4e70e6d17fe14581ff0bfe085c23f81268bff17fc313cba3051517fe92f86eb0362142437c81bf26aa111c23f80b71951176e354907520e21a8c83945758fda2a4a1aec36f06ba2c04545834f15ed0d7634c8a3b06ba0da4577444f8aea25cc227896c8aeb114422e8ab68aa710ec343453582ba037c1a0452b888616c422244fb88060412261cfbf216e230485e42c389860b0a277c46d084a1aac7d9446d908a41a2210c92b153d0d6e1ad892b07c90fce1c9888887cb262c544846d150d0c562ba8afe85cf1b9c173864484ef15540c384fc84432d2c11241a7830e1b1c2e341878b5220fa07ec5db012101462a5802d19410046015871e80033e7c0008ff30022)) (q (ReplayFast.packedGroup 6 0x2f9a0f6c1b10bfe0f6c14585410f861fc43b486710fad07161c8835d06fe310c6708d1f019e0a5c51441b187b60a2c0ff8391036206dc0f68247066a493c6028599184e2ff410c802d0a821f0c3f887691a9a1f5c11a8289181a0df495081c509e2065a19ad25f04ab0fdc001424783da0f6c001859924be091c04d8188848f030c014828b048e243c20b8d6c848f105c63d41ed80060fc40f6423d8a8208dc0fc41ed976a06fc37c8449082e2f5c0f68203885e2faa0f6c0031ac608920e3c1c724fe253a0f4c35b221d07166048bfd053230ca001c1ed000600bc0e2819f05160e4c2de81e90a1e249c57482030bfe309c6198c0907da0a642358c5f24d6302c098865510a107160cf81c5249e07b414581e915d2080c2ff8c27181a301411a816483db000c0f685ff08522ed20f6c0030852080a0e2c1c503da023c11e817f191108f6123824518dd07b657482030bfe30341218c2c838b0a2c0e2856500060e840f4850f124e2ba4101803b19be17fc3af8c33181230b42f9841b18f249920f4c429000507160cf92a482ff09044918d2082f7155441884fc82f308f497b40cd82f23d2c734817f1ec902ce2a4851680eb150c2f9802b0736146441686a10d361eb403a87ae80f70e9403d920c80eb03340f681c50f0612540a785150be6033c0f48039074202cc19a85a10eba01d41e5855f077901d602380750e2d02ce31e838d0236033c0f4803907421e643cd87970f1a20240d487e9175e18cc059855f0b3a09542e9417982f605f40bc8ef682f73b4c0bd90a6879b0f340be817b1da10f3659790a4879712244078632878305f40bc8ef88737194c1cd43778be60dda0d3c3ef034d0ebe3538f6482c340c41f7816084c30e8c13043778c3a462c408436584863c5211ec23d048619ba11ecf85047a3ec21adc51d08190d66367865c86af0c744148674814f14dc05384f30d910d56217832d88563bd20fec5470f8e1efc3b487fb065a07f219cc5b70ad50cbe01b80ef24c628743b3432d8b7e4bfa032d263000a019218ac4150856432a173c06106290a461f88356831b17fc0c6401980320a42150c6f305cd0756150850303a90c1e37885dc85ff12dc45a42d185fe0e12148c00b07950a362ff83ae80af15bc02b42678d823d1a11dcccb135d08065838b0308ae26120a4c149150507262138425082243320e3c1c5038e07244a441eb901623f447f41bd83d629b41f481bc83d707ac74d823504820fa475141eba2620fa449e41bd9d023e2c11d91308373076445341898aae361a0b0cdd107d237220acc37f120d052e0a587050e0e2d620a5cb8b0e122d6a04ec027013a439a0a4c98501262912091c7150c9104360ec814a81d345042fd40e381d2048c73580e31e5204347b685b708463d72091c0e31e5200fc65240e3821a3db46ea801d01c6085478c8f6b0472012420a842f1eb23d74735805d010600fc962802481c737540918e6b1e32038c93a8f6a824704342178f6c821b37542f38f6b021a038c78c410d829239ac8d08f290bce3dac6ea83ef0bd2178400e82131e3215040868f590af6017465b86a3119e048c98f87610e3a142c0ac8f411e323d348ea823506da48fc0ec832c82b33d047b38159059220642ab84251ead056600e88cf070a06448fe8a5515a9048e7a08f1918c20a2414f828d02460dfc00083e105de02c2086c5e71ed637541f781491cd649843f58719187a10e421d810c82933c642f38f6b1baa038c06189011eb215ec63084291eae05240478b988293155c0f585ab0b8e17842a8815881c73c7c0b280e31eae058401f802d07de15942a0804b0e1e1f0c22887eb194a1c6479483c3047208d47ac81491ed905961f78541005a04ec66f416187de15040168a6b1cd5052643b855718c23d344658759014601f45308463093202c209dc6df0ec1048e17482ed1e820a34000410d99923d72074cf5701c710947b3409b86b6171402983b9001a27242f0800f001644cc03585c30e1a179c04d81bd043207fc46a828b0da61e7465b86b50a0e45ec0ce829f06b2122c3a4898b148e20ec1838a9481370d6c2e28053077200344e485e1001e002c03585c30bce0074109809b01c603a446784db031204b41e940e98b8a0ee400689c901c6178400591330b86007409183d301d2190c08640e9827603a4427819c82771bd40db81b1032e03a2091c4a309420c92086cca909620c92071c5e10b8a0ee4007800d0e1a0434322813b02460b4437880e2827725fc27589d1241d048e17e85c50772003c899827f024618a4257813b0d721a240ce853f112a0ce4555413b803a17142e1864310e602c43588ad0824717141dc800f04fe002c89985c30e1a0c9409884b1024611f40a486c706fa065c0da90f91659048e35c86b50d12067429f874906720d92086c5c50772003c2e1870d003a233c43881890a0e231204dc21306b6171402983b9001a178400791330e1a179c318831f062e0c841ac86b9013632a425f80e38b8a170c386801d15f621b41e68b9114be06e4206409b8b8a0d6c02991330c621c341dc800f062e0d641bb837b0d720c8418f8213001a27242f0800b00d61a642f38509093a06ac0d781b108e621ac88284490136018c071845b1281038e04c893322da138c22d8999043a25f2031c45b089a25b2029c35b00d6) (ReplayFast.packedGroup 6 0x16ac2e385390bce041c1ed85bb06960e141c181c705120adc91e8c41069219e425684e90372130c3558de71fbe3f6c1bb8f9a8373475c3808a59134a2aa45b6875116d105ee2d5817a827306242d585e707f2201408384bd09564af421f8139027e05ee87c87c1116e0b4209cd167008606e41c283830da20b24334833b0f0101660c485ab0bce0fe405b81272556041c0518c39199206449629355031610fc0b68059099602c2083c5550879039e372870d1a05008e4a1863d0612046c38281d112d2039c08387470f1a20241d5825502721cac17080230c66012c01585f30a7a187440083ef2319041e4b487a31f2d039e31e830923ba041c10289630226039c4b884dd1bae45e41a587dd0f1a20240df40e786124774102815f01ce1354665817b08c225bc43e917881cf18f4184811b0e0a074434a896706a61eac7e8899125a6039c3d183ef0e8e224409c417ba3ba08140af84d5199611844b78435246e1a9c59887d0807b007401e846b0c421ad40bd446b807a1554388866708ab0b642e3403d807a12cc5fd416187220e0a01ec5e10bce1c448d08161007a0a6405192c508aa0c8418e864488ab19dc403864714720a0a0b0c7110426058c454403d814600f42f38455100e02dc0acd1fd1951014e3e9816110aa186a01ec455007a014c402403d8bc22fcc050803d258a179c403831d06460c8405b91a10b761c4400e808f030e147c2e2815911420e6a0acc11d02b22a0c4c28ac713de2be457880ad039a1dd222ac5e7016219ac10c41fd8be207f4233444b854604dc3974443812e081216ac113260d038616a80e088834c94891443b84ca0e9429943d381560f4a11fc9a7047e091478144398fae1482211c61d0a7a152c7ed8e811e2a14c47ea4357a63e00b4311400380060d5a053c003014d05ee001817a883f000c4cd441b800613da206c00310d50226001808887e7000c53943ed80061a421e5c00312c10efe0018882877b000c48243a5800627d21d0c0030f910e6e00189528727000c37040e1800603821c8c00314c10e3600185ae870f000c427437d8006276a009c00300250d9e00183868667000c19943638006223a1adc00310c50bfe00182fe86a3000c44c40db8006036a09fc003027d0cd6001864e8663000c33a40ab800602aa197c0030a010b7e00184fe8163000c05842d9800613ca16bc003094d0a96001847a8533000c16c429780060b5a0e0c003038105b6001816c851724345a3834f16c50a1e15280e284ef25ec0498a3c84cf06bc999424791b2091a12ac1cf0ae1091e1028351111908d605d8bac84071bb443741e9800609dc4f641bf8e5648cc01141b78b6e14aa0d8c17f1e9610ac7a3417f9b8e05fc72e81b110ee4ad20d8cf43084a3d1a0bfcf090bce3d242a083ef018605fc07181b11e4608dc11e88230ec23c6c38e82130a16196c79c41b1811e16dc53a41a78e1632da0bfc17f011e10b453a8267031105fe2148f428277127c8be406f86c62a0c57c83671489015e2ec80570fa901ae12f92a280d31da4077404f800616c42da4041862a42fa001c00300de189a001c04108fa000a020c3910082069c034806b009e36941228239186649b466e406b97e2013c6d2806f1b4235343b0871d051615946b74069808201bc034804f1b3a01bc6c58437184e06dc18a4069808204ec0348bb5009e080a034c3ef034e00b4145817f077e00b4145804b0aca0e4c14482af05320aac0348655064a04c455140698516012c2b28a4f005a0bf403583910aea16143f787270e1e30fc03481cd023604e43a287470f161e543d182df072e1b5c1988b348277069c0bf81b1037e01ac0018bfb0bfe06dc09d8c5b189a107c629413b8516069c0bf813b1b4d06fe2ff828b177604ec07741b1834e05fc035800317f617fc145856503ca06dc0df8c531b222f846b38da7074a167c3af81b10eba17c46bd41bf836e01ac0018bfb07de2fac20f8bd6836f01ac00186f1036e020c887851d13b106c62398002834f069c035800317f632246408d63083e31ec04181e8834f2ff4647806f190e0a2c5e0807b8052069a027c06b268a000a020c06f00060a2c013803f00822ff45e08c8f034e321a020c1b10006003403786f90dd617b40208d63057501060138003007e010403d86eb00de1be42f6924f037e118c027407b80de0a2c5fb8c591776069c071404f82fe000c01f802705160794027807b052e033c0fd87610ed21c7411a85650f860fbc5f88bd7178e17cc1d285a50eb508d6001803f00de0a2c6138be71ada335c0258237109105fe037854124f901ee037828b18122f2467881a70001013e001803f001e002c037806b07220e4c305827f050e01ec1588527009e05fc1ea84171ada01246a341b180de16ec92f407b8006010401f802700de0a2c0f28bb51866309c5fb8c17180a306c29e81b10b4a17c403d41ed8a960716157832e809f000c0278bda80df01bc2f381c51b2210b461641c5885e10ac61041b1819e0344604860b183501be0018cdb00d7000c0d885ff00d62f04944828b009630dc63581c503ca21dc3ac80a318f601bc0b583a51b3d071612a862705120fca035c00307ee497c0d8800310ee17fc14581e507220e4c035875901464b14955806f02d60a1c0e2828903da31646b68cf1006e033c1d28d9f0096)))) (q (q (ReplayFast.packedGroup 6 0x39942a585f108d2119c2608485057602447ad8e8f00962122007c5f1074e034488c8cf902de03dc1e68175183e04cc98f80110ebe0dcc3df8607222a119c260924105761f44774807702a100161f880690aae0ee402b847f08e611f40e890d51fa6434449b8f5f0a7a00140fa90a0800b11cc0e88eed07e211fc7af847d21aa3f4c15780690aae0ee449b805721a2369c3b3874100621d943fb87270a7a35e400780c307de0194262806725f204d40999083000a011c804861b02f602443ec879f093a05a48a783ad16b105a67e98f5f055e108c0b485ef0f0e41820faceed076e001c06181f483a30fc403485570772003c02b847f08e611f42168ef31cc639f47778db90a7a0abc6d387670eca1d843a087f70e3a0fbc2628ebd0612074476686a7084614442c141d188e636e402b8eef07e211fc7318e7d098a3af423e8ef3055e155c1dc800f00160c3c75782b1060e2c2c46486bf03a10c3e1f8847308fe398c73e80571dde11f4779853d055e36e42628ebd061e369c3b287f709da05a2187c61b148a033c1588eae8613398c0b5819d0c36033c75782b1060e0a84058428787e20a44654406988fe01a4239819f08fa0a1c2168068846308c4620406988e6067c1f8847d1dee3f7487090d30be211fc7b280d10612121423380690f8d0c2606883a71fba00cc0f18091201a393402580ef0ebe1efc1c58717222a40ec03984c11882433214cc16307aa028405180bb072101de02380770b0d08ce0f2920c83fb181c0988298833f16ec1f8847d08fe015c184830f046632a4415871103fa12fc0988355085e10ac6dd8e651df239fc1f7819e83fb1214217842b1cfe399477c80d1006e0abc0fe42338b76015c19d4231a47a08c411984d2861f0fc4187433ba6ae0a42197c6e9088d0c3e88785230a3600fc187430980ae11fc239847d061210ac7e9430988560c22187c163258a21dc1ea887b08c50c268688e431ebe435401683ef055e131453b90830426402217cc47308fe0be41f790dd21ae438c1428f6885f3391c6e98e55050a3932179c033121d0b862a585431fb90b7e7db828521450b4e0d886a5075d0b163dd874a85331ec4233427b8532396c13d8f3b10ee3cf42098f3e853310b479f427b884a3cfa01ac035005e00ec6d6422f802a08ba137cab913c20c445534229861e2d8210ac31116a5053e0a7821d04dd082e04d881d0407015c100c09b13f9071602b809b0881067e29e81c4817f0c041988a4b0431015602a80be821b158c71a40fb945a0f62011c02312c903364ba8965004625ca02bc19f00ae17ac2f18215042e11fc2c985970b32179c00e847304060f44086847d01f60332086d1fd021a12fa066c01d0cd20e1414f8201096214240d68a8f05e60334152801b0a2608ac136883d0531033614f82010a1206ac34985b704524b2c523895f0199080e02b85eb0bc6085c23f85930b2e16642f3858f003a082c1629167096211f407d810d04f6080c169410da21e0432169c383053e0b3410042c5841617ac2f1821708fe164c2cb85990bce163c00e84bf08fa47f428480fb035609ec1018383053e0b344f582630533176c5454203803a080c3c0427b86fa1b4429b82d32339082e2cc8057093a32a202bc5930b32443c2f585e3042a085c23f85930b32179c2c7801d123611f4006800f01f6082c02b84630faa461424988af009e0b5c16f420b8bce00742cc847f042e08542f185eb08fa03ec48d800f0b26165c2c785b7041647f40ce810d097e461413d8645051d09ee164837505ad082e2db85e7003a166423f82170bc617ac23e80fb1236163c2c984730b2e15fc16f82990a6e100416282cd0cd209ec24e84a309d224dc1058acb11b9082e105860501863afa162c38505890b7e164828f058b0a7c1368a830547116c4b1428f803a0dfc1018d02850b00dc14242879d0639a477f90e71de20a1607787670e821d7c3df82af09f24454272911885030db4914835c84f700742c785930a6e165c162856d05be0e0a13cc2a3050d095609b90530f490806229820083df23d447841d1865e44ba053cb1b12b501d603a8379014e18041bd828500360a042b086bd0d6e363c08b841b05de0742053c07506f218041bd828503de0a0400d862f014e08ac2dc41d188fa049a053c60103de20c408b40758c5e1c344a880750d96326203ac70d12a2206c3f2860103de47bc053883105f2085c4fe406d80da01d20e3c06d0fcd032e03680ca837f01b492541b980da1d5a0d4c06d035105ee036872482a301b43a9413980da1fd208cc06d0fc5045e35e86b7038103b64b4897312ce25c43b9877881b717e48a8408d84f20e12043c189016e16ac2f3810707f2049c02e86a30b56062402c80870086007405b85e707f2049c02e92ab011a12345a68151080611ba046c1890b56021c0838482810f00742f08189016e16ac2f383f9024e017440285e900b204e408383db0b7611dc0bd81b923fa063c0468833078e021c0b6408d83aa063c076805d069600741ec843f01b605b431a8bad0226044408c82ed247a023413d8679022e00840df81d1038e121a0e8cac3133a101c48941c78a0a296c34341bf837e1c0c1b88a5b0d0e28920dfc48709c1045e0ea81bf022e475c92341bf937e24fc389828e822f262c4fc8b1915aa045a0dcc17b0312) (q (ReplayFast.packedGroup 6 0x176422481b5003e441426a86e500ae0624415401f80ae11f400880050faa17642248847000e06d423f81af032e4d2c11085b3224614b462080bb0376103c4858711245e15cc456831f063609b41a3811d067d004600e847f08e611f4003800507ee12b41da83b30966004400f89f70faa17640da81af037621ec075819704be00c442382210b6611042748045070a22c4046404584da0d1c1238b9301d900c68ff801d0cfa441407488052649007e002800708fa11cc23f83f7095a12cc00883b3003e113c0188785101a171a018d23d08824c9465d838304d9007e25984ad000a001c23e847308fe0fdc008801f089e0fdc23f847d000e00140184037865a3bea018c3db21ce173c1e2856b009a158c2c685830f6a1fac38c84510785007e002800708fa11cc23f83f7095a12cc25a801107660f6c0e285c70b3600744028187089e08942dd868303aa1b6c37f80b10c6e00c400f832b06960e7478e87a70e7200dc56f80ad012e3a8412789fb1df23b8477a8ee903ce152c2f8804d0ac6154a01bc9b9139e047c4e340318d061bfc36d81d5089e08942dd84e9054e067456f80ad069610b41ce87a70e72093c4fd8031006e0a14068820f195a4b4a01bc4131dcd00c62098e60803f0674274892880230ecc0088143003e00c40e28cec8063050c341821b088200c401b84e9054e06741a5844f0db61bfc99887a10eee257c126403792be3bda018c143085a257c53f401f99e613446769324802308c43ea40078146011c003847f0fc9001e0088213008e00fc002847f008a017c962803f08fa011c01881c5014611fc0308045076612b4008821307b600dc6529275000a00940418445000e222400f82a1059e019c22786db264a23443f09229004201943de8887120601a62c6876a80cf17a422a4007802211f418b81c5008e00fc23e847f0596011401883b3014612b42398ca524ea001400385e90bc2201447282d6800f111422786db264a1f8491480650856001a023c005007e028c0058ca5003a0044018814108fa49d4239849f07660ef417582e505d20c5c0e2885d01ce15f4147401188fa004423f829f059a00fc0228ca5014649d4002803122ca007c25684b3076627dc56a8047258a086450f82ef04c617a42f082d9054a171c0b182e6808f00fc65292c504fe1824141401188e611f401f80a3001606ec0c99275000a47f465288770142111465484b5093e0ecc4298047003a004410c82ed10ba039c2f688cb0381011e02382c880cb0da4354845d11f1011e1768218803f028c01f8ca510d2001493a8031095a12cc239892d096a00dc03083b3008a125c8a5804704321f9429f898b093e0f6c047816302b606640e183e500ca0bdc00f85b91126008437f835d0b7605fc1278e1d214a13148384065896a12cc4f5826300fe2562023c03708e600c40308005076600fc93a892d008a125c259853f131612d425683db05fa011c0e181ad194a077c109888910d20bec167892f1126113c31b801f069e342472780211c3a3fec29e876a808f084c01f892d008a018405187e511ae0662022c07d0b0100de0228473006d011601f89ff193a33a4239813c806311cc0518031006f21dc3e24031800a028c887851d228600dc01f800b037600c201bd10f0a3a450c002847f0146204c018c44502b1004617882eb0431003e86290d707ce391a005c1910725001e00790ac800b0fc423e819f08e611fc02b8005007e2fec887851b0a7238f4003800b053200c487080e3215a05f40084031801e00c402280371e2e05f47ee40459ba605f47264037801e0aac01885f1005a10e427c875f05a60dcc3df80d103fa1c82018c03105560ab478b403180623c5c6e982d302cd00c691d8fdd0e6637aa008cfe501c642b40688a10801f429c16f81b080170a441f88005221e146c24e83d7017a005471e851d007e11fc052839103b6068c2849143065d001e1f88005221e14e428d8bfb007e015c23f8473033e11f486d8fd71ec2435c1578037000e127404883d72016391c022801501de1d7c87f8a9305f230040f6912b24d6029409a80c102d6032c30d400788e611f40cf83f1000a2fec86d847f1ec23f5c157805721ae443c2918539007e391c6d38767050e1d042ec8bf310561c4404f816b0c3603d40648131079e0092002c3f100d2155c1dc800b000a232c2f4840d092602c2002c00507e201a423f90e700ae11cc0cf847d000e003c008803105562d5a018c0e30782034415480f90e7e1d9415492430fae090477e401188fa0fc423f805700d200140cf8473000e003c0bf8285085a3b52007c011001e2492008c42d1d09003e873800f085a395a007c4c70a7a10b47404007874e155c1dc800d21ce24dc0038e7f1f663c4c7ef8fdb19f203442f8853d0e761efc88a84670982121415d80911f9a3de403983ff0465001e0038b8905520aac0714007a1ce0eec003817f2152429406880ef09f217c42a5875f0eca498c3df87f7222a119c3fc867f2482196488e87ca800f001c07190df1df203445be4007a1ce0eec2a5800701a2003c1db873f1dea1d9498f40078be206748738e651ec609040c088250cb2195c13d820509f21a7c34c8e6509361d7c3df8771048231442a5817702e20d7c1358f330022001c06a8ced1e4a089c11185a3038e0b8c1288e8e8023) (ReplayFast.packedGroup 6 0x3e6c00684251f2902ce2a5817481570a4c059409d91f20da4500408d8e960b143aa408587ea1294091407b861a286a02cc22913e1014e83c809b221a104c83b405180b241dc2099078809b49843da87eb08a2186201ec27900a2196c3b2822d0fee2f5201dc3e706ad00a610a8a04804b37841218e2c800705fc8d8804d0005006e052879e8027157c0df40038e060e243319241139618ec29e92610ac618443f5871d0e321d741d487b90b9604e2000c09b0006004c00680b7011a084c2f085e9000212fc01282bf00350096192837f0796190200dc01b0002000c009800d016e02342f085e9057a0dd4042835b091e46bc05882d90d2d006e00680b7011a000c00084bf0026077c1c28025010a1244051843a8003004c00682130bc217a402b91fd0e860e141c18c4b03ee0a24158832706b600945bb80c90036144c04e80010fa64c2c014803b0daa1e243a087b307623c2c73b92691f7d00ee7388f9d00f63dc2014ce851fbe10cc7e2400183ee07ec3af87670ec21e0c38e80290d5600ec13886d50a22160c000403ba0aa10b4756402991be29a2012c1290025000e25080130bc200740c08321070a47f40b5837f06621a5400680570ce607dc01e8029000619541a580b7004a0324081805303ee081c0a34025801a02dc04680130bc200740c08321070a17a41bf83310d1e19ac44e86950ce60c7401e839b031e044401282210a65009609783d301560092009c0130642026c0ca800d016e02342f085e901be0ccc08e84bf25c2468401d82b508ea443443487c5117202c424980d08077003405b8013023a065406f88130bc200ec575411da3fa065206fc0130226065201dc321001a02dc04687b68027026c0ca800d016e023410985e10bd2015c40292ab002607dc0c48325007a00a40cb932d0076047406f89c9003619140cc90f481bf4cb406f819b0852239a0cdc5352432066614a8bbf13a5037e39180df21e9047654189c50239065e00680b7011a0624192803d01364aac4028013032a015c1ee87d325fa29a40cb835d055614d4498919103b628620c4c09b25562014009800d00ae06241ee87d325fa29a4155819712620a8a0cbc00d016e1ca40f04189801a02dc04d805704264aac402801303ee0b3c996803b032e06242148ed10ed63a220cbd0930ed63fd20c4d2c523420e7c02b8213001a026c9558805002602dc996803b059e07dc0ca816b0bc217a4212841103121dac40a8ff917060a944ea91428313003405b809b265a015c852403b9c32377c7118e1f1bde00ec21481891b660e7c0d84195813600340b7800d016e06549aa85b7032e16dc0ca800d00ae4bf41b682470566057a0cac00d016e015c0ca85b70146065c97e893110c208120cbc731123e24a44e04195801a05ba0c4c2af14ed047673a811d1da1060e05e82350e6d004e00e8013243d008e011897482cf180c592415f82421f041a041498212226a046c08d03b217840af81490faa107c461805910f1052604681490bc207642518363040620120afc4b11951052604684b103b206cc0da815f074a2bb20a3ca1311c5023604d85e906460c7c04685e106a102362f0805706460c7c18d814705fa084c0ca836d070a06c42dd8183011a144c2588645032d02361b68385026206240b3814909620abc595808c83070db41c285bb17f612c40468b9309be060c0cbc53f16c9065618f836d070a015c97e80051075064e1df8384831300a46d98e751da23b1c744854d15e506062e285c30c860e1a0bfc1cf0f9e31fa0becb8d062204cc5fa417b8456220465b4177895a2b520bac547260905ce123893506d905c6340852e82df028c2994169835606cc146916681f3001c1fc40d98a4a1012000c0010e821ecc8de90c108e611fc86c8c3b01c60e5406c80f882cf3b542b38fff1c463ee417990aa82b715940d2408b8b4e022c11c82451d41054606187b4810b0af415f8482809f0214027414f8376099a0a0c1e504c101d61c684ce80330de403a4017802e006209ec18b07d904d61458a9c826703b422e84e708b226d204cc19b03322fcc9a9407f80fe020c04c896280eb488c03a86c4823f20ac654411d94ee3a2207bc989012e16ec57e81d301362c644f283690f4248b43bb8b13049a086c564821d01ee469c57a40f787f6262404b86990b7602b40e987750342116c57a8b13160e021c09040ed803a082a045cef7046e40ea01ac6ed07c20bdc15b83a0805300d430f8de1005239da012c87b004a022c22340a58ef61e540a740598146064404d880515ce01642f0803d10ee457496480a5091e295417f40eb884a384a045c08b02d903561ea84a907b103463ea8ca880db0a6c03640cb9bd61c4c71640a5868602c2050c5b704d9027e0d883651ed102560dc877f04b502364da895b136226144cf89b30c2a0822041c095088501fe4ab820480ef32a42ec820280e700a429d83ef14d5019e065871680cb45240ed81a322960652030c23f134e3c5c11b8f268023135c8ed400d88fa11cc008801f1952127425884af23fa476c38a81ab001a0714018c031008a017e5aa8451133d011602289ab135e26d44ad88bd07fa0dac21781a0808b114452e8b7511762dea018c45b089a26ec4d089b7129a26f40b9895c801b102426a800d0dde246c1dc85570bd9007e23980050faa))) (q (q (ReplayFast.packedGroup 6 0x195c00940698d0227943d087ff06d216fc31680b9070100d62df81cf016e006c4f2879f0ef60da40348381118e00d40108317017100d600d805706d2002c0ff821320e602e41ba803509ce4d5c5a040b9826647f45ae8b0680d304c40e780b706d202e433f86790dae073c05b801b059e015c4f287a10ffe0da400580bb0d3a01a423a8d0919762e1a034d0e3201e01a472a40bb80ae002c33d900d21ba002c72682e10ed502e600d800b017202ec34e8213210d02ee109908c8173083433c801b0d32084c02b800b20e6385c7d680b9097e034c2f2863f0ab2245a05cc00b21161c549ab847d066a41f492a907e816f015c1b48711063a191c4f6860f0b7e0e0433c83010bb20562058c0b11b7e10a471640b1884e10bc6da40af915642e204dc0dd24ce0d9c30b82eb022d026612281ea812b0034849842521490246520845d1599021e5668a4108ae09ba03fc00b11b901e6005811e80a702a4231402f871e025200dc079005e006c02940798036267a017c4b100ae00bc00d807900bf4d5c02f40798036267c22e88cc80eb267c029c45d16b1006e03c8053024a01d40a582fd005e015c48591b5238207fc12f8abb00fe4bbc04389b11682298c5588ad900364cc2043d2ef0ef21e7c3ca8087132a25ec4ad8a9712d5021e977802f08ae021c1028aaf1536227c2ec89fd1569021e3bc879f0ef61e9c3a787df010e28f456782770266463a043c02f0bea02b42e4825713fa08745a281cb14a1006e056801a80ff01d403f8b8b08ba26ca03fc07900a600bc485831900ea0c3422f407980ea233422e898c80eb01d4258807f0622285c4a58087140619943cf89e90ef601e450789871c49021e258807f062201d44a58a170606014c13986fb1c4a21943cf877b06220bf4017805700f2242c507899705e901fe4d9845116f201e6017805726ad01d60178057003a017640e89fc80a70c14258866108ba1aca005c5e7005e002c028c00d07f100c64d889ab017225ea017c5e700a212c4005805126960144006800b07ba014c0518145006200bc5068731234e0e0c420402f80a20034000800b07ba014c0518145006216dc6678015024e0174090802f25e23b2202ec5b70b56000404d82d1070a041c4028669042100be09092f11da236cc763802f246900c602e84af093a026c018405d8016176411087d480a747f4028c01d001632a42ec8449001a01440298079029d014e000812680a332a400585d9089202f4000800d01a2088404d8805003a179c9558465024e0844351921c807b02b40578ad6806b2cf48818ace8017002c000802700160004014d3490041009e1f8812702764d22005c0010016008600681268017002c04884930af619b402b85d90136007400085e901be02c43948cb70aae15540f484830af638f402e85d9003a00d40c6802108c606d405d802702e64bf40a28840804f04240808026804315ec71e818d0122124c2ec84cd00ea04fc0108113004f009c9968909037a20f2013d2fd06061082010c17325fa0514590400b8bd200041f88127196e002c01084b5003a0f240c385550dda026c95585d90002009c14481930fe644d414e84ad09d1009e00e83c9030e155400085d907ea1bb40f485a90e52026c95591ff07e20f6c013808700ea05cc029898b058e09cc33484fb0d2d009e00085d907ea0f2400e81e923fe118c05d80a307e20f6c04d801d000200a45cd802700fd00a604d801d000202fc013c1050cd1008600e83c90016061c2aa8539000217641fa86ed03d219e41f88127196e0b3c04d92ab23fe0f6c2dd816b113a008423180a9035e06ec05d82f7157602dc04c8275020209cc013810f260e023c1a5913703aa014401e80db01922dc40148ae50eea2b12064c4e70191036e5208ae316da1dd45a7403d8dfe036c01e86ab03ba1044787403d807a03d439e873f0f221d9418981fb049e0ca47df40db81b600f409b8e290826389a01ec0e31e16372401e8f5281b71aac06d813701c6196c78a40db88223792028c00100a21aac2128fa88133000404d85d907e2049c65b800b0dda4aac44e802108c606bc0dd8098817f251441e84ad08ba03da05bc289013302641f0837e8043176404d92ab00161bb444e801d0792061c2aa800107ea07a41f88127196e1ca41e383db010e10fc16a80211f220a7c3f9827d01c204fc0c681db15aa212a010c5a90dda026c95580011316014c1ae913502be450c13e80e10292076c1f2802101ee2b545fa924680a70004277400b80020fc40938cb707ea1764394809b255647fc0e080bf05de002c2aa8053003a118c0da80bb0692036468187f306ba02da06cc2c7059204041c140b79a06262c23684111072427432d909e80a7026c1f883f507b60004043815f02063e441ae84ef1315002e00083f1024e32dc2ec81c105e20bbc1fa91ff059e1ca404d83c707b600742e385ab01b2118c0da81af069205bc0b5809903062eb4079837f001611d41448027023a014c35580b701b63c3c1618f1081b7033c8a8850d01c9014e23a83f100a602dc7de80db1e15014e1f8800107ea0f6c02984132166389c2628f4e823b000408e90b91f7e3d4471484c520f1047635584111f9904467c486ab205d03ce00e8099175a03cc1bf4103800221fa06fc57b000217842f481a681931c048eb8b6c816f) (ReplayFast.packedGroup 6 0xd40018074803700ac1a580570016006c9ab84b1141e11444a5401b806a1c1c0058057264a004c00d80330f4e1ce43d1880900f21c34034802d03a600c456c8b07156202b430a80970b7e031c127838103e607c436c835915e630aa018c06908ba00b64d889850c2a03fc2e0823b135900ae00989b300562854258845d171500ae0098ab302162e3c0018034803300540088057003a002c02e8384802b004401a800b002a4cb4037804500320d843b64015802a0044009801b00ae002c04a8031005a098c1cf821311a206c40f7802b007600f62a0853b1f6d00b60098035003600cc3d087770f3e1dec0188057012a00540478011043616dc06e859b005a0934124853b007a25ec31c89ab00a600d400580570026006c019879f0ef625ec31c89ab26ae26c40eb87a10eee09244c289b3109a078c04a824d0a76095c12d85650f861b743f5875d0c26342201ec21b002600d400d80330f3e1dec3d3873900ae025404781d3007a02b4063804f04ad00f606e9267011e019c05488e10079019e01a801315b61c1c56380570016025400d87db187e27f4109861715ba18547ff402d802a0374933821b002600d400d80330f3e1dec02b800b012a00447d082191c1e150401681ff00ce2b6c56389fd0c2e370456e406784ae096405680b50abe4a52019c9c3072e074c4d94031802a023c0088013006a006c4b58ab314f6074c3838c7f015a1e7c3ed877b0062015c0058095006601867db800d084e3ec2019c5411a9a056c3b0825d0e3a157c2c14031801641cc20a842720da21dc83440158022004c01a801b00ae002c00a826d15062acc0188045012a3ad47d09073203200cc11e80710b421d7c3b18771086e18540b889a8808b2a0c005932d00c201ba018c011001600541368a83006a00c4022932d00c30d3400c8a9a808b00d4005801504da25ac0e9801300362acc63f879f0ef629ec056801100ae0254492854100c207e43b0871d0b061f0c2af825c806300440378031028a39d2018c06f00cd005600885b7002a01bc018804500cf0514030c057012a150400982131b663a24027c02d007500c6008806f0026006c0a28eb4802b00c402b8014808b002c006841c80772bcc3b5813116dd00c600580190026006c0188115029201d455a403182ba015c0059325068a242c008801300621c5425881db009e022419240318b6e32a487b84628023015c0059325014a0044018803b008a09b42db801505b606bc0ed8aec808b015c01d8213001600c400880a50512004c00d8375057a0afc87380150ad60f1404680610b1a012c0f28a7715e625543e1870f0ed62cfc0e6821f043a02b43f58b4311d6019a00ac00b0b6e4ab48ce822b0b1617b4292801507aa1c54068403b806202940058013003601fc2db88ec806300440358035014a0da402b800b264a0a24009801b0076025401882191c1e098c7d0931f0b6e49b43af906d24e21c645e1881e806301ac01a80a506d2015c01d8095011e004c00d870307321e843bb828904260e7c0d88031001623440f7802b14ee3edc006842702f100ee00880a500d647f41ba808f0016004c01a801b0b7e32a400185d917e61d6448b831f08f227a44a584191405004600980a5006a006c035870306d20e6400881450f421ddc018c21b0b7e0932008c0570076084c0058011006a00c423c8013003601ac38180a506d20e643d3874f0fbe4c9434c80a304da15ac1e2808d10ae0af4022858d21ce29aa022c8f7115a1a3426f814d030a24ec531403b8026006c052800b0076028c46e403b80ae029410c8013006a006c0088031097e077c035870306d20e643d1878d00161a642db803b20da1054839403b83fe0e0c19e8337241603f444281b702da489c51f8166806300440358035014a0da4005805712161a641448013003604c418f821903fe01140518115154223a448e8cb7036e029c01880931ce600ec75c404580ae029418f821903fe00440098035003601ac381836907321e8c3c6800b12164c9434c88dd04c632740b48897070624742b98349196e1bdc224825f244e0b740b3401180ae002c9ab8013006a006c03580a5264a1a6414480a3028a0114008800d0286028447b8b9a814b01ac0528075806a25ac38180130036015c00586af0f4e1f7c05b935700e902de4ef8ab313462ac2052c057063e0294258810903b2055c2b9876f0432176465b8448814b00d44b5806b0e06004c00d86af0f4e1f7c10284b103962ac203ac451155d01ae076807500ee002c02b9357002600d400d83890af226d455a8b8f14ce2b745bd89c303a600f42e887a30f4e1e7c615878d0ef602940ff80f1168a4c9410c821b062e0c7c5948a1702361cac03581a880ef002c02b9357161226d42288b7a80eb01dc034c9b508ba2e3202fcb8f02fa285a01ac00b00ea015c02f40138e22015c25780788007015c001871100f212bc001c0570016000c4d9845d08a22e2c9ab8b788007004c8fe81cf13ca1e9c3ef89a3164a18f40e789e50f4e1f7c4d187a10b7e0da400d85df0eee1e8c404878d0f9a1d1c3d4879f0e061a641c48911122a26c45c28b250006025c9188b7f049a332c33c8119118e094c0a94013839e02dc00d803500d20a2418b85bf0d02015c4f2879f06d21c0c00583811c2e422c29e8fad263e1d8438e850b0b06)) (q (ReplayFast.packedGroup 6 0x46002800b007a0f6c00a87c30fe21da498f8fb700e639d2000c00d001e084c00183db000a002c0088289000200f400a87c30fe21da498f8060802b0014005803d07b63ff47b9931f0ec21c7421385831fea0fc43be40118026007c006800f0426000c0768325073e0b3c00083db000a002c01e81b10ed63dcc0088fff08fa185c7fa80dd03de1c4a008cf7307b603bc1258020801b000c25980150006004400682688023015c07680030022007c00e802306960bf400c848108ea48f401382b506da0a0430b80dd0339009e1a5834502ba102c503402386ba04d404e831708ae20dc011402587b63df47bd8f731ee23ddc15e83f11e0200ac7ba402187b63dcc7fb874d07e23fd200dc01f00ae03b43718213000600441ed800500160c941678015001a151400d844e802f004c02b8213003e000c00880ed002e0c944f186410256003413480fb07f1007e25a8002803b000c00886da801f00340074015895a000a007c003002612b400740138966000a007c0030022002c009801d001e0084227800111a1003e0018013003a015c1fc80110016084c5118cb700aa00b42558833010e003c4688f310029007600585b70bf9004e00580b08007002c002800307de004c00680b08027004c02b80030bb2007c5f9801d000a0fbc1f4800b02c624643ac80250fa64bf432f8239000237dc010817b0ca1007e5f9875907b9004e00987151951004e0018057003e018c2eb800500060f8c1f780570016009c93388d100520f54963805b002500a647788fa804f015c2ea800500060f8c1f7800b004e23ec04c8db6804f175c00583d5045e0f1200dc00b011a1dac1e2400f928a267422b801b13e201ec50440078022009a002c00700ae003c00281630022002c227808501f1001602b8005001e000404a800b005200fc65289030dcd00a602b8005001e000404a800b005242fc1218fc08053003c0058057000a0e7c0008007013e025400883db00523f8415486aa8053025400589030486050c27a400f80ae002c1aa8efb085a4372003c057001e001c0518354800f0014007800300ae0c542db8031000e00041cf8029003a0192018c05706aa003a014c7d31bee08e448c400f80ae002c0148fe108fa11fc871800f1ed100a602b800b1ca200a4001400fa1ba0a1423990d6800b015c0058033000600140078e511df6001c014c3eb217d003e00280330006015c007802900620f7a014c00300ae00a400e85d90402116422d89190b7e273a007c00500ae002c0038036800b015c005842f0066000c01a8e51011e0b04002847d08fe11cc7f0800f1ed202cc22540358016422c21b90848067004402b800b007200cc01b803b010600d421784170972422c8678339159900ee019801123fa00d2019c007006500e60088021007204ec01840398976004401ac057001600dc217844f082e0ce486740338066004401380308067015c00582c0806300c40018057000e0f72018c05701f100b6075800d1c2100ae03680390155007e00585ec803b002c9ab401980164c9200bc00b1215004e1c88c9c802312d402b800b002200ac132800b0b2a4d5c008802b07f20f1c00c85d9264a242c0098447235a06ec4098001172a0bdc264848305722b545214013801616549ab801100560fe41e383c9077617642f686fd264a27f400c83db0b6e004c00b86cd0fc2000409e818b024e2e543c782ed02ee0d24144855b0592044401a860f003a3c7422e8993043a25e200ec1d5003a2b4c10e8b38803b0e743d187a10f9a1ffc06b86ad10cd005e005932507b6024448b8001245227041ae8317003e0332009c011001600ac2ca935707f20f1c2db85d917e600642a293250bda27f400b83db0026000409e818b024e2e54176834901ce007423a800b0856109448b8f551c5a09547e1401380164c949148013084a05e2009c00b0a8a05ac04885690856109448b836f217e3d540658fc30026084c0b2923b08ea402a015c01907e227dc0038736802300342ec800b13fa4d5c00881df264a006400b83f9014613a4021921108061004018802d087e00aa008c00b00320f6c051826521ce0fc423e81b70116004401d80331fba437402490c6807704347254011801600446dd842f1c990046873800b00663f7400890dc806716442178355009a3b8200fc45d0c5500660058019003e099200cc5d9002e2fcc01991be8003085c0b180a3032200048ed80190e2230d403c882b0bae035407c4019808e006401d8269057e222200cc0a30322476c10b8001000632a42ec8bf30eb2006400083e907d6392c2188e508077000410b890b014606448ed8213007606ec03e82fb0eb2153c02080031bee1f4c48c82390cbe0fa41f5885e8083085c000803b00fa1d642a2890b042606ec17d854f01460b3c1ed80f9027a010402780450e26400420a9002809f37147bd4041800207242fe876b0081011600081c913cd00ee076831706fe0c6c0008217264a028c0c891db07220fcc0968d030102026c3ac8012803b007406c4035803a03a2019c01d175900c600e867c805b0074490402b803a0a5a00cc019085602ba00dc9f10616016200cc65f07d245a200ac0ed02c1004e13484be8023002c2a085830fe21da48928d4d1ba5000e00880150032006c09880350026015c001807700be1c3403c40038262) (ReplayFast.packedGroup 3 0x2b800300a2000400380028003000c1ed80050016084c007800d00020044009828905620af415f90e70b1a00540f2856512aa1dac3e1804b15e61c3c53b87eb0fe2046c06280c101863a0c7388e850f06395c21380cf0be6125473b83f11cf20e8c0a0800918f217340aa802e802b002c002858d051200547368151004900561ed800500ae002c98f87610e3a160c930801510ea401421483f12005005621784271d1a0fc4745401380220004009801b002d00460008013003e0034007821300060f6c002800b007a00441448325059e1dac7fe842f1d11))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27157 : (runProg 6 (evenMask 217) (s27157,get4 s27157 0) p27157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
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
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h120
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,Z7354,(R u1 Z3 1)⟩,⟨Z934,Z4989,Z934,Z934⟩,⟨Z1911,Z6038,Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z6792 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4118,Z7665,(R u65 Z226 65)⟩,⟨Z1283,(R (R Z5329 u86 86) u96 96),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6218 u82 82) u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6914 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z491,(R Z4534 u96 96),Z491,Z491⟩,⟨Z1397,(R Z5541 u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6462,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7037 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,(R Z4813 u72 72),Z692,Z692⟩,⟨(R Z1549 u96 96),Z5777,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2655,Z6662,Z2655,Z2655⟩,⟨Z3542,(R Z7190 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7433,(R u65 Z31 65)⟩,⟨Z1038,Z5047,Z1038,Z1038⟩,⟨(R u38 Z1933 38),(R Z6086 u110 110),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2992,(R Z6837 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4262 u86 86),(R Z7719 u110 110),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1301,(R Z5361 u86 86),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6254,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3188,(R Z6942 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z530 15),Z4630,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u84 Z1435 84),Z5609,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2528 113),Z6526,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7069,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4851 u72 72) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5864,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6706,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7227 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u72 72),Z7487,(R u65 Z70 65)⟩,⟨Z1093,Z5103,Z1093,Z1093⟩,⟨Z2019,Z6122,Z2019,Z2019⟩,⟨(R u63 Z3037 63),(R Z6862 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4310 u86 86),Z7767,(R u40 Z360 40)⟩,⟨Z1330,(R Z5413 u86 86),Z1330,Z1330⟩,⟨Z2295,Z6306,Z2295,Z2295⟩,⟨Z3221,Z6979,Z3221,Z3221⟩⟩,⟨⟨(R u108 Z601 108),(R Z4733 u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1494,Z5668,Z1494,Z1494⟩,⟨(R u49 Z2545 49),Z6563,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,Z7117,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),(R Z4890 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1786,(R (R Z5962 u68 68) u82 82),Z1786,Z1786⟩,⟨(R Z2775 u56 56),(R (R Z6731 u68 68) u82 82),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3699,(R Z7254 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z152,(R Z4044 u72 72),(R Z7619 u110 110),Z152⟩,⟨Z1236,Z5152,Z1236,Z1236⟩,⟨Z2083,Z6166,Z2083,Z2083⟩,⟨(R Z3095 u44 44),Z6893,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R Z7851 u110 110),(R u65 Z446 65)⟩,⟨Z1366,(R Z5495 u87 87),Z1366,Z1366⟩,⟨(R u38 Z2356 38),Z6406,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3244 63),(R Z7005 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4766 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,(R Z5730 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2596 49),Z6600,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z4944 u86 86),Z811,Z811⟩,⟨Z1822,(R (R Z6014 u68 68) u110 110),Z1822,Z1822⟩,⟨(R u120 (R u88 Z2889 88) 120),(R (R Z6754 u68 68) u82 82),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,⟨Z3763,(R Z7290 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7384 u110 110),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5004 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),Z6050,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z6814 u68 68) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R Z7684 u110 110),(R u65 Z237 65)⟩,⟨Z1288,(R Z5336 u86 86),Z1288,Z1288⟩,⟨(R Z2212 u44 44),(R Z6226 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z6921,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4550 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1404,Z5549,Z1404,Z1404⟩,⟨(R (R Z2504 u104 104) u110 110),Z6482,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3274 63),(R Z7042 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z703,(R Z4822 u72 72),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5782,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2673 u20 20) u56 56),Z6671,(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,⟨Z3560,(R (R Z7198 u82 82) u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,Z7442,(R u1 Z36 1)⟩,⟨Z1069,(R Z5074 u86 86),Z1069,Z1069⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6091,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u106 Z3003 106),(R (R Z6844 u68 68) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z300,(R (R Z4270 u86 86) u96 96),(R Z7729 u110 110),Z300⟩,⟨Z1305,(R (R Z5369 u86 86) u96 96),Z1305,Z1305⟩,⟨(R u108 Z2276 108),Z6270,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3197,Z6959,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4646,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5616,Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6536,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3345,Z7081,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4858 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5890,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6712,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R (R Z7234 u82 82) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4008 u72 72) u96 96),Z7578,(R u1 Z90 1)⟩,⟨(R Z1097 u24 24),Z5110,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2028 u104 104),Z6135,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6873 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4374,Z7794,Z406⟩,⟨(R Z1338 u82 82),(R Z5427 u87 87),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2319,Z6314,Z2319,Z2319⟩,⟨(R Z3227 u110 110),Z6983,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4740 u72 72) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1499,Z5693,Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7125,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z761 15),(R Z4896 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1797,(R Z5978 u68 68),Z1797,Z1797⟩,⟨Z2806,(R Z6738 u68 68),Z2806,Z2806⟩,⟨Z3716,(R Z7263 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4059 u86 86),Z7633,(R Z165 u20 20)⟩,⟨Z1248,Z5178,Z1248,Z1248⟩,⟨(R Z2108 u42 42),(R Z6174 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3101,Z6899,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),Z4474,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R Z5510 u96 96),Z1375,Z1375⟩,⟨(R u38 Z2363 38),Z6416,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3250 127),(R Z7012 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4788 u72 72) u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,(R Z5743 u96 96),Z1515,Z1515⟩,⟨(R u49 Z2609 49),(R Z6615 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,Z7170,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4956 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1830 40),(R Z6019 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 (R u88 Z2900 88) 120),(R (R Z6761 u68 68) u82 82),(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,⟨Z3774,Z7295,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7411,(R u65 Z22 65)⟩,⟨(R Z969 u87 87),Z5015,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6062,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2966,(R Z6819 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u38 Z256 38),Z4170,(R Z7693 u110 110),(R u38 Z256 38)⟩,⟨Z1293,(R Z5346 u86 86),Z1293,Z1293⟩,⟨(R u108 Z2219 108),Z6235,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),Z6929,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4573,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1413,Z5576,Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z6498,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7047 u82 82),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z711,(R Z4836 u72 72),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5824,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u120 Z2685 120),(R Z6694 u110 110),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3582,(R Z7215 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3911 u86 86),Z7450,(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R Z5078 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z1941 38),Z6096,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u106 Z3010 106),(R Z6848 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4282 u86 86),(R Z7744 u110 110),(R u15 Z314 15)⟩,⟨Z1315,(R Z5378 u86 86),Z1315,Z1315⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6282,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3202,(R Z6967 u110 110),Z3202,Z3202⟩⟩,⟨⟨Z565,Z4694,Z565,Z565⟩,⟨Z1469,Z5648,Z1469,Z1469⟩,⟨(R u113 Z2536 113),Z6546,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R Z4864 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u42 42),(R Z5939 u110 110),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2739 113),(R Z6719 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7238 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4018 u72 72),Z7589,(R u1 Z104 1)⟩,⟨Z1141,Z5128,Z1141,Z1141⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z6153 u110 110),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z3063 127),(R Z6881 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4390,(R Z7837 u110 110),(R u1 Z415 1)⟩,⟨Z1343,(R (R Z5454 u87 87) u96 96),Z1343,Z1343⟩,⟨(R Z2342 u110 110),Z6327,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3233 63),Z6989,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4747 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z5704,Z1503,Z1503⟩,⟨(R u113 Z2569 113),(R Z6587 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7133 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),(R Z4903 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,(R Z5994 u68 68),Z1812,Z1812⟩,⟨(R u63 Z2826 63),(R Z6745 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3724,(R Z7270 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4074,(R Z7639 u110 110),(R u1 Z200 1)⟩,⟨Z1260,Z5189,Z1260,Z1260⟩,⟨Z2135,(R Z6194 u82 82),Z2135,Z2135⟩,⟨(R u108 Z3111 108),(R Z6904 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z471,Z4494,Z471,Z471⟩,⟨Z1387,Z5522,Z1387,Z1387⟩,⟨Z2401,Z6438,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z7025,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z679,(R (R Z4794 u72 72) u86 86),Z679,Z679⟩,⟨Z1519,(R Z5752 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2624 113),Z6622,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7175 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z881,Z4971,Z881,Z881⟩,⟨(R u108 Z1846 108),(R Z6026 u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2920 49),(R Z6778 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3800,Z7321,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,Z7423,(R u65 Z26 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z5032,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u38 Z1929 38),Z6072,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2987,(R Z6829 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u38 Z267 38),Z4186,Z7702,(R u38 Z267 38)⟩,⟨Z1297,(R (R Z5352 u86 86) u96 96),Z1297,Z1297⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨Z3177,Z6935,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4582,Z512,Z512⟩,⟨Z1423,Z5583,Z1423,Z1423⟩,⟨(R u49 Z2524 49),(R Z6518 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7052 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u110 110),(R Z4844 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1628 u24 24),Z5855,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u120 (R u84 Z2692 84) 120),(R Z6699 u110 110),(R u120 (R u84 Z2692 84) 120),(R u120 (R u84 Z2692 84) 120)⟩,⟨Z3593,(R Z7221 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3978 u72 72),(R Z7475 u110 110),(R u1 Z44 1)⟩,⟨Z1083,(R Z5087 u86 86),Z1083,Z1083⟩,⟨Z1977,Z6106,Z1977,Z1977⟩,⟨(R u63 Z3023 63),(R Z6854 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4300 u86 86),(R Z7763 u110 110),(R u15 Z320 15)⟩,⟨Z1321,(R Z5395 u86 86),Z1321,Z1321⟩,⟨(R u108 Z2285 108),Z6292,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3212,Z6973,Z3212,Z3212⟩⟩,⟨⟨(R Z588 u44 44),Z4714,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1479,(R Z5659 u96 96),Z1479,Z1479⟩,⟨Z2541,(R Z6556 u110 110),Z2541,Z2541⟩,⟨Z3397,Z7107,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),(R Z4879 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u102 102),(R Z5957 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2750,(R Z6725 u68 68),Z2750,Z2750⟩,⟨Z3644,(R Z7247 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u72 72),Z7596,(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),(R Z5144 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6158,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3082,Z6886,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),Z4418,Z7841,(R u1 Z426 1)⟩,⟨Z1356,(R Z5469 u87 87),Z1356,Z1356⟩,⟨Z2347,Z6342,Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6993,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4757 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R Z5713 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2575 113),Z6595,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,Z7144,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z785 79),(R Z4939 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R Z6000 u68 68),Z1817,Z1817⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z6749 u68 68) u82 82),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3758,(R Z7282 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4104,(R Z7648 u110 110),(R u1 Z211 1)⟩,⟨Z1267,(R (R (R Z5316 u86 86) u87 87) u96 96),Z1267,Z1267⟩,⟨(R u106 Z2170 106),(R Z6200 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3124,(R Z6908 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z484 u42 42),Z4510,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1392,(R Z5532 u96 96),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6450,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7033 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,(R (R (R Z4802 u72 72) u87 87) u96 96),Z688,Z688⟩,⟨Z1536,Z5766,Z1536,Z1536⟩,⟨(R u113 Z2635 113),(R Z6657 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3531,(R (R Z7184 u82 82) u110 110),Z3531,Z3531⟩⟩,⟨⟨(R Z887 u20 20),Z4978,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6031,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2932 49),(R Z6784 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,Z7345,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,Z7360,(R u1 Z5 1)⟩,⟨Z935,Z4992,Z935,Z935⟩,⟨Z1912,Z6040,Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R Z6807 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u86 86),(R Z7674 u110 110),(R u65 Z227 65)⟩,⟨Z1285,(R Z5330 u86 86),Z1285,Z1285⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6219 u82 82) u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3140 63),(R Z6915 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4538 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,Z5543,Z1398,Z1398⟩,⟨Z2454,Z6470,Z2454,Z2454⟩,⟨(R u63 Z3268 63),(R Z7038 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,(R (R Z4815 u72 72) u96 96),Z694,Z694⟩,⟨(R (R Z1550 u86 86) u96 96),Z5778,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2670 u20 20) u56 56),Z6667,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,⟨Z3553,(R Z7191 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7434,(R u65 Z32 65)⟩,⟨Z1044,Z5050,Z1044,Z1044⟩,⟨(R u38 Z1934 38),(R Z6087 u110 110),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u106 Z2994 106),(R Z6838 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4263 u86 86),Z7721,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1302,(R Z5362 u86 86),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6255,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3194,Z6943,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4634,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),Z5611,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2529 113),Z6530,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,Z7071,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4853 u72 72) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5865,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),Z6707,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R Z7228 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3998 u72 72),Z7567,(R (R Z87 u68 68) u82 82)⟩,⟨Z1094,(R Z5104 u96 96),Z1094,Z1094⟩,⟨(R Z2024 u104 104),Z6126,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z6870 u68 68) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4330 u87 87),Z7784,(R u40 Z366 40)⟩,⟨Z1333,(R Z5414 u86 86),Z1333,Z1333⟩,⟨Z2300,Z6307,Z2300,Z2300⟩,⟨(R Z3224 u110 110),Z6980,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z603,(R (R Z4735 u72 72) u86 86),Z603,Z603⟩,⟨Z1495,Z5670,Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6566,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,Z7118,Z3420,Z3420⟩⟩,⟨⟨Z758,(R Z4892 u72 72),Z758,Z758⟩,⟨Z1788,(R Z5966 u68 68),Z1788,Z1788⟩,⟨(R u120 Z2781 120),(R Z6733 u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3703,(R Z7255 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,(R Z4046 u72 72),(R Z7629 u110 110),Z159⟩,⟨Z1238,Z5153,Z1238,Z1238⟩,⟨(R Z2104 u42 42),Z6167,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3096 u44 44),Z6895,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4462,Z7852,(R u65 Z447 65)⟩,⟨Z1369,(R Z5504 u87 87),Z1369,Z1369⟩,⟨(R u38 Z2357 38),Z6410,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3247 63),Z7006,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4785 u72 72) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,(R Z5731 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2597 49),Z6606,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z7167 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4948 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1824 40),(R (R Z6015 u68 68) u110 110),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u120 (R u88 Z2892 88) 120),(R (R Z6755 u68 68) u82 82),(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,⟨Z3765,(R Z7291 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7386,(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R Z5008 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u102 102),Z6054,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),(R Z6815 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4146 u96 96),Z7685,(R u65 Z238 65)⟩,⟨Z1289,(R Z5339 u86 86),Z1289,Z1289⟩,⟨(R Z2214 u44 44),(R Z6227 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z6922,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4560,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1406,Z5550,Z1406,Z1406⟩,⟨(R u49 Z2509 49),Z6490,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7043 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z705,(R Z4824 u72 72),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5784,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u120 Z2678 120),(R Z6690 u110 110),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3572,(R Z7199 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7443,(R u1 Z37 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5075 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6092,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z3004,(R Z6845 u68 68),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4271 u86 86) u96 96),Z7731,(R u15 Z302 15)⟩,⟨Z1306,(R (R Z5371 u86 86) u96 96),Z1306,Z1306⟩,⟨(R u108 Z2277 108),Z6272,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3199,Z6960,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),Z4678,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z5628,Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z6538,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7095,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R Z4860 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5911,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6713 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z7235 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4010 u72 72),(R Z7584 u110 110),(R u1 Z91 1)⟩,⟨(R Z1098 u24 24),Z5111,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2029,Z6136,Z2029,Z2029⟩,⟨(R u127 Z3057 127),(R (R Z6878 u68 68) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4378 u96 96),(R Z7812 u110 110),(R u1 Z408 1)⟩,⟨(R Z1339 u82 82),(R Z5438 u87 87),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2338,Z6316,Z2338,Z2338⟩,⟨(R Z3228 u110 110),Z6984,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4741 u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1500,Z5694,Z1500,Z1500⟩,⟨(R u49 Z2550 49),Z6578,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,Z7126,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),(R Z4897 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1798,(R Z5986 u68 68),Z1798,Z1798⟩,⟨(R u63 Z2820 63),(R Z6739 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3718,(R Z7264 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4060 u86 86),Z7634,(R Z166 u20 20)⟩,⟨Z1256,Z5179,Z1256,Z1256⟩,⟨(R u106 Z2110 106),(R Z6182 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3107 108),Z6900,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z455,Z4475,Z455,Z455⟩,⟨Z1377,Z5511,Z1377,Z1377⟩,⟨Z2364,Z6426,Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z7014,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R (R Z4789 u72 72) u86 86),Z671,Z671⟩,⟨Z1516,(R Z5746 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6616 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7171,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4966,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1831 40),(R Z6022 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 (R u88 Z2903 88) 120),(R (R Z6762 u68 68) u82 82),(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩,⟨Z3793,Z7296,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7412,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5017,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6063,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2969,(R (R Z6825 u68 68) u110 110),Z2969,Z2969⟩⟩,⟨⟨Z261,Z4174,Z7694,Z261⟩,⟨Z1294,(R Z5347 u86 86),Z1294,Z1294⟩,⟨(R u108 Z2223 108),Z6236,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),Z6930,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4574,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1415 u20 20),Z5577,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2516 49),Z6500,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3296 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z714,(R (R Z4838 u72 72) u96 96),Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5828,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u120 (R u84 Z2686 84) 120),(R Z6695 u110 110),(R u120 (R u84 Z2686 84) 120),(R u120 (R u84 Z2686 84) 120)⟩,⟨Z3585,(R Z7216 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3971,Z7451,(R u1 Z41 1)⟩,⟨(R Z1075 u87 87),(R Z5082 u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z1942 38),Z6098,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u106 Z3011 106),(R Z6850 u68 68),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4290 u86 86),Z7745,(R u15 Z315 15)⟩,⟨Z1317,(R Z5380 u86 86),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6286,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3203,Z6970,Z3203,Z3203⟩⟩,⟨⟨Z567,Z4696,Z567,Z567⟩,⟨Z1470,Z5649,Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6547,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R Z7103 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z747 79),(R Z4866 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1752 106),Z5943,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),(R Z6720 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R (R Z7244 u82 82) u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z113,(R Z4026 u72 72),Z7591,Z113⟩,⟨Z1142,Z5134,Z1142,Z1142⟩,⟨(R u40 Z2035 40),(R Z6154 u110 110),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3068,(R Z6882 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z420 1),Z4402,(R Z7838 u110 110),(R u1 Z420 1)⟩,⟨Z1344,(R (R Z5460 u87 87) u96 96),Z1344,Z1344⟩,⟨(R Z2343 u110 110),(R Z6334 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3234 63),Z6990,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4749 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,Z5707,Z1504,Z1504⟩,⟨(R u113 Z2570 113),(R Z6588 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7134,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z766 15),(R Z4905 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R Z5995 u68 68),Z1813,Z1813⟩,⟨(R Z2829 u56 56),(R Z6746 u68 68),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3739,(R (R Z7279 u82 82) u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4078 u96 96),Z7641,(R u1 Z201 1)⟩,⟨Z1262,(R (R Z5313 u86 86) u87 87),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6195 u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3113 108),(R Z6905 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z481 u42 42),Z4498,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1388,Z5524,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6442,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7026,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R (R Z4795 u72 72) u86 86),Z682,Z682⟩,⟨Z1520,Z5762,Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z6623,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7177 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z882,Z4973,Z882,Z882⟩,⟨Z1847,(R Z6027 u68 68),Z1847,Z1847⟩,⟨(R u49 Z2921 49),(R Z6781 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3813,Z7331,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,Z7424,(R u65 Z28 65)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R u38 Z1930 38),Z6078,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2989 u42 42),(R Z6830 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z268,(R (R Z4255 u86 86) u87 87),(R Z7708 u110 110),Z268⟩,⟨Z1298,(R Z5353 u86 86),Z1298,Z1298⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,⟨Z3182,Z6936,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z518 15),Z4584,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1428 84),(R Z5598 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2525 113),(R Z6519 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7057,Z3319,Z3319⟩⟩,⟨⟨(R Z721 u110 110),(R Z4847 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1629,Z5856,Z1629,Z1629⟩,⟨Z2700,(R Z6700 u110 110),Z2700,Z2700⟩,⟨Z3595,(R (R Z7223 u82 82) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u72 72) u86 86),(R Z7484 u110 110),(R u1 Z45 1)⟩,⟨Z1084,(R Z5089 u87 87),Z1084,Z1084⟩,⟨(R u40 Z1978 40),Z6108,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3024 63),(R Z6855 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4306 u86 86),(R Z7764 u110 110),(R u79 Z341 79)⟩,⟨Z1324,(R Z5396 u86 86),Z1324,Z1324⟩,⟨(R u108 Z2286 108),Z6298,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3214,Z6974,Z3214,Z3214⟩⟩,⟨⟨(R Z590 u44 44),Z4716,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1480,(R Z5662 u96 96),Z1480,Z1480⟩,⟨(R u49 Z2542 49),Z6558,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7108,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R Z4881 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5958 u68 68),Z1765,Z1765⟩,⟨Z2753,(R (R Z6727 u68 68) u110 110),Z2753,Z2753⟩,⟨Z3647,(R Z7249 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u72 72),Z7599,(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z5147 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z6162,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z3086,Z6889,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),Z4422,Z7842,(R u65 Z434 65)⟩,⟨Z1361,(R Z5471 u87 87),Z1361,Z1361⟩,⟨(R u38 Z2350 38),Z6344,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3239 63),(R Z6997 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4758 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R Z5715 u96 96),Z1508,Z1508⟩,⟨(R Z2593 u82 82),Z6596,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3465,(R Z7148 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),(R Z4940 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1818,(R Z6006 u68 68),Z1818,Z1818⟩,⟨(R u127 Z2846 127),(R (R Z6751 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R (R Z7287 u82 82) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4108,Z7649,(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5317 u86 86) u87 87),Z1273,Z1273⟩,⟨(R u106 Z2172 106),(R Z6202 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3125 63),(R Z6909 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4514 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1393,(R Z5534 u96 96),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6454,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z7034,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z689,(R (R Z4803 u72 72) u87 87),Z689,Z689⟩,⟨Z1545,Z5767,Z1545,Z1545⟩,⟨(R u113 Z2636 113),(R Z6658 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7186 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z888 u20 20),(R Z4980 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R (R Z6789 u68 68) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3842,(R Z7349 u110 110),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z7368,(R u1 Z9 1)⟩,⟨Z936,Z5001,Z936,Z936⟩,⟨Z1913,Z6042,Z1913,Z1913⟩,⟨(R u113 Z2953 113),(R Z6808 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4134,(R Z7682 u110 110),(R u65 Z232 65)⟩,⟨Z1286,(R Z5332 u86 86),Z1286,Z1286⟩,⟨Z2189,(R (R Z6220 u82 82) u110 110),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z6916 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4546 u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1400,Z5546,Z1400,Z1400⟩,⟨(R u40 Z2468 40),(R Z6478 u110 110),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3270 63),(R Z7040 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z4816 u72 72),Z695,Z695⟩,⟨(R (R Z1552 u86 86) u96 96),Z5779,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2671 u20 20),Z6668,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,(R Z7192 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7440 u110 110),(R u65 Z34 65)⟩,⟨Z1046,Z5052,Z1046,Z1046⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z6088 u110 110),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u106 Z2997 106),(R Z6839 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4266 u86 86),(R Z7727 u110 110),(R (R Z298 u86 86) u102 102)⟩,⟨Z1303,(R (R Z5363 u86 86) u96 96),Z1303,Z1303⟩,⟨(R u108 Z2273 108),Z6256,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3195,Z6944,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z544 79),Z4636,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1443 u96 96),Z5613,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2530 113),Z6534,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R Z7078 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4855 u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5871,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6710,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,(R Z7229 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u72 72),Z7570,Z88⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨(R Z2025 u104 104),Z6130,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3049 127),(R Z6871 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4354 u87 87),Z7785,(R u40 Z371 40)⟩,⟨(R Z1335 u82 82),(R Z5417 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2302,Z6310,Z2302,Z2302⟩,⟨Z3225,Z6981,Z3225,Z3225⟩⟩,⟨⟨(R u108 Z604 108),(R Z4737 u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1496,Z5671,Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6567,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,Z7120,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z759 15),(R Z4893 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,(R Z5968 u68 68),Z1789,Z1789⟩,⟨(R u120 Z2790 120),(R Z6735 u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3704,(R Z7256 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4052,Z7631,(R Z162 u20 20)⟩,⟨Z1241,Z5155,Z1241,Z1241⟩,⟨(R Z2105 u42 42),(R Z6170 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3097 u44 44),(R Z6897 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R Z5508 u87 87),Z1370,Z1370⟩,⟨Z2358,Z6411,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7007,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4786 u72 72) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,(R Z5738 u96 96),Z1513,Z1513⟩,⟨(R u49 Z2598 49),Z6608,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7168 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4950 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1825 40),(R (R Z6016 u68 68) u110 110),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u120 Z2896 120),(R (R Z6756 u68 68) u82 82),(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3767,(R Z7292 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z7393 u110 110),(R u65 Z20 65)⟩,⟨(R u84 Z951 84),(R Z5010 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1922 u102 102),Z6058,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2961,(R Z6817 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),Z4150,Z7687,(R u65 Z239 65)⟩,⟨Z1290,(R Z5340 u86 86),Z1290,Z1290⟩,⟨(R u108 Z2217 108),(R Z6228 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z6923,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4568,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1407,Z5562,Z1407,Z1407⟩,⟨(R u49 Z2511 49),Z6494,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7044 u82 82),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z708,(R (R Z4827 u72 72) u96 96),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5785,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u120 Z2679 120),(R Z6691 u110 110),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3575,(R Z7200 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,Z7445,(R u1 Z38 1)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z5076 u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6094,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u106 Z3005 106),(R Z6846 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4274 u86 86),Z7732,(R u15 Z308 15)⟩,⟨Z1307,(R (R Z5372 u86 86) u96 96),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6278 u110 110),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3200,Z6961,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),Z4680,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,Z5638,Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6539,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R Z4862 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5915,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7236 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4011 u72 72),Z7585,(R u1 Z92 1)⟩,⟨(R Z1100 u24 24),Z5114,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6138,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z3061 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4380 u96 96),(R Z7813 u110 110),(R u1 Z411 1)⟩,⟨(R Z1340 u82 82),(R Z5439 u87 87),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2339,Z6320,Z2339,Z2339⟩,⟨(R Z3229 u110 110),Z6986,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z618,(R Z4743 u72 72),Z618,Z618⟩,⟨Z1501,Z5698,Z1501,Z1501⟩,⟨(R u49 Z2551 49),Z6580,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,Z7127,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z763 15),(R Z4899 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,(R Z5990 u68 68),Z1808,Z1808⟩,⟨(R u63 Z2821 63),(R Z6740 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3719,(R (R Z7268 u82 82) u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4068,Z7635,(R Z167 u20 20)⟩,⟨Z1257,Z5183,Z1257,Z1257⟩,⟨(R u106 Z2115 106),(R Z6186 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u108 Z3109 108),(R Z6901 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z459,Z4482,Z459,Z459⟩,⟨Z1381,Z5519,Z1381,Z1381⟩,⟨(R u38 Z2368 38),(R Z6434 u110 110),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),(R Z7023 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,(R (R Z4791 u72 72) u86 86),Z676,Z676⟩,⟨Z1517,(R Z5748 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2622 113),Z6618,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7172,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4968 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,(R Z6023 u68 68),Z1834,Z1834⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6763 u68 68) u82 82),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,⟨Z3794,Z7297,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7419 u110 110),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5019,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6068,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2978,(R Z6826 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u38 Z262 38),Z4176,Z7695,(R u38 Z262 38)⟩,⟨Z1295,(R Z5348 u86 86),Z1295,Z1295⟩,⟨(R u108 Z2224 108),Z6242,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),Z6933,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4575,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1418 u20 20),Z5580,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2517 49),Z6504,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7050 u82 82),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z718,(R Z4839 u72 72),Z718,Z718⟩,⟨Z1625,Z5833,Z1625,Z1625⟩,⟨(R u120 Z2690 120),(R Z6696 u110 110),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3589,(R Z7217 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u72 72),Z7459,(R u1 Z42 1)⟩,⟨Z1081,(R Z5084 u86 86),Z1081,Z1081⟩,⟨(R u38 Z1943 38),Z6099,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3013,(R (R Z6852 u68 68) u110 110),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z317 15),(R Z4294 u86 86),Z7746,(R u15 Z317 15)⟩,⟨Z1318,(R Z5381 u86 86),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6288,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3208,Z6971,Z3208,Z3208⟩⟩,⟨⟨Z576,Z4704,Z576,Z576⟩,⟨Z1471,(R Z5653 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z6554 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z7104,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z748 79),(R Z4867 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1753 106),(R Z5954 u68 68),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),(R Z6721 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7245 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u72 72),(R Z7593 u110 110),(R u65 Z126 65)⟩,⟨Z1148,Z5137,Z1148,Z1148⟩,⟨(R u40 Z2037 40),(R Z6155 u110 110),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3071,(R Z6883 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z421 1),Z4406,(R Z7839 u110 110),(R u1 Z421 1)⟩,⟨Z1349,(R (R Z5463 u87 87) u96 96),Z1349,Z1349⟩,⟨(R Z2344 u110 110),(R Z6336 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3235 63),Z6991,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4752 u72 72) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1505,(R Z5709 u96 96),Z1505,Z1505⟩,⟨(R u113 Z2572 113),Z6590,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,Z7135,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),(R Z4910 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,(R Z5996 u68 68),Z1814,Z1814⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6747 u68 68),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3747,(R Z7280 u82 82),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4080 u96 96),Z7642,(R u1 Z206 1)⟩,⟨Z1264,(R (R Z5314 u86 86) u87 87),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6198 u82 82),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6906 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z482 u42 42),Z4500,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1389,Z5528,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6444,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7031 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,(R (R Z4797 u72 72) u86 86),Z683,Z683⟩,⟨Z1532,Z5763,Z1532,Z1532⟩,⟨(R u113 Z2633 113),Z6624,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,(R Z7178 u82 82),Z3527,Z3527⟩⟩,⟨⟨(R Z885 u20 20),Z4975,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1852 108),(R Z6028 u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2927 49),(R Z6782 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3820,Z7343,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R Z7430 u110 110),(R u65 Z29 65)⟩,⟨Z1025,Z5042,Z1025,Z1025⟩,⟨(R u38 Z1931 38),Z6079,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2990 u42 42),(R (R Z6835 u68 68) u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4258 u86 86),Z7709,(R (R Z294 u72 72) u86 86)⟩,⟨Z1299,(R Z5355 u86 86),Z1299,Z1299⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6250,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3183,Z6937,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z519 15),Z4586,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1429 84),(R Z5604 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2526 113),(R Z6520 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7064 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R Z722 u110 110),(R Z4848 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1630 u24 24),Z5858,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2701 49),Z6702,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R Z7224 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3990 u72 72) u87 87),(R Z7485 u110 110),(R u65 Z66 65)⟩,⟨Z1085,(R Z5092 u87 87),Z1085,Z1085⟩,⟨Z2015,Z6110,Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R (R Z6859 u68 68) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4307 u86 86),(R Z7765 u110 110),(R u79 Z344 79)⟩,⟨Z1326,(R Z5404 u86 86),Z1326,Z1326⟩,⟨(R u108 Z2288 108),Z6299,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3216,Z6976,Z3216,Z3216⟩⟩,⟨⟨Z594,Z4718,Z594,Z594⟩,⟨Z1481,Z5664,Z1481,Z1481⟩,⟨(R u49 Z2543 49),Z6559,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,Z7110,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z752 79),(R Z4882 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,(R Z5959 u68 68),Z1770,Z1770⟩,⟨(R u38 Z2761 38),(R Z6728 u68 68),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3649,(R Z7251 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u72 72),Z7604,(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z5149,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6163,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3093,Z6890,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),(R Z4426 u96 96),(R Z7849 u110 110),(R u65 Z437 65)⟩,⟨Z1363,(R Z5472 u87 87),Z1363,Z1363⟩,⟨Z2351,Z6346,Z2351,Z2351⟩,⟨(R u63 Z3241 63),Z6998,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4760 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R Z5716 u96 96),Z1509,Z1509⟩,⟨Z2594,Z6598,Z2594,Z2594⟩,⟨Z3467,Z7151,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4941 u86 86) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1819 40),(R Z6007 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2849 127),(R (R Z6752 u68 68) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3760,(R (R Z7288 u82 82) u110 110),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4114,Z7650,(R u65 Z221 65)⟩,⟨Z1274,(R Z5327 u86 86),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6204 u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3126 63),(R Z6911 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z486,(R Z4522 u96 96),Z486,Z486⟩,⟨Z1394,(R Z5538 u96 96),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6455,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z7035,Z3264,Z3264⟩⟩,⟨⟨Z690,(R (R Z4808 u72 72) u87 87),Z690,Z690⟩,⟨(R (R Z1547 u86 86) u96 96),Z5774,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2645,(R Z6659 u110 110),Z2645,Z2645⟩,⟨Z3538,(R Z7187 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z889,Z4981,Z889,Z889⟩,⟨(R u38 Z1873 38),(R Z6034 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2943 113),(R Z6790 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3843,Z7351,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,Z7369,(R u1 Z12 1)⟩,⟨(R Z939 u20 20),(R Z5002 u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1918 u102 102),Z6043,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),(R Z6812 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4136,(R Z7683 u110 110),(R u65 Z233 65)⟩,⟨Z1287,(R Z5334 u86 86),Z1287,Z1287⟩,⟨(R Z2210 u44 44),(R Z6222 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3152 127),Z6917,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z497,(R Z4548 u96 96),Z497,Z497⟩,⟨Z1401,Z5547,Z1401,Z1401⟩,⟨(R Z2477 u44 44),(R Z6480 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),(R Z7041 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,(R Z4818 u72 72),Z702,Z702⟩,⟨Z1553,Z5781,Z1553,Z1553⟩,⟨(R (R Z2672 u20 20) u56 56),Z6670,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,⟨Z3559,(R Z7193 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z7441,Z35⟩,⟨Z1048,Z5053,Z1048,Z1048⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6090,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u106 Z3001 106),(R Z6840 u68 68),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4267 u86 86),(R Z7728 u110 110),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1304,(R (R Z5365 u86 86) u96 96),Z1304,Z1304⟩,⟨(R u108 Z2274 108),Z6264,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3196,Z6945,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z545 79),Z4644,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1447,Z5615,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6535,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7080,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4857 u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5879,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6711,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7230 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4006 u72 72) u96 96),Z7577,(R u1 Z89 1)⟩,⟨Z1096,Z5107,Z1096,Z1096⟩,⟨(R Z2027 u104 104),Z6131,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6872 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4356 u87 87),(R Z7792 u110 110),(R Z374 u24 24)⟩,⟨(R Z1336 u82 82),(R Z5421 u87 87),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2314,Z6311,Z2314,Z2314⟩,⟨(R Z3226 u110 110),Z6982,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4738 u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1497,Z5686,Z1497,Z1497⟩,⟨(R u49 Z2548 49),Z6570,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z7124 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z760 15),(R Z4894 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,(R Z5970 u68 68),Z1796,Z1796⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6737 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3706,(R Z7262 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4058 u86 86),Z7632,(R Z164 u20 20)⟩,⟨Z1247,Z5156,Z1247,Z1247⟩,⟨(R Z2107 u42 42),(R Z6172 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3100 108),Z6898,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4470 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5509,Z1371,Z1371⟩,⟨(R u38 Z2362 38),Z6414,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3249 127),Z7010,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4787 u72 72) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R Z5739 u96 96),Z1514,Z1514⟩,⟨(R u49 Z2607 49),(R Z6614 u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3495,(R Z7169 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4951 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R Z6018 u68 68),Z1828,Z1828⟩,⟨(R u120 (R u88 Z2898 88) 120),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,⟨Z3773,Z7294,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7397,(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5013,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z6059,Z1923,Z1923⟩,⟨Z2965,(R Z6818 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z247,Z4158,Z7689,Z247⟩,⟨Z1292,(R (R Z5341 u86 86) u96 96),Z1292,Z1292⟩,⟨(R u108 Z2218 108),(R Z6230 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),(R Z6928 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,Z4570,Z502,Z502⟩,⟨Z1410,Z5573,Z1410,Z1410⟩,⟨(R u49 Z2512 49),Z6495,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3293 127),(R Z7045 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z709,(R Z4828 u72 72),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5788,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u120 (R u84 Z2680 84) 120),(R Z6692 u110 110),(R u120 (R u84 Z2680 84) 120),(R u120 (R u84 Z2680 84) 120)⟩,⟨Z3578,(R Z7201 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u72 72),(R Z7449 u110 110),(R u1 Z39 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z5077 u86 86) u96 96),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6095,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u106 Z3008 106),(R Z6847 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4276 u86 86),Z7738,(R u15 Z309 15)⟩,⟨Z1308,(R Z5374 u86 86),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6280 u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3201,Z6965,Z3201,Z3201⟩⟩,⟨⟨Z562,Z4688,Z562,Z562⟩,⟨Z1468,Z5643,Z1468,Z1468⟩,⟨(R u113 Z2535 113),Z6540,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7097,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R Z4863 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5918,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6716 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7237 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u72 72),Z7587,(R u1 Z101 1)⟩,⟨(R Z1102 u24 24),(R Z5127 u96 96),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6140,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z3062 127),(R (R Z6880 u68 68) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4384,Z7815,(R u1 Z414 1)⟩,⟨Z1341,(R Z5444 u87 87),Z1341,Z1341⟩,⟨Z2341,Z6326,Z2341,Z2341⟩,⟨(R u63 Z3232 63),(R Z6988 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4745 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,Z5703,Z1502,Z1502⟩,⟨(R u113 Z2568 113),(R Z6586 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,Z7129,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z764 15),(R Z4900 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1809,(R Z5991 u68 68),Z1809,Z1809⟩,⟨(R u63 Z2824 63),(R (R Z6744 u68 68) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3722,(R Z7269 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,Z4070,Z7637,Z194⟩,⟨Z1259,Z5186,Z1259,Z1259⟩,⟨(R u106 Z2116 106),(R Z6190 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3110,(R Z6902 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z462,Z4490,Z462,Z462⟩,⟨Z1382,(R Z5521 u96 96),Z1382,Z1382⟩,⟨(R Z2371 u42 42),(R Z6436 u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3254 127),Z7024,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z677,(R (R Z4793 u72 72) u86 86),Z677,Z677⟩,⟨Z1518,(R Z5749 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2623 113),Z6620,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R Z7173 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4969,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1837 40),(R Z6025 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2912,(R Z6768 u68 68),Z2912,Z2912⟩,⟨Z3799,Z7305,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z7422,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5020,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6070,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R Z2986 u42 42),(R Z6827 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u38 Z263 38),Z4182,Z7696,(R u38 Z263 38)⟩,⟨Z1296,(R Z5350 u86 86),Z1296,Z1296⟩,⟨(R u108 Z2225 108),Z6244,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3175,Z6934,Z3175,Z3175⟩⟩,⟨⟨Z506,Z4576,Z506,Z506⟩,⟨(R u84 Z1422 84),Z5582,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2518 49),Z6510,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R Z7051 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z719 u110 110),(R Z4843 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1627 u24 24),Z5853,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u120 (R u84 Z2691 84) 120),(R Z6698 u110 110),(R u120 (R u84 Z2691 84) 120),(R u120 (R u84 Z2691 84) 120)⟩,⟨Z3591,(R Z7218 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u72 72),Z7466,(R u1 Z43 1)⟩,⟨Z1082,(R Z5086 u86 86),Z1082,Z1082⟩,⟨(R u38 Z1944 38),(R Z6102 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3018,(R Z6853 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z318 15),(R Z4298 u86 86),(R Z7755 u110 110),(R u15 Z318 15)⟩,⟨Z1320,(R Z5393 u86 86),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6290,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3210,Z6972,Z3210,Z3210⟩⟩,⟨⟨Z579,Z4706,Z579,Z579⟩,⟨Z1478,(R Z5655 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2540 113),(R Z6555 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7106,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R Z4877 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1758 106),(R Z5955 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2745 113),(R Z6722 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7246 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u72 72),Z7594,(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),(R Z5138 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2039 40),(R Z6156 u110 110),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3073,(R Z6884 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z424 1),Z4408,Z7840,(R u1 Z424 1)⟩,⟨Z1355,(R Z5465 u87 87),Z1355,Z1355⟩,⟨(R Z2345 u110 110),Z6338,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3237 63),Z6992,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4754 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R Z5711 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2573 113),Z6594,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3463,Z7136,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z768 15),(R Z4938 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,(R Z5998 u68 68),Z1815,Z1815⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z6748 u68 68) u82 82),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3756,(R Z7281 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4084,Z7644,(R u1 Z207 1)⟩,⟨Z1265,(R (R Z5315 u86 86) u87 87),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6199 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3119,(R Z6907 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R Z483 u42 42),Z4506,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1390,Z5531,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6446,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7032 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z685,(R (R Z4798 u72 72) u86 86),Z685,Z685⟩,⟨Z1533,Z5764,Z1533,Z1533⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R Z7179 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R Z886 u20 20),Z4977,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u108 Z1858 108),Z6030,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2929 49),(R Z6783 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3823,Z7344,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,Z7432,(R u65 Z30 65)⟩,⟨Z1026,Z5043,Z1026,Z1026⟩,⟨(R u38 Z1932 38),(R Z6085 u110 110),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2991 u42 42),(R Z6836 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4259 u86 86),Z7711,(R (R Z295 u72 72) u102 102)⟩,⟨Z1300,(R Z5359 u86 86),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6252,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3184,Z6938,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z524 15),Z4628,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1434 84),(R Z5606 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2527 113),Z6522,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z7067,Z3323,Z3323⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4849 u72 72) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1631 u24 24),Z5859,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),Z6704,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7226 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u72 72),Z7486,(R u65 Z68 65)⟩,⟨Z1086,Z5102,Z1086,Z1086⟩,⟨Z2016,Z6118,Z2016,Z2016⟩,⟨(R u63 Z3035 63),(R Z6861 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4308 u86 86),Z7766,(R (R Z349 u72 72) u87 87)⟩,⟨Z1327,(R Z5411 u86 86),Z1327,Z1327⟩,⟨(R u108 Z2293 108),Z6303,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3218,(R Z6978 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u108 Z595 108),Z4730,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1490,Z5666,Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6562,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7114 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R Z4889 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1785,(R Z5960 u68 68),Z1785,Z1785⟩,⟨(R u38 Z2773 38),(R Z6729 u68 68),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3697,(R (R Z7253 u82 82) u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4042 u72 72),Z7611,(R Z139 u68 68)⟩,⟨Z1235,Z5151,Z1235,Z1235⟩,⟨(R u40 Z2048 40),Z6164,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z3094 u44 44),Z6891,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4430,(R Z7850 u110 110),(R u65 Z440 65)⟩,⟨Z1364,(R Z5484 u87 87),Z1364,Z1364⟩,⟨Z2352,Z6402,Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z6999,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4762 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z5728 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2595 49),Z6599,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,(R Z7159 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4942 u86 86),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1821,(R (R Z6013 u68 68) u110 110),Z1821,Z1821⟩,⟨(R u120 Z2886 120),(R (R Z6753 u68 68) u82 82),(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3762,(R (R Z7289 u82 82) u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,Z7658,(R u65 Z225 65)⟩,⟨Z1282,(R Z5328 u86 86),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6210 u82 82),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6913 u82 82) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4524 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1395,(R Z5540 u96 96),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z7036,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,(R (R Z4811 u72 72) u87 87),Z691,Z691⟩,⟨(R (R Z1548 u86 86) u96 96),Z5775,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2647,(R Z6660 u110 110),Z2647,Z2647⟩,⟨Z3540,(R Z7189 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z917,Z4987,Z917,Z917⟩,⟨(R u38 Z1879 38),(R Z6035 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2946 113),(R Z6791 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,Z7352,Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27157 ok27157)
