import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s33669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 8117396146029278461990) (lf 57349)) (node (lf 4362346525) (lf 1080981571400237142) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 7379562420672666271798) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 7305577260705321746440) (lf 7315742795) (lf 7315742795))) (node (node (lf 900799099506311300) (lf 3539303) (lf 7305793459875714990136) (lf 900799099506311300)) (node (lf 1400973) (lf 1008885487811330064) (lf 1400973) (lf 1400973)) (node (lf 63228026200147) (lf 9298086864632337252424) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 8707854069482969071624) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 113262784528408) (lf 118760812511306) (lf 5570207763)) (node (lf 31339638464533) (lf 117653516222488) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691760790363645214744) (lf 9396019212) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70926889492541) (lf 7748380189865518874644) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537361547) (lf 1135014320561684532) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 7084360467899201519662) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800609) (lf 14966784056) (lf 53332555800609) (lf 53332555800609)) (node (lf 3219847) (lf 93462515236900) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3195205) (lf 111061815083046) (lf 1204363)) (node (lf 303139) (lf 837748699420622864) (lf 303139) (lf 303139)) (node (lf 13490512069) (lf 8855446061760190873654) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 6789149491433807593480) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3187075) (lf 134152767569976) (lf 11476885643)) (node (lf 16040452239) (lf 1134992876326060056) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076883) (lf 1135020364117213262) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104664461493) (lf 9002758782482003574796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190542357) (lf 837759151358033948) (lf 129757136912476) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 783712102706954268) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139035) (lf 1004411578487455764) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527069) (lf 8117396136133673811988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 900822190994817082) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 927837186387722286) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 945863686705791044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 491556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 101166478721066) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8264843985735028801552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212802) (lf 1080966172667183162) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 7305739390291907379208) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973579) (lf 878287698908119056) (lf 14496235580) (lf 1140973579)) (node (lf 92487031319406406334308386) (lf 1135006070465789976) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045637) (lf 9298240000213807661152) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577896665) (lf 8117450174931155845132) (lf 16577896665) (lf 16577896665))) (node (node (lf 98966516703364) (lf 810743601377476654) (lf 98966516703364) (lf 98966516703364)) (node (lf 100617327796375) (lf 837755298235498524) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 122608834625572) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 9002893894868871446548) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 981890282822516800) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 837768492375031860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 14497079384) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 1062960569982205988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 1098976173398392882) (lf 13355835527)) (node (lf 162731479302152) (lf 7379535378184181071888) (lf 162731479302152) (lf 162731479302152)) (node (lf 1495254456089526284) (lf 9298086860234290741312) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2105585) (lf 8707745983091911983112) (lf 2105585) (lf 2105585))) (node (node (lf 7600842263877932630150) (lf 1080953530431176720) (lf 118760409858116) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 105558753935384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571222) (lf 14966390792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615731) (lf 8117540246923703418892) (lf 8389615731) (lf 8389615731))) (node (node (lf 48932092846101) (lf 1080971124630487086) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 9298059818845317169180) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218653) (lf 972882534281707562) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 8707836061681529323540) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 1008919579315667022) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 9298059832039456702516) (lf 1728707) (lf 1728707)) (node (lf 1958119) (lf 1062968272133914712) (lf 1958119) (lf 1958119)) (node (lf 3309867) (lf 7453250308979743342630) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3178813) (lf 909818389160493094) (lf 155655)) (node (lf 6509830169) (lf 1080983768276009050) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 9298023804341949300790) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 8117233999950018412552) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960827576452) (lf 3375473) (lf 7969876246530466807864) (lf 109960827576452)) (node (lf 15839084684) (lf 9298167898639304491024) (lf 15839084684) (lf 15839084684)) (node (lf 102157552558725185994768402) (lf 1080973869248577608) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 747674506507878412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 119857706909720) (lf 7969939306820854759498) (lf 10134659219)) (node (lf 64325524299813) (lf 138546787287064) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101272265) (lf 990896930777956364) (lf 15101272265) (lf 15101272265)) (node (lf 68726792364093) (lf 93468420816916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 878307492667850806) (lf 14698111123) (lf 14698111123)) (node (lf 855786745484361882) (lf 8855247898978539700270) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450695200) (lf 1099000916973879352) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3383707) (lf 97860561813540) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3342661) (lf 118758396592166) (lf 1597587)) (node (lf 1368227) (lf 79170474541072) (lf 1368227) (lf 1368227)) (node (lf 14564270277) (lf 7600923351756606799930) (lf 14564270277) (lf 14564270277)) (node (lf 1135039063399416036) (lf 8707610875103090622472) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3416479) (lf 8707854095871248138296) (lf 1155085)) (node (lf 1433745) (lf 927837185984806936) (lf 1433745) (lf 1433745)) (node (lf 51132995625029) (lf 1080981565829988436) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 97865930522636) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 927831143905607708) (lf 8707836095766389784658) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 14966489108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 9932603412) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 1008908582051905594) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900736126696767540) (lf 1080959575597416494) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1876163) (lf 1098986074036666436) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 891820483057057828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 107763548586026) (lf 10000375941)) (node (lf 127005875298439) (lf 6715425569931664982032) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 8855446063959214129210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 8707691939896383438856) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239499) (lf 819744752043212816) (lf 1098993765584617532) (lf 3154239499)) (node (lf 100617462112403) (lf 100061195714584) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106587207) (lf 105012487553032) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577667257) (lf 111060070252556) (lf 16577667257) (lf 16577667257))) (node (node (lf 3691175955) (lf 837765199141748782) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 7379562406379015110684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 122609640030244) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 7969903248337021779988) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 1080969471201902627) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 9297996781644673400884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 14967079004) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 15838576676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 129754318340146) (lf 7305658333200028598407)) (node (lf 10994520702000933650442) (lf 7600923328666862616592) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322920488879339945998) (lf 1080969471202066496) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 8707773004689676255240) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 107212852920344) (lf 7969939303522319876164) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 1080969471201902616) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 1098983321566609416) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255135803) (lf 9003074034455920082956) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054144109948558278664) (lf 837768497676632116) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12416639157) (lf 981870486714220572) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232520860) (lf 122607492366386) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 9003074038853966594068) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 117660831105108) (lf 1269911) (lf 1269911)) (node (lf 125357748953282) (lf 1080962874132299828) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 8707628905994274553894) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1062940778772791334) (lf 1138821)) (node (lf 10805813393) (lf 1080987068958376032) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 9298086854736732602422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 74770817515528) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3482023) (lf 108863999754296) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 864776894657298456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133605361377491) (lf 9298122893429356281928) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 6272640659568023879692) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013723795) (lf 131954482479128) (lf 9003074068540780544074) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1135024762163740696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033349713947) (lf 122605478903828) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 97866467393556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1008906383028650038) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 7379562416274619760686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942040) (lf 778300) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244301) (lf 990889780730806308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 9002956955159259398182) (lf 1409359877)) (node (lf 6778429477) (lf 1080943082922508304) (lf 6778429477) (lf 6778429477)) (node (lf 972888033719779464) (lf 8855301948771138011194) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211023) (lf 93467615510536) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 972885277557686332) (lf 9887580933094851559428)) (node (lf 1974417) (lf 819754091852234776) (lf 1974417) (lf 1974417)) (node (lf 46734814781461) (lf 1080987063388209236) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023639) (lf 8117396131735627300876) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371656237060) (lf 981874339434151964) (lf 9003074072938827055186) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 9297969746852769595420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 1098959680723976212) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 927847081589604387) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 7084369478396991160372) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 13557555274) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 972885277557686308) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 134151828045866) (lf 2617319431)) (node (lf 1035927981061849222) (lf 810727103401459728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628107) (lf 7896107289032050409536) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723052) (lf 9127297032) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956871) (lf 878307490117713936) (lf 108864805060676) (lf 9731956871)) (node (lf 133602810945683) (lf 864793387331960856) (lf 133602810945683) (lf 133602810945683)) (node (lf 103367511432038939215151126) (lf 1004400582565707784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007225) (lf 9002920912068589207564) (lf 2007225) (lf 2007225))) (node (node (lf 14429642899) (lf 900815593925050414) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1004400584578973734) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 118757188632596) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 1135014321366990912) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 7896071253637961613364) (lf 1597507) (lf 1597507)) (node (lf 1876165) (lf 16375513183) (lf 1876165) (lf 1876165)) (node (lf 3309861) (lf 990910671452045348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677860873) (lf 3473761) (lf 9002983983354093436978) (lf 1677860873)) (node (lf 12550791339) (lf 8265006115321614434320) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 8855401031261475225664) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 107214463729688) (lf 8117540277710028996676) (lf 9731956877)) (node (lf 33538661834773) (lf 981894675969933336) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348761) (lf 122604942032908) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 882786895388770324) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107194376) (lf 107214463991860) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 14966734898) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 91263491948580) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 123156241842260) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 8855446060660679245876) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 8117197971152999383048) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 7453286337776762372134) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 8117450189224807006246) (lf 1138823)) (node (lf 15100813457) (lf 702640708586242064) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 1080963973643927606) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 972852292208590856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3309941) (lf 115461069619256) (lf 11476770955)) (node (lf 11745452175) (lf 963856087935844376) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 9298239987019668127816) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664576181) (lf 7231871351402665394188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 134154512400466) (lf 14161436819)) (node (lf 134702591025301) (lf 1135030259721961496) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 1004400583371014164) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 828743699323617300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537319477269) (lf 1135007172595253302) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 900815588623450158) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909216) (lf 134155384815676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 972878680487821348) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 801734196187250730) (lf 2483134469)) (node (lf 3154436103) (lf 6862891436130552741904) (lf 3154436103) (lf 3154436103)) (node (lf 6107521035) (lf 9298086856935755857978) (lf 6107521035) (lf 6107521035)) (node (lf 16175194347) (lf 7969795155348894924808) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537279629) (lf 123156241842243) (lf 13556596796) (lf 10537279629)) (node (lf 32439150206995) (lf 98961684070424) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133264076821) (lf 8855446079352376918102) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 7453367388276404027404) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 1080953531236483100) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957911) (lf 9297978754052024352796) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 122607894986788) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 7748515297854340235284) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 105564055699520) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 8855256909476329340980) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 1098989372571549770) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 13288128548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 3825524745) (lf 9297969740255699828752) (lf 3825524745) (lf 3825524745)) (node (lf 6241689613) (lf 9298059838636526469184) (lf 6241689613) (lf 6241689613)) (node (lf 202318730371180) (lf 7453367386077380771848) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 13892706443) (lf 107212048072720) (lf 8117477227315245695044) (lf 13892706443)) (node (lf 133603213598867) (lf 1080966172666970136) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 1004410478170505224) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248755897) (lf 129751768203276) (lf 17248755897) (lf 17248755897))) (node (node (lf 963870385950048390) (lf 981880387217866798) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 7896107269240841109532) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 860288695306485802) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 7969939277134040809492) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 113260637093966) (lf 778263) (lf 778263)) (node (lf 680003) (lf 9298023803242437673012) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 990907373118521426) (lf 7449927719) (lf 7449927719)) (node (lf 3457321) (lf 1098999263142838308) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 12348522552) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 8265042144118633463824) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 9298140903429819285568) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 9002956938666584981512) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 105564055535640) (lf 9003002007648207601732) (lf 10805715081)) (node (lf 64324987412501) (lf 113255335444504) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972287513) (lf 105012756185100) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250171) (lf 1098959680723779604) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 1008913530995081268) (lf 3959660571) (lf 3959660571)) (node (lf 32439015923739) (lf 8855446047466539712540) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 882810542673657912) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 972868784883023908) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140627507527822) (lf 131954482479188) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98530627489893313900199942) (lf 7600896327959819272246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876169) (lf 6567707497755597504520) (lf 1876169) (lf 1876169)) (node (lf 3359031) (lf 9002812839971183280166) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 8707691956389057855526) (lf 90117)) (node (lf 6509830173) (lf 1135024764781297750) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 864791189650931766) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 81372987424776) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 3178861) (lf 7453367412465659838520) (lf 900799099506311300)) (node (lf 1941675) (lf 1080943082922999824) (lf 1941675) (lf 1941675)) (node (lf 50033483997203) (lf 963880277192114248) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727329415221) (lf 6124985642184786214924) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5570224147) (lf 13086916632) (lf 120959835799626) (lf 5570224147)) (node (lf 64325255864357) (lf 119852807913496) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509769) (lf 14966423564) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329366109) (lf 8117315071340380995604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 837769597188259894) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 7379508373079091216430) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695256) (lf 945857083193573432) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3285391) (lf 11408850980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3227973) (lf 7748542329347709157414) (lf 1335435)) (node (lf 319523) (lf 864770297587499024) (lf 319523) (lf 319523)) (node (lf 14564270279) (lf 9298167919530025418806) (lf 14564270279) (lf 14564270279)) (node (lf 16980484331) (lf 747672308961034248) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3219847) (lf 7969939296925250109496) (lf 13624369291)) (node (lf 96218744414351) (lf 810743593928343576) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 8265105228598277226574) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135041812513980596) (lf 765688906493804556) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801155093) (lf 864780749122306076) (lf 134155183489116) (lf 46732801155093)) (node (lf 134152566751380) (lf 6715425576528734748700) (lf 134152566751380) (lf 134152566751380)) (node (lf 120410684874907) (lf 909832138022010900) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 9002839851673342902292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85835946946058649289785356) (lf 927843788759089210) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 963865983540953134) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 972885284470063172) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 118753161871396) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 882798990016872490) (lf 9463472261)) (node (lf 100617059360903) (lf 9297861653864642740240) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 1135009369000935482) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 101164197019656) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 783715955024183312) (lf 14764703804) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 837769590141796376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 105014769737770) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896633) (lf 8707745985290935238668) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 878300895061114926) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 8264979100320919928860) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 1564708) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 7969885233938512265236) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 981891934036115520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601592) (lf 7896044232040197341236) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 14496292952) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 14093533220) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 107764085456946) (lf 11208417415)) (node (lf 1400875) (lf 837748701165731856) (lf 1400875) (lf 1400875)) (node (lf 1495254456089477132) (lf 963875879145603136) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1990771) (lf 9002893888271801679880) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 1080971122617221136) (lf 120959433146436) (lf 1187857)) (node (lf 8929061901273685835922) (lf 963875879145439256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 945860934235734024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615723) (lf 8707836057283482812428) (lf 8389615723) (lf 8389615723))) (node (node (lf 48930482233353) (lf 1135002774548742190) (lf 48930482233353) (lf 48930482233353)) (node (lf 3825639449) (lf 7896134290838605381660) (lf 3825639449) (lf 3825639449)) (node (lf 138553499295962) (lf 990896932791222314) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067521) (lf 9002983966861419020308) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1080977171206242382) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 927840484922605620) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 1098999268176199772) (lf 2023655) (lf 2023655)) (node (lf 3326251) (lf 93469628776486) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 11140562982) (lf 155659)) (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 8265042165009354391606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 9002677715489687502856) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3408241) (lf 8117450199120411656248) (lf 1138699)) (node (lf 1433647) (lf 783712100156669976) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 1135017065582329928) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798452) (lf 828739301008506892) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10403094675) (lf 123156241842200) (lf 8117540281008563880010) (lf 10403094675)) (node (lf 64325524299797) (lf 981902372551442456) (lf 64325524299797) (lf 64325524299797)) (node (lf 123159866687688) (lf 1062954524816015372) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658419804) (lf 6789203541226405904404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 107214598209590) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078634) (lf 9297969756748374245422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450662432) (lf 107764957872188) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3211529) (lf 882803388063301668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 120957419880486) (lf 7158066364012550996100)) (node (lf 1400995) (lf 963849490866044944) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 864793388674187322) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 1140957195) (lf 3506557) (lf 9003002001051137835064) (lf 1140957195)) (node (lf 1974447) (lf 95663149137944) (lf 1974447) (lf 1974447)) (node (lf 64327672045651) (lf 1135024762163740756) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 7231952416195958210572) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237074) (lf 89620667334684) (lf 9002984000946279481426) (lf 83418980840616371656237074)) (node (lf 30239992635415) (lf 810733700471226396) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1004418175557320724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 945837291111677972) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 1080966176089964602) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11658900734477227950108) (lf 1135002771931168814) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876131) (lf 13289119814) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 909834881834975268) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 115460130095146) (lf 13221601413)) (node (lf 819750800901554310) (lf 6862999522521609830416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241738821) (lf 9298167921729048674362) (lf 6241738821) (lf 6241738821)) (node (lf 8855513644349823500462) (lf 9002839845076273135624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 878301992559493136) (lf 990910671452045372) (lf 3154239495)) (node (lf 133602945179827) (lf 1008906378532012056) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003847) (lf 122604673597448) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105589) (lf 7969903243938975268876) (lf 2105589) (lf 2105589))) (node (node (lf 3691175943) (lf 878304193596047406) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925142) (lf 864776895999770652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 122610042732580) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 8117477200926966628372) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 1080969474624847936) (lf 270359) (lf 270359)) (node (lf 12953526433) (lf 7379562419573154644020) (lf 12953526433) (lf 12953526433)) (node (lf 6778560549) (lf 15838576735) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 16375513124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3375457) (lf 134152364916786) (lf 1122313)) (node (lf 10994736881380318601250) (lf 864770298930003984) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339913230) (lf 1135012667535818816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 115457848393736) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 95668450738200) (lf 8117513256112264724548) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 1135012667535654936) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603593) (lf 1099000913752653832) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599027) (lf 747678904554389524) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210772) (lf 864790095440904244) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953526455) (lf 1008892084881096732) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944732) (lf 882810542271004722) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105597) (lf 765703198936973348) (lf 2105597) (lf 2105597))) (node (node (lf 1269903) (lf 119857706909780) (lf 1269903) (lf 1269903)) (node (lf 109964384813188) (lf 1135006070466052148) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 9002776811174164250662) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1098969576328626214) (lf 1204357)) (node (lf 12953329821) (lf 1135030262339436640) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 963870381587464246) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 882780298319003656) (lf 16846250187) (lf 16846250187))) (node (node (lf 80396297311661228071944203) (lf 3506545) (lf 7969885253729721565240) (lf 80396297311661228071944203)) (node (lf 11142328850567594852366) (lf 900805692213133336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 8855419050058031251528) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101521842143284) (lf 6567788564747913576460) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14161207443) (lf 138549404860440) (lf 118761349382226) (lf 14161207443)) (node (lf 101716973740181) (lf 1008926169741606936) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961290) (lf 1004393986301149204) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 7748434233061047418900) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 864786791604420654) (lf 35738222026805) (lf 35738222026805)) (node (lf 1013431976714764448) (lf 1826876) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375377) (lf 1098976173398310948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3539273) (lf 8117540261217354580006) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 1134986279256260624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 9298023806540972556346) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 801715504489578504) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 3506559) (lf 990899676335603772) (lf 9731940491)) (node (lf 131954281660560) (lf 837768490630152216) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158293) (lf 1135030259721961556) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023607) (lf 8707691942095406694412) (lf 2023607) (lf 2023607))) (node (node (lf 99516339626131) (lf 981891931620196380) (lf 9003002018643323879512) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 819740899725983772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 122606686879780) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 7305793440084505690132) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230797) (lf 927847087293972544) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 7379517383576880857140) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 13556768842) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 990899676335603748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 8117540263416377835562) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7896017190651223769104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241738765) (lf 8043681241621995257920) (lf 6241738765) (lf 6241738765)) (node (lf 202317723713644) (lf 972852292208787464) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 11745239183) (lf 900827137522073616) (lf 111063828348996) (lf 11745239183)) (node (lf 102816619585683) (lf 900822184887795736) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 860288693024784392) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443449529) (lf 115458116829196) (lf 16443449529) (lf 16443449529))) (node (node (lf 12282159239) (lf 95668451049518) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 8855301932278463594524) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 12819152934) (lf 8389369941) (lf 8389369941)) (node (lf 2023647) (lf 120956211920916) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 109964249694280) (lf 221199) (lf 221199)) (node (lf 565315) (lf 8043645206227906461748) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 16376389748) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1062968266563715108) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 9003001997752602951730) (lf 40133852274697)) (node (lf 11745452171) (lf 8855301925681393827856) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 9298122889031309770816) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 134149546344456) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 100066497314840) (lf 8707836088069808390212) (lf 9731956873)) (node (lf 64325524299827) (lf 1008916274136809496) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106505241) (lf 860280996711710732) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315739) (lf 9932406804) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 8855401011470265925660) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 2105585) (lf 882796790993436708) (lf 2105585) (lf 2105585))) (node (node (lf 1564823) (lf 123151745450051) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (node (lf 1974503) (lf 8707493781512778776584) (lf 1974503) (lf 1974503)) (node (lf 3227955) (lf 97867675353126) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8707745999584586399782) (lf 1204359)) (node (lf 15101075617) (lf 783705503086870544) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 1135007169977679926) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 1062924286098178056) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3342709) (lf 118759604551736) (lf 13624254603)) (node (lf 16040452267) (lf 981870486713761816) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 963883575726997582) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 7453232280287582666764) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 878300893853155356) (lf 120960775323736) (lf 1220629)) (node (lf 101167217918100) (lf 1135039055815114776) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 1004403881905946644) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 7231952420594004721684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 8265042160611307880494) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 13154902084) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 1062950674377408548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 97867943788586) (lf 4630618117)) (node (lf 6912598055) (lf 7084252365015470014480) (lf 6912598055) (lf 6912598055)) (node (lf 7181262859) (lf 963872580610719802) (lf 7181262859) (lf 7181262859)) (node (lf 16175194343) (lf 9002812823478508863496) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 89619861536784) (lf 990902974870536252) (lf 10537246853)) (node (lf 32439284424723) (lf 963869282075574296) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610181) (lf 9298167937122211463254) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 107761535320076) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703378) (lf 1080971123422527516) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802102669491) (lf 7084387479601361141788) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869909) (lf 12818284580) (lf 6241869909) (lf 6241869909)) (node (lf 909407) (lf 7969876226739257507860) (lf 909407) (lf 909407))) (node (node (lf 121506572181645) (lf 107215269298240) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 9297978767246163886132) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 14094426194) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 972886377069330468) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11945869362) (lf 11208302727)) (node (lf 3825508361) (lf 7084369458605781860368) (lf 3825508361) (lf 3825508361)) (node (lf 7315431437) (lf 7896134310629814681664) (lf 7315431437) (lf 7315431437)) (node (lf 16175194349) (lf 107761266884616) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 981874338628845584) (lf 8707773037675025088580) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 1135009369000722456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 1004411577682149384) (lf 118211661586583) (lf 118211661586583)) (node (lf 1777849) (lf 134149814779916) (lf 1777849) (lf 1777849))) (node (node (lf 48929945346069) (lf 1008901984982138926) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 8043681221830785957916) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 882810541734133802) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 8117513229723985657876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778255) (lf 113262784577614) (lf 778255) (lf 778255)) (node (lf 1614019) (lf 900818887158333492) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1062964973599031378) (lf 7986798663) (lf 7986798663)) (node (lf 3162411) (lf 6567806593440074252326) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110510650499207) (lf 3228003) (lf 972878680487854136) (lf 110510650499207)) (node (lf 15771984011) (lf 8855337954478412857360) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 8855446067257749012544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 8117540244724680163336) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 107215269134360) (lf 9003074065242245660740) (lf 720655664502898824)) (node (lf 33538930286629) (lf 963883575726948376) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287234073) (lf 882810539720867852) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846119099) (lf 747678906030800916) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 1080962877555081268) (lf 6107144219) (lf 6107144219)) (node (lf 67623924949035) (lf 9298167905236374257692) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 909832140437930040) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 990883183660941348) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 138549404860500) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 837769591886659638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974473) (lf 6789068426640514777096) (lf 1974473) (lf 1974473)) (node (lf 3424567) (lf 828753594928267302) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 9002839861568947552294) (lf 155653)) (node (lf 2214797329) (lf 1008926174237950042) (lf 2214797329) (lf 2214797329)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 7748299118475156291592) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960357789828) (lf 3244397) (lf 107764488110136) (lf 109960357789828)) (node (lf 15906201741) (lf 1134986279256752144) (lf 15906201741) (lf 15906201741)) (node (lf 63228026183699) (lf 981894675970031688) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329300565) (lf 7231790286609372577804) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5570256915) (lf 117658683621400) (lf 129755928952906) (lf 5570256915)) (node (lf 64325255864341) (lf 123151745450008) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272279) (lf 945860934504169484) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366077) (lf 8707610881700160389140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 878304194132918326) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 810743596075876398) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600517664) (lf 1062954527768805432) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293443) (lf 1062942977795899428) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3260741) (lf 8707773021182350671910) (lf 1597579)) (node (lf 352291) (lf 900799095143333904) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 9298239977124063477814) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980517101) (lf 91268592222216) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624500363) (lf 3375485) (lf 9002956965054864048184) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 837765192095219736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 981902372551442516) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 93467883945996) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 878307490923020316) (lf 134156257230956) (lf 29139004465157)) (node (lf 134152768102548) (lf 6862999529118679597084) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003407790235) (lf 12819005460) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975724) (lf 882786895388966932) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 107214866645050) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570810909) (lf 981880382318870574) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 1062957277017636932) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 120952453562404) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 972870983906459690) (lf 10000343173)) (node (lf 127005875364007) (lf 6641611572038928285712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 8265105217603160948794) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 7748461248061741924360) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 810737552788455440) (lf 15838576700) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 864791188308672536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 860268901815189512) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023641) (lf 9002893890470824935436) (lf 2023641) (lf 2023641))) (node (node (lf 3691192343) (lf 819750800632234030) (lf 3691192343) (lf 3691192343)) (node (lf 135801968320663) (lf 8855274910680699322396) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 778276) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 111060607123476) (lf 2105567) (lf 2105567))) (node (node (lf 990878240020267148) (lf 1008911880586788928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96718788228421268288241696) (lf 8264979113515059462196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 14967046232) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 14496235556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 111062620389426) (lf 13355901063)) (node (lf 32438747488267) (lf 9297996761853464100880) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 981890277923520576) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 129755526299716) (lf 10035172900632860393480)) (node (lf 1482805) (lf 981890277923356696) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1004418174752014344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 9002983962463372509196) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846089) (lf 819754099167117364) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 9298086840443081441308) (lf 4362543129) (lf 4362543129)) (node (lf 123160135155868) (lf 1098983323848310826) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969249) (lf 8707854076080038838292) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 1080977173353726030) (lf 1564833) (lf 1564833)) (node (lf 5704851525) (lf 963869282075836468) (lf 5704851525) (lf 5704851525)) (node (lf 1892551) (lf 1099008064269221996) (lf 1892551) (lf 1892551)) (node (lf 3359023) (lf 7748398214159633039398) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 972868784883204134) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1135026963804553306) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 8855337975369133785142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 765686706262540296) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812045835) (lf 3441009) (lf 8707746009480191049784) (lf 1812045835)) (node (lf 25841409253391) (lf 810733698323546136) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 8265105225299742343240) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781667380) (lf 882782497342259212) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12013707411) (lf 123158389325848) (lf 8707836091368343273546) (lf 12013707411)) (node (lf 64324987297813) (lf 1008923970718318616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 1062972117002059788) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 801722101559345172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078618) (lf 819750795330633774) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474265) (lf 122608834625596) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457291) (lf 11945787428) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1089541) (lf 3211591) (lf 129753513033766) (lf 1089541)) (node (lf 1466531) (lf 981863889643962384) (lf 1466531) (lf 1466531)) (node (lf 13490495625) (lf 7896071256936496496698) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 6567806576947399835656) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957189) (lf 3539325) (lf 909834881834975292) (lf 1140957189)) (node (lf 1581201) (lf 963865983540641816) (lf 1581201) (lf 1581201)) (node (lf 51132995624981) (lf 1008926169741606996) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023667) (lf 7453313345080875483148) (lf 2023667) (lf 2023667))) (node (node (lf 83418980840614172431630340) (lf 107212853379100) (lf 8707854110164899299410) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 8264952078723155656732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 1004421474092253204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204256988) (lf 972858889278554132) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 13288333382) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 13153894436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 118758665027626) (lf 13221666949)) (node (lf 1035927981531652258) (lf 7084360451406527102992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315480645) (lf 9298239979323086733370) (lf 7315480645) (lf 7315480645)) (node (lf 1974385) (lf 882780298319200264) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 1098997064119550012) (lf 5301985295)) (node (lf 102816485367955) (lf 1080963973643681816) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151174) (lf 1004393985495842824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248985273) (lf 8117477196528920117260) (lf 17248985273) (lf 17248985273))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7896071240443822080028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 134155384815652) (lf 8389402717) (lf 8389402717)) (node (lf 2056415) (lf 8707773011286746021908) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 1080971125838446656) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 7600923348458071916596) (lf 17248559289) (lf 17248559289)) (node (lf 1941733) (lf 15839518828) (lf 1941733) (lf 1941733)) (node (lf 3227941) (lf 972892974139195428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1140924423) (lf 3408225) (lf 9002956961756329164850) (lf 1140924423)) (node (lf 10994736874783047434250) (lf 7896071233846752313360) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 8043744292016778559552) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 118756383326216) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784712) (lf 107214061027352) (lf 8707809066472044118084) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 109956800512024) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603545) (lf 860268902083624972) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599019) (lf 801722100888141844) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 878307492533633076) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526453) (lf 1080949679992766492) (lf 12953526453) (lf 12953526453)) (node (lf 138553499295900) (lf 12819251250) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050865) (lf 801731996492808228) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 119859854393428) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 8265105214304626065460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 7453115184498247565320) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 801731997163995174) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 107763280150566) (lf 1335429)) (node (lf 15100813469) (lf 1135030264486920288) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 981884780365381686) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 891787497707962376) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3539313) (lf 111063023042616) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 927827290380009496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 8855446071655795523656) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549875) (lf 6789149493632830849036) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 783715955829489692) (lf 120960372670546) (lf 12013756563)) (node (lf 134702591025331) (lf 1135026961187029016) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 860280997248581652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 7969795161945964691476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537051025429) (lf 1080963977066709046) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026781) (lf 8043645202929371578414) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 122609640030268) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408145) (lf 101159096746020) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8707836071577133973542) (lf 4630585349)) (node (lf 1368103) (lf 6641530507245635469328) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8855337977568157040698) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 7231925392399170682888) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246859) (lf 102265520676922) (lf 1098986069003108412) (lf 10537246859)) (node (lf 1466419) (lf 864790088797028376) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 1135039055815114836) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 9395732492) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 1008895937198424092) (lf 9003074076237361938520) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 8264961085922410414108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321755) (lf 122607492284452) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 7453367392674450538516) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 927848738507571264) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 819754093865517108) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 14966931530) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1062957271447273508) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 828760191998033970) (lf 4765048839)) (node (lf 3825524773) (lf 8264952072126085890064) (lf 3825524773) (lf 3825524773)) (node (lf 7315480589) (lf 8265042170506912530496) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200723052) (lf 990866690986704904) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 7748542345840383574084) (lf 13892722831)) (node (lf 133603213631667) (lf 102260219002904) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 105012487749640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105561) (lf 118756651761676) (lf 2105561) (lf 2105561))) (node (node (lf 14429642887) (lf 107214061338670) (lf 14429642887) (lf 14429642887)) (node (lf 3825655861) (lf 9298023790048298139676) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 1004418176765280294) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 129752305074196) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 963880284506996808) (lf 188431) (lf 188431)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 972892981051457618) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 1098997064119549988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 882806686598266936) (lf 4899086345)) (node (lf 15772016811) (lf 9298023783451228373008) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 8265123235300205346880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 7969939270536971042824) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 107214597963800) (lf 9002983993249698086980) (lf 9731940489)) (node (lf 29140480991253) (lf 1080973869248479256) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 860285394758287372) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315707) (lf 945837291111481364) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 981891933230809140) (lf 1946378259) (lf 1946378259)) (node (lf 33539064487963) (lf 8265123215508996046876) (lf 33539064487963) (lf 33539064487963)) (node (lf 778319) (lf 1099000916571226162) (lf 778319) (lf 778319)) (node (lf 2105569) (lf 909818389160312868) (lf 2105569) (lf 2105569))) (node (node (lf 1826967) (lf 123158389325908) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 9298239976024551850036) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892553) (lf 666607514057605128) (lf 1892553) (lf 1892553)) (node (lf 3277107) (lf 8117369124431514189862) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 9002893904764476096550) (lf 1335431)) (node (lf 1008911880453062800) (lf 810727101253746704) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1477229061188665352) (lf 8265105215404137693238) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 68727060930661) (lf 1098953083654012936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3252619) (lf 120958627840056) (lf 11476787339)) (node (lf 11745419407) (lf 1008892084880637976) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 1008919572671791182) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549813) (lf 91268860657676) (lf 16980549813) (lf 16980549813))) (node (node (lf 46730922074131) (lf 819744752848519196) (lf 129756868477016) (lf 46730922074131)) (node (lf 134152768102578) (lf 6641611578635998052380) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139083) (lf 122605479100436) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 101165002326036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 864793393975787578) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 8855337970971087274030) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 13154115652) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 1098979471933243428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 828755793951522858) (lf 2483200005)) (node (lf 30239724199943) (lf 7379400270195359711248) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 981886979388637242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 828737102253850632) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 107212047581200) (lf 1062960569982206012) (lf 702640716170477700)) (node (lf 63225878470707) (lf 1008905279020367896) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972254741) (lf 9298167939321234718810) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7748515293456293724172) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966046916740) (lf 1134996726765027356) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107859607) (lf 7379535384781250838556) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 14965768228) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 8117450179329202356244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720662262378037388) (lf 963875884313002048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564847) (lf 7084387492795500675124) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 14093639762) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 13556596772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3293529) (lf 972875381952970802) (lf 13355786375)) (node (lf 162731479318564) (lf 819734302656217104) (lf 162731479318564) (lf 162731479318564)) (node (lf 7315628045) (lf 8043708263219759530048) (lf 7315628045) (lf 7315628045)) (node (lf 1974511) (lf 7748515291257270468616) (lf 1974511) (lf 1974511))) (node (node (lf 13892706439) (lf 1008895936393117712) (lf 9002920942854914785348) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 900825483422728216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571270) (lf 12818907144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913395896) (lf 7969939272735994298380) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 31337759285257) (lf 1008913530592428078) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 8265042150715703230492) (lf 3825655833) (lf 3825655833)) (node (lf 123709890977949) (lf 11409285162) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 9002956945263654748180) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 981897979403911246) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1098993770618060882) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 765703200144965670) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110510650499205) (lf 3309923) (lf 990893079265771576) (lf 110510650499205)) (node (lf 129205167055019) (lf 9298059812248247402512) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8707836055084459556872) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 109964249595928) (lf 118760544075846) (lf 1204243)) (node (lf 33538930286613) (lf 1008919572671741976) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 1004410478438940684) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9298289549712696230074) (lf 7231871355800711905300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 1080971125033140276) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 12819300408) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1062940778772611108) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 138551552344148) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 8264979114614571089974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131956832239816) (lf 666607515668217864) (lf 131956832239816) (lf 131956832239816)) (node (lf 3473719) (lf 101166210285606) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 882796790993616934) (lf 286725)) (node (lf 4362346521) (lf 1008926176385433690) (lf 4362346521) (lf 4362346521)) (node (lf 118211393151111) (lf 8855301946572114755638) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 7969660047360073564168) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960827576454) (lf 3285391) (lf 7748515317645549535288) (lf 109960827576454)) (node (lf 1941645) (lf 9298140877041540218896) (lf 1941645) (lf 1941645)) (node (lf 102158438020456222141603906) (lf 1008916274136907848) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329300533) (lf 81373255860236) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570453523) (lf 117660831105048) (lf 134153975529546) (lf 5570453523)) (node (lf 33538661720085) (lf 131948912214040) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384969) (lf 972882532268441612) (lf 14564384969) (lf 14564384969)) (node (lf 68727329235005) (lf 9002758786880050085908) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 8264952088618760306734) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 1098983324787834936) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3482023) (lf 828760191729549348) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3293509) (lf 115459861659686) (lf 1335443)) (node (lf 417827) (lf 927820693310210064) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 7379562422871689527354) (lf 13490512009) (lf 13490512009)) (node (lf 16980484325) (lf 7969741112153366380552) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 9002983986652628320312) (lf 7453250302387237781643)) (node (lf 1581231) (lf 864786790262095896) (lf 1581231) (lf 1581231)) (node (lf 48933972369429) (lf 1008923970718318676) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896951) (lf 801717703512834060) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801187861) (lf 900827138327379996) (lf 8117540285406610391122) (lf 46732801187861)) (node (lf 1499191) (lf 7084360458003596869660) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 9932890132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 909808493555843092) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 981886984287633466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658630518499585720348) (lf 1008901980485746734) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990885) (lf 1062972120760156228) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 134148203708452) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 1098971775351881770) (lf 13221568645)) (node (lf 127005338427527) (lf 783705505637187600) (lf 127005338427527) (lf 127005338427527)) (node (lf 1053962173196812426) (lf 8855401027962940342330) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 7969822176946659196936) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 878300893047848976) (lf 16375513148) (lf 5301739535)) (node (lf 102816619602099) (lf 900819985864507416) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135043605) (lf 1004384089891045384) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023609) (lf 108861046964236) (lf 2023609) (lf 2023609))) (node (node (lf 5838675991) (lf 878301994572759086) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 9297996768450533867548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1826852) (lf 6510321749) (lf 6510321749)) (node (lf 2105535) (lf 7748542319452104507412) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489035404) (lf 1008913531800387648) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11806492703664705601568) (lf 8855274923874838855732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 14764728412) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 14764703780) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 118759201898546) (lf 13356032135)) (node (lf 58827831894059) (lf 7379562399781945344016) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339946054) (lf 1008911876090396736) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679251) (lf 111059801817096) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 89620666875928) (lf 134153572876356) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 1008911876090232856) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777753) (lf 1004421473286946824) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 8707854071681992327180) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 878301994975412276) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288719541) (lf 963856087936303132) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232520860) (lf 1004403883919212594) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 9003001981259928535060) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 1135020366734786638) (lf 1826977) (lf 1826977)) (node (lf 97926681115941660810297348) (lf 1008905279020630068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892519) (lf 630578717038575624) (lf 1892519) (lf 1892519)) (node (lf 3408175) (lf 8117333095634495160358) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 990883183661121574) (lf 1106053)) (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 9298059833138968330294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 801715503818375176) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3457393) (lf 9002893914660080746552) (lf 2885787659)) (node (lf 61026049810471) (lf 837755296490422296) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 8855401035659521736776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724904574675183108148) (lf 9395535884) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 131952334995480) (lf 8707854105766852788298) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1080981565829988376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 1098983321835044876) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 7231925398996240449556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998013082) (lf 837765193840148526) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890961569) (lf 1564732) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195149) (lf 972875381952888868) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3424585) (lf 134151559610406) (lf 872488965)) (node (lf 3557072901) (lf 1008885487810838544) (lf 3557072901) (lf 3557072901)) (node (lf 14564270217) (lf 8265006138411358617658) (lf 14564270217) (lf 14564270217)) (node (lf 7584211047) (lf 765686707470549000) (lf 7584211047) (lf 7584211047))) (node (node (lf 1946296333) (lf 3359103) (lf 13153894460) (lf 1946296333)) (node (lf 1974465) (lf 1008901980485435416) (lf 1974465) (lf 1974465)) (node (lf 64327135158341) (lf 1080983764853276756) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023655) (lf 101164465455116) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 9003002015344788996178) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 8855247889082935050268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 1062954525352886292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 990873288056471572) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 900827140743299136) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 6863008549512073887796) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 14966898758) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 945863679390810148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 882786900221427845) (lf 3359063) (lf 120957688315946) (lf 882786900221427845)) (node (lf 1035923583015338118) (lf 7379508356586416799760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5033730061) (lf 900825484228100160) (lf 5033730061) (lf 5033730061)) (node (lf 1657395039200723052) (lf 909801896486076424) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 1098999263142838332) (lf 9731956875)) (node (lf 133603213615283) (lf 1135007169977434136) (lf 133603213615283) (lf 133603213615283)) (node (lf 103366625961301253300994070) (lf 860285394489851912) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007257) (lf 8707773006888699510796) (lf 2007257) (lf 2007257))) (node (node (lf 12282159251) (lf 878307492130979886) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8043645193033766928412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 801731999512805414) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 115458653700116) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 1135012670153392192) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 864790090139303988) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007269) (lf 16376127604) (lf 2007269) (lf 2007269)) (node (lf 3260709) (lf 1098993765584617508) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1140924421) (lf 3440993) (lf 8117540267814424346674) (lf 1140924421)) (node (lf 10994736881380117200906) (lf 8043645186436697161744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 8265105220901695832128) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 120955406614536) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971768328) (lf 98966985670680) (lf 9002956971651933814852) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 963880277192015896) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348809) (lf 105012755988492) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599003) (lf 81367887282196) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 927848737702264884) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105565532897460) (lf 1134992876326518812) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 11946156082) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 828753594659684388) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 123151745450019) (lf 1826971) (lf 1826971)) (node (lf 1026930679425286276) (lf 9298122882434240004148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 76974940848136) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 7231925408891845099558) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 7748515307749944885286) (lf 1597573)) (node (lf 12953329809) (lf 1135039058432458864) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 1008906378532257846) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 9127100424) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3277173) (lf 8707773031077955321912) (lf 10403029131)) (node (lf 11745452199) (lf 85767544340504) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 9298167929425630068808) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662517) (lf 747674507984289804) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161240211) (lf 878297595318222876) (lf 129756465823826) (lf 14161240211)) (node (lf 134702322573461) (lf 1080987063388209176) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 860285395295158292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 9002812830075578630164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025421) (lf 1080971125167358006) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 8265006131814288850990) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 134153237332028) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440913) (lf 12348489764) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 9003001991155533185062) (lf 1409392645)) (node (lf 3691372583) (lf 6715317483540607893520) (lf 3691372583) (lf 3691372583)) (node (lf 7181295691) (lf 9298059835337991585850) (lf 7181295691) (lf 7181295691)) (node (lf 7449731119) (lf 97865662087176) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940485) (lf 107215269134371) (lf 13288128572) (lf 9731940485)) (node (lf 32439284441139) (lf 900818886352863256) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672078421) (lf 8265123247394833252438) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 990868890009960460) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 1008913529384468508) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 8855256896282189807644) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 105015708942372) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 107762072190996) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 105558753935395) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 8264961099116549947444) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 972888583004946506) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 1098986069003108388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 101167015591986) (lf 9597689991)) (node (lf 2617548809) (lf 8855247882485865283600) (lf 2617548809) (lf 2617548809)) (node (lf 7315628101) (lf 8855337980866691924032) (lf 7315628101) (lf 7315628101)) (node (lf 202318730371182) (lf 1098953083654209544) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 11745222795) (lf 89619862028304) (lf 7969903274725300846660) (lf 11745222795)) (node (lf 133602945163411) (lf 1008908577555300376) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 882810539452432392) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105529) (lf 120955675049996) (lf 2105529) (lf 2105529))) (node (node (lf 14429905047) (lf 963865988708352046) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 900805693018800156) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718556701) (lf 1099000915765919782) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 134150351650836) (lf 1958111) (lf 1958111))) (node (node (lf 516119) (lf 1080973874818842696) (lf 516119) (lf 516119)) (node (lf 614467) (lf 8855301945472603127860) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 990907379560972370) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 1062970465587003428) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4899151881) (lf 3539297) (lf 909828284765143096) (lf 4899151881)) (node (lf 12550758539) (lf 900799095949033488) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 8855419045659984740416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 8117513223126915891208) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 102265520603160) (lf 8707854102468317904964) (lf 10805715085)) (node (lf 64324987412517) (lf 1135017065582231576) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332377) (lf 860288693293219852) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250203) (lf 972858889278357524) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 1008905283517022260) (lf 1946378251) (lf 1946378251)) (node (lf 33539064422427) (lf 9298140883638609985564) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 122607895019576) (lf 1843423) (lf 1843423)) (node (lf 2105537) (lf 11140382756) (lf 2105537) (lf 2105537))) (node (node (lf 1564815) (lf 131952334995540) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768226848834) (lf 7084387493895012302902) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974501) (lf 6124985639985762959368) (lf 1974501) (lf 1974501)) (node (lf 3424565) (lf 8707664934791293583398) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 108862791794726) (lf 1597575)) (node (lf 1335331) (lf 819734300642705424) (lf 1335331) (lf 1335331)) (node (lf 1477229061188648968) (lf 8855401025763917086774) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 8389533805) (lf 6272640657369000624136) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3449251) (lf 129754720993336) (lf 13624270987)) (node (lf 16040452263) (lf 1080949679992307736) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1080977167783460942) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547829) (lf 7748380185467472363532) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 878301993364799516) (lf 134154915053656) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 6715398554930970476572) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 882810540257738772) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 7748461254658811691028) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 878307492936286266) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 9298059828740921819182) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 14966882372) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 111055640952868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 7453313361573549899818) (lf 4630683653)) (node (lf 56628540203047) (lf 702640712344371216) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 1008908577555513402) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 7231952413996934955016) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 734172510832263184) (lf 14093533244) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 1080962874132037656) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610133) (lf 9298239996915272777818) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023669) (lf 7969876222341210996748) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 1135014318951071772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 7600896313666168111132) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 122608700391460) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 8707745989688981749780) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 963877535526600768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 7379535397975390371892) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 14966997074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 990902974870536228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 990889780730888242) (lf 11208351879)) (node (lf 162731479318536) (lf 7084387473004291375120) (lf 162731479318536) (lf 162731479318536)) (node (lf 1495254456089526340) (lf 8265069192104676802624) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1974509) (lf 8117450172732132589576) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 1008913528579162128) (lf 115461874925636) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 927847081589604376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 9127583752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 9002956940865608237068) (lf 2056315) (lf 2056315))) (node (node (lf 48929945329673) (lf 1080959579020197934) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543157) (lf 8855337961075482624028) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766813) (lf 945860936517435434) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 8117540251321749930004) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 8855337974269622157364) (lf 1663171) (lf 1663171)) (node (lf 13208400242012120989734) (lf 1099000918718709842) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3260715) (lf 7231889380094826070054) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79174032212100) (lf 3342691) (lf 1098979471933276216) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 927820693713305616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 9298239982621621616704) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 9002983960264349253640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 113260637044760) (lf 129755660517446) (lf 3422724115)) (node (lf 64325524332597) (lf 1080977167783411736) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691792317210438565912) (lf 909832137485139980) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1135006073083625524) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 6862999539014284247086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 12348809272) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1098969576328445988) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 8855274924974350483510) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 7231790284410349322248) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 7969822193439333613606) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p33669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c44c43f18baa0fc2928c0670be21042927c22d0de21bac17140d781b6035c01543e787a60f9a926c5b1003e471280bc56f0ed2161a600cc01094a12fc25d8f389803300425984af1e7530067ac84c721d12b1e6008365158d3c06377855f0e4d300656e835d1801126e1f0849a9dfb3bf478084c7202d3bf625984af1df9492e1008395249305e40d35247896643aa3dec81d0f7948d61079234a48b05f4374847f0a29490e378838a8b1715bc2c543ef808e0fba31cc63b0c7216fa920c56f0406152c2c3523f8172071291ec04500fd3b46226845b1da148ee7a090f5094e43ba91ccf6721f212c4897449b8cfa126a91bc181016a06f2818c76d0c4a1c92783cf07206212c480e50c99e62432425890b48937046424d52358ade1da42c391a1078d48ce1ef86170b7d0e361dc838c8fc7203c3f15231821e1272917c017003e01fa916d223244d48ae02281392453006c03f522780b60942912c5790af6125a911c5ef0bd61d6a910c2710715487e1f0810f09354876378838c9ceb39d473b84a71cf539d625c84ad1ce90f3e3b883cea4370f8424d4ac7958e0d6456e5219808a021290bc3dd0846179420652158452179c126515f818a0ecc3198765235e195c3f2d15f0fc93b9e0628294871f0ee41c74ecf87721bc41c74ecd8306070a120c22300a20902761c6470c8616fa280c4c90a013b06112808f04dd16663bc85989d733ae47618ec1089a3b9a761ceb91d9a112c7614ecd88a23ae67678ecd08ae3ae2909c75f0e1d43de229844f21ed48461dc866f0ce60e2a907c225012209ba413c869104d1e86080803d061a12cc8bc87a102591e8e43487a2a41b198432e875aa41720a43d2c80f0f49482622b84591be51e262f88788a40f049c0d352058b9a179c8e442458e9e1d2c3a48245069e07c415242478e9e1d2c12382a488ef15dc06a8476a4070edc3bd821b079d48063bd8596a3ff18cc1da80c5052547f63af86e50c3e150438891fb8caa229c454888aa3f31d8c1e251f78ade1d942c4472d817202d4396805f005508ce2e28603044a023c119826d23eb1f6c3e442c38cd212fc07f812d058647ce3f8879ea3e347243b5875aa3d31dec8f451ef8d8e1b5c3ad51ed82be12fc09651eb812209b23f8c8a10fe147a62bb821b0b31479e06a80faa3cb479487285c7224947962e085c321cd478e2df86950c51478608c849e86630ecc198519b875e466a8efc3dd00c2037c208424f8452019c14f824ea3bb0cdc3c451db89d213c458451d9a1c2115c88d51d7a1c2116c76a51d58136110a8e9c1850302110a8e8c8b10fc9473e0f281f701f5473643687b591521ed28e5d15f1075472637686eb0b7d471e307864aa38b08a4127478984521e228d9d1c521ca46cc86951c5a38a113c2268ed8a38b441422d8ec8a387184c222844100461bcc2df51c184ae3f228dfce5b237b39c42268e66a3770edc1e751b983a603aa8dbc6ef0abe1ca28dac17b0a2d46ce22a844d1d7546c63198656a35f18cc11b8294a2cb15f406f9164a35b026c22351ab8abe1caa8d4ce5b1ce2116c6f751a7a34e439422c8ed8a34f115c22e8ebaa34b3b5c890845b21c5468e2b7820f233616248d0c81910e721d4439519f87660d648cd519d8eee1bac34a8724a337083c1e45199876608dc319829503aa0cca8cbc6e902fa0df28cac3b90df218e43ad51938af20ee437d875a838f19f408c82de838b07140ef81c6a3230be426380ff025d0ff62ee805507f91f2e05085b30b6216b413f818700551e2e3e588a30f15463e42788b10f4d46363bf881e8467088401c8232a31708848c4c3090465208e4118885913a22128c3c309230b1c1434847838f06225c34851838d7a055c1a55181844208ca8bfc0190022020a8bec1bb027145ee2598101025d45e62e4830d046545de35e815709c145d609787a18f9e221c3d043ed8d7e1b2c3ad414180960fb209dc42f010d02260a080130275021e044800f010d45ce2bb8598a2e31b1436a875aa2d70f7c8b5516f8bce0cf40318250a2db042c09b516b8c2e0294222516987b610a41f751678df20e2a085c10b021207e28b2c64908ed44f62be864908f50fae1ed83ea8e5b06bc0da80b503f2042489e472b8e561cfc396513d845202f401581af036a44f28b1c065005545161168317228945862be8476a2bf22c44444835914220d2415c3db07e11dfe3bf882a905b043409e4007800e0014179882ca2b30f6c8ac47db91421f6a8aec021027d21263c18848905b0dcc33482c48feb1e0c3fa47818f0220b28adc3db07dd45662eb83f0a2af043409f47d591421f523f9c7f30fbb22743ee5155841215bc038858922a703bc8a8c8710f3322443cc514f82a20554015514d82a6053c015514b8dde0614295478980ce09421e3c3af078d1e1e31987650ae20314106858910d621c43c4878710be1e64447851701d6115432a5149813a0a6413f51478626043416f5145821a19cc16f514383c207a40e1514183060b541c45097830206142235083a282425c22d9082a2831154227908ca27f078c0f581c29f0f3e1c89f91411f4e0ba48304f879f0e0bfc17382fb1f25450617683031f1144fe89f8f87a2820bcc1848f86a2833e741779058a27f3e5482a82f720fd44f603181f8a277012c1f85139809204fa89bc20f0789) (ReplayFast.packedGroup 6 0x1cc27d92e58b1649740b752e380960faa95ec76725794b863d58796a5bf074c96052ad8af64ab296ec7d310514b6e03984fb01de4b668a8858aa5af47443c952d58dd210d428b461984ea1862969d27302dd4b468a6834ca59f08042a89286a59b1bec29752cb816e02cc01552c9829a134a963c1790aa2080c43687b5015e06a2941c63125054b1606292c0a587012405e52c1878e4a2c07552bf8c664af694892bba4fe195295cc61f0ebe15640bd86e5086a1c4494b8516a56f1c4495ac7bd1159491692280eaa56705f428b52b18bce4abe02d91c4a44348842c451b9a37206a2956c6bd0eb54aae2f391c4a55317541f452a7828e05ba952c763078d4a8e0c2852ca54318c4234529f8be2103a94ec1eb01f54a6e0bd854525331b9428b5297901e22aa94ac1d502cd4a4e0c786fb0a59196609081a68ca719643998652a5230804947c767078d4a3638887370ca94a2e3cd8818a4eb158493a52898ed20f1a943c769078e4a168d08588a507031c234528190fe195a8e6c1a9239a162293fc81b112949f610c8596a4f71ed43d4527986ca0f0293bd26b0b1549d610a8596a4e71ebc40c5271a3d6020a937c17b0dca49b623f8514a4d721cc449526990761e4a92dc2ad010d49660769255a36a195a922c7990f7148ee3728514a45b113c7d652218e22481643e886ca40349948fcd15101d947b610a9172a3d7015c02c81f8a3c700343e15153a2a649928e1c0eb0caa46d63ce8894a34f171c92a51a587fe138a8d1c6e5111d467e06380eca32321fc32a518b823219f41705187801e006c09f472d80921cb28bcc5d323c51e1e29a8786a28308a492d42c3845248b2113c227058544de600923aa1ef00c48f64ee78b92461a459c3af234522c68d391a4915f0ee492c48a98ae24912453c45521ed228e1da8ee691430ef4910489f8aee480244ec2292409225e1d791f88f4308843d048918c0a47aa447c5712369221e01e9178910317248c548758ed2467a434c3df2385219601f9190857f089c15f43c9875e0f22149c3b5052509ae112826a84df0894137426d844a09b221ec3d7087916262b7858887ef0eec8a043d587aa0fda199c3b306650a561da829485230ed4148433587660cd2197c3b3065d0cb61d9832c84d3089413442c5844e0b12160c227058120761d79136878b0ebc1e243c3875e0f0a1e0c3af0781122e1ec848a87f30f541fc43fb87aa0fea243c3d9090d123e1ec848e89130f6424445178ae2145a234c57508d1144e2b885128f7f20743df481b903a206a3f7c81d0fdd1ec640e87b08f3b20743ce41dd90ea07723ddc8750f7520e643a8838908321d4420480f90ea21923cdc8750f351ebe43a87ae8fa7203c3e9400d90d2003242ec86910b9212e434884a81272244049487f9122223a41fc891107d20c644888308fd722443f547d991221f623fbc89f0fed214e44f8852905f227c417487d9152229a430c8a910c120de4548836900722a44014879916221e23c2c8b10f09217e458885e909f22c4427483b916220ea400c8b110011fe645887f890f7221c44b485b910e216a406c8871019202e44e880a8f2322743c84859914621623e3c8a10f8d1df6450877c908b2284422473d91661cf243cc8af0e79177e44085de8b4321ec2d047c790f216823e2c87f0b411f0e43e85a083bb1f140ee47c18f8607723dfc7c703b91e363e081dc8f0b1efc0ee40938f1a024a006c78500191df63be800ca31308842e09188a4cf0134415437d87620df21bfc3b106fd14562b88514899b15cc26644d18ae6134226ac57309a9133e2b984ce89a715cc26944678aea119a235c57508d512361ec848c8b0f15bc2c345838ade160a2c2c56f0b090fc61ed83f0a02f083c80b52438772490a1f7c3db07dd16662bb8598879f0edc1e752278452489a89dc3db227548ce1159232a43b0ee490e523187c248c28eec5f123b9499610691f6a3371da48cd520f8c0a483a123c0db048d474e1ef91d2a3ab0f7c8ea51e18cfa47828d6c3df2359465e1d8919687fb0f541fe414187b605028b4c5d122d1459e1dc9166a297157c8a542a5877a0a9223dc57d08f5498e1ef913a8a4f15e429343e987b60fa2224c3df0891110e1ef844288830f7c2205147845a451a23ac57d08e911ce2be847288f315f423c434987760d221a6c3bb06990d3e1dd834e892f0f8424b439187720e421c5c3b907150e261dc838884a308a4128424d84520932129c22904a54526115914885b708b416d42df845a0b7a24fc3e1093d12661f08498849708a4125440f87ba103a272c57b09c9138e2bd84e289c315ec270434787760d1a1a5c3bb06950b8e11682e285bb08b416e42e1845a0b8213fc22b04fd10461ee8410881b0f74206440987ba1022205c3dd081511161ef8444888f0f7c223449d87c2127226ec57b09b9137e2bd84de8b2b15dc2ca452f8af214ba295c5790a5514a62bc85288a5b15e4296509787be425a2c9c5770b2516462bb85908b2f15dc2cb525187ba4942912c3e1244945de2bd9176838f08b40e351838776460a8b7c22922dd49860269158a4bf05ac92ec86f0f57227c3d5525b8bce0942127c5f1049d482e90583e68faf227c3eb485590ea21523fdc89f0ff549661388388a4af060c0de52558d1e3c1e1f3882711313bf677e8f06a4a7)) (q (ReplayFast.packedGroup 6 0xeec6bc4cd79aa6095c6d1830d19ad368e07a8ce29af319cc18a82dc99c7334c3688ce899af354c12b8041283e460407a8da119c504a629582b51aa633ec68f8d790252095c66b4da18cce12cca014d8ba82236a418a944699af03d466b4d7985ca0c34a084129850e36946c5803d283e368415a83b9077646043e887cf0f4621ec8c294111b5219cc18a82e31af2004c010801b0252064c05e4d5b8502356a094c101025e04a4253815d1b46335c2178080a30b12cc33391848a57354c1dc83bb27020c4c295944784aa35e26f1c23f04ce1f1a44dc2b10bf914ae1dd83b927020b94020889b07760ee49c082e528a2198c8a2941f0a5651a26ebc3b9077a511a295d41f077645140868dd707724e0417294510b6a198c3a781ed0d1e45f42958de3235a112c6dc517d809245f26ebc04928d6012425784c122fa375aa35cddd095245f46f151c38c3e470aa34cd051a1e12bc3474dbb9b76199c3475467808603d4040460d87720ef43069446a8cb0ef41db82b2a8c7058409647f386e61fcaa30ccf3288a33faa2fc3bd28bb0edca2dd1cf05655166338921a9aa750dc6a954578b6a09faa2ac5ad0c51514e192831d28a30ee41dd944f821a0b8a3f2d3ef0fca228aa26c519092d512e007801b027951261dc83bb077a092c00d82e30b5e0932a08c3b9077636a4a088d6aa88f026413f544587720ef4a21c617014a09faa20c2e506dd50fe007882aa87b494c87b543b8ed214d445954398aea03340ee543787760ef490a5435810250ce00c80bca8631744933542f8a3246b2a16c05d081d50ae1ca83a3188550a628c8562a84f175c89d54258852508e2e883e8a84312cc347541f87720eeca0ec1190cfa0b8aa0dc60b0c5105062e88429028150662e8913aa2d301348b4468b8f9e21ec3455417910a18823f9c003000a09bc3f982c4a82b1fac3e05413825a494c34754118ce60b725e4c3951791503e3018ec08f231e443e6540d8ce21c843514b25964e2c941cb8b30a817175c1f754098bca103a245c66b020e122aa03c10f027950162eb842b07dd500e347940190f61f3a9ffc42d26b54ff6347889b91364fee3e99180a7f30d645e753f78ce248c29fac3bb076e0dba9f9c3bb077a4fc602d824aa7df18cc32a53ed87621b9c43c53eb8ff220429f4c7672583082c96053e78926139233bc67b0ced4f963738710a7c73c74850830d1f2d4f8605781ff03514c560669314a7bf074c28b516383f2044c8b153dd831e1bec29552058ec248129edc7750db94c8e10480732645033e06780d100554f663ba93cca7af4a2c1e453d582f24f4e373837c913f086c44f53d18ec214dc2c453cf8a6a10d488153cd842a16529e5c21922e54f261069340a78f08342c553c58d56053419953c38aa206a295bc559256d4f062e583e6a56f0e7495b53bfa29a00ac164834aa77b055c27252e584124b929ddc53715414ee6104816ea21b05fc0de50d99d72229c86c845b221d044e08b811303f13b8e8868ee3089e43ca9dbd25d02cd4ed62a6854f0a8e2dba9d9c20707421d8c1b083c4a7631d8c372854125e94ebe1dc818303f14eb60c1838ea75701cc99a53a98a9213dc91a53a78c92037c23c537b829a4dea9d2c15903f14e8e17293811f0d4e86026813ca73f200c4095289841e4a229cec6e925654e6e0c1921ca323156430f875f04064bfc8c89220a73307fc3af80af267d4e5e3af8549263946e60ff879b0f7646e29c9c0af03fe4e4a9cac7650a964c729c9d2ff27234544075533b83064cea9c7c271071d4cb699680ea82b708342b780ed0f261e643c2887102b6162a3c6c78d0f56059a9c6c07302dd4e2e08f81fd034d4e263728710a6eb4dd40d353878e921adc35e921f0a554e160228080907f20fc4385383856e465a9c0c10d05b54dfe0ab84e2a40b161c902870ea4431d84910452987c20f7c294537d830607029bdc6ab06614de63df8842a6ef0b841a55269a4d203b29bac7bb100d4ade0bc86e7256e06a29b9c7ab0f194646438873723214dc695a870e8f1f1e043c7536f801a1f8297dc21525f54db6022813ca6d70fcc23a536980960fc29b3c6f926cb09e41c75363808a47ac0155361a19a3cb426390b0a6bf01149aed1eb00fd4d6e02383eaa6b31eac40a83c8a6af100423a5355821604f29a9c1850aba070a9a8c58922a24c0a9a7c25b1f8d4d36430886ca69708149a4c07101d94d1e1e3934583524d0e3dd8818a683031c07552dda5ba0f9a99fc61f260949d63b79274a67b10cc8b2533b84e23b3a99cc633235e1f9432a533782fe06040155335828a05ba999c18503854cc603a8653236a03ba997c1f906820a92996c7990f814cae430883ca65301d492c5327a5c203b2992c1831d9d4c8e2c5925d02e11e1e0be86e90f0d4c863a087490e514c7e13f8288a63b4bf4932531b8ec60e5c96053198d6a1d6a98bc435262b18dc23446778cee1d6a989c63705254c4640c88730b154c3e02e8080a61b185413f530b8df20e3a984c6ef0ab61ca2983c7c923014c16062863323854a961d192a4a58f0e749635303818a03aa980c75105494bfe2a887610b114bf6438887f23614b3e1d192cea5f71de42cb52f987ca434a97bc76325eb0f1c979c71125e321f440952ef8236059a976c07301d94bae1079286a5d349dc32a52e7841a) (q (ReplayFast.packedGroup 6 0x1652a3fc0a30a3e111a391c7430e961c8aa3ec53524c951ee10991baa8f313a4454934d0b0951de10181a6a2f700f4186917aa8eb0c3417c8d3489171324245546f862a0b7a6b2cd6516d54fe6021946ea3eb4fe45da400180020f9a443c221110e47d44485473852e0e3a685c01b1a15500e2bd857d280551c62098084a8c704042539462a8df016ca28546d866e0b7c00d8b7ea8d7006c128412d807a04b2a34c31903760222666c57b0afa336c9288ccc905b0c4c416546186260434024813ca8a303d403f5447a88e0ba417d8d68a88f35dc1778d66a86b15e42be91d4a2a708348a9541f85ca04f2a08c045245204f2a06c34d05bd500e69992511a81405e10787690792468480b44858efa12143e353bd841a48829ddc5770af6142a9bcd37908d14dce9b98168a5b3031c10692d901d94d1e022931b80b60212989c10d05c136e69358654993719cc086831705c11776a13857703ce07bc2bc92611b710fee27b8c9a80ab01542ee83faa2f7199c589917aa5eb064c04452f1828e0824278876124be161a3c1c78310494b7e2ea9266a53f16d424f529d8ce60b82940c5790afa110c22080110b4a20aa929c57b0af2369258ac69d0e4d2c4e929869095372a6c9408b130aa22c52940c5390a8a2c628f9c0cd2625478610188599bca1622410c4fd10b220828bac7670c62082c6f0cde1079137e63b292651bcb49ac32b4de38ece0f0a6f0d281102d375e978870e9bab15ec2bc8db69b7719c49124db9837a15926dbc10f093136961f091e09b2f15e42be8d8f8c1611026bcc05d08151c4e3b087129adb1dbc2b093cc9ad7156405781ff0ebe0e8c96f93469acb2dbc29b8b689ac71bec0c7838e9ac30e8c1ce8ad09abf1d8c37292f49ab7019c94f4a9b95364eec54e4d59a3e60b12697c1df2539348e2fe863d23dd347e2f38b7e9a2f345c17b82f91be9345e6fc830d1c1d1e7e2f2840c891b04bc24688450f3d345628485989a1f1bbc2934d0b8b5e0942684c307033645d48c04d078c161112682c221110d33fe30b844699f30a5c8e2408d87b20414046877c99db33b43b9875a99eb158c0c2856c99e706142974ced8d62142a661c2f71e212ebe1859185033622643d1917a96ff0cdc128480b8de21c923d0c15f0f411a863a487410d421c923e0c0a3014a0e3a306c6bd277914ae8c083ab10161f321e9c039006637aa195c27703160e2215fc10705de0b141959180847b00f41b980ff04de1f7c3ed87f50f920b142ce9180832b33d40ca82e505d24fd467b419599f2172c02091810f921f6c3f88195057e51841e983190da6341c25a84a31a123414338822304790f4e2958d52857f354c1b9920f19fe0afc1948cf70da6341c25a84a31a12341433882c18a3248c215fc2c1057e167c005826e832b01042e591810f920f4c6a983b9077618341b9819517f60c641948cf68c1b33cca30844d0506342a1d6c5cb00824602195c7f10f9109a610093468127024c6c742238e42174c35141959aa6088c1dc83bb077a2ed45e08b85057a378a049cd43025207940f6809319f633d467681bd0082172c17791810f921f443e987a3032a0c6c11fc6d1064508f62268d0a832b03fc1e98d531af20ca467b8195047e0dcc11e8cf2847f354c1dc8d96847b354c11183b9077a0edc15e8395170208fc11e87c50efa17fc045827e832b2cac43284bd1a1e1b4c68340939a8604a40498d1f007a35ac17782871b4a17148c087c90fb61fc46ad80ff1aa60dcc301832b057d024e306831b064635b402085cb05ca46043e487f10fb6024c0ca826905023452134c373075a09ac134859f0877002c16243ad86e60a1c6978603075a09bc00582be875b08dc6a941958082172c17291810f921fc43ed8d5301fe06541b982bf058a167c195c23704d5065614084bd1ac1024e17285cb00822ebc68b918101fe0b941e98d5304460eb41dd83bd076e1f243e887a3025e06640ca8b7f072a300c5c9832b057a08fc11e87c70efa17fc21d80c91bae024c66187c096ff354c1dc83bb077a2dfa68bcd5307720eec1de8d16975f354c1dc83bb077a2ebc68a8d1786e62dfe5fd8237171d18361dc860d16fe345c1778bc106e6348a5bfc5cb00820ee40f281ed076e0c1c5e08bcf072a0e5c8c08b2b17d61f440e080b90ac21e8c4138a5117ce04c41f3820b0ed24b6a306cd6d1aa62dfc69184b1098e130c25e82550c1a35642268db68c1b18346b28d5f1ac6174ca064db79bca36143698de09ab33564a228db91b6e1b4c6bd4d599aca35646b0c6d31ac1348e68a8bafa88a1834691844d1a5d2dfe1778d5307720eec1de837316fe08dc5d74da9850e1ca26cbc3bd046e2dfa6c5c2c50fe220226c3c5191b4212726bcc3b907760edc5d78bb1072a2c8a692c0c519c7082c98d4cd7873a30aa094c1291a853316143872482530ad46a981290b9617246c5452b84aa33da094c1290a5633146928041283e354c6dd8da91af2095412b8ce319ae46026bcc3071b0e35e46cb4dbba83e0c342638d530446221c3e7887b1b7536a625e84b11baa1b3c6ee4da3808650d26d0c013004202f26c3c3b907760b9418082dd0ce6361a66bc7d1104e0f9c2098086998b354c12a81290a56354c12b8cd719da03d46624cd79aa6507c1118cd71a0a33dc6bc8d0f061a36844434d798772) (ReplayFast.packedGroup 6 0x2f251cc397074628e2acbc3071ead565610381fd1475564e3038628969f14dc5a750559e32415417a8f94ab23083c2c5558f8c0e563631385beab1721f43855589a9a600aaa72c76929c9561e08c849caa770b1ca9d838ca98f531c8b9558580860202ac1c1df0b2d56062038068aaff1d2c3a18724aa5f005401180bca867003ca194b23aa5e2c8aaaace6d2aaa426aabec133037955ee1cc8c26aaf30b1c19555778d320b2c18e54d38eb21d5c08894d2aaeb09dc053557381425562ab8c5b30b72192aaaec3dd2ab955be5a88c2f073a31f261cc395187155b683582ef1f9555ae7d0905b05ee431aab4c10f0271559e0a2832caacb0e5c59e55638bd21042ab0cbd1177a2f4c4548bceaabf19cc16f555d87be547c618c0d508e92f1e5e38bd718620e645a9555b841e080c1048a90aab3184413f55579cda438420b90fcaaab05747a855498b46552282cc2f120b1554e63f8b53073a30c2aa8d07f1e320be482a4f459e8a3d542268f36aa9f4474880844d21c15416a859504968f0e4c1cf83a1168d553657381fd16a1552e88090e10896446aaa4c5a50c95551e63793c518092f1eaa38b2f072a2f1aaa3c39f07262d12a8fc5b12a3d55163078444812f025c04a81f8aa870adc9bd5541a4d6537aa9fca9d024e2af2a9ec2c7243a54ee0f4834aaa73055ca84834eaa6f008409c5535aa120c8aa99c435220954c602c8158aa5f047c0918b32aa5b08dc9e2552b8bc217f2a94cd630ac9549e2d785b50c9554960f084e0aa470d2c1a48153238954663a5875105aa54641a7552182420f9479b551f8b6e192aa8ec61f0e15481e0bc8399240d546e28493caaa3307a41c85517858e0e32a8ac229045a0d22a89c7590eae06c409a80cf03f14dd69ea839d02f24dd2a43c645290d5446167838ca4bb152c090858524ba05a27a1cf3b1e86105c703550f8eb21d5c0858138aa1b012409c550b87c20f7426e5509845a0f8433e85bea4bf0c2c7ea524189ee0824090925f2481541e032834eaa0b453c27155038ec2540a070c0e103f15396107839f29c9540e2a68582a9d3138ca7484dcaa03486c29754ffa5aa4cae9959316a56b4ad40d352858ed2081c2a69285276553f609081aaa9f7157c951527ba4f6059aa7cc02100360382a7bd25f0b0953d60ab834ea9e7053426854f1a9e653c459754f3823e04845f454f182462db2591cb2302422ed2a5dccc31f963bcc17c8f8c9a2f345ca5d54ef8ec215242c354ed88fe1342a47c211291d53ae8c7816e883f0f9420f54e982a21272a73c1e9069d53962a792851039538e9398906a9c31d942c554df8eca160aa6ec55b0a59536e2788ca8a993532473854d982160562a6bc7590eae1d441a7838103f153561ff864a9f531da47d454d3822a07e2841c0d5012e026ca4794b908e93ab68418eb31d56113475654d1831e061c24e54cf82ae0d32a66c01b0101532e27d93c6a82f505c3e654c9a1ca105c87f5151a2a2039aa63c1e109c542468428e43082e4242a62c20129870e8c44b54c190c2204aa5fc11f02cd345e68b8e0b05ea38ea0d6c42f010906ae0d581c9035905c615a937a82db05c40e5816c9faf018c1284fc1a3160d3a7dacfc51f5a106c70b4fab9f563f047da844b1fad52f603391c4a977345c70e4fb99c2e3ee47d64c1f828e051460f54b980ca136420754b7802200640424fbb80b601641a74fa989f64b9270acfbb1f52384c20a8e149f53106420d8fa89f7738647d884171f753ee620b8fb89f7f00c470944d38d560fd42694fb3821a0b7a7d5cfbf1f6611447d54fbf889a115c7df5111884e01743cf4ee9a1f644442278ee8a96b08440de54b3807e131c33491a6858b19a407f82c4a94f169c2d1833716fe006c171472d84521cb215fc66b057d08f6178823ca5b7081496d54798d6a529a0cac12903294fce2999478a30b0c2c8c24d09807234225d7c5c1175d4c8e27d93228fcb18cc3f253c384064f0a9d5c20527554afe3b392bea58b082c96242c3a7e60b0a113c2f9044d52ae25d94aaa93f1784a4f5485841a5212a1cc3b528714c5e0669316a5ab05f496a530384164c0a943c20d250d49be29f926ea963081493c51af876a46ba1e9c04107a54f9e35a93e6a7ab0e749ea52a584024a929a9c21526a54bfe10192fe91230894448481d8ed220728a5c579229552bea5794b1135a0e5449e54b1872e0e8c49054af933a273c1ce8922a2f712cc8bd54ad883612f41f354ab8b8e106c1f354a98a32111aa53c5bd0b76453c015840509c5486602e842524314dfe35e937ea94b17842f1875a99f3179c67c54a384e2358a41fc55d25f511ae2c4883f08d552863078448a93f181c2e685bea93b01840fc549ba932325c65984f916315266a4c8c8b09ee2bdaa4cc4f509f62c2278ad4991e2a0bbc77b5499860e0bc47c75497842203440fc549586d20932a49ce311bde39c41198e169987330c17a830d20d5330e6618f5699f70c4c0e04195832a33eaa48c67705c1523e2be80d503f1241e103816a920b241448385bea91b08041058207143142b68568457089a42ea856d0b308a242b2a45d48b291a2f3c08f8ae0a91b049c0908ab4a9172a445938123169552261c9839516590c3e15b830ea90f19042df5485818a4e4493248b38ed222caa41c0c70c6211aaa40c21b0ef6)))) (q (q (ReplayFast.packedGroup 6 0xf748e055a786ca0d645654b7d872e2df2ab7d5a72add574e3b2876118fd570626392dca95b00c4a56517b8b9245ea8c2c5c123092ebe01b8baeaa1f09dca87559583765772a8dc2052b29537637794dca95700d4a5554fb8eea546aa67c6ef29f552f635e94cea7cf17c4a5e537982a24f9a242c3d90909458e1ee9162a67315d49bc4d238afa348a997c3b52671400e1de932e80ab01543a587432a72400aaaed5c129c154e632d95d6a38317a42df40d3a13e3abc22d908480ab034c02a91c0a74b43c4770844f2215470621791c6a1fb12ec96e502988b23aba02ac2b100a93126009801b010901563a5874300aa400a5d6d55905112c562f085d10bf92a9e12f87d710291e3e30784408eaf54e48bb405580aa575a232d0e108b23b5221fc015003a021202ac2ad00a90b4676a9101089e4382161c5e10c95015602a874b01a61d0c3ab8369058610b421385e1162a1c8429893a52796181c30d835100d61d6431584650c920354618955d05a2084405c909703f252d40a1811b087e2a9c459878e954f2eb46108cb1046e40bc25d9014887f194c44688890f561f5c8e8825f087e2a9c8e08167172e30140e691ae954f2b1411b8aa6887f22cc21f478f98d213dc57444658c0e312202ac74b01a61d0c3ab83690586109c2f08b15274a4f2c209860701c60aa4aae864b08ca30c416881930172157c223808b21fa3b547e2902900aa00e43c780b0887f544c32881cd040e22245578acb23a246ba168c72101a601f4ae980d300fa01ec21f82d0abff0ffc9bf4b158e861d2c58a55fda26e300425e84a31eb9536ea6d8cb0a74b4e94aeb55fb808e0fc2afcc5d507dd57de93983c0abeb016caf155f188963b22ac4c5430a9e32b29d2c509274955265c78b93072a2c829d2c69d01a603e4079842500fa01ec3a5874305521c9caae93a50626562491b95492bbf11d421fc43f0ac955263a5828301a60aa4aae807d01f201ec07987430e4e4e94ac4950f29a6549c1b482e2aa1f062c1c74ef59dea577c77c4ef5895e131c77a53a58eb21d5c191810b2a1e141c1b481b12749551e01f80411de5034e15880d2998b0804a8940d381a633143a193ca998b331406982a92aee5524aa3952aaaef08648f355478a12034a7a3c121086a11fc7a340d38e961d0c0699002a38308246dc40d3abae034c8e053eb819a46ba2f5c5eb04992de61ca8ad881a71d2c3a1869d0e4e14c4303861b055a3314abb84e7238e0d441b485e116f2139c31587512b5a0aa4069864b2a9a46949f58c7b180a2e5c3298237111a1fecaa353eb9b7257c2624c2a90c952de63a587430d3a1c9c298957709ce471c1a888b30ea217841b486070c360ab4662862b2b5a34bc15480d305060e3c325954d234a544c6108bad189232e45bc8237072a4f149f583c0abe32ba42788c70a9b7536c5838b0f89d22c3aa6dc4f729b5563e602835d15cd55de1549577238e0da490a95cca01b403472982571f4555de154955d0d3a1b6c18e85e1045a563cabb9571a42a572aa8fc2571f29544eaf895b4a3831d0c3a59002a07f0b1c9214db98eca36e42c450038d3a1c927cdc6010c0640fa724c07715d138a67148f9b2382386a714ce49238209547144e499c92095c80151c184b609647be5035a05a47047384fd39cfa40d412b8fd281a70844ad68d2f01f6479ca5a81c301a6547cab89512abe701dc0b755f1a4fe1942af7c4a7097244baaf6c4bf096e12947ad55eb842e0f3a802c25b04ae4012af4c2591efd4b761d685cb00824b727e7c4a31f9d579e78d8f23095e3c7a662c69d0e961d0c66255e5864a56cc18e478b864a0cdc1914079806601e43c59180abc717ac8e255e19f9211347de50a58cce469a73cce79098e12c48524e79a11e12cc8434e0b9cf237fc70284af1c1539e6af084c7096239e2af0ce6309663972aefc4b11f9d57760249568abb7199c34855d99f5e3bc42598fb6abaf1784aeac5cd0bf9574e013822d02720c8a7ffce471f32095c7ff55d1991a13b4579555b872a556a42cc76510b1573e4598c94ab9b39b47e282572051572eae595c79eee571c70b4f7784b2096c7bb55cb9ffa3e5c12b8e42ab9319048d68c30ab8f095471251c78e861d44ad7513188da471a876d12921e643ec25290eca25344a425184bb226144a689a84af225156261169588ab8b00fc26391a6ab0f19f4ac355a9807a37fa028c05300a2407aaa6d5a92a99570e3a587430e5157063b28de4aab705e413455138266544aaa6d55b2a9956fe0898498ab7b083c1038af2ab77083cadcc207121556de7ad84af1e7956d63b383c8a9bf537c935d26b0ca54c46988919aab67043409c52e98eca4ba2328c7670ca156c60af8f18ab5f1a7436e528f8ece194493f928eab5b07840f880faab570f741ed8430ab53556c10382011539569ead3839707462d0aad3cc4b072a2deaad2c27127594ad63738179256a1c4234cc2e306450b463a587510056563c34c82d10646043c33f55a3906e21b2ad0c44f212953562f494d4aae71fdc18751cd8a9a162286dd59d14e943663ac87570c2209fcab9809d03f13ae610691cc914f3ae486c88a708ba116486d51cd815e153c8e6559f886a3b2232cc5570cb1567651c8a3b073a297aacdc61f27c94a8e1cc839b16a91ff62ae92a28fd71fac3fe55998086) (ReplayFast.packedGroup 6 0xdcc21d826eae3f1c84b5a571da316460ab8dd4fb00fd5c6613882a4ae2f080c29c8588ae2b3e8412d8e50ae27153c6dc556190be558293bc7750a0a4f2a905c76509f649da095d20b025553d635e94f4ae231464ac356d3ada64942b7bc05f2ded5c3e1e582b2ae1b184c28e8446ae1719bc24e560d8a3a583203cc0790fa202bc3d1812aae1319c4b83c51909395c1617b8309061a3c3278bcf1705ea0c1c8304f179e620bbc78b528ba51603a2948c39525215c0e0bc839d03515c062d285b50d454cd61ad93349677104c1f44b25964a2d1c9518b3aadff038c15953198af64c62b7ec67705c5470e3af91c2adf7155490356f98b4e18a2a09c6670202504ab7bc5e721070a748e24d098432026c23b87430eb2191484193ca891b040468483070b3a1232b2fc0452cbd03a607481cd01dd1efe1d981450f7d5bd60f4838caddf1d8c0bd854504d1520e29a84352ddd49a6063926929055bbe2c4934d0a2d2c0e58196eeade714248f456f18e6a0df2581d6f3160a086c3bb8b03152e0ab451481ff054e2aac901836b15924b5c03a96f0ade70ab45148b03152e07fcb7991f70eca0a9c97e8aaaade72c0c2a78a96ade32bb42849172aa231bd4a88559b8ebe566ab77c2af160d5bb62d185af0d452c0e1538b02adcf1ddca3d526ba4d64992581caab16062c2415682af14522c1c062875f0c3e4cbc56496b38eee5aca581cb03055a28a2581c2af04260f3c1538b0306d62b228e5d1cb262d2c0e1098b070ee22aac11b80c50c660a543f688732dce2c0cb75c1850abe46dcb74c28703855b9e583947d24ea2c1296bc237018a18cc45192d701d9579e31987651bca4f1a73cce792bcd50b6322942cadcb16b42da82e12a455b76b6e8edaadc7561c30656e182da4d661039358adbf42b4862522da45a3ef2b6ed0e708b6449274fce9f095e3a82677c60b088d06560ca8ceea9b353640fc4db1889e36c2ad0ceaf2b424212b6dc22b05113b7e22d8fc88f23128c25d8ede816300e48c0879101615b662dc85ab0c515b5e2db85a90c515b5667f91b2ac4308acb1056d3a2ee1e22b68d37f27ce52f2b67c6b306955b361648346ad974cdc0de56c987720eec18982daad8f0f8c45856c5840e082c5175673ab1a1c92836c0192ce53c4e8368f17095e3c4a836c4c7096241b2b61c5d5283555ce10981c0900b0adc9ea81272ae62012902c551040648128d0d3c7234256d2454c185042a15740e048518a7a22a2398c7310e5e11fc268851510c22142b60c36d23755afe1de86470eb55af610880b9038510262f28408ad7715749ec56a38ede156c2c8418d831a5a8ab32c0432cc95ae6b56870cad6f047c5f356b58ba618a2b59c36b28f55ac641591b2ad5f063c37d838cad5b22b440d83c6ad571794a1656a98d62141c8d2537183c206f232cc55726e21962b53c5d707d15a9621083e8ac731d0c3a09638ad47062401556a18d621372b4fc4df09ba07c43a88478ad3b08448f35525a5761ac4a9252f3a5e60f12b4dd343078958aeb1585bead331ac427056978eea4f2ab4ac1e325755a4e23984750ea207c427255838dde14ba966c18f259953763b7855b2b065372b48c6f30dee16fab47c6ef0e4d5a3606a8478ad1700540138138aa6f0044a9b56898bc61ad42df56878eda1c92b42c4d70a3252a42da8496ad070aa49f356818eea1642b3fc6090c16149ab3ec039110159ee2ba85710122181421e56798ede4f2ab3bc01b027159d61898088ace7004403f56718092368409c566f8c0609aab36c4c7061a04aab35c5710ae6199c243566981ea368ab33cc490271599604d802aacc315cc2b7815f094e13f4b30884510ad598e07a80bcacc315c42b981010911597e087802aacbb18c42a591e0acb71c142e08620acb31a5434d9486acaf0eec359875aacab1d9cb114cff814a33fa2f8c0670be1594e2fb85f30b7d039e0ea80e6aca32adc0388a4e8be317c4206564f80ee01d450e564d8d72138a9fec67705b93d962e493fc9e9b01c454946759eca3cfc2258f4c8cdf19e433a875a8cdb19bc336875aac971bc41c85649a35a185e37c8617071d591e099813501ad463e11b88a282d70484276816b231e1342b22c1a70f6a204c1e05311841e4c42b21c6af0d5a16fab20c20b06b64d649d5527386ca49caac6c6232b1958fe1f993a6ac7b1ddc1b6947aac7718c432a5635841658d2b1cc3ff234a07c423c5637841601c4b1ad3d701d949ce03893b924e6466a93bd27723614e36102938cac6749ccada56318bea58c29e3c765278d58c62fc91c8ac5f0ffc9d3562d86a2480ab15c023088d58a611b8332ac4f136c032840e96271ac42714495892a14ba432c5c710ca19a458956258eea14242c856238c66031499445ed8bda1d6ab10c2290549587e105928eac3b130c7b1561b87360e84615561984160f1ab0bc6310261585603a8a58ac27103c0309160ac23078c0f580b9296a55f409a80ceac1f01341f5560d8c2611027e0c15726fe45dc9f38fc0ac171a7439556098bee17cc8e45607a3e64c5442087eca5771dd48b941318ece4aec1e1412b82620014095560597d22f3c528917517c5580e2f284270bf9580630491eea3c31d948f0464f886a18c43af861f0a821b943278893101e210428b81d308d1577667a94b50ad9575e2ea8628a383)) (q (ReplayFast.packedGroup 6 0x49168d18925137644b44e186ff07ba0f7c1f089cd2dae187ca9989b52d2626fc23f911693130f741f0860d1312051447d4eb787be0f843738eb6a3f71544101876109d249bc9a68586a3474c548d188d11376064c01483db002e53ec4d788fb027254828d1c3e107be1bfc8fd96d7257226d48d192cd133e3c9c4a780cd0ab207fc0579244a62b1bfc8fd96d707ba0f7c28889c704061d842ac8f27129e0f7c1f089b50b1221ac436883b0f6a21f498b931513864b344cf970308aa443a8fdcf27129e0f741ef83e123f60e744cf92cd234626d495c89cd273230c446851a393861564793894f086a4cac8d151fb832600941ed801707be47ec4e691b3056202f295cc3dd07be14428fdcf27129e0f741ef939911a247ec61889b4a3f73c9c4a7861f0c661d7c2ac83df07c24ae44e192cd133e47ecacd4f2785523c9a97cc3db07be4be44d757418ab6343ab9fc79910e21622b9ec33f04a15cee0a3973989e24b924c9c3dd07c205140a389930c1a27fab9ac1df2375567e10983ceaae7448487194dd889a440a793c2a71e4d4b1e1b692029a1f0f7c1f08d0e934b4b1c97f492d925a155c2a889f4925b24b42a48936924f24b44d28926a48b49149f2c0af2e054cb628393058d62542a959c95513853c9e1558f26a543137c4df525991a2009400b83df24ea537449280bd138602bcacf512d8aba2552795c6b10a0a542a793ce77136a273431888d1018e3c9c4e8875f1cba3cac92c510f873a4f92793c9cd11a2443c4e18e5d1e4d443e4688e5d139a39dc4da80c7086a4a84421879d01da3cae10288fa9e4f0f7c1f094cf0dde249429385310ab6271c05791529cef192473b4eb7933e1b9496689c29cef0f741ef80df08f53976468807111f538160f182a49b5301c44634cfba24e43c4257913293b70f6c1f0912721e212c47af49a591d2104c00f83db002e23040408073134a276c72f84b11c11276e25684a91bfd26961ed83e11c0a39dc2618e5c92ab061429445118c7a11ca142c28503d614444fa818513da0f741ef8475279e276a288c0b9050a02a40c189a503d6236444f89bb0a2249d497d89fd13f20e5c9f4451187ba0f7c06280c71e550a1614289f50a22227c4dd45118a5227b475b828513ea33ec6d489fd0ec6240c10383af290602a42b883df07c21504b5e88d925f627e430f9305225a443c4aa8511086a4cb44ed86492ae536a697d96d699f70a1493a89f4850b3c9c4b88eb719f636a44d2869d264a0a143954da99e4e25c46d4963d137536a629489ed0a6a1da429489ed0dd205f41d88903232e33ec10494831d6e15c4b9a858710d6217c3c292b32ae61d0c6d4519789e2465c35889e8a9070f741f08145028e520ab9ac6e902fa0ec4104857107ba0f843a4874b232e161c435885f256655cc3c28143028e13944f4557387ba0f7c05f847b086a276a8cbc4e709e2542c4f44cfb9e4e25c4481852913da16ec1ee89fd0a6e33ec4d2963d13760e5c91a84e709e227a435894e8a27b037c89e4cfb93fa3c9c4b88eb72ae606d48cb89bb05020e3c1c4873f19f651ea8cbc9fd232e240aab9c9032ae626ec8cbc52913da14dc1b288b29d6f3c9c4b8852913da450c0e281c30236084c10a8903137627d475b89a5232e27f429b973506a20d6c4c59737858e5b3ab9ac3dd07c24bc44f484df09ce405a8cbd21d0de20c5c85dc76b0e4d3ade0e1821513ea14a44f683db07be5cd48cb89fd0a6e3adc859844f2175465e0e1821513ea084c4dd876904222364793897103f644fc294919713d95cd60e1821513ea084c4dd876904222364793897103f644fc29489ed072e27f48cbc69d232d520e4c5860d13d1465e374817d07ba0f7c395862513f2520c3c38f2b93b644f44aa4f2785ca3cac4fe8029002e3c9c1d089bb0426465a793c2e50052005c79389f5042a465e09e81c09e4f16ec17285a91e561a8c4fe852913da14dc867853705ca00a400b83df07c23e94186813d1e4d3e3e1848f8e9e570b9429489ed0b7600a400b8f2b13160b7c9cd89a5056e240c09e83570382084c10a89bb13ea0e4c40e939f232d3cae17296b313760f741f0860d13d200a400b8903027a07040a38211042a23644fa84f124e53c9e7938f2f0a1e3caab99c6b30692179ca91573182fe04cc0e04f938cf2125a0dfd2e32c1e06fa77cc61f1b712f261d18b24968f2c945a38bc89ddb42847e582fb218d0bc617883091e2d0bc61788ef905e63bb2178c2f106163e4aabac71f0e321d6a0c5c18b2ae95cbe870911f098e3d42aa9c39727c92da629a854f0a8e2da23abc6070c121d6a235c0cd0c6e11aa070c09701c1100e20186bd0ead440618182fb21994136a788a9f024e2afa626d11f1ea244047e2888720992df686190af08b23ad25a2d55316fa2d141d18c4c96fb0e545be54eb83764f62964c6ab028e53ac9645095889a4252b96c77523d932e627b8cb8ae570544b4c57298ce21272b93c6950d3616fa9b0c52f09365b3a89acaeb07362b42792d361226a3c9425d8f30a26b12f425f90b498670e946194f6982a21382405c77110153c1e7a084b71e793b967728f6109763da2772c4bd098e44d276ec7911dba12bc77246919e0e1a42249c3dd0806054427084930b7d5c96226911cae435c848805723816a54dab90c44f1da92b865818ae08877) (q (ReplayFast.packedGroup 6 0x88e1a886c101c20f841ef92cd120600a41ed80170272094c9018a070ace088c19481211eb63cf425786cf24710ca64818029002e04e436083e107be4b3407092030ace088c3bb91bb042e07ec793893f122e24cc49b8927118253bc283886f10d624bc42991d108fe051c26887390d56228c48f8235116d094e1a886c101c20f841ef92cd07ba094c30683631302246c4ba897323f6480c4bc42538b760d4436085a90d4600a400b81391e4e007c1ed85b107c20b7c1298efd12ce0d5c194891b1e26048478749678b7600a41a886c10b521a8c00b813907b60f844cd891f12ce1a241d290c88d8303843bb8f27120616ec01486f12376077c0f0838f071a0a0c012924d0e4a1b0434e940c940f281c299854b1265281e49b853f140d249e01480170272249a4ffc6f1206127f67748ed121ba115476249ed840e56d24a5cebb12963b4a4f4c47f29e5252e2578eda87630ec41da894a93b7450c1a749d583fa081446049d3828e241a4e8c20d23f127366eb92a4925b031c062892c938f0e7492449c3855a03824dfc903004926eeac5886c933f0e8cb77496f8ec658d2496c9e11cee2572481c96f133e25bc49689bb11fa13ac48149bb89da13cc4e9492d89ce24b24b7c96f09ce4c124b7c96f13fe27a427385bb0b5216dc2d8890509f22754496d4fb125925be4f485bb0b5216dc2d8896e936b0e8c9c59343276526be102807125ad267e4cf89f5232e240a4cfc4e909da24324b7c4f71209250e0579484925b0f6c1ee922f0861231e35986dc834f08040bd81a6907b1b943b1870e8bb74e7c9ea452983de1d6a111c3db07c2088c4ed84ad098643a2287cedd1d7d088e1ed83df07c23cec7a48f591ebe143c25482228a4f0d44258c6b30691123e0c18388850b15cc2b8848e804b0094209888f003e005c042422387be0f844f68d0f0a52255429389fd03be1cfc2ca892c804b00944cf82232236255414285350a8e27b2142c955050a4f6450a8541140d0a164aa8d6d140e14ec1424223933e02a401284b1111e01ac29881bb044602e4463883d128625e46b685db12e1250e10691510b0920f6063883d12de39dc4a14223933e00940dd8fc5096216ec1ed83df21820c1c4c48f3b1e9211341118f608bb716ec2d486a30bb5267e1ed83df05a100960128fc5096200a400b813f0bb625c4860898986120c1c7b14025896216ec1ed83df004a23ec11188d0804b223c01280172cc525b615780e0929f2f245a348d19dc623444a790d691f74e9447d90d708a63afa492d1e90acd20f606280cd118e10dc4b744b1924a0b941ef8fc525ba20f4b9084b112da06ec88d496d8052005c09c44b187c2444c2588f5091a31134468494f88aa3afa492c3db21c123ee22584591d95234622d8eca911f0f6c1ee9557111d22de1638349068e1d24b7a488f8b5256ac2d88e6d1136234c03888fc90c314dc978484b85ee469a41ec3df07c2112c25491088f8746341f3472f8e921cfc36e46858ed656ba332c20706ca56d22edc3db07c2300487a84cb9ec612c4895446b8e921c92234c1e9027a52d21e8c53529fd03861e880e1086f0f741ef8c3081c311a44e3856f01c22744793894f076a0f844da80cd08d6270c8a58d0f086e249429881730406132c2c2886b0f0a26244df814711f5132e07089d1086e07a44dd8469138e0f741f084e709d24a82235c469136a271c07089d11e4e253c29a8435262e53fc41e883b133e2184435846b124a4c94131960688d7223c397971688d30f4407089d10052005c1ee83df07c21dbcba089c308d226bc9e58503137630c493a88fb027226fc4da8f47124911a607089d12e82270c1e883dd07be104c61889b5137610d497c43d19e4e0acc1e88468886f0f7c1f0958287a3234423589c7041a0f4429880e113a21db4793894f0b7600a431284cb13864c5c21a94ff107a20ec4cf886110d61bc42c485850e4a1cbc44789250d3a4e6c4dd82df0d6610da265c0e113a2083429883df07c24b348a586ef124a26ec05784cb2791143627395fc8997267c07089d10f2a1ed4903896d0d3a40c2235c0e113a24ae492c89b487a303844e88d0f13864ae41e889b524b2271a070c0e1225a271c8d189250a6214dc9594469a57226d2070d12d138e1d8407088d1041a162443887991e4e253c0628e5d01d9038607082b10c3e273221bc4e709d2542c4df40e1a25a271c92289cd23462494070895513860f461ef92b9279e26d2070d12d0dfe03842868562820b0834081d3910b1103868d18925138626ec1ef83e119e61d2c89689c7248a273475b8f27129e22dc1ee8473136a0384081820d05622342081c0cd0c6e15343b0856f076a0f441ed83e10b1211ac435886d107621e443e84690bb61c2c21b86650d0a1f0c425810321be113c76941038996123c08181050f090386793894f234624941ef83e119e61d2c1ee8473136a03344dd874f259a267c01285b704fe06142bc912d138e15343b0856f1d6e0ed400f80a9037206ec05c88d101c208340a18589244221ac4368785106e0ddc231904b09623c22922d12d138e468c49286ff07b60f7c326926f0a624914b6b80b9236549be326912d138e468c49286ff12aa270c29b96d722414916793894f0c6623441068db8a25b468c492912d138608544dd9245257226d421a8d1525f1) (ReplayFast.packedGroup 6 0x1fc0388e3c92db0dac116822906920d1c3a083b092c323ac4b0896d06d625124b6c927129225b44a0801d002a0ab403f88c300e22584198822d056e1b4471d49718242254a4b6c36d12c3249c4a4822d12c2250418d896712c60e7449f4967ab3e5a2a4b0c92712920e641cd89152b3e258a198c22d0d020cc47c3895d863a2502198c33112ab0db44a04947840a01c40b3433186620c2417982ad118608b400e801511d601fc0388e0e86630ab41988941045a00741148015128e0bdc7f6825700fe38ca4a3c8c3003a0054475807f00e23842198c331127f58f448a4937823e23aa198c9530d0224ec4a08927129223ac19881fd2df50cc63d988010f6e1fec4a08927129205e40c98027002a23ac09b893706a20dac4a28145056e5bc4198493b845a0db418e4937845a08a42588321128a25041ab82b7023e3c2a497c1fd24f6271a493c22d0456249c1c481df07161cfcb604927845a08ac24789150b7a16ac4a092430712258c0ef81eb03de0e94493892f0d4624ce1168f171f4d24be1db801522d924b68098fa704ae395a493c91512820e941168027002a23ac09b811f2e0a3bba1c8c18f0721246e116822b2485245e2ab895292231d9c05482a9122a25241ca817904d215544a9490d93064a4448e46438c860a92253d09b121a128c2538f1a921b428c78f84bd210d241610484f70b15240e1b594bc900f005cb04920c84a707f49ea8551100e4dd4439816104a524063a487412e6a0e3247ec6492a8923c610786310051143627889d28997300489b850d099523663b18dd70785234eaab88d911a6105473248ed8ed258d2474c0170dea1be4b2948e3919a01d44d048df85ee3d9246cce5b11a7106420d90d0917b12ec25290ea8b6f12dc25a84a121dd16a629f85570a9632f2246c39d17b110de75a90c3033a3ca21f0c203040207fc5384391845a08ac37d839087bb08040ff88ce87b71544388422384460e841cf8b6e84472fac1d18b2a81c3066c24640298ece3782012c5cd0c51007e69781bc802f005c00f864d125d005e012801711a60382012c01701c2240c0128509003e088c486899313ea081c01488df086e2784ada881510321eac483811b024224dc05c82a912ba50e40b994b48053005c0708903004a142448682071326007c11195b5102a1eac038816e802f240c01285090b52088c014801707b624344bc89f506da58f41568937027248bc46f812100e237ea1edc3bf1206009428483db15c2520c15688d900e216da1edc3bf1e4e16a400f83db11e223b4b1e82ad11d24e5445e43db844600a41ed801707c20f741b6963d027239e448186cf00490f7600f87650eee4cb448180250b52088c4b981472482246c15682131b520f748dd488f8ece5b8243ac2072c66241a2ddc5c707cd16de00f8223120608140b787ad0f561e6443780ed29c224b22d4c2e50052005c09e8903004a088c36786db27c5134e36786db1cf10f7e3b3964087bb16ec014836b0da60b7c91783de810708dc710401f810617ec2db801f002e021447e408390ea275c04188e307ba265c2db8223120624440a2888f01c216a41038a1102de3cac21b87a71402279442784d2911f020c15688e290eb020c47183dd132e16dc1118903265a53ec500891114221aac0a693b90f4e1eac3fc881510ea0cca041c0e3245e020a43ac23712c221d47934083810617ec48080831206223c284932d0b6e088c5008a1112221aac0a6927327723c9c3d389610ff258a2480c08307ba17ec4cb40838b6e005c00f80e3010623f6481888f044623d636d8e4291a7088c48185b08b6f240c035888f07ba088c2db932d0a1217ec48889f91422307c104854729ee048c090897d127658f480b80e09197151c45945b78b6e0ac449745b78b6e234c47e43df80520f6c00b83e1027a382c68b897087bb0f7c00b8903003e0f7404286db111d0f762fd83dc8b631da498843dd87be0dac070836907ba0f843068903122228044be8147004a088c481850913f2284409194e323350f7e1ee83e10c1a088c48189bf07be16c44888a01028e24bc28489f914221da480b92410a6214cc49d8955141516c6158922f0bf6232c2d8807711a701d445e48cb91fa16c42dbc07700e2234a2d8c2231c8516a61118fa887bf0f7c07043f58d5627a2111c5b70b62088c2d485bb07ba0f8448b835911ea183448288cb0826005c00f8085124e24cc95c890107ea3992499c8cb082624be2d485b10bf9249e11185b10b52232c2098075113622f248fc6332396194248bc5a912da16c446584130bf9232e1118903003e005c46588fd0a125c6c44748cb9196088c47e85fb0446240c48688bd12224f1c3b2887125fa21fc4768e77120218c432b48cb8446232ca7d88fc9197270c11188fd086e17ec1118903121a24044888769041e18c46f294e0842f1ddc10b91ba8447088c1568916844748bc481888f06a2088c465891786ca0382465c3bf07bf1ddc79383de876307848dd422386a20d9479380e12dce088c1d889170a0e240c4ea835d130a2634465898b128e247c2b9814700e203140bc812126e5245e2d485b106ca038415785fc91831d2c39346c18cce12bc7b2422386ca088a1efd1bb03c24934194422386a23c9c070877728f6088c8dd81e106ba49344c583298d660d32129c7610b0d))))) (q (q (q (ReplayFast.packedGroup 6 0x3842485c0711215245e011801d002a08dc12a8257132201fc48ac36b1c7923fe12c8f7891ab58f4116836d2d160c6a461c3690d4b08b411484b081df08b4115848f299e58f4b59890911ee23cc9c188ee804703bc15580228c9f1a941a7402381de0aa401140bf845240d2011c01d04520054011807f2b95008e05f80ef045a0074114801506a2008c32794f50d8e1b6c1b5834f11aa01fc0f895cd2c4218ac187820b00510c3e4e288f909e226f211fc0c72c69008e07782a7017e283c077823f0b720c3c01184451186272c459854f0a6a24e4a678a088c9f0d4407780bf061e08b436882a706de0c8c32788e113c6283c4e5890f018e1da41e2464f823603bc18788d511fe194c30d96db2a5e06ecb05861f0c9d235605f80ef061e237446a88f1119d23fe48a88f922ea23fa48ac8930f3622343d5820500e24a549a54911926a0e544d4490d878a23da475c8cf119a0e5445f48c3817e03bc187822911c2278c50789cb1356285c06383971f42402c12b825511d922561078db88e1b14146b642f1841656d211fc22d04560e241c581eb0e96588205fc0ef05560a9c154830f045a16ac2dc8229045608fc30d82870c52490c93a80bf05e21c3445f89391246082c318951306a20d64258891c8e1b02bc47088cf119a18c41ca92bc85e323540578928817f08b411585ab0b7218a4921861b061e0bc446a89e3125226cc05f89a285e308ac2d585b90c521dbc11485b305e20d4440e870d0bfa1b4428487270b2a1d2c702470d8b5616e4314861b0b7a009c11480150e42156c415849d0e1a225474f8e8f04ae37ba44ac2291d3237ac12b8e8c8e1b27dc49589b90c623312178c5ab0b7218a4116822b2486186c00e801500fe08b411484b105e21c344e5835913291c363298893112a1e6c40d870d119e248c06381ff01d51c361ac890c85e308a474a8e8b04ae37a205fc395017d08fe15382a9061e1c34054952f0a1a49d411f88e113c6272c4d58a17018e338a11fd52f042a08b4178823f063606ec456c7750b2d08fea97822d047e16ac2d981bb0bfa14249ec464f91ca279c4e78913018e1d9cb1b42f1845a009c00a864f115a244409e82f0915b25ac4bf839712d1193e114864f2b96207600e801500fd193e187952f0b5616cc00a85fd0da21dd4284882b279a06ec2ae8f2513d6276432789fa8e1b0c3c2dc8023088a16ac38640bf84164fa405f928f0c565882402c3972c311c3600a96b0878b0d94b1b430f81be1924b1040ef861e03bc198c65f2db503be077830f056254ba077c30f0662256c077853125f50cc60778531061e153429a896312b21db431286ef0e5103be2868949061e0cc44a682b11186082c1e2895b0e1a02a4198894d04161da42c488710f3208a44598f7701dd1c361878331129a5b6c30d862512c60e5c2b0c6e725ed0f1610a8331129a16ac00a92fb0ac2254c4158963072e0f1468a8950878b0f94857430f8e1a0f1448a830f24ea256a187c331129a0c3c40e88051165225e8678fa505ee417a40ec22d112d2016187870d078a24544a985470a76256c4ac876f1e010f16386891b12920c3c198894d12be1d9c1168201100a0e54191831d02360d441e24805928224dc386891b12920cc44a68941073e08044af8767103a0f161e288190f76492c298870d061e0cc44a689270a86256c4ac876f2d1d1c361878331129a258c3868915074622b44a08805103220443dd880111d625641c8894927aa245c49dc11b05f224ca475c331129a05ec2a289b511d522b64b18331129a1c3448a83a304020c3c11688ad298620643dd83230236245c4a4839112b215140d34917866225342ac924a915b0c3c116835106391c36187822d0e1a225e1a8895d103b0cc44a6836111d51c364b1850d12921b9c198894d072e257c3b3861f11d6254c1038897102621f42a98710861f0cc44a6830f12c61c341d18397122a14344a4470d92be0c3c4b18681066225343b3881d122a14344a4861f0dce1c34456881b1bc60cc44a6822d04520d44475835b0962251240ec30f12c61a04198894d122e256449d881c922f0cc44a6895f061e258c3408767072225243738917139924ee456881b254924462de85ab0d4520762a2883c900b0cc44a693b311d51436116822b091d0c3e402891512be14341878331129a08b41159243103a244414487210e36249c2cb895a924f153c9754805900a207619882b2900b143411580b905121c8491f926116f91436198894d045a08ac921850d12910c3e4af8331129a08b411581df2c962524402895b061e14361c9850c861f0c3c286c69d12810c3e0fd8331129a0c3c48a821111d6230c1b091a109ee254a187c22d0456077cb25894911d61a04198894d045a08a41b08971103a20543d587f70a1a0c3c4ab94f512892016198821905650cc619882af12be24fc40287650436256a198c96d128a25841988927129208b483082b71276250249fc93f122a2554475896d128a0514402821b12b649044a94805900a258c36883ce927f20144b182ad118623ac4b08331003a0054acf807f00e21b4472b480592da25144b08331124e25242de822d0b561bfc4028941056e1a8c8304805927e20144aac96d128a0d74475480592e625544b6894512c20cc44938949100a254a4b9c8eb12c2007400a82ad1186) (ReplayFast.packedGroup 6 0x18a211dc36506b223ca11cc22b051204dc0bbc0230516197c1594175878e4a24adc40c98ec60034003802304560324388861b051202a497589a9126a02e4092cd2511b9032637392eb1351003600381370046087c0c994af01920f0c13481d302f205dc0ba899d116a26a49528551102a206440888130fee1eec8e8887d057e1cdc37186e1052a0a4c11b823b047209bc4c187e10fba1a94461800d0b420d444b4822f0d0e049418842bf8ec608b4115890f0e1e186c3408289015206ac08d853884d304dc0038193295e03241e18269103222ac95289c5057e1ed443692fe857f08ac4ce89c50dce1d849e1894d07b509a63dd8137000e064ca5780c9078609a44e282bf278509a63dd822d04564a94409887d04d226a42a893c328ee02a408d82890c361c4c3408539864625a4b82893b1f1109a613485510aae27c21e1c193078614362d585b3127e0f76a7d85fc8787064c1c8c2b104790afe09b822b015225541444269a54a204c43e876302f208acaa9894d04d1032609b8007032652bc4d680c903260afc1588179026e273c2d585b90456285c3b382690152250215fc023026e0a2c159823d8456197c49440c98aaa27ea003c137004608b4115839107160e2428686df0e7e05cc0ef81830192273c4cc8a0d127a0d641008237000e0afc11e8516857f218c43387fb10364f148cd95b51406284c50b80918a0a1662003c023019214344cc8237026e273c1ac822d04560e240c1893d02e616ac1148007051202a4048839f12fe0f7415f844d1ee6499ca138322857f0f74116822b06e216ac11483c3057e1a041919267089a3f7a1e1c5c500460a2c114920f0c0a1f6c3e488830c4246043268033056603d4712423d8a6214e42cb8a128123080411483c1202220643dd84510351001e064850d133208b41158389030624f4011823704520a1c00387bd1d2d001e064850d133208b41158389030624f41438023046e08a400387bd1d21001e0648137139e08b41158389030624f41cf897f0a1a26641438023046e0d6411486050122001c1e187bd1d263a54750823d06323a0a3dec5ab0b7218a415880af11c90f0e1148e891ede3dfc0cd83191dd5001e1b8920f0fb61f243ef87f5019204dc4e7822d04560e240c1893d073e14344cc8287004608dc1c88229000e3a240d0856b0f7d001e11682291102001c01c8e92819308b411583890306143409b80230786238411b80c912460d642a287bd050e08b41158389030604dc49183a112320e4448a856b045a08a41158ff51fce3dec80083dd0c060244382823d206e0c6478147bd8742008c1c88237050e1ef41c883710b7a08b40138229045640947ba8fe11fe217143018917093a408a2a2c22b0a8a0a2248ac915126115162d585b90cbe18a2064c023026e08b4115838903060f0c28688e1046e0e441b8822907460e94064854505121ef44a989551d11254e1d2822d045208ac4ab8e931d223a6c4a9860501221f6c11e87c91d060eb496f8e9892af0e8c4aac5ab0b7218a405782b1119d254e114822b1d22483c74d47bf84523dec0f581df00460a2c1d690190cbe4ffc07d82b28a8b0a1c1eec39106e208b42d5822904563df47fb8fe90f7a40943028091241e08f43ed8f050f92499c1d6901a81930e4409b83a3138215141d2850d045a08ac1c4818311c2186c3828289057e03241ee82b10c3e272a15fc39106e216f41168027045208ac7b58fdb1fd61714a138fdf00820afc24e8fe4819308ac30d8289072208a40648f7f284e3dcc3de844d1ee91ef600b85bd0b5616e42d9962a8193005c301822b0c360a24054839106e216f411685ab0b7208a42d985c501923fe4a138fef075a1f243ed920f2c563fc2064c391026e27042b8822d04560e240b9838b0dbe0dc401189170a2a219c3de81a5047a03243df88f8922f19ac3f982be91c3261c1d1891c878704dc01188e1046e0f0a470c22d04560e240c1838b0dbe14341c88987131e238448e43c38452143409b83c305ca0d541b78ffa91c308042a296ef129a4bda1e1c137072208b4115838b0dbe0e240c1822902e616ac4708923123224c43b1835907862064409880f10fa245446c871125321a04226832324ce401a48ac53d1255243e10092f691c30e4447085570a8a27aa470c229201e0e44116822b0712060c2b54137855a04da45dc2b71fd91436116822904560e2c1c4874929cd04de011822d0452251448b82af026e239450b820d0eca4bf49e3891300e213c496b8a0329ea266209bc81d055e251448b88bb11c204dc5048391135608b446a890f12f601c41b1839b1c66245415b8994826f083401180c50ade08b411488d5121e25ec0388363026e38842588237132904de4bd890f00460ed41168027002a1b441b58d17132a046c09b81450f1a14340be89aa9177251448b89530a9a008c31988bb04123be24a9c0230c661d84062820d25fa499497f93d10a622424054925501d5242601180c50c6608ac144861b0caa224c3cd934b1212239c4a8c2132665253630d80a905112526114822b1fba095c7c04945a4061b6c8f449418c520a2249fc5ab0b7208ac3148929aa5e0a2248bca13122e24a449bc8d512ed24a6116822b07360e944d4848f1269245e46e801d04520054485891700fe388a48bc8dd1216007400a891700fe)) (q (ReplayFast.packedGroup 6 0xabc312898712462674144839912d60da411680272a1a0c6a134c0c9017e08b41158007248626a449a8991138a0e6414889768197032405f822d0456001c92180cb04d226ac4ca89cb073225ec148c367052109a606480cb004618cc134817782ee478215dc02305165bfa134c0bf045a08ac003924312da09a44c140cb924625b448e40c98456001c05f822d24860324490891d0726230c48c40c98456001c05f822d24860e541cf8983118625a205fc0bf0196032448e82bb124e261a15dc22d0456001c9218983123a05e415682af119226543b28eb8819308a4064900a851b083c106820312460ab445f41a991aa25ea065c0bf13220494011822d0456001c92189a904ca24d40d4828d04ce22e437f801d0452005414382371fda3dc480882bd05760adc06594511c45032e2e28023046e087c01991810f921f343be87c7110a032c02986350d5218848d787ef0bbd0a360118229046e3a5a0d4c007004608ac05482890c36189450780af0c66237415692bd138905d64159006817f08ac011896d02ea271449a80bf11ba0ac450786330ece06a405482890c364af20d4c22d0456001c92189a92ab615544f840bf82ea25b44e28935045a08ac003924313520494011822901c602bca978e9705120a3c3128a0f017e4a420bac96d02ea08b4115800724860c443b481d3051a038ca9792c125d60a24057845d0c4a06a2188c99d02f2248a146c1c9024a008c1168229051a05e41bc8923117e3e247f682b1051e24e412a8028851b08b4115800724860c420bac229004604940ba828d20150c464908927133906a61078311004505de2a7892282eb25b40038023051608ac0ba8177056505d62b7896d045a08a401183b5056206a430d8175041e4a2440c81dd02861acc1a74311927218cc94741758046248c4e5820302e906a62b7896d000e008c1da822d045208ac14480a909621acc00686d1069e1cac0a185310f0a1ecc40881a92512248a148c007045a259c18d4137873224da092c125055a04da134c8d5123a0e644b24137803a08a411580151f063f8c12b807f1c6104960118137124627141c88125139504de09b822d0456001c9218269072a24d4107876905220ac431288eb051202a401180c5045208ac0758f831fc61e6412a881707910a4609b8269072a0e4c48c8023051608a411582b312720a4430d828901ea3f8c71882571f050a460118633126a083ca89835911862472134c22b1f0208b481c82291fba008c14585ab0b660e44159894904aa38bc81e80f527fe226c3688ea3208610bc8238039208a0bdc33484bb1ec905de312892882eb18ccb894137845a08ac0039243135208b411580072486248409b899d00460a2c159822d0456001c9218023119a031449082030c4a0a240548175052208dc4c1817710321e6c072807111ed05de11682290a4e466a0bac023119a03143f6879b01ca17ec4714137845a08ac003924300460ac44d581258c66153c8f040c9846e008a05fc81710fe20643cd8023045619444a69302801b56ec4e2820911f1001e00385bd0b7202fc37e800d086604dc011828b024a0acc06489cf1382150421a89b3047a008c14582b304560c444e2876102ed0326003812500460a2c09b82b30b7a16e405f86fd001a10cc0ba94af04d2283421a89e70622197c06443118c7a16ac11485b30ef220748f6847322c2572c21181f71a4509a60118763072e2334062890c82eb0494011828b026e0acc11c800c824b003400382b1026e05d205fc00d000e04dc2d585b9045604944e782690562272c314861f051203d405f4269826e273c011828b04560acc11c94af107e27143b0854d02ef05dc0828288847308a48058fa104ae394432f93ff218a11348574125801a001c092813700460a2c1598175845616ac2dc8629051202e4a578229218a402c7d0845504ae3ad407a8e50824b001c158822b0cbe0a24a97883f019308ac1588289024a284c18880c8824b02a4092854d019309a4975400d800e00340ba8017026e52bc11c8023051616f42d585b90b660acc19880c9050e20742d58229002a20ac8108fbd04ae46fa11cc5ab0b7208ac05c82b1128105d611c85ab0b7208ac158817505621432149c2b10b5616cc1ee4239826e008c14582b3047a005c40e85bd0b5616e411485b3107e58ac8048f9f04ae393a064c83f2c550036003800d019208e45098397135108e60648137295e008c14582390a620c4415996bd030a0dec1cb829286f726b429b89a686231da401182b10a9a239406283c5122508e6064822b04720ac413482bf8cbe0a22134c769041e008c0548269072e4d44466426980464d444724239826e008c14582b3026e52bc2d585b9045605d605c8940819304dca5785ab0b7208ac4e789c50ec21534082828904d205da006c00d000e04dc06489cf124626744e2854d026e273c3b086e704560414144861b026e273cb6c82b1277a233a082c023015202e446780c5020903260068007019226b449e8a1325d64a24408853102ea02a411c96bd030a0a4e506853313f505d63b4856f00460ed41168229045605d48a18e971d463a9c11b828f06f62664327887882eb1da401180b9258a2392064c00d000e1d8c0ba881310fa03242a280a9052602e42a68125804604944d44293926a152449542698562) (q (ReplayFast.packedGroup 6 0x35a09fc39d256904960fe925c820b5724b4640ef8aaa5622065c4bf2bdd03261c992a2817f05fcabe400d9fc6095c718400781de14c4064800701961db405f8625236e041493a8a050dd205f415888dd055e27141058023018a08ac14480a9001a03ac3c9885f0472145a077c0170196001c05f85bd0b6616ac2dc876d0c4a46dcb15800d047203ba082c00701961db405f8625236e08ac14480a9055e0ac4006813f0a6a041497588ce820b14d411580cb000e189414482af0192003405f8023045a08a410692eb024a53d40828237130d04fe01189c111b61da496240ef801a42f42d58015105642b2065c00d0452402c0068fa1017e032c05c822b0512186c09f80ef001a09540a48023130e26543198130829302fc11680270452005435984b1069e0da4234413f8192008c09f82650196038c00680bf032608b42d58229002a02e411b8fed1ee23a5c15b80b10b9605d209fc00d004608a411582371fb903be15680cb81de02fc06580c9001a008c11682292c7a25ec0a4813f132905264b680ca81df02fc06596b3000e02fc06580230292084c3b896eb2b3e0324077898f0f0e264436d8d6c81df005c2de85b30b5602fc00380cb04261dc4b7585b92c56052401180c5000e02fc00691af0fda1f9c3cd8803269603ba0a4c0c9017e032c0068023045a08a4b1e896d118a232409fc23711750326116822b000e490c06488cd027e0abc0bb413f845608b40039243029202a401180c9119a031400689ab27d204fa0a4c22d0456001c92180c9119a003401182890c3618944d586332c3e04fe09f899c819308b41158007248602fc0a48023045a08ac0039243056226ac156899d0c6602fc108800d0b72083c975928f0a62186c05c81c50386425c45392610e55003605f800724ea03240a694cf001a02e411582890c360ac415682110b56072c0ee91e72c0630c20eec02313c6277c4ee86330a6a36e20e5c22d0456001c92180230c6e03340e581dd138a247c50241dd817e008c11682290eca36e499785310a6a450c4e0898f2a260d441a341cb804626ac50783d1141106a606a9160829b005c00380bf0b7a16ac2dc85b3212e58ac0a5c55f2d79003605f80c9000e0ab493a800c824b04944e289bd27e626e2064c1cb029606a400380c90eda02fc011822b043e08c44c382370c4a0a248db89c10ae205f40a689bd020a1c344e241058152008c062820d0a6a03ac08287930e664744451414d804608dc11780c5017e001c1da814d278a1ffc0ee820d24ea2712118c22d045253d410f814b137a15cc1178023039603140d480bf000e0ed400e801511f201fc1028071028e08c43c287a702de139c6b6830e846308b4115837706ea38b2117c8f906a208b4114835d0962261a10fc22d0452087c1a884b10475087e0e58023043e466c40c879b260602a419880c8843f072c1058023018a001c064822b043e08bc11b8625051202a4092823112160392118c20b0f261e648e8881711461ccc1e4422f817e001c93a8990843f06a41c98125118625da0e5c14b0352008c4678393118a072c11b88c31191072e116822903960dcc7f941cb845208ac7f141a981920abc116822b000e490c46680c902ef267400380bf045a08ac92181770f32205c0d4919b029106a6116822906a20d64258898282ef08ac00380230c4a0a24054930282970abc0644149a4ea26a2064c0cb019204fe011822d0456001c92188cd018a26ac4b68983235e1fb43cd934b11ed032606588d5000e02fc065959f019204fc0a496b313290526011822d0452052209fc0cb000e02fcacf80c9004608b4114813f12da23240a4c2b7046e3db418486d11ff104fe06580c9017e001c3b882132dd604fc0a48205017e5acc4794149817e001c3b882132dd604fc00e822b002a5acc0a4807f11e60bbc1b980711c19052605f80070ee2084cb75813f00460314acf8351045a007400a96b300fe23cc4c780710f0e03b470789910f2e0c1c6b687ab09ce05b209fc017004603142de85b30b5616e4b158007017e567c1a882b7027e0adc01183b5045a087c114822b046e46bc6a78fdb1eda3fc43f487ed04ce09941bb8231045e0f5c3fd81dd065e052c0a486a90d4e478a09fc023018a001c05f959f06a2072c11b91af0fd60cb2064c023118a03144bd8007017e032cacf835112da03244b24125817e49d400340bf817e0a4c11e8125004604fc49c88bf018a186c32988930f364d2c473413f872206a40bb828d118a09a41168027002a235c09f81271e1a3bbc17b82e912661b4482a428d804606a414588d5056509a60d48177045a08ac0039243119a23ac1cc88d5118906a614980be82ef02fc4a280e3047a0aea09bc76f2611032e011828b056503268d787e90ff6008c11b80e3003a005403f88ef01920dccab340c9804608a4115823700e2387a05fc22d0456001c92180bf0192032c4d481371269032e06580c9072202fc116822b000e490c4d58939073206a2065c0cb01920ab4092c22b1251032e14680c9055a008c319861b1b7214c414387650a9e14d448488be819303244e283911396008c319817712450326116822b000e490c05f89110192032c2a783591165032e116822b000e490c05f80c9024a24841b98023045a08a411b8ff2819302fc116822b000e490c06482690196) (ReplayFast.packedGroup 6 0x21143d2848b28c63344663831706a50ff645a8dc90bba0ff40fac6cf2776127c45f81e719d610a466c81f51baa494c66388bb2b8907d645f8ceb093e339445c866703e9127e20993bb117e127c67346918cce1a4245fc1ef04b6351a3a6cae116120e5c56a43fd83de0d441fe41ef83de1b6c6c041ef9b8a07bc670449f8826127a0facccb19b201040fa449f918a233466d41ef9b0207bc46b427d852e0a220f7c74d03de23ac1b488ef11c2198c45f86690cce17d412b849f1ae635541168b7f292a11dc00d827d05c5127e2bd857924a6127ca358d5091df1b446e948e191c2351c0f380331ec923ae3688dd311c20d4e0f385770af62f9c5f284f106a5238625284bf1a5237546df48d791ae23842bb857b11cf5744472c4e909ee2bba471cc5109e22b72470c5770af6237e6438c8309e22bb246bc413083223146d748b999d633942578cd887fb1d143a986dc86a7079c2bb857b15722af417ac4e915750ba65338a3914f907d60f38cd9234e33aa0f3c1f50da2079a0fac2e905ca07d46a68d751b320c1c698810d26da33ac0fa8d4d1b320c1c69882e91aea079c172874d03de095c45c8d5683eb364c0fa830905ea34fc257830b1a220ba469a81e711ae237c40f877f07fa34cc68f800f06a5237e2e382e91a6a0b9445a8dc90afa52ac66580452222455c6a081bb082a33c401d83e687fb0c2418588d703ea0bd4688835309ce003c02288e11a8238541fe48d783ce1b6c6a548b9866e4854a39938086a70c241858d1105d234d4086941e85eb0c241858d1105d234d408682e5274107d60fa8d491bbe0c246ca41f588fa36ec6ea82f483cf079c0fa8d891aee0c2469c41f591c6173c0f382e91ace19cc11682e50e9a07d40f78753228a326c1a6838f0d46179c13c801685d3079c17482f305de35343688d3885d30ad417488b91a790ba60f386d11aed0b9e50f83531445079e17482e70d9e079c46b42e785d2173c1a8874d03ea07bc3a982e72a2a0d2c1a686731936179c9b2832c83cf0ba46dd835103ea15ec3a9857d03ce237c47288e705f60b9c6ca834d099249446c648e785d236ec0f388df11ca0c042bd857d11d6494469584c91a41237e2be825904aa352466584c9222235020f3c35f06c60d443a2857b03ce46ec571427d84fa0e3a174c2e511ce0ba4086936d11bd23966a484c92805237e472830304b633aa174c2e911be35d2475cd13060234ca473c8e71a9a0c1468848e786020c0c69848e59a9a0bfc69e42e786a24514a238d3505ce34f2471c8e311ca346c17d8d1c91cb0c041838d7691c734e468882fd1a7923862bd857d11b9237e1818d3485d30bb41748d4c91bb179420848db86c60d7c56e48d79a960c0469648b9917236641778d7491ab179c2fe48cf992e22f457b48cd88323382464d29f089123162bd857d081104ae01f812a87fb13241fe48c380723d9245cc2f7061235a217ac5790af60bd46d288b91a5522fe33386691a92494c69a486585f22192431c86316c122f627884fb192122ee33186670cd248946b948b99bbe0c346a442f585ea34c468882f71a310bd6a3a8d7505ea3532113c15f044d22d645a8db50896367c45c88b51b6a114c9b48d02916b365c45a48b9916a37342288db4916b15e42be91d5250222d46d3845d19f922d622b84591a19227624e86710dd61c9a44dc54d116521e62ad927c8c8b1d443a186450c821fd436e48678ec24b9a431d565169120fe6b08a8f072e2a4240ec6ab29e520161b389012a760d2c39f83b090071ddc1d896ce8fef010c9ae47f58d3e1a5c19647efa7ce4dfa3f6c30502ba504a348c5cb008212bc34847eb9ac60b8a387c70f02a2137a3f4c75f0c3e4fba3f3c6b10db9195e3b286568fc307fc2ac93e48fbf153c4a147dd8a9a4baa3e3c5cf0d451efe032949c88ef17e42fa832c884b55dc23b87bf18621d0c21293ca8f7f0354abb8477285a11d23dec0af2371063e0c786fb2a2d1ece0c786fb27ba126c1c647878a9a47da3c2c2e11f0d1df606e802a8ef307540b747338a6222ca350c6a704f21a84196472d817602d419747138ce2534490e45f1a7ce45942f84711841a4802387c4dd26fe1ad416f470d8b66179c2f2806900551ba637787248dc71d7c30f93888dc3153477c46a98bce08a42e786cb07da19b430a832c8bdb17a42f64017802e5c9a353c0172b191a9600b965e8c9f005cb324639802e59ca31ac0172d21181600b9688831b005c0c645df802e5b2a2dfc017266d16e600b96108b43005cb184545802e582229cc0172c8514a600b96468a4f005c9684517802e5962286c0172ca5125600b948688d3005ca4f40cf802e033a1eec017277d0f6e00b8ec287a3005c9b143c3802e4b2a1c8c0170c710dee00b872c86f3005c44e4377802e47c21bac01722f10d1e00b91c88663005c8a6432f802e453a015c01700550cb600b85be86230e6c9c1430f8aba520215ec1470ed25ce215dc66911bd0a4e0138015027906b600e801503590a460f68528824b13dc092428d8ebe4cfa134c7631009099e25b88bc84cb1d8caa9423d877e253a11dc209241508e610791a08463082cb2a422f86d25cda10fc7692b2107763bb96c08397083cb6241898ba25a920bfc14f2d9905de282952482eb062424a414d8ed2574a0a4c10d2d91035e00b828b0046)))) (q (q (ReplayFast.packedGroup 6 0x1d844dd85889a2f577491f4d138a9a151c6354d118a9a151c6504d0fa56252f4b5546b98d7215ea686d4d305b5340e8058fa104ae394267ec0a3088533c649c91c499db19c41914ceb8e0a39ca4fcc18513f1146e28d856299cf1bbc2bd4ce586ca16c2671c133026a00aa4fcc1ed0522060c4fc425999c6096c12c8f7099c7384412a8e2299c3431475a845b215d336e6fe8efb04ae3bba66acd5319aa095c69d4cd983d225dc486832299a3354c668825904aa3322669c25b1f7133466a98cd304ae34da666c0452ccd332ea0b9180998f096c12a8e26998b08d412687459aa61d1265bd3e70bca541c2074ca58ee6197436388e88fdf1fbca7a4ca3859e0b541b74449a38a00642244c6383d2029c1984c518146261a60fc0132a0130261918c018936132a1c2c385022a0b8a5e4c38f030e25ac1c54195832a024a5bec3bb066200ac0fc8115069d2dde4d681f8969f0c8c92b82e2968f0d74604486198c6319c5708c6b10c23192585c7570fe9104669791cf23ce1042584caaf046e2b2a57dc10b0271261e3a9898695ab48b47474abba0524272550c53911d12a6e00380170e492a3e2998b769493042ca8647ed80621fb251cd015089a408250bc445236528561dd832d137e19dca914a139ce2096c7e44a11814200aa205c1e7081607e2507c5650dd215b2506c83f1541282e33686770645262e57b8add1526267c578470993161c241818f56941326fc1a7452d8a5a2a6a503d47909264de237cc6f90dea11da4c7c5e71272263a502c9c31ecd280e3a887430db91a963528093022527762f2964c8afb0ee42bd857d13b928062a88b4e93f704444b549f98eae1bf24d6c019135910460f3841093ef53c48268b0693eb5c748bb49f183ce103a4f5c939049527a64df857a93cf1dac47049e58e8a0942387c1c70e1d278e261892893c324a4263923893bf18244eec6f506591ae698c86b9065927665268a1d06b62922264c4c913af2b8463184f118cd132626484f709da31ba4eac5330a9231e24e9c2091445273e089921a939b273426184c5211d273684584c72155272e2608f20938b131c26290f0938712f425f84b921f127062f6840c937f1aec35b832c937b23e400b49b98c2615ea4dacee521e526ce36186cd0af526b60108158935719dc8a348e391c631524d4c6c90db215ea4d3c67b0df9266600383471325265e4cc8165132d268e8b591b293431bc44c9499d8146341a4cdc5ef2e7926666fe81611ca5265e0ae8f2c932b38f4ad8907a868708d46a9867706861d5c19649938d3a26463b58724931f09442df833103f126360dc81b303f1262e3848ef2930f05640fc42d985b20cb24b8c971218d261685b8e51082e42ba26cc53906ed102e26c840a9307549c23444cf821a00aa266c86f10d6214c42f84cd099e1cd40e88514930326044c18a1d024e28624c1c121024628d24c0ca2914a2047c51f497fa53a0b744bec14f0651112631a844892f714e402a837692f3029c015497782220562384c301060a3f2a383c7090e0e44924bac7550e8e1b724b9c381051125c61868f2892db0c34866496b8cee0b7a4b4cb9718be4fac60245258a4a11224b3c4f31975259632e952a8893184c2244963a05a402c384902a92c33f247e387091f41257e55383c88a5b18d42964387870e09fa4aec6ef032123a61dc88e90af5256e74e82551d5d25660c3802a92af112c260910692ab1734a0d495389f616c24a7c0cf01f525266b19586928b01c4102836525a60bc24a1c6052a092016163880492834e2494b923a927f1dbc2ad8594927b0f6c49dc0d7054924e6031805f03f124de0f591d3212e190423c493599f20a22499c021027924c646b81af03f124ae02288d683eb0ef41dd81f51aa524a6494892b1eba130479c492b895212ac7a04929ab6e3d9a493c6f10e4d248e373839d240924861008361297d24760638631265124661099256922f0c34ae047bf86f200920f3c1e70f7d24560f3935c8fef079c3fb46a983ce1aa22f6c1e70bd9201e0f388069227079c9fe475783ce1d5a488c1e72e15243e0f39574921b079ca6c490b83ce4d52484c1e722e124060f396fc91f3079cb5f48f783ce56fa479c1e72921025e0f380968cdf079c337466d83ce19b2477c1e724e123ae0f3960091c3079cb2b48d783ce45b2466c1e7292d23160f394a4917f079c90648bb83ce33b233bc1e70ced22e60f39162916b079c9d7411383ce044a1e8c1e707a11e960f3935e8eb7079c801475383ce47aa3a2c1e724450dee0f3837a8bbb079c8f7437783ce0dda1f6c1e707d915f60f391948217079c085457b83ce1d6a0fcc1e703f115de10083952d36492a264cae709d22b8a24fc5390db9122e021945087f7079c0d7916c83df079c3df840c83cf079c6e283fb085e07ba1fdc1e7277637120f3c49f07f613246df849f091610540f38dbb1baa494c6e98d71296634a224fc1ef0afa44446d743fb89160fec24f8db51b2e50d46e6845b1a050fee2bb857b0afa328c1fd8afa8af313dc5f6449f8af615e421a8b0b0af615e42bb8cb709ee3292245cd9f27fe07ba1fec19b01610d4e2d785a70bf907d66058237173507be45f81ef07fa33620f7c1f503de0d443a287530dba351c02088bf03de095466681f519ce127c0f38dbb19ca128c9e0881f1052) (ReplayFast.packedGroup 6 0x3c161b48dd298db31b414d86769e0713a427b8b10997732ec2768b18982705146094ef9808a06dc0d8891499b31ac402a876b0b4215ea5b8c0ef16d52846283937e8f972dc42768a9c8cfb141c58940a580fa01ec07c80f3000e3be466c836f0d6628443e581f90662029433e47cb83d20d3c14b87cb255d19f633e80f51df74ffc8d94cd985523362771c66f08ed3366213807b01f203cc77c807d000e3b8c01580a103f20da466c85072d42029423a82b104f617d436b84770c9619ba77cc0f50cfa0a226f9c5ad244e190a61cd0e705ee418a33ec28300fa01ec00380f901e603d433e85df021600ac2df84271872029a628cfc3095e3f2a61cc60b05621734012814b027a363c6f9968c96fb0e8c61c467d855253ec003807d00f603e407980f50562109c21785f90bea181c36b86c725620cb433e8c5106de00945be85a11c9e1c9caef865a8cfb5a849bf95690cfa0c8c1b74c51800e0da47718c51005604e423a818b0646192c4804c51800e0da47718c5100553bbe5e38db916853bae2b688b09dd3132c15e4ee3821604441914edfa976132c69bcbcf17822fac5f38b2b047a1b9c2a88d369da308249db91f69d973b2c7db4ebd894a3af2765cfb1094a3eba761c4bb097a3d5a75fccb323b632aa75cc71b0e2a27a275bccff22c9284619c8111142207e2753d44323653a8e22c95f09d433f1c7a99103209e221c8914e2583d24dc26a3c4752d1a1904a3f49a9935251fa636c47704f20b8a564c35106522b225bec6b316f90af65f28be7179e0af455c4c5b9c4a09fa616cc2d18da4b5462d49e385c2549c47941118222351a4f0c043035e06d448a492993c224a426289e29d3f13c45d14b0f961e536a529ca55143a13c452944419372110274dd4a90b6a5c1a74cc36515713a5e4dc8446847f132445994db150232743b3823e958b0d8c1af83551589183e30786130bb93a567d68edf1d1d3a4e37885669d232bb45ed811f16ad1a8e95785a30b5e1d1438b86a29d171734a9c96032d19339e3b88ce69373183c4dc4dfdaa8a37f2744c11f02d93a165f39017179d26a63078613135139de28c84989cd3441c2278eda88a73aec22990d29ccb084492b4d7185e60c247c648db91b635c45e54e5dae025ad272bc9e706dd279647089e49c9f001c1bb469b8d360dda2bcc4ed0af138ee7b290e69c673bcc7e595c51f5938be23a8473274e078c0f890d89c5b1bc413f4e278f56251a712c6150c2226ca711c35f06c62b82710c3bb0d661d5a70fc5a328a93726889911f1f8a37248bd8f509baf01046eb4e159bbe0092707c73725ed27a61dd89e89c1b430c76b819b1ea52b3e1b28359159d38169d389a29bfb21a42bd4dfb888a110c2da87ea9be70154ac94deda02a3a7422790209bd301544874de5aa8a5c342bd4de18abe07121c0c38128ae0b8a1eec6b307b9377e2d685a50bf932e63fa8a02961f32e45878b16997313b465c4dd7807200f47424dd58306347a6e9d24f1325373667f96af288537267a88ed5033643026e2c4e309ba0544b844c2788f21d443a5867f092912a6254912a95932b24601835d15c127e610881c5037a07b448789f896cf0e8c6134b4196822dbc1cb8b4a952f2dac5b384f1152d36fe0f281bc9b77125423c413f83fa04842ab813e9b6b16d4b7c4d0f802648a2474c77311d10ff618383fc8fdb12cc3f645df800e177a0b5c1fd02d527ee2138d0e938b12fc4e2498383e627ea32dc65b13051efe30487be8dc715043714865898e21926a0c6f51a8136be339946e924f1dc449348798ede21e2401c36b100536a602093c0870b19ec1c24da7884e5aaa0bac6f302e9367e28c85a5088e00842d3849c9b33001c1964745846a1d12475c3652c8919660fe865882d7051c0b548958c622252201c40326fd038601e80e08d7b1af47e046078c0e23aa1eed51507b9365e0dc81b30fed365680a902f2b8a3bfa69ed3b51a7a2daa6c9d1d72239363684a909e85b3061c16c4a05896a28124e1cd8d13863c1a6c6d0f121ea131479d4d899ac636926c0c2792a11281625d8a0492af4384b928fab25ba255c88547098e124f8a6bbd0851e3a131c8504d559f762df26a8cd511aaa0e841d18b2c9aeb0c241798f9091cb35cc573836317a913d627a88e49ae70d7c1b28abc9ae30d9455b4d6d98fa154c6334d69869654541984d6788be568c2c44d61a2063b5c22790e293c712b44f190ee9aaf019c90b96d29aab2f541d28b509aa32dec63e839f17e5353e63583a51695149ea8a85269047208c3104d4d883242026a5d09f210a115c84e4d498cde13821adc35b182d0b6600382d9071d351e08a81f89a330d9441f8d189a370cbc68d84e49a830b3c1c54ac986ca0d645644d3f800e033a5a3cb4715d534661b28d1915b52d0e5a18d3f17aa0e646174d3fa9120e7c5e24b4396a252245a14d3d8aaa15646594d3b859a0e2269ccca3071534de100876325e534d66598c3f072e319a699c72b0dd21592698cae709e631ba696ca9d09e62dc2695ca9d16ba13e45b542d984f20b641c645218a4215a2246c48d177930ce0648c329a530cbc2704d25872a30da691c5452d0d34866908ded089a37ca690c45b089e39a268fc0a104fd124e013849293c348e44f09247125134765948bcb07462f8268dc113122134661ca8a0c9377)) (q (ReplayFast.packedGroup 6 0x19b43e34a8fada2092c9f3824d02aa5932502c5e50bf923fe47f8e1893f304541c749c1a2023e8c17f8fd493533e6483d8309214d25ce6b191ac92572aec842474f876e24640de89e303d624dc23a4473892a11ca352c90105c6169cac946a396d6319c1ca8c3e88a716a42a48a8e887f2f141cb8bf283ef1be41c541f58446353c5e740a58d4631641d28b4880fb1b44052892b01ea01f414494451df501f6052892b05064ffc15880a507760dbc17281f30eb20d446cd86db0b9a580c6e08b132d1a10fc6e08747279603d403e94b711c607d46838453116501f63a38d9b0562001c3a7807b00fa07dc6838d8f28360084393855f1cee04e426592dd1a8507de6cd81f703ca07b40538ad51b6200ac96e86a51db924ae1de80870d9b17ec159443f882a36aa1f7c0af15290c5650289c2857b3a9c144424798122d0466b8c6a814b029404380f901e603d462494b7087e091c15e86c3062a0fbc0228319268e35541b746a387420e7c5b043ef857a0294a0580a51892021c07a80f301f2091c15e83150da65a5c36686c3055252dc1f7836f0d46316c14446a3810e0aa407a8e652d5e22c4351834f03d248742b343ef814a312404380f501e603e412382bd062a1b4cb4b82a9296e1a741448c5b1cca5abc2b388b0862b0c546d7929d067225cc0fc42bd848e029404382a901f203cc07a8c49296e10fc15e836f0d660fbc022892b268e0cc445a8d5505c2515c144452198fe14dc63b442598b2315429b8c5287df091c0528087055203d4a5b83ef0ed60a2439286151c590fbe05280870db65a5c12382bd06de1acc1f780f51dd6029404386db2d2e03d468b43ef810e03e407980f5189252dc21f804707de00ac98d8d550b4e1d4c4b982e0857b0da412380a5189214846668425014a091c1b482bd0a42021cb4b80f526b63baa292cc871166313a290c087055203e407a8c49296e10fc144852107a206c49ad88b08a4306f41c083228817187c32942bd848e0294624840b057a1096782832288171b2436c8087055203e407980f5189252dc21f804507a2486466682890362060c0c2927d2ab2346c28542bd814a4d6c36c8369048e021c15480f901e603d462494b7057a27e420588b10ada141421289a9130d102e02e935b1af2102c4e085050a42149445349f9848e029404380f901e631245a7856d13f214146a38986969f4d6c04380f5116127e6052935b0d921b64043824701ea52dc6f291b2857b39945d68a0b169d091e36880a5010e0ac412382bd0c4e580a1cdcc2f073631f2215cd630acd091e05295f9014a3124123836926da029436d824726fe0da435982830856358c4fc876b0c4e1bbc4b2857a93f3021cb4b861b01ea0ac4624835106a654e436b921b05c227e476f442b814a091c359808701ea52dc215862719de25944b8c90f114d10ae04382bd85623852123c283014a021c1588c49296e10fc1b783530db654e436385dd048e5a84a82804506461facac34247810e0ac474580f901e63124a5b8987070a1494191808701ea33340d888a6847f313c64583a316ad029636885fb014a0acc1238509085a5cb421393a7047e41b4acc8df2848f4ffc21380a505664e9c8368dd7048e109c21580a5282208fc1b78a110d6641b41a8806b2366010c2458fbb18020af405e8d9712e137ce6eb91b28857029421382b3274e41b46eb8247014a504411f842b084e0dbc50886b320da0d4403591b3008601fc7dd849b017a365c49482bd12e35b7c6b08faa847f17ec11f48c38ec24b6211fc427048e0dbc50880a51a1e41b4003841305660a1c9d3842d085e17e42fa8607065a08fca088d072d02198c30380250ab612642658ad5118625c46b0c3092b2d30ae4b88fa08193032411e8c2a847f029421382b3274e41b46838607000e1b5c11f80250b421c9a11fc06b014a091c1b7842714220acc216842f0dae181ca088d610bf2001c2fa832d274e0a0c143861b0d66343c1a88531004a16844878d390c5608fc60084cb1e4a0d3c24c81e12dd6374eaa68eee847f08fc1684d61800e0d4419b829f29763b8c7744c6d80864fe449d4247848e0294687906d000e109c1b485070d625a842fd95050566011402185f90bea1b5c6b0828918da0c8a6b0c6072a693026a158b4093c33bd4aec48a79ac2114e7518452848f0b94052906d000e109c20982470a121dd4b9685fb0566229c9d3842d0bf217d42d0922b1bae266431c8c09050e198c4abcad511874b7475d90e711863eb2453c427014a0da412382b30eea1b1c2fa93a720da17e46fe85092576077cb40972d000e48ac2b586350a5e4e3ca0e8322848f17ec4ab80a50566229c3b58323247a48ac0038ef90e561c9c1418627048e0d1a453d3ff084e029483682b3274e375c4ab8dd306d2001c191922b0a52278445382b3050637cc0124dd78c1e11126e9c56d1df20c8a4abc369014a343c4ab8dd30c4a0da44ab876b014a343c92787271ba60c4c8368007084e0acc14186230c4e4e9c6fd8539121e0f6c331828705ca104cafd8ad51bae10bc60092dd1c75255e2fd93ff0936109c0528f0705664e9c18982e520da104c1a8806b125210bc2fc85f50dae1b1c6fe8f0f12ae3eac96e823f21a611448724f0f8eae0092783c2b3274e0da4687906d19ea158c24d94a305c616d433d84450a5d) (q (ReplayFast.packedGroup 6 0xd4431386230f823d043b58539113a13845a147c1848a249c30d835118ce32c45828f0d13d915de43f8652834f0b4436d824505ca1fbc4938283050e0d440d38313009e15dc1238679195a21843e089d709911f0600396992d421ac469481f103161f042e685e513bd32b66338b6b074632ca2bbc313000e0d4431386230aee1a8c43090bb06d214e43758eab168722cc26448619dc2405c7af819b169515de37890ba834f55341418351064615dc08d8247034e358c33c838b07121d240f484e110c2405c4ebcebf07462a5a3f7d0cb1caa3e94859841b25b915de31186270dfe0d44141954d0646046c0d382e5000e0a1c67d8b43217614e41a385e509ba22cc4eb41a798ce32c45b595b50ece20642bb87bb187e358c9218cad19660e8c0d342458fde064c14186db04ce19e479d892705a20a1c1a882451e0233b444b843f1e8213dc559cab315820e5c55a443f887e2f527a0ce7b1dc2414c8788fd1202e41bc04785cb06e602c40388ad09e030a1c3f7824505061b6c1338f01050e0714793cdb5243d3c060e2813504ce043c2dfd13f2286001c58985cd13ba17f4202802b0b7e506c053489d9e0222725a1cee120a63f44899901720de59f41b987cf101a0ea23f7c2830db6099c33c8f3b124e186c5a18245168a20fc27b94de848b1b6c1338927000e0a0c3138f2706de33b485d83470dde3e4c12287ee99f70c8c087876b21761bbc44e4b4385061b6c13386791e76249c5a1956e8cf3358cac3867884cf33ec13390f9094644ba79dd0cb219e12ec8594b438db6249c793808921762d0c7924f2785063cec19183691e4d3cee31186270db6001c29c90bb0dd60d1c37785a10bca48c4a748cfb11be099c1f290f89983151c2aa8b2c8cf30e2c1c4867929a12d0e3788b4296eb14ec2aa8b74911f2c646608a8900e2223a2d4d56f1ac616a45bdcb7b0a7a2dd279cc6a316d6358c0774f3198ce1a8c658961719390e16a248384927b0b3449e4a018de21bbc5b48b42819303246a882231ac62804635492786da249a795c4b5096e398e7db8e6304ae4072793c313129224a2676cced2b0d249e15383cd055a0edc16880070c360dac49387e50db63c9c31386230e4e14e43df85a10dd60d1c37785e511a653a455b85792b993c9e3638f0e8fcb2ed45f38b8517d2294411b87650fc9249e1b583cd076e0b4400386db0d8e17347878727124e168437583470dde0b742f282f311a653a446f4ced9ac6462a44bcced112d0e1612689eb070a1d12790c0af01d13c7e31891c29e1b49fc32942d180fa0b448f48d950a120b42505d5271415365692d807c9aeb0db403e4d718c0e00925ddc03b1d1d2e2e5c58a5917ea2fcc8af8bba99df35c4ab64ced9aea3f64177907285e733b467782f31f1d33be83882ef1fa933b6866905d05ee3e8a168c2d100f91ae63a487510eaa1ae2615d3a70f12365a168c2d10826496a168c07d06d60b425f6cd970f1244f2168c07d05a2496a5a0c4ab21d125264a4941c8fbf2e145958be917ce1f7c5284a53ab0e33b424e495d99de1594453474f92ba30aa0b5cbb717da2af459686ab02d50b4603e82a727e20ab48368d0f06da50441e683cb076e001c14182870c3604ec21386c70da217342fa860708ee198c78785a121761364298864b0e9e52ec33f94a91b2a0b4423a81f116262c3c529926b16822c223a7c74f2a520b6a4aecd611f960c2c779452f849a1d1437882351aa6093412589eb0e8a006400d895c860b4824730845d1bd50bb631a852e85d70bac18282ed1e190bae79882eb20c13c6e1a387249e2f043447942e785ce2762723c673096134767238d1d2111103e357840e9cf3486c73c4bf78ec65ae21acc35906ca0d745fb435995a20d645614f1387061bf2785c773000e23a447949cd82aa2732783d0af217211348624f05a97a142a72fc45b1cbd3ace0dd92c29a3b105c84949cd81ba5602052c0a51a39272e4e68f1b13963c8a758c54d1375318e0f88c629d473a8c758845908b642a2758ceb308ae3ac277ac2f306163c2a698c1ff145d2b8e10682031431238e4718d3109f613bc5714eefaa1e0e2c166838f005607a40f580689dd30aac9f34edf9b4244e2755c2e3283a3da2753c0bb016a149a751d08d211611747554d4989622ac2302c9dd065a18146a44e8b8cde125a6c6c2790659353618e944f06492aee55d8d4d1c7d239e099837a9047170c41183e691bf239c46f4b5d9a5a2d726bcd613081128366c69084907f20fc5068aeb072a2b6a5a3c01b1af12b3e721815f1e3927065678b468dfb185437e49a9938226a2720c22b19ae1fd42f74e3b880a01a24f8c5e513e138b62bd8e19918a192a6fdc5e511a537ce23c80dd2555375e82082331d5d36be462832c91ff23fc7ff4dab937e0d326cbc6491b2d103e358840e9b2f037c1524d798032064449c4d55801e59da6a7d5232429346e27a8b029a2f11dc66bc6110c2a0fb2666ca111529331e0f582a497634f9c218469384ae3fea275c4eb16091a36349859d0d192b161849078839b07343704ab1958a2ec455a835915612ec61b2835d176123fe66388fe98b740147ce4c09892a06a25d6c93925552d3e955801b2dc92d062bc8be6952b1e247eb8b128bdf1b2c35f8a9489bf45dc3c484dd09be17bc7eb4abb883610547204a9586ee) (ReplayFast.packedGroup 6 0x157c48782d7264a47042388d0d11ee19fa0bac757000e0a0c1438627121e0b5c2b2847108da12542008175031a25e2499c5cd140923ee2e687bf9bf617f2127c24f077603242e689650d66243c70a45ed836e06c40fc42d78e32243c2f6864a849f0eec09c80c90a620b440038283050e0d4420982d7054e1b6c21885cd0c0e17944df832d0dae198c20891df049e365c15288dd0c565464007801b02a604f41a78c010f7e47b46b8874f12b91efe3a785be849f17343df824e88230eec003917712660a7c77142d7877604e4168800705060a1c36d836b0d660acc47d84311a5e56b430385f50dae11dc9f38411069e328c33b82d703c608444f18089080211b40278978926753d4493cced22ed23ee35e867922ed225e008893282730db409c467b9c6a3fbc12b8f8a8c0b3eb480a82571cb504e609c80c9000e249c36d80c905a2001c1438605239e23ec38c80550bb904e644b82b3077a35c444b82b3077a19ec209813905ca032400382870e321c7c2af88c50d4e1774331864912ad225e33d82d1000e0a1c302467b88261b6c09c82e501920b440038283050e0d4421885e506d21b1c36b87890cf61c6435388970cc6350415983bd1b2e1774315895d8a62186c4ae855b12af363c4ab495daa9a3cc46dc88b318d1253e5b68b4b0416544a44eca6b147e0e5453147ef94d62a141d18a3e827303240038139124e032414183690db61fbc44e81b7000e04d409982d1050e253a44ec1390192001c44e89278566385431386230e321dac29c88f90bf9227614183690db61fbc09c80c9113a23eeb4b856c913b189c38c80550bba0d4c2fe81f31b3637042f2964d094612ec90f8ddc8c0b08442dcc5b901f5029e053832e82730da406482d1000e0a0c14381390db61fbc30286c70dae19ec2ca80251e1e190ca2d467b9e1e15b41de93cb0565181611a91411aa6018c3028d5489b7387ca0d82ec82730da406482d1000e0a0c14386ff0c4e188c38c85390cf61b6c3f78477062619fc0878431112e0acc1de8d970272157c30284db1b6d04e600384770cc60b94a9b81391a0e00b456a868b1cd2439a345c5c90d16460244bd1cf1bd121861cb88d88fdf0c8c4a484ca8c0b06dc302467b846a354c6f4890f053e0aca302c1b10b2a07e2127c789049e27a22cac5b90a520aca2c0c0070c4e0d1c3934533a702451c254c67b27590fde5f58bcf17820e5c1fb446586620d3a064c0c90db65a021fbcbcf17d2585c5f1437983be1652133c3f704cd0ba66928c58847307c46dd41a7907e01dc03882e882632fb415940c9850e04c41bc80c9038a05246b88287038a052408682830c090326141813106f233b411c81a70db6249c168843f08ca0324254836f066e45dc3f7900c895303245b5836f01122c1419b811f19b5119611c8465034d0de614184a9091e0a1c8a182390262069c36d89270c360d441b786b3069e0de429985b705e60dbc359861b06a215342c08ebe8f83586c6358393188516de2a68bea8a67319c658839b1e1a378a1bcc379217512a611c8131034e10fc04494ba887f2f9c2a78b2a87ef16dc1fb84c116810fde2db84a921e908e636d81a710c204c4493828306a20dbc1dd843f19da0cdc26585b70112043430283f70a6615243e08d630306275465f96bd04722a1a3e0cdb526250fde143913f06de001c141839b03060fdc23487c0911f0a9415946058ed642ec992874b11e510fe43082830c0a223c2478547073710fc1cd83a10726312a447c08929763302302c6b3050e42ec500837913b5091678695b48263069c143824502620c4c0e286051a791fbe54b85511d7d181618981c508cb42ec377818196d22dc2098c245034e1b6c49382830c360d4419181811a7a04cc09a848f06d211940988ebf09922c3c3028f0d233518163b18b05194e305c61f89ed0ae61aac40a88110ff647449f693c5233218ac11a893b174d04c61439143034e1b6c49382d10c360d4435881310b031604689854d196a526ca8991a50c623442098c0070c360d446338cb11a6a33542e686070dae181431581308b532bb40388a7683030c8c49382d1000e0a0c1438627030216a2232c28708c916a61918245034e1b6c49382d1000e0a0c6aa836921761bbc2d0914116d203bc6958f39201909160d386db048a0c4c4e184c1096a5872122c323048a0da449382830db6069c2d4888f0a8e1fba3e0c2a50f811fbe0d387ef1e4e16da3f7c11b0db6069c4938351050e23ec30587ee911f0a0c49386db034e16a4143914305a22c4c3c48f2b1b8235c23f7cd6d0aa623ec44790972d7916a643085470b5109160d387ef0489218643084b5096e42d2430d0cd098242c23f7c6270646249c168800705060a1c0c0d143227e04cc09a90bb0e960d1c3df82a50e1a0acc0c096bc8f835af41594245a1761bbc5b48b74834f091436d892705a20a0c1a881a706de0eec35985bf112e33b419c833709c21f043f7886109920e8475f48619cf63f4412b90328fdf39547d28257201d1f06143876b21761d2c37886ef11e63c5c01081c512b916fe5e788b317cd069e12286db124e0b44141828706a20b943f781a70326071409981350626123c3e0874d1a6a3d0427885bf09923afc1cb8c3a8f83069c1418287038a0c4c24781332286064c16886db048a0b943f78927000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf725a0c7652361037606e93568547017c1514b3d876e339a550c0b91cc9133e11684ce931f08a44c7497f8ce625fa503c5a7140d23ae10088ea8deb1bd469c49318ee62a82224c22908910d0e11683429237012449843fb83be0fea350c91b0d4118e6003863895371dac54d44539aca114c5bd4ae3847a1a624efc9df27592b162008bbe814f07a40f880a6927b0b3c49e49f98022457216fc2df13f20b7254cc3bb255910de21b8e0c94cb3c747579079033625b65968b2f12da2c72521d017157912a60868fb309520b6a4f4c4bb1f9d262675b8d9682c305840b28e0292db18cc974894f84122b8a4a4c2df05ba045476749278ede156cb47489d8076429241cc5af0d6e548a3f5c4af2bb50dee11a8d5306f51e863d08eed05fe0c0c7d047a19dda2b147cb46d99f2a4b7483a46b99c9638fc2578e448d333e5478c903d20fe221c83b42eb85d655422cbc9272305125678e90a11f2e245c842445f80e24b9221fc4951312497c77b4411815e2a0a1f4d4d509b906062ac8b66805b060401680c90baa0fa41f8c5092e59079686d959d14ca0e54521402d805a04e695480c8805b0324214813901921754314802d03021dd4710836e827303242ea882b008e004c93381810ede188c37f802d05060a1c00383e30c360d4423b85a11a720acc1b796a30b2227a43248411093214c4315829f1b92340c3a781392c0900b60c08509019200b40c082830baa18a40f280c90baa00b46da836907e1100e8ef925105490fc641583c58026013434c42f38ece0f241e2881503aa389a0f2cd63261615ac0ef8592805b06043b7828301921754933882b0646004c016842b0e4e493c3c582b30b2e0a92016c1810a1200b2098c6310c662aa2016c0c90baa499c19181810ab6561c41580470dfe0a1c6e4802d218e42fc7288f290f423e82016c1810ede03242ea92670646156cac38623000e45cc0f086b90506077c76781e5050e1bfc6e4882b0022111c38c8531005a0b941f1861b06a20da423b85dd0262198c3158139113a253c0578e8f0d163b6a09cc13905e6224c3298c7109da2a62179c80f10720bcc2768c2c85e72b7c572843508bd04e609c8a9909da2dcc1ca8c468303032495480c908065b0c14381810a0e2d7417981c52bae0fc467a85631b6a182460f42f396ba060427386d908060a0c1a8856d0e9e10fc4b68e8483031b64064840305060a1c2ea83510c5236d4933882b00261fac0e282f319da59fc0c042f3850e0714141861b22ce52ec11e82f31a6d1fae06485d5080618a430492672b260a1c2b68cf5037a07942ee46d98192100c15983bd0baa1fac36c86c90eae18a23f5c36916ba0c8c20180c92d860a0c14385d50c5236d44158609002625243f581c5030125b621f8b41047a19e45f642f3850e0714a5d843f05e63cbc25f90ce85e70bcc21f90ca830320ac24e8181008e3d4c891911b222a39bc3d08fc6929315b42b1894919e5100e20182b291f34eb4a9444959e5a25b47d14403800e100c2d090ba88071b6c47c80c90baa001c3118539077a243c324829f0c561dac145828306a212542018b3c91f303242ea8623000e14e41de890f0c921dac38c88f925be0a2c14183510646542436d85d50c46001c29c890f0c561dac21096a1167b4b7c30d83f10022379459e8c4c96bb4b7c0644b598a125a548b04b41887e430a4ebc9d716ba2d642788a92886f2d0421b4c019de63f0c2598fca97db2fb488a84b31ea52fbe21f8ea097db3d5c88c84ad22452f8e7af91330966449a151c2a304952f7688d911f0956444a5e1c01329992cf65878b3d09912efe06c8478976730e47d64b8387720b6a5bcd5372ad234a25bac1e322e5193e0038da10c9d2dc6184869096d31dbc93e4b47968e47122cbc1e30b2d2a6654c8a9e96cf150c65e4b5ba88638ba5a1c6f907192d060cf81a11d0d2cf60e59512964b04d419785ec95b714a44ed4a9996f22ba239bc7371b7110fe660843e8aab084c2ef4497892e132a29dc53b190a150c5ab453b8a7615545ad4a97842a070c7668d1e950f00d401f8df4949f17b46aa4a05816a02ec01548e7846a354c4734a01977e2f2c1ca8b2883032da45ba81808cff1a9c1a3867e93b707ac0f181bc869f225c09e8331021a0d3a431cd630656111a174c86305d22d9c1b8839d10c5123662b8c9907462d7a1c9d13507260e8456d423d891a2c9411e8c3293af34b427d84ef153125e62e688d4891b08f42468b248efb0c2496e40d981b21df24aed4010d19255e80382571c9923ee7398257205d23de1c98b3c91831d3c989855e88571d0c46042d19b12462a127c1111201032636880c882eb0e6c2748bd117860e5c5f74139a91a544a064c2d102ea1b6c47d86db02ea093c09c80c9050623dc15682a723d225744ab874f0856157a4aec3b70c4e1c644b285dc8a672e0c55b8bdf149e26bc5d9442b8a6610ac9c046b98d7213824abcbdd17b62f7c5c18a4f272e2f8247bc139049e0dba0bac24f027205d424ac2a706dd0b5e7e684af1fa905d612781390db605d48f4836e82eb1b6c127813901920b4414384310b9a1b5c36385f528ba181c0ba8d71050e517400384d905ae5354b4e970f092905d6064856d01921b1c36b813905a20a1c0ba8089009d0bd627b82f48abf33bcab544958eae001c14186270e32) (ReplayFast.packedGroup 6 0x42e07a93ff236622c41a881ad14065a342e3897501f203cc08583d10ed603cc07c81ad06a203d49ff91b31162280cb4685c712ea042c1e88777257650a4b508d93236622c4264835f06ca140428c8db68a034794b6e8d930c1a140486f845b1da5140625286670d1e226442e85011d8e116c868460da1da445c76c889d21c90f46501872f12ea1f9c4708986835b10bca5b82b11bbe03e407a82a912e209fc1dc860d004a1b3c9ff92b1055a1b6c1a98c49035a03cc06989a31d2a22c48d996dd1a8e52a418183d1064a2ac4a5e872292e30ac42178ddf0c1a009407a82888e472784616460d885e1b5436286cf0db652dc9ff80f301ea25c450b847918621d6439180551d2e146443c850b0c1a0ab461dcab101a5285e07a93ff12e20ac42178ddf296e285a4b8c2b1085e1b3c36d8353035a03cc2e682ad1b7625c41dd9453156235f24b8c2b1085e377ca5b844501ea54e436293ff12e1137e2d0899089bb137c98084dc98730ab403e49e186ca278455c4c2d985a2f3a619c3632771176e2ed92a4985b278473c4c1f99ee3614a2284551af5300e87290d308a2438a5f7c45729b9178e31385fd0bc61dac2bd87150db92fb6b7382b29793476488e4bc582265c2217cc55d27990b1617c82c4976318940644a01805a04e219fc33f04991e463c88a011d892e0e334868a834b07fc05781a493370aa405094b4927324e44cd401f8422007a2f4c5e922610566032815896f719dc789857a96ef13047a945ab9bbe16ac2e695391c2a14e44874b0b97d2187c5f549d59a7e17b225bcbe10c3e2f7a1c3c2a9070d128625084b722310b5e4ea82d71d952b8e378876f0e49280676e8ebc93d31f1c38b83ec93ab27a476548f7940227541cf88f695af57847d647e59a421f9256acd4b28fe283254ad1f506be0d5460143879a3e0a22148c6f11321028605082910c2a0e1a2d9c49b064116ae2d985ab0bf9278677e825513c12996b7191828c97192c7274347800e0d1c85d49df97ae48d45f849d5aaf62d22464d1851cd51e0e7398e1705ee38da2e3c51f19f9148e6678ce90576332208bc5c70f05028e08b80a30a4623224e9c1f902220e0233fc1cb0cfd25660e58959040a29c24dec1fd1a6125b69588bb092d7464c19d96ae92b3072c33f8ae691bb29bc538853714e9228622b844d1e951f967308e5908aa37aa387d37f0e1d11ce1ff84728fbf14dc4ea8c648e37344c6b646a58a9a114a34cc207041628a233fc20d13a5196e5c1896a8c53523454845d5814e2c4a2dbc69708ed0cd60a283348b2f2dec3e044538a6a31e21c4cc4509da2b5a0c0c18108a5039610593d701c90cae1c4832b12b1027613f8d1f013a2dda2cac20d1acd16062c08be70aa62fca2c0c5470b6d1596b918eb2892b051c93942df91ba10c20b5c83f00e20792016c2df0da20b7c01682af019217541e682a7076e12541a882870506001c1b6836b0aca188c29c92150bea4ffc21085a106f2160432592df2de6188c2ea861b000e20ac47c801100260b6c33f94bb08fa52a43f2847503e2276c271816b05ea57322b2c02d055e0b7c1db8d70805b00b436882de892b0b7c24a82af0852032224ac2df0da600b616f865f00590de631184d885bf0b7c00385f506f20edc3bb849506f20b7cb1e82a7064a48ac6aa92ab2b950de62fa865f05be001c15983bd06f21b2c24ac6bf16150de632f82b3077a17d42e682df000e0de431184d9238e0a7c21795ca86f30b7c192831d021a4b7c32f82b3077a17d42e682870506001c6da941b2b2618a4304890906f2125445343798c521dd471086a51ac64c2c4ef856b06f11586ad3958e89b707ac9c74495863a0c942b68cf511f216540db875b1a990fde28493da85bf0b7c003865f07ee0edc3bb8e5d0c461c54462801687ef0b7c2e98007092a188c38d853907ed125672e82de87ef001c72e82b30c461c544de42df8cbe0a1c30d8413000e0b7c1db877723760a9ca3d920303c60fdc31186270a721b7421785f5084610a423b84e70b02136433180890aca196c38484750fbe14647198a65086f096c70543f785be1ddc153828707ee280c39785f911c23314a0d95cb27fe568456a82551bd90fde16f92030eee51ec15382870c36139c044856d0e1210dc4b642df800e0acc1de82df0c46189c3b585390dba10bc2fa84d9053e572a16fc28705be0fdc0e287091b6a0acc1de828b0506001c24a8a030e5e17e423b941b09b61dd47108bc915622b8a26dc28b05062fba24ac2b3077a1b543628f0e87ef0b7c143828325be36d470f80070112450c1fb93132d9e2ac449543f78b9a277a16fc49512aa1cbc6da82b3050e0a0c26d859705be22844aa828b0b2e2ac434c8709140614c470f861b22ca0fdc11e89db2e5a0a942b08a9505ea31322cbc72f0d66165c9ed856d0ac633d4712936089b712544aa8a031c3e0acc143828325be50448b284310806165c55895a0892b0a1c14180070a0e14242b6856319ea2f14712849515625b3c67684da892b104c2148494978b33d42b18db5000e487c26dc5cd09b52dee1cd84f707252dce631832896cf0134af2456194aa2af41028bf317aa2f141cd8560926317dc49843fb83da0fea5aed3a30e110c5627383148c9f50cc3274adb800e2b6a0c0c54f03010e060508380829706140a543dd86d2)) (q (ReplayFast.packedGroup 6 0x498445841b18eb2009c0d8475985621d162fd80868e870a6c16147418aa6566a391c5312b351c7616588388cb715b4494433f8e921d043a2833e86771d0419d865a8e1b1ddc1b588c68d4f199ca10468f805a1a6a325c0070d3a348a1ddc077040e1d9c55383ba8c0b009c213930e8bc7009c21380868b7f016ca334555805a5752299c8e72a1914961b496ce8277009c09d412b82be12f420d812a89cb4a2c17844df9dea416479144978d6611ee75391430651101e27081ed800e1cb471241cb83960f22034c069050e101c03480b903da51942e780070da21a5423d83db17d911ee00386bf0da2173c1f683770b42179c235c0872b950e1e140888e86eb1d0423541ed83da07be00384de83db01a439581b3037202e420394650fee06ec29891ab016a02ec34792751bbe26448d6874906ea168c1c382b322ca07bc0f6829d131d0e1e034872b0376101c05c874f2356377c8d681b3037251943fb868f054e58f4b598bad0a661814b2791bc86eb01a493a840701721d3c34788d50bfa17940f6959f054e58f4b5986db11a614ca0f6c3532b960d4436d88d3092e14920d8d4651df101a603485cd0b9e46ac34785cd01f75b54144406980d21a3c20380070ed603ec3118bb10a7206c401685fd06a654aca3288c50bc61bbc0f641b1880e009ca2f800701f6188c29c868f17621dac203821103621b7401382a9029601a40f685af23ce192a0f6c623000e49d43538469246211dc2f2890f0a16450c27241b18ed6001c390871506ea070c0f688c481f71dac0348007051206c423d838704220aa407d869d0d2a512c44b8cf90aaa0ee413c86f11b5d15563688c9b04fe352460f8cd681f7264437886ed229203ea23dd59f054e58f436888971322202c376827e870f101ca3282890d1e001c159933b04ea0a5c14d853906ee17941c3869d0da225fc38e8d491d450e1e14482990ed646dc67f83868363101c013946500d20114013800708f6264439585a1036e06c4477447b80d2009c34e941080d31a3c20381c51bc2276c71287590f1e01a401396030e860a2467f83870da21e421c3d57f08f6268a034c759038a101c03486232e3e1c8c2d540698d1e013c3b587591c4a276c003828900d20844a5a8aa1246e44341c3870d19ae3c6a034c78f0d1e155436380688aab37841448cff0f1e1d6471289db0f220712034c04f0ed607142988e2513b63784003927506a21b4436d89911e361bc437585e70bca125c03488c10aaa16fa3c8c68f080e001cacf82b3267609d414b829b09b236ac38e85e515622d7423d8d772c091e3e34784070d3a0c945d8957f05121dacb1e89990d8e266c15985e51c091d660f68dbe8e471dac00387228e8700b42d5469b800e16844c9468fa846174434793ff0e86567c203869b05121d6415982972b951c7638e87170cda36ba3acd431003d1d0e2e880070ed61b449ff94230d1e499c391c5a1003e00b4392469b805a4b7c00f468f817620aa203c5fb080d19d615592aa892f53a424b4407880e18fe31280071a45101ea1186250da2101a31dc2811d9d101e3b691b7080e1d6431f95c30c7a18ec3c791b30c1b0ac40dc81b319e21fdcae544078562001c2fd85450be6021c4c895cb0d7e101a2f0c5d111a9114633a88a11e7a114479a450f8f22143a17bd0131ee20bdc7f645d5a436099a2e3caed191221d4627418d8b4e168ca3641118222063210fc4fb043d15a61388c2a89bb05ec9364407846a354c114869a87a306ec52441d7886a4a0a0adc76110ce4c8c0ea81d103ae056a1ddc365079107ce0a384f32719020e90a835d010506b60a384f32be506563af861f2c75063628183ff2c722dd423c411187fe1d0c3a88503298d03e664a901718ad0216a03972b0279009e01384271b2a03e401384272222369c2038085008a0ac4b0185cf12664ffc07a82ad064a30ea085c4bf057503e601382a913f503ce1b5807c80f7191423c402780f6009c9ff80f51872034a03dc2b1004e06b49ff80f500f61dac2e680c90c4624ac00385392e3e1b7203dc5cd0562009c9ff80f528360324ad04027804e001c07a82a925620ab42e693ff056201ec35f86cb01e61a74787941b1b3636c40ca40f38d961afc2e68351056235245588673077638842348eb91e1d01ee07c82a92562009c15682b105060d440d680f3140625d4397807b1a922ac408886b30652279c0f48025071e5b9203dc2b1035a0d4401385cd14065a3407c80f3063a0c94086807b133a506c3b583d080f70d440138325008a0c7408681ad12ea0ac42e68a0301f24aec00380f505524ac414193ff01e62dcc45385d5130e54c42d589d500f617d40c683790ad1009e1a881ad27fe03e407980f5116246cc6c9810b0b9e137495892bb0d7e37140f984791a8e178432080270a0354541a486730659009e07c80f30eb207e43a986410bc20d444c38977004e1fd41568d4883e71b2c35f82b12c1a14042e383b703e6366c55889930d2e27045878ac9289a187c2518dda8b8f26e47164501877623844dc8e1889bb46cc4588351077a4e9c7028bc50b8e13740fc960d0516008c1de85cf0d7e1b2c1f68de5053e0f6c4d686730691042e07a93ff236622c41a881ad01f225d4501968d0b8e1d4c280804528e2042a280d3ff257622c428081bd0ad914061a8872f1321) (q (ReplayFast.packedGroup 6 0xfccac3863108ce10cc94941618552279c5d38b4715920ac45558365175227b440a87ab040e53ec5cc8077077605bc0b08235028625ec5c64b4789ce5a5a4f3cac905620aa45558365175227b440c8873040e279c5a1c7871755279e1548ac905622aac1b28ba913da2064439821f1732008c4f38ba309e216c25a0ca650a152cfe1af8e98964b2c14b5b8b6a962b2cac1ca8bc086b70d6c5824b0d8ebe4ada57dc07706c63a22564c2ad05522e4a255c8bf2ba9032e25580cb2bda3d5a1bec17906f90f7e5e78a5117d22ae41ef8bb4958b050c0fc44ab81962f8c7ab84ab1eb12ace08f8f28874f3a7422d902c867b19ac1d3409381260cf2460c093118121d60498874954f024c57d45238126148a433c09310cd0f4604983d08c1b024c3064a49812629222d5c0930b552a2e0498b7a93d3024c4f4437981260de204ec0930139293e0498b469483024c5924a3d8126293a505c093141517b604985ec849f024c1274a17812635c2503c0931d152636049898c93f7024c78745ef812617ba4f8c09313e114de049853693d7024c74b49e781263362307c0930c1d273e04989ce93c7024c4f149e5812637f24dcc0931371274e0498e4e9367024c6f24441812611024c3c09313c925ae0498ee2922b024c4c34913812626ca26cc09309b1079e04981e69223024c48a47f781261fda354c0930d51201e0498806921b024c489475781261d5a485c09312212426049890a9203024c48448f38126240246bc09311e5025e04980968cdf024c337466d812619b2303c0930c0d233604988d6918b024c46648bf8126231245cc093117d19de04986768f73024c45c41138126044a3d2c0930f49177604985dc86ef024c1bb43ed81260fb22bdc0930af507e604981f88ea70a7cafa44eb91be13ac27c84f3194d13ae2758b0c892b29dc6438c4f15da320c46f84948987024c0d78ce3036a079a115c0930456345a238c4c30f7111b604995270cdd0fa61cc8f288677081497643399292490a0b0c207266905260b09554822b41b4acc40f38e0a2b0206ec093021a0c4c19d89730dae1b6c115875301e60454308874301ba2c54026847708e205240f0890a8293024c30883390292274a19cc0930626077c1e582b31946523c4fc827e81bb024c08a810d06260cec4b987430dae1d4c06e81df03c20f2c159948f011103760868313067625cc08a87430dae1d4c07986db01ba11b4237843102920d4c8a3411581261b5c18985dd1e2e1bc408a414986720cdca6b90d8822b024c189810d0676052478b896b16f5037604983130dae1d4c0798281021a0cec4b986db045618443a191e705660dac0e39147022a0d4c06e847107d224324b9c0930cba3c2a3a9c09304e20a6c78b40f38126009c03e923d01e60f2c08a875288e311c406c804d0861243e3408322918f5b3c8a042d380260b4c6b4452b860e00f4295444b97de441422591208c7b18f49d38df28f7313047ab47b78ba2179421085fc8e8b17444154629853e4aaa288cac107462a320d5c63d121e1442073c1ff03561edc3dc87ab0f32039c0b4442d840a58cc9c643bd98d6187c63443b992e60a221dbd359120d024e04994231a86024c21683b6857b231ca8d862882530ac43a295ca8127350c04983b9077a0edc094865f05790ede66e82571aa504a61de83b7004e0aca049c0a90252024a4f0d4371759276e2f38d4e8e1f016c013923c85a31c3c16849c589ae27124eac51919fd271673b80212d0926f65b28397167d26b67298e7f0e0a39f24d5c1471825223eaf38a8a895b08141048a40874f362c1d340cb911e032c26284ad225516ee4e189c5062a130c8994037833600dc07f866906e63564097407f804e01fa08bc1170b7526767a68a3c88771f6c3f886690875266e5bb8f36913b0ed4a0a91ae867b0cf44f54031913a3bcc0188e169333234c46f498f8a922bb24bdc3690651256643d8ee680f3106403c49399b3e20ac00880131d3524ae2e293fb1099027e04f80d908890406080830b287a461203cc15f097e3414186807892371c1434645bd8b6a16f23aac129123505260a489aa8e8718443a144dd8a7e13723a8c7551271007600e892a87f707ac1fd433b8ea20cea33fc05f2105061e0c38d3a8aff25642bf867e8703080c4de4115822a0e024bbc027010d25d6a3e887110fe2d024b8c0071ddd17be2e785ee927b2d3c90a422d845a24f21a7d68b16f10a4e149834e92670efc68c45bd8b7a281a495c00f158924860038b4290c7459c431490f8bca35e2477c507199907de00381f68a6f173c72045138dca14dc28947b38aba1eca463c1fd03fe080451148c18bea25ea45dc81f0b75229e103839f2bee2482450c0ed236a195a44ec033007a380a44cc36d0565223e0658be290eb18f445d439387262aca433d5851b46015c02c898c907308d46a9943300be018c4c647919bde396c2278e668f1f0dcc13547478ee61b72291d3212b860dda0d8c09b005504a66a9812901ea337412b8d428253519409485fb2c1d04a63a3828703621e3c6e087550152366c0948d4323ca1b74020852310521f4c8c082e527e9148e1db807d1b9e52ac25d85228f1f354c11a813b0db6572a0d8c6d10362009c66841b18da2334491580270362021c0168289036a06bc3fb85fb28c906c614182810362) (ReplayFast.packedGroup 6 0x36cc23981d924ee0fbc51341d9806e15b439081d883b700dc2eb8d270aea15bc0e29159284a5a9c0098015008e370c66f815f2cc236f433889392e525164b5d847315f9076622a8dca839f00dc9308d9c820f19ac083828481c318241f6403781c2374468081db006e073c6de81d91b3a131caca8d26839f12bc25284b3039d00de01b81d91b3900de0ed8dd1006e372c0708d011a8a16646de844d1b661464a1785b52462349c48b8d0508261f4441384ff0aee11346d9942f0b6a361a27fc44d1b6650bc2d6851923aa041406a89c52c4e370c4c694ab09fe337a2ccc0412cd624ac1848d908aef064c0dd8d271b221c144328d6f2e2211346d944ff889a36cc14ac0f50c9d076e01b8dcb1b8e076422b8d9c83b30384a0c8d00839f36746e191691a4d038601b8dcb01c211746e340e19ba200dc6e580e108b63672070c0e11b7a24e422a8db281c3116c6ce94251b861294b35884d0fa63514b3e8d90806f0a1c6808d911ba215dc2cc802d2552351414181cf006e59f43e888270f9220d42b88d5d1b3a349cb3d84bb295603846d98cdf1b7a182c8bf94a8806f37442cc802d25523514b3e87c9108a0c241418d9d03b259ac2278d5d1a4e36f46d980372e2235ba0e7d67d0f922114141802d039e36740ec844f2cd615c46ae8dbd1b6619e428c9711187a0dcc6b741d9906a1dfc2578d5d1b8636f4b3d8db30c1652a44e2917f1b5a014c66f41cf839e12ec6ce41cf823659f43e8885d050615cc2b78d9d09fe59f43e487cf10f61f4441387db061200e42e481cf03b2076ca558f650d1a167c6ae808f1d820a541ce8167264e02c214ac7db0e76073c0ed808f04da3b041ce80b101da1e4c8e88255052916660168287255211666808dc708b236722bbcdd1050e15dc14180e31a0235746a28d91011e17241fe92df1a4d15de15880c91a8a009c6bf825b19bd14d628287750fcd105e37d87fc80a715d42b98053082e0fe228ac4fb09de2c02233caf706ca3162129c29f0bb906f63e08bcf17820e5c5f541a5850237540de416191a227f422a845b094a4352048caab012205840488aab0046094c0d2835d171a1acc40341a59752094c0d281dd04362e9c3b2809106a2567c5908151148e2aac3478b99015e4b6a0d2c091034a2aaa129c77701220d44a3d8bab06a22aac5908e2306ba2e145c68805171e480c5d38253056a200a0d2c363170905861b28b92812305845d38151148e2aac0d28b9900e613ec0438e6d034a05445cc8161174e291c555807302b62eac0488b9309f607cc9e38ba9010e08140118467171a4eac3d68799233e2e842a2887488cf0dac72141f380e6081443788710f561e640b781d5067506960488b93034a2c842338161174e02445c98777042605440f98bab2dd62e9429a8aab2b3e0dac5c68145148e01c43b2871122a63b44b9d80c70152046c5d18ba11c4a5aa20f9c161174e05445238aab040a1d842a6858910de21c43d5879900e24554b9d919f01da02a45d18ba103aa5aa40b3811b1c4906960a88a4702c22e9c0488b93155606940388f20834b2aac0a88a470a9e08143cc887123ee119a0b0caab02a2291c0488b932de62e6403981610a0a2e8c0f987ad0f3221fc7908b2124ea2eac157840b175105860a88a4701222e4cb798b99155601cc10d8599175206945d5861f02c22e8c0f985770f590696a40853104362aac0a88a4703ba49d449f8b8516422e9408f8f2102f61e543da81a482c305445238aab00e6187c0b08b21061f3c843cd851482c3187c0488b93290214c41878ba50dca145440781608a2b224c32941618d6205445238aab00e608143d7879b0676074c0ea851502ce11f408d8406812305445238aab040a02441e088151032204c3d5879b10fa05843ba86e3173201cc0f98ba30a0a03a40578b21042a49d417c85990c491b8e0b08151148e2aac10280910782204c43e88190dc614c4b1246e38dc62c840a887bd148d1b8e2848775042a49d417c8d150c4b2eac5d286e3175105865558151174e254c5cc8023005a05845d5876b0b421ccc39441618fba02460488b85073e0e8459080691755024631288190f3620543d583bf02a2291c555820501222ea43cf8ba702c221045cc807301da13940ea80a902ce046c0cd8b21042a495a420c79f174e14241df81610eea008c8b981df2a224d9c23b479f81222ea4312881910e605445238aab040a254c9328b990a6200b4b058b4281232aac0488ba712a617ec5cc40918c4a20543d583bf02a2291c55581610f3e2eac1d18b21042a34545cc81f301222e8a3cfc69d13fd18961df8151148e2aac10289ed0792466c5d48763174e2eac93a816116421bc41cf862513262e123a3c3530d5a1d1a233c2af1751087e0f3879e82c32e4c5c79549072e49d45d5415185622b241548aab1752081c1b289ed102a20643d5887302a22e6410f81ad174e49dc5d1415185522b24555836529f62e9c2d882a908ce53ec5d38ac9077e05841b78aab06ca0ac45d4802309ce13c45d18a8f02a223c45d04151804e5aa44e695ad02a20f0a233c2a908ce4f9c56482b115560d945d489ed103221cc3b3820729f628445d38e9f0b15119e0b08ac905620aa45558365175227b440c884110e61d9c10394fb174e162c45984e709e214c45d195ff29ea284435e91771742)))) (q (q (ReplayFast.packedGroup 6 0x139c00387210a622404460862b11ca0224aae8709178e277a1a2c32915610c861fc8e9085fb197c38f8719117e001c390837906421c64480850900d200b4315861b2bd60154aa6808905fa3c72190c71f0e3222fc32f95d485ff262414b8c2a85fb522ca8989f685eb0bfc17e8f56808f011c34a8db484a31bdc379847682ff25ec0a9817f078656b20d8c60b1a39034e5148b0715c245d457c404d80c619d42eb80630286034c128804d15722fa45ed82f502ae2f9427992ab05160a9c0a88bcf085a2942026c063228245bc0d883210a6a034c0a781b1009a45bc1a985e11cf10c8606981b1009a07c40f082f502ae142c2f0844b0b4e235217ac063228109460d8804d00c645bc19083412281034e0d8804d00c645bc2f392ab04a20d141a083f7054e0c7c2f3806304a2053c0ab92ab051606c48b7804d1e3a175c0a1822905ea12242bc8121090e034c593448982a2117a243c5b117e225141548a5485eb3c7455c8abd05ea122429884870852272a22fcbe517ce2ae45f48a510eca13c422f41b1809a018c8b785e70c5209442e983410635034e5028e24809b179c031825125560a7c67c810922de07c40f0822905520aac2aa80d30d9611cc0d88c63009a3ab20d8ca051491034e03185e725560aa41558555045207840f8916f021209441a081b12862034c75641b18092281418e88cc81a704240318229036250c48b780630bce4aac15482ab0aaa034a305c41328122aea2ebc2e500c64aac14f85d30bce09441a0916f1f0d174e2f382290bdd170e0208a86807f00fc01e8fbe8b7753c42cec0891e5113be58884ef1631166e07a87f68b330b943c243798c4e280c1bc44a5a9f600b2250c4a1222a12948914585a74e2d6a2bbc7ed1f8515d68628703218515ce55f861f158115c610688a084eb09d4159456f9d0e3cdc22d8f5489ff084c9be44fd8d123d5a0b8c17106450cce11b88a30e720cca25ec6690082212a239c6bf13720022238c03b006a01046f343f988e211cc5494343a2421c14891427b8bce17341a140e1a226447c2598f50806f1974330800706a217cc2fb84bd11d200dc15580e107f2197400388e90cc224344be897281c30d4415782ab2a462ac201bc65d000e12f447486610af617dc2f9835109fa0aac01b8a1504f64c3201bc5f306a201a432f86610cba17dc25e80070af618d427e84ff05563ba48e2800f00321974330857b0be617dc15880070556285430986350bf6021c32f828922b62994306803725f61b3c46980e089ff12c45458ea7051113f61a882b10bf6021c2f982ab049a572a25ec2b10bf6021c33083510e921acc1558cc52b95128e0a394ec86fb0ad41be448994862ad2243c4b9098a429a239c121024e2ada238c12102462ca222ec02d0511116602b805914791146aa086568897273c265443d859e0c8a20cc1b50ea90fe6126893d14290fbe301878e83e707cc2c243db8af618d44f541db9e86076c20d84191e650f5622b8fc6836301240d84391806656a2197c0bb009d0c5673987031ce10a162258c0283b737fc20a8e0083b30124086837b2b65073e27393ca833b173c45f85fc82cb006c479410f800e0e42083c28b00460f6a070c8df2a950006000889c812b00043c6408180021cf202ec5171225014e7d58451060e5b7a01bc32511ce149a00ac315138616ec2388f5e8013173c336832c800b02e42b64001833a35140008cdf0012001425e841b02be0382000c00100ba122c00a400980120012000c0011b5900260048d27002a01240298037036a55a2029c015000e043c0248001012a00ac0308dac806f00540248037035e55a201bc015006e19c490f8007009207e4b91832e8013349c040841b1a8a00246d4881f108a20d401b85cf00a6059400a8049000215d42b88573000e36f46d68d7f0912121c08385e50632002c2cf86631ade0fec21e832d1936185c6d9400980a602040b28015006e128c004408199be073c0008dad084e02020e7c02719bd020666f8001270a01746d64053802a012400080530826106c6d68cdf00ba009c04040539a8a01040298dbc81c315cc2b788211b51014e2b9856f094613f42b8857310ae216c4228825090e16741f34009896a360ca348dd8800300dc00480010ce2372c32f8047808e014c0038468808f5b6470f804680a71c541f6404788d2173c070832c800300046de4009800236f40298009006e19c46ce844d1b660054013864f013600246ce80070086011c1f980370d961afcb969505137211dc0e74053808e002400080371b3a370c6de8cdf0b86113433880531b661dfc40f94ad08ae349c1608dc6801300dca13801480030004002c015006e509c6ce40018aea15c42b9819d094610540008489090e001400440018aea15cc42388490f0220941ea83f90b360002004c0090b3a1f0c1fc41cf8ae615bc64685730ade0f94653419d9b86011e3678036802b340400a803708b6372c2e980470e42113c6d9865f2835011e00a83e308b1005601b8d9d0bae2cec0e78d01006e367469381db002a5a9c6808dc7033a15d42b9804703b22d8c281968083b334046e3803708ba5a046e594052aee00b2023c19d006e175c2b78a9d1056011c66f815f0852370a00ac0370bae349c2ba9159284a5a9c0098015008e370c66f815f2cc236f4338893928b2) (ReplayFast.packedGroup 6 0x20444008c69072a0acc02a876b11c25ccc36f837c8bb716a41e7c3cf03c21dc490182ad0d3a1a3c2d983290e1a1ba49f38b408b530a2c0a885a88b7f2c1c10392788b531a7434781748b370d9458345999962254c6444575827213741a344ef919e13bc45e8966895b3b0cb97447995ba176c56941398cbe04e21c2c337070911be4df8a8b141106866f781a11cdd110e58e8b2f146a579c59641398272280221bc085011104e60d782b10271109e3b586b10b4215ec20cc5172afd102655e835d176d0e0655f835d17710c5610b802d03dd092e1d28ab284730e042564175890e01a43b5957f13221cac37486f102e9084e21b8c0082eb08e43979425004a0d4c1538175274e58341098297051250cc6d085992ce20c9446b857511b6593c8df4213804a084a0bac175081108e629a8a0e8427571c50641759ab6262206bc08913023c72064c2711b2d017e18a8e6e80b316a403b80751451014e90a87730e3a043c47040478496017c23c4025804a010c4bb842f008e47a40138d0f20da01fc15980d7017a01644c693d8804b009c8368977084e10bc02391e9004e0acc9d3805300b61d4c012844508861bdc3ba8986804b009477d4053804a4ffc8d98977084e10bc02391e9004e0acc9d388fd22d65a541524047804a011c02193ff00a6181408a82130b3624dc0d9828480a7014c2fc897680a7011c021802705020acc02985bf178654ac49d4053804e011c9ff8115016a01a415980430c0a4e9c1408007085e343c9fc807d00fe035c636864300b21d2c3239545128632e420c898d275a553c02981751e0d011e01380250bc6343c0234025804e00b49ff80c90049011e013808727fe22c48d98027000e10bc30385b50d5a51fc836970d29521114b4f93a725620acc0238777233a15ec23782391229181e9ff91b30bf217d491982888473084c2b640478bf20dac359870d06920ca43398238804b377c09d80252baa011c3b586af0db913fe10984ff010a3b322eac4e723d9171e05d80b507b916ce1b684868b4753041344575809a231a2afc00f0032090c29344f1a7ce18f216ac5b505aa09fa26ec1af0059130ea2c85b2894b265c4ca434791aa572a161cd4d05b906be1618007035e181c34681af0562285a161c1af0da206bc1588a17035e173403485f50d8e12944e9862b068e0ac40448f2913ee186c156954d05850d1e0d786c70b9a17d44e9862b094a0d1c29882b10c0e001c23b80690506186c15686f51ba50b0e947948a835f0aa400382c30b6a18240d780270b9a572c215d2ab287e25b21bcc5f50bdd0b0e16182b100490b0e311837905620aa426180070856145c16144c38c46001c2e685f509b112a636286d513f5128e3738860892b15643de42fdae7e3c8217ac72505fa1c9a175c2f505d511b6278846c88d307fc057862488bf14242c94305a4060a4e109818512a202140e04267a54a530494d4125824a075438841b589ba1cd425141af88d224020acc559298a0e8c9a2413d860a1a82099cca3124104262ba90c6819f5acc06e84a8810b1b440da8049019e58f448480f10db6501c09e972b105a200c04294eb03760424024874482130d441338b031356157c22f40cf8db6001c26186b5036a06bc2cd80850db653ac0dd804902360d44067814303e2042448483692832056421888d306a6237c2ea85c6819f1b1c02486b5036a06bc2cd80850db653ac00381bb03f2025c24a8293036a06bc0fc8007009204cc29480cf05651256363882d0b4616bc2fa85e7243e583c3df846504ce0dbc24a88c519c5130e3968007036a012458980972d32130ca0346b5836a012418c80692dda1b0c484829386de19fc14944a189422f72042c6db00921ad404286db0d6a001c02486b12e46130ca8246b5809220b400381b50d6a242444b82af06de1acc23285f30cfd1ad615881af036a1e9436d828729d606bc0da86b50bf64b8c4f889988d6b001c0dd80490d6a5c8c26146b58d6a0fac5e446b5a83210c2350cdf11cbe3a0226fc2890cbe03220bac17503790bce1b282f2894713b4251415582aa38ea049c1e901250eee1b283ba85eb0bd426f45bd8d6a16f204cc01101310e46020839085a7008416946938cba1d0a00ec01b00390fee02483fa8b2f0b942cb468d8bf22302179c20705e519e61b088a68ceb0d446a4432b800e0caa2dcc0b90b7119ae30f85531c1e4a3a331d53d207e1aec35b86a08cc31d848e642b9ac9e5942060d2c101d2074c06180c100de0dfc9e9826d05724dba32bc0bb11ce06d448444d183060b1c45741c99abe07244a044b389661342327c1072bc518a62d689b905d902660108099127517262e485c52249189630f8b0c822b03d408a46158dce196216fd17705bd184630886150bb9185e28289f48c1b14149ec460b84e20a222efc9b51dca3cfc25f90fa88e31c942b6403988e2010401c8eba88e32eec7d6402f88e20f4c709802f1d19175e0088019112e177a2bcc02723cd12769c78271198d11b6236849c89e353e408944ab8ec65ab441e4479a7ce17ac23c448980b601fa22cc45900fd0526aaa8149159d121e01685cd11aa112e4bb95ca87f30104360425984b21a4c71e43f78e321c7c1bc82b109550de6003871f0e420de43118627093d0de6141871929f623e4313862305620bf403495eb2a9a)) (q (ReplayFast.packedGroup 6 0x46338a81160a2f9c1b0808322ea3272041cb050002319c5f38361005a1d9c54081cb102a1f5c1388d97046a01c412f405d8a0e57fa02acc87005a000463387671502082c118891d01223274064823507762c12000c103000201540728b6b00ba00b404193991965020e145800101ca02540668c1705160db41df8ae10d1e021c02c8082812b0154044805d00020efc57080e516d62f9c08f80951c463c7204ac11f06a20dac60b81450129039602e83bf15c200b408180c50c6601c42b8405d80022a0401683bf15c20a9c048863300aa28fc02e8a850aa208e442c405d80ba1bc407285b31325039602e86f100aa294471180d702721b444c8405d820601540008a81077e2b84016805d0d1e08ec53b40cd86da0f3a02eca63147e02244c083e914a10156034805500022a0401683bf15c20a9c048863304121b845424055877e2b840168055054e024406296e72d661d941028071135e4bf4388853100d20a4c60d93d11829015600083bf15c200b415396b3012226bc60b4001805a000402a80cd150a040c02e963d17d618cc06283bf15c20cec3c991d1114608d43cb87ab040a388c4d781ad1836240c65540cd80aa5acc1f882a70122480c1a8802d0ebe01640668a5d046e097c3eb888d236103361538091077e2b8410280c501da0244016879b11261fa202ad2c700a90176b798c8a80ab017402a96f316ad01561df8ae100aa2604039805d08262cac0438e2311ea47a202ec02d077e2b84000805500ba1d7c4c08205023e5bcc5ed9623020501765b7811f17d50156901808900020efc570802d06a201540a2805d150a251c15387a701224744319918e80bb3ca40a2805d012b251c3d391d10ff20ccc081405d947e0e94528405586d62ccc60d824b1769000610d83bf15c21ddc016927503ba0224901813906d6467415380910a5e0254794805500022ccc0578a5c800304e40038145135e28fc52881fd032e0e640008a63019a1bc4405805d14fd02564c089af164501567948055147e294452e8399046e298c74182810671015610280c501d61e4c8e891ff04c6252492189af16662fec1cc8bb4805b073c3bb809501ca2fa402a8a83005a2db40ff8007160e388c2cc807102720dac0a58c19196a1ba40a286ef122652fc28b87ad0f3216a204ac02d16da32bc0bd81cf01ca2fa402a8a8303fe2c1c4fb8e230b3201c41b58c19028a0ecc04a80c50205052e0728be9005a2db41d285bb160d040e153809081cb0154541802d16da07fc0728cb1020631a41b6814b196a1a7418a8b0706fa16cc6448c190e5613ec1ae853103e5052e0728cb100aa2a0c0818c69005a2db41538091018a052a072c055160e03949638c68805b2c1c0a8802d1912056c6588b0700aa2a0c90182a706a20244062833b0f2e1e4c3fd91d12d6606a460c415b960e1ddc0348cb5005a322402a8a8300e6056c1a8947a805b2c1c02a82f5062200b4658877b0ba90c4602a8a83040a00b4658877b00e20a9c04880c501da1e5c3d5920306a208540b692a7023632a4454850302221ac42368406805b05440168c9f00aa2a0c1028071233e1e4c3cc880110e20ed42c485312dce58f45f4836b09fe01a41498c19188232d41888cae876b1d8420842f581ca31a2016c02d039f040c634402dac7a2fa402a802d1506081400382a7012203140388e2301da1e5c3cc87fb10e2198465a96b3084e3064a968ca883530514199415198d20154072414b80aa4e4c541410380aa0bd206ac7610a9a040a02ac2ad00aa53ec06a8c69160e05445f4836119624a1465a814b287632ba0a8c0d50422009c00385b881ab054406a8b6d035232c42a788b2835353ec02acc8900aa32d40a882ad18d2226c6588b07040e1d8c1e488150f5606b493b8ca882a3166c06ac2ad18d1015658382ad18d20d945838c8900aa139c2c94055855a31a402a85b1196101563b781cf00aa32241568c690b7e2db4583820702a20ed45b488790a6232bc0bd80d5193e18dc066843529fe4ce46208145028e1bc460c8a991951035643c967916d21dbc02a81a901aa0f0468489eb0d921a7419243c1827655da06ac0d504320f4455380452aed073e64482ad18d216fc5b68be929ca32c41e0876f039d0f061cf8b07040e0f0440a87ab15f516fe583927512a632c22ccc08913ee3c722c9c4fb2d2e32c217acb0701cb0d9417a8b6d01ca32c444d841180d232d2072c59905ea2db4541807106ca082c93a8cb50ec60f2440a88190f561e6c407816f0b7e139c64f80e503a603140489275196a0854b5d859322ca32bc2988433253103961b28a8304160bd45b69275196a1d8c1e488190f3601c420880e48b330bd45b68a8300e20d940ea88ed196249d44b78cb485eb2a0c05782f488232a0c20885bf0b32327a2dfc20b00e2467a2ccc36504162db493a8cb50ec60f2440a87ab042a02a4038800726a632bc2cc8397074231045f49257030602fc08d813501b22b144a3459984161d8c1e48819101e150437293b108aa4f7c4b742f586ca2a0c10585990b7e1e6440b92a507820f2465a8395073e1d746208be90d3a1bc4571813905e916fe541807101d116660388365196216643b480e503aa031406392730122327cb178b0e8b532a0c8cf8c9e86fb16a41be85db18d10df61df80690cc62db462083950b7e) (q (ReplayFast.packedGroup 6 0x26636880130566009c0028e430d9e426c0728099009e4854082817524c23c740af83932a3e3fea0bac0130566039400284dd02b70fb401386d10d9e10c42f48a0c820b1b4426e80070d7e1b2c34b85b7045626e40778a0c800b004c15980e529f61374003804f0d7e1b2c558869d0d2e16dc11589b901de0a1400291b281df506414440998132039600982b30b9e009c36883468133001c00982b3009e1afc36585cf0bea1374a7d86f905b20fb404c8673228a557c115847715421a746b189b9051206042b394192ae502661c5838d05021a4c0ef8578809f004c35f86cb0da21b3c2e79515009e17d4a91867308ee26e404c80e505663024077936703d210ac19440ef93c624f40a7834c81cb1afc36886cb01ca0ec41a640e58d7e1b2c368893d2376077c9b340998d961afc3689515009e004c2fa95230ce611dc4dc822b0d9e5b442e7869d05920c5c2618099042e5b9c8dd92c70002077c0f0845d05da0ca40c0892527f2039473a8e0881cb4d3c84e409980261afc368804f2a2a1b3c2e782b3004e10ac0bf404f8da21afca8a80130d96173c4bb88d5069a078402786d10b9e23542fe84b10d9606744bf86f12dd9013e8dd817f0565004e35f86d10b9e03940ad801312ee235415484b1069a0a9c0f882a5070e09cc13885271936508c0274013820a506414580230bea173c36880e502b60fb431a86cf01de047c08286bf0abe122c04c83790026012452982de82b7041c14f8e468133039408286d10d9e1afc2af848b0b9e0a2c01185f501de0fb431a811f06f20f742e380212a6e02645298d570861047e06f9160820b039408284dd0ce608ac14441058da2137435f8349053e1aa414440ef8516008c35f86cb0da2173c23989b9053e1402072c28b0046173c08f80e50df20fb4083829b24210396012811f0da20aa436580e5053e1aa48a0866d00360b8c2e9845d0a660c6a072c5cf0d7e0a2c011811f0bea1b2c36886cf01de07c406f829905420fb433685ef0c6a04142708eab01c90416154845d08060642077c6d10d9e0a9c2e786bf0516008c08f85f501de0aa40ba85ef0f8e2ac414d86712136390c0ad864908ba0644210956328963c74253810483231b3ca13843082b7173c35f828b0046047c2fa80ef02ea1f1c33886cf02aa056cb5041758516008c34b85b70456190a0adc11f0d9e0a9c2e786bf0516008c2fa80ef0da20aa42f7970115620a6c249845d140a08f483c41518da21b3c72184a700b1047e36889770b9e0d1a082c15f01a5040e36895cb0556276a077c695020e0dda075c5c5199500fe01f8ef081cb4fdc18d40c1820a475204bc0c101ca025c08f40e58b4e039403480ef01d60b82077c0e50b4e1734abf837501de01a44ed82ab05520a5c04a82890826040ca199140812f173414b82a90b4e0394abf837501de025c0a8818d0b9a0a24395957f0ba201a40668edf297608743b781370b1e242c26585f917b5054603480ea812f45bc2e682970512169c072957f06ea03bc2f3867f00d203ac04b81f92afe05440c8411f8b4e03942e6957f06ea03bc2f380692556485400d806305c20d2c08f8a4f02a31bbc72b411f8b9a039495585a5003209fc144872b01ee047a077c5e700d20a9c59e92ab242a293c00d806307964dda060c0c1063a0c8c03480eb0b9a1cac07285a501de047c0a5c2972a1a0a2208fd2ab003220e498f40efa2de03ba081c5a70b4a08a41a5804d08ee236a060c0e5294e17341ba85a700d203ac170864b0d0a1a6c06040ef8bce19fc1548a3d255503ae2e680130042006c9558cf9055202f414440e58b9a16942f386f11535033620980830bc2104c4bb8413010603346ad878927ce019c2f881571bbe1cac04a86db2d3250bc49a40cd8826020c3b58ddf0bce08a446986db0d8a0304072800f003655fc54d80cd177e1bc44f189da81cb4aac066c4130106234c36d809481831b6c03483251aaa4aac04ac2a902e9020e04184130bee2592041c0070a8a17cc3b680830c720246003854507d9020e2d785b50b4e136202ac05500d2020a02ac055187e00046338a81196609a440c879b160a024404a800118ce2a0402a8c3f196609a440888010dce34d4041820b005a4f4c15a80c1019a1a0419180850639033630f8bf68183015461f8cb3000234d46338a8104d2204440093d3056a025440a87ab010600b4060811b019a2c148a18525182e0d6c0a28946819b30fc134881310fa1c8a060cc67150209a4408880127a60ad4409887d0dce00b40e28531121e484a04acb0517ce00046338a8100aa30fc6598d3513de27cc0168269102e21fc408880110321e6c37387670416187c3f48bf7251e1a1c341862d0c5e03043e280ab0fc609b41bf809183a64d2a041c02d1502000402a8c3f16d61a8c04180af17ce319c94888190f7605e4540820b0346047c58240838002319c0168055187e2a045b5929110321eec04187e11965020e0008c67005a015461f8a8116d64a4440c87bb02f21a8c3b5869d27c214c4b4780ee80ab000402a80830122025465986f109ba264a04aca8118ce00b46b58b6a8123020c58280011502319c01680691966199430f8767102a204440b87fb23a221fc04a87e92c7619442478091193a1ce415a82c71b2e305c11a8334812b098c13891ff0121020e00082b3005a) (ReplayFast.packedGroup 6 0x3aec0248179210a3eb412d82551cb6122480a417982ea056c75d94611e6e0014873817506e205e486f918b06d250720bccfad1a0a1f3c43d9185215d05d68318373215d056e131894c82a35074b9582da8253197c4aa41038cbe16aa065c12309f902760228d5500fd01eeb9784ad21ce12fc79b4015854e0abc04e87772376078406583290bce001438684e7002a25dcb738217240601ec46a95d5012e0c9438482b9088639447398e031ce21c140cd819f17ea2fcc8a98a588197485404e844b002b02740658803054e485400a813b2b95005604e82170bf613743bb800500f65b9c901805f0e5e11c400a40cb8196027400285fb0eee5b9c10b920300f6017c26e81030002283c4944103a83a1c34283849a8197027400283150bf217d43bb91bb03be5b9c10b920300f6017c00386f9071e36042fd865b000102761568139013a0a2402f800500f61b6c1b5836d019617ec08180a902720a9c00a853103de5bcc5c580010bbe3c942b9861f0e02295c8aa8bf0813b017c00280cb0bf6001c308847700f61b6c153813903de0db41b583cb002a069404e4015802a000204ec001099624940e396af09220272081d4bb038e0396265800081970ab41b6836b0db601ec002805f0196071c26582af0001033e1c8918081970ab41b6807b000a52ec15c82af12ee1b6c02f8001095a396a04cd5e918b501ee002807b06da58f418e810d2a1a001403d836d054e1ddc8dd81df063a043410b800701321c34501921511e619dc9b3847708d50266002807b06da0a9c18e963d258e017c04c82830196264c77540cb870654dc986409986da04ec157821705121174048c5cd068d01ee048805f027201ec1538437051237348d94091adce022203dc0cf0111017e157805f02720a9c03d405f854e0244a1882ad00f61b4436d836b06da017ca5d81c70196000202fc07b06d6485404886d10e560db444f93ff055a2e2c02f896104ae258a03dd3ff000a01ec9ff85d10131035e06b80e51eae0c246fa40e5860e0c2c70e40d79e5224b41868e108123024436d86d1027250c43bb85d1227647a41448611054e0f2c0d28a0e81234ffc2e882af01220266214834681230a9c002807b8e1a55c2027c47915ed005e139893a80270064008807e800b00142fd96a70d7e00142fd89770562001c2e786cb0cba17cc2be80130da21b3c15782ab117218d429b80910cbe04a40818ee9151e3694469828902a202a401b898b05d21292009cc9b0205002617c8088800b1b44009804f000a0ab4b73920301ae002400b8acb153a28bc58b8aaf06aa102434e93991631005e00480d70d96001436891bb03be480cb7382ad000e013c340801706ba0d8c6108b35176e1a742db8c2300024d9c3af8bfd02f20e7430a40178012035c36580050da246ec0f092030026013c90a86cf0b9e17f44ee89770da21b3c1ae8c0b183a13cc47f40098d9e004c3688005055a480c36591bb001225dc0f0804f242a00040ad88fe80130014156800100f617d400b80d70d96001436891bb03c6077c0fd80132dce0ab4003804f0d7e1a0427b809901ca0024315955c81cb26e49b3819109ee0d740728b39146e4e5c58f40e5acba30444918bf881331a041ae8363166e30941c089230b6e4d9c5ff407b89ba17d400b80d70d96001436891bb03f60ab4003804f0d7e173c34d8377000218ac27b955d06c60e0200bc0d70d96001436891bb03c607849018013055a001c02786cf0b9e039403580872c0617d433e807b000205fc04c801702e905fe00280130da20ab42e786cb2dce480c8dd81fb03be078c072808700021b3c02780d700d6580c0f0867d00f6065c0bf407b800e28c45668355157e1a7403d8b1b161e230c57f40e58026013c90a80e50da21b3c47f41978a9617d400386bf0d96173c3b2965d0b0e21bc4298197143e28ac1aa881d07ea287423e8a2d0c521fd20cbc5f50d96579c6fc8aa90c5611cc8b0417f9432223c54f40e58da200149018013055a001c0bf809901ca17d400b800102ea2c3a072c00502fe346a04cc6cb000a1b448dd81e303be07ec90180132dce0ab400386bf0b9e16b43ab89b926ce06440728523161e14c404c40e5800e0394298852c832319048b0417f81ae1b2c00286d1237607840ef81fb00265b9c1568007009e1afc36785cf13ba138c27085fd0aaa10841ff8671045611dc4dc9367283a05fc0ce81910d36148c2988099157e0d5456641919606065c1b98191215d06768319065089a41a20cbd049032312d4072417f95862b64510915f1549035e36580050da246ec0f081df2406004cb7382ad000e013c90a86bf0d9e1a0484d80d70d3a00040ad84dd0b6e26e49b3817f09c610845064181963201c4544417f961e05d43e58389197605e43af839d0dce3fec32c8b0882eb13a427b8a2b16224e5c556415b8d9e173c2fe89dd0261035e36786d121361b2c00291bb03c2480c15685cf01ae17f44ee8001026313d427540d78bea1b3c368909b000a480cb7382ad000e022400085ef01ae166478e862b097237e4082d53f0242048c59640e5929e02645188a9f1636269456c409982622162002c0e50bea1374002874b0a6e03bc00982b3000a03942e780070d9617d43a584730c6a1684a7d84dd0ac60a12002c01301ca1374159800501321a5411580ef02b5))))) (q (q (q (ReplayFast.packedGroup 6 0x42a080c1af020a000c1548027022e10c44b683f3000a05047e48fc31f8a3e847e58101025a3bca0a0c1af0826095c0859027201640bc3828b70822f108c27380d105520504082811701a2009c00284e7020a000c07b80f1055202e405b80f5154e084c26940f588264b74172874f07f603d208bc005035e000c01a84131f922b5c7e58fc318a2187c1ea80c10cce147c07a811682b7034405c80b72ad105267a294a91ea505060a0812d05620414001803501a202e401381af08260ab41408119022a00cc0028705064a1c2409980eb178e096c2ff83b91f350506096810501a20a040d78003006a104c002874f02664b7436d84ac82673e847798fc91f063f2c3828603098e208a096c0d1017202dc07880f7154d042e87f93e72059034608280d1000606bc2098e950ade245c00296dc81a3009c15495ad035e0414458810b2556034451e410b835e009c0018e952352095c1d3410587c6002a07fc0051db503d601382e501ea00144f092ab0e9e08448c340f5ab961b6cae640f38e6e26ea077c3211e5103860448f1d020a2c9204ec4f715d5022e36b861112d501e664a84f701f1017e1588e4918ad014675f8f031975012e359800527b500c6287816121d900aeaf2808880471c1c1a1400b801650c4001401f9ce233ac728400b80064ffc00f828b000600c401195cb00660a5c07a8005022a1c24015804b0016410412d8e30801717042e8828b0c0646043e487d10fb61e8c448826d0016014412d92631ccd014678e8e4321ee050484d404b822a524c12d8dd6805700cc07a80051de600ac18f82ab1f2e385c08a85c10ba2572c2f383470f6e23bc24d857680570a9cae5802b05561782015cef31f2e385c0ae80050e1200cc2148fc5156a12fc59f40238006008c0158fc3000a3f2c09c8fc91de650647478fa1033611543828fbd12723f1c39581c5098a2dba015c00502723f2423e8fcb1c2e03bc7d040238272007c1458003000a1724011802b206a0aac36d87b72b9a4e9c025800d00be095c739830d110e524c0288e6680bf40bc18688870466408474e80518136183c222404b80560a04025825700a240bc80f80791d39012e6f7845522d6399a011c6db0bce0a7c14b85d10516008c15588d50f6e1b5c2ee88ef0df200f400294bb004617442f385dd0c6a1b5c09c80310096017c71b8e73021639b202fd4bb0096172401891810fa21e8c3e487db00be41ac8339069207643dc301800b04d9017ea5d804b0b9200c48c087d10f461f243ed805f20a2431c1f7912480bf03fc15d90f7140e0382025c5c91e123d547ab86031e220274794403d866e05945bf4033800a016a015ce031de6095c77f401f800e000c015803d0066012c0458d0300be108414080050272184436b85fb03de11dc159801f1a5e04cc2c28a0b0479022e02f804b00660a040458d2f0d99022e90a833719f20064308892104fd012e025801107d5012e0038033011617444b280050c221b5c00a86c70bba0fac13f86f100960e0c8c98ca506460acc1b795ad08dd022e2e8896519f20cfc2f0801911721844498930c806700c400395cb19f2485400280f50032006c031874f064a016c08a80330bc25b3c35989728067485419385d10bce10a40a4808b13b600cc1ba80f281170b546c682e0807b00ac001803d000a572c955921527ce018c07a811501160466b8a9078822b284c84f40f58ba2197c2ba408b80b60c943a780310b82022c7018e311c2e180c440809d0f9e38dc43d8ced1191022e02d83250e9e00c404580ef19da5b3a077cef31f8604045d78fc502823a3a045c5c12302096c3e78f1d208221ec301809d230a415c84c942505a1016e7e58e7304b6428201ec003027203ba019d0c71ca2416c7948227218100ae9ff8003800a439c7d6802b210a0c0c001904905060a04857803321c900ae09c90e500560014873800320923eb414090af006700e4382868b0cce437c8d989d5116100ae00290e7000641247d6830d1766037479b40038056000c87284dd027242147d6825512f24052015c0030cbe4392001cfad02b600ac0198e5b215e00f407a805b210a0bec08c86030b8a1c1408a87db04de000c04591810f9e20341d581932585045638288090756064c08a409d8cd21fcc21d930680b700cc72d803d0056021404e403da15e056c7d68ebb0072503c3ed87c923120462019cfad00b63eb4019802b0c061714857803d05ca0c4c18c918120c6439c21d87c8807b00f408cc00521cd00f6015803d1d7642bc04280491f5a00cc301888106121f2421d915720c500f67d6803302b6503c3ed87c9000a439c44090ae80573eb40158e5b007a016e12d9084807b3cdc1a8815b0c063eb42e2800521ce0c3468287c90f9e1f343ed880d110a09ac85787052cb614ac1d48633033200a2015cfad1e6e00f40ad86030b8a00ac1a890af060e46043e487d10f9e1f343ed87a3101a2214137826b00160a2c00292b10276439c03d90150e0a596c096812f051e0ea40fe802880573eb479b803d02b6180c2e29085060246043e487db281e09bc75d808b000a001c0218fad1e6e00f4842830123021f243f890e702fe0b1486f9063023200ac02d82552029056e7d685c506e205d4002817902b605fc86f8325231505fe7d690e71e6e34143e7887b210a0c0c353415b82b6) (ReplayFast.packedGroup 6 0xe7c62b8399186a04e41d28c9910161b4c5ef8053073e315c1e582a7173a0ab453d83a519321dc401681270326016c1c2967515ea496c0388df7046e0dac606405b97be014c1cf8c57074a326409c8399186a202c90e871303d24bd478a8af5005a13b4b4c8c8e80a700b45ef812703261672027c201133e099c1d184551abd01365af82070ec61bfc1df848d078e2064001849514f501062ab94fc80732d9c1924037809e2a4a01ac15f1e51007e27581310a2a237a006c75900160f8c01c8035001a007c044403585020aac002800b07c6197c01a80371eaa44940508916806f002c002874f050200d4aa383e3089a010401b8f291a06245c774898480830aac00280872246016c88388fb067e026cb8688b8806f002c1d687cd110a1f3c43d83e30cbe00148f2864d0e0a596c05187eb0bfe180c263899b209650bc7a24035800a1d3c0059547001a197c158864d1f963f247d08e1702661c140419614801b0abc00583e30cbe00148f2801f056219341728037206a572c6818053050200347e58e171f061c1401a86030c42220c21d8f8d062604cc026808300ea1fba006c053050200dc681865f206a0b94002800b0c9a010400688fb0c06017a01bc2ab2556007c00285e7049a35543c5401f800a197c02980bb016a002c04382b1003e00dc8919125036606e422691072e1a244402d88fb0ea222e201bc00b006e014c3a7801f075a1f443d18193010e0ac405b80b11e52430cb368917082601dc4338e50816f002c32f803700a61d3c00f83ad0fa21e8c0c98087056244847aa966d122e104c03b88671ce102c6005865f006e014c3a7801f075a1f3c43d83e323ca551c05a80870c9a017c38280a30bfe1fac26381491e9d007e32f8037003e1d3c00580691f963f247d0804d0e0a2faa029c053001500de0588037010e06ec042909c803f001417283250db6002caa383e30cbe47940c9864d00f6007c05b90c11f8a4474051911e803f002c1f1807b055e007c03e8e16803f0abc005865f00fa39c4728801f018239ca05bc00b0256106c96e8ef2816350c401c40878cbe002c22b8fc90cbe002c22b90c507c60ac41558005224a130418492dd0826021c0504033823200cc38281148047008c08440a1a9924f9c81a405387c600e62fd82ab0cbe46cc3ac8039242a572c0038ca528860afa01cc5f70ee617cc00280070d6600e436d83690cba201c45c8ca50c6a1af402981ab09e2184c28689a70cde32dc50481f1184d014e32f8869236500e635987592b9600e4955801b12e61d64ae585f709e217cc32f8053089246ca01cd5cb2e664852012c0ff1d1e028434080250cbe3b64326800b07c600e47478eb500be028c30086030982252c7648ea513aa3b5a051d18900be1f3c2cf8958804b00140058e8f01723b540128ec7082a028c74389171db5028e00280b91daa002c0128ec7082a3a3c76d84bb1b5220a43e980a31bde02c405b40a381721c3c7478e9d04ae256c6f786d101463b6a012ce8f01a23abc012825b1bdd034605c86d11daa3b6c0688def01473b5400584bb0145034600584bb1d1e106c12b84bd1d3a477475440b99d1e1b6c757825b027637ba022c04508b102de6f78e8f04b63aba059c705170502c6005803502723b648c48eb48147002c6ca8eb508261df474740a186123ad2049c0af2681011e04980a103f100869d38046802f008400880168123299c1b28a24811f1d64012405f8e0a03aa026cfcb098e3bca013c2551c55000e00583e3009a14c4051802700d6000c15882a9055a34bc04780912b965a0c4f082190162017c12d8e948163002c1f1806b19a64242048c00b07c6013429880a3004e01ac15482ad06a21b6cb4b805f0836234cb4195cc80bf017c0488633172222cc5cd4091812202c42288c5480bf0ac4ae7805e8163024456e8c5502c62162048d5bd00510136013806b0006028c158804d011f04e4048404dad8e002a001c2a901624f9c02682ad017202dc013806b01464b8c00285e500063ed4a5c86db1f2e57941a2400381464b8c00182b11bbe001402682871f923e8414082ad016602e404740b1809a0a1c7e48fa105020ab405980b9004e01ac05182b125c600146ef80031f72023e56b83d507725c344c882e8809b009c15880a3011e5a0c14380f7055a0aa400583e304b602e4054806b000a23544f0804d242a025c0b986b30162034446986db212103462f382b11bbe034436d8ad481a3430484d9495014902c6273969709c655344eb84ef02b2238a047c25704b6002c0358d031ffa001436d902f2b9a0c2420d90fc804f002c013800507c603448d480d11bde39cc70b85cb07c60ac4071813905061e847188e51011e0ff40588e0303420fdc3c88db507f20b0473540d1850e02dc05c8e171ce239cc2e580411ca2007c18491890f9e21ec3f58e6b0182131cab48e0281830c24020895d2311028e06880052832009c0518e511c2e39cc18481af003e104c00189170d22380c0ad8e6a8147034405980b7035e041400182a901e203dc003810102260f0c08580f51f92028c56b80c10a320f52051c00709ae1ee420080a315ad03d606880b7020202e40598105055203c407b800702260f0c085956904b6139c001800501ea1b6c6bb410b800e06bc013843112da0fcc3dc8401080a028c56b82571472)) (q (ReplayFast.packedGroup 6 0x2f640d18095164e02bc9cc846917022ef41388d97004a4594615829510c60cdc019409597ae068c5e9815b01f602a406f89751702182c04a40df97ae2f640ad8bd5042a2ad406f8b81018a1fa4449879b2695037e06f809281f72f5c0498bd902b603ec5ea8215156a08141468b8101bf192406f80950306569413888af116a1cfc3ad898281f72f4c5ec854117ae1d7c07d815a812b024c5eb8bd90ebe187c5e9854103463adc5eb8d97012a043e054827c812b056c04a80fba2aa2ad204ac15b17aa2ad41028071266203a45e5879302225582049c15b17ae2f4c5e681d710762224049819517b1024e0ad8bd317ae2f340eb883b10d651f45ea88430f3a49d40498b26810f187c2a084608073031c78f401f93f20712003c005000e007c31f81c1002a02540ba401f800e070401c8139000e35d400289910dd61bb436d81c3039655fc043876b06d21ba41ba801f05020bfc4d1401f9b2e0a940f581e3043e45cca74801f2b9900e6003800501f601a401c40fb800e001409c83691322268437583c503820faa003c00503de001c00280690ed6077a003c00503461caca118005124e068c00380fa81cb043c0724001855e0002027c543009d024e0ff809283df13740f7405b8416016a113c00d02e908662ae8304842f197c70f41f985022a5a0efc1a31a65061e1408186836327449e341a38cbe04e410c41918322197c25441918cbe064426e8e148323001409c86230c4e1dac10b40218f1200820bfc1a3044e0d841ab80d082f71ac40bf40e5820e05d2066c2db1a160b7203cc17b2a19014e57b804780e20452003c0070da2001c93a966925c605ec89c855b0ede0a44abf890b11ae1b6c03c80e509960164a5d8e51162a2f3a003d2752cd24b8c0bd91390322156c3b78079000e0a4429a8499008e014c36e80e50996103c3598a950361011e93a9203008d014e273855b24ea05ec0038535093259a4971913900f20a443b792032afe235c17580cd043a12c433a86b903f1001e367871724ea59a497181910ede22fc0298007081a234a003c695000e27a2029c76f24ea47a48b9805303be18ec47b4229853e05d201fc5c3072200fa023c8f700a5001e00384188007000c023408b800e022a048c003012106060018180844f000c17340e58006039210ec00305710006001800080ab000c02a42198006121a10bc007093d084e003825081a7000c0694211800609d2100c00707b507f60038a0483f7000c22e41f980060f7a02cc00300b107ce00182bc83cb001c671409f800e027a0eec0031339073e00185648397000c44c41c780060e1a0e2c00708c9070e003850c8383000c34741b980061a620d9c0030afd06be00188dc82d7000c0b540a7800e029a0d6c0071481036600380d8834f000c0d341ab800607920d4c00712d5069600386f88347000c4ec41a1800e19120cfc00708ed0676003872c8337000c1f04199800e18d20cbc0070a510646001943282ff001ca82417b800636820bcc007066102f600180bc82eb000c1594173800608720b8c003145105960018a3082c7000c52841618006292a0aec00314b1056e0018a4c82b3000c52a4149800628720a0c00314bd04ee0018a60826f000c510413380062912098c003144d04b60018a68824f000c5194119800629da08bc00314cd04560018a7c8227000c512410b800629e2084c003150904060018a6a81ff000c53140f9800629ca07bc00314ad03d60018a1a81e3000c51a40ef800628ba075c0031455038e0018a1e81a3000c52d40cb800628ea060c003143102e60018a22816f000c53640b1800629c2051c00314e902860018a2c8133000c53740978da201ea015c0490055021e46a8005012d009e00280871c96009c70e4087a00a0262041c0050a69011e14b833f05660d9c1e583cd054617ac0234079800a18fa02fc215030a157402f93870381017e0e181c12e620dec23d405b840a2b72029c08901dd013657a8053009a2f7c02d8c572dce01e202dc083193200b40268bdf0d122bd402983610742001483f404d81063264029805f2406315c57a802d000e154c0268215010e1a0434b869f00b6128c61a818326ce0cb429c80a1181a22dc169957904922814671925681432bd4103808319321d8c1e4881510a6017c016972d09ce141464787b307ea324a043caf500a6017c9018c57010632643b1802d0a6a323c276814706ca0edc08d832481072bd402f8053005a49d45af81210106315c043869d0a6a323c0a384ed124e324c29d817b0e620d941db40878106315c02f927515ea014c5ef83610b31020e57a805f24ea014c9638bdf00f30d8c2cc405f802a016c0168c9515ea13dc03c405b95ea00541b28c5680a7016c64c805f24ea2d7c09c8137192605ec016853f15ea048402992c70d3a264462b86f111d60e5461a405f80b6326457a805302720d44016836d0d3a017a03cc5b118ad016e57a805306a200b402d8c9509ee15241b680f880b7014c02d92c718ad016e57a804d06a2081c3b183c9102a1fec3d5972d15ea014c1b48c0d028a0d4427386d30a0a241c647811b02e1014e0298b5f17be00b457a86d1002a315c03c8c990196021402d407982720d44016927500bf1cac298807880b7081c016868907424ea464a802d26a649d46498c990a7a12aa029cbdf00a6) (q (ReplayFast.packedGroup 6 0xe8400086ff02ca085430f806301ea020404f925726a602fc09a80a101b2247c098409f83064d9c0b280bb0186036404f8131123e105c05040c3830e0002040c1650dfe0e840008397026e018c07a86330c3e08540c183af0ebe22d40a180c3017602d40ce817901d61ecc07186ab01425924372891f08fe0204098885526d61352061c215072e04dc0b2861f03064d9c1d080010dfe4d4c050891f0262030c00c81e7088e11d2061c21524ae079413b818b02520a22031c215030622bc9c784d104e20b343a580c3116a0a940318fd703fa085c14440c381b607f456d404182ca1d7c0e480b88067059407781b30f0d000600080150065000600080410cca0382000c8190f360efc00381a30002010406180e100e20d9408a8f2100fa2cc430f8e708083038400080c3000e082c11e83a301ee20643dd80af008200b207bc0070416000411e83a30ec6586406140e1800e2b0411b8001018635ac546400180020fc4061800701c2082c026876300ea08dc1b2826b09f200b2070c0e101861d9c10e963503aa001c07b826704be094427c842c81ef25dc10e81a31ce103861b28007034608744bb82671ce1030e00a8033029203dc1b280c3000e05740d180c58c3e427a061c351000e057400a80330292081c07b861f048900060618163018a089c0618000818b03140038580818b0314070926510ee206c153803305e24a1c00380c3034603ec0788222824b001439740fb837a030e06181590066049407d80e10346001c0b6813302ba22cc975839701e205820b6c12501c203140ac8033041e47dc43b881b01f605b43328aa282db049407080c502b200cc10791f710ee206c17892870186001c0d180f106ca0e4a078c3512b4a09c4558874905a6157c0fe82888187049407080c502b200cc10791f710ee206c06180f1250e001c332851082b303ec0618159054e2c720acc2a7024a03ec06280e102662a8c93284f710e21e6407080c50eca01c49a581d52dce0d4497241258a8e038207dc0e10a8e031431980e1000e03ec0ae814904121b8207dc0c501c21d9498e40c381c2152c06180c50c664782061c0c3000e0a9c01980e1040603142a591f710ee206c0c98159250e4a9428880fb0249056601992a502b9030e09980c300e22a8a061c0c501c2152c0998125154501b603680c2818b056401980f702da0314153823a82db0384003820b0ec208dc07b820d26921e6443889050059056611b80e1005a13dc672415188fe1332091c485103e0f9c241848123c5038600a80e106a2048a070c23102b2038400581d10066086c0ac816d03460544738421b957a01c422d84e483a308c40ac8abd054e086a0b6c0e1046205640b68abd03a2086e5c389af06d62eda0e8c2a702db01f4070415180e22af2091c03302462af2070cabd01c25b9c019812382b235cc0388115811e390a05ec3e50015015e0c2855d042a5ba4890404389ba4482009c0430026122c05e80571319029611082251f090256084802d18d645d465040478516089a010caf70042119c0d88c972c5a0086029826d00420da45f081b1192e1dd408a804d012a316417888190f76011c27391ed2d022d8405285310cf207449c540218362325c3ba8115009a025462c82f110321e6c1028053233e32044bb881123a220543fd804709ce303c0a28333173e47b401080c905d2394204ac04709ce06c48f48c96808f011c04a8123186e011c0d88c97027209bc1b68d9502a2060c10c816d2c924b8c8df416d8362325c10c821b12323b34b0785d70fca33fcb8693ac82a3011c137836d17c204540268b611d121e9c8e882a7173e03148d7836b181d048e136826f06da36546458be104da09bc023812302da1e9c3fc836b17c20dc402381b1192e303c15b9543192214140a88e3884df011c08a804d18b21d9c135426d808e02520d8c05304da2bdc0268115041a5264a7081b110de07543d58169191604840918b612c7a2f82136c46718b252642d8426b840e0f2440a87ab0ef258d2134ca392059037e9d38226801b003406f4229801a08a2001c00d00050136006804c84cf00342b9402d801a00b202ac00d00a9097e00684b681a700340694211801a084212ac00d077909460068b0a839700340e541c7801a071a126c00d11a9092e0068520849300341a9414d801a0532121c00d168905960068164847b0034597423b801a2e2207cc00d01f103de00680f6847300345a94237801a2afa119c00d180d08c60068bf08457003463d421f801a31da105c00d17e907fe00689c883d7003457441e3801a31c20efc00d18fd05d6006801502e9033619b80cc82e705cc46641d785de41aa0e2c019048609fa0e1c0770171056e2a782fc8187030c076401f810a455c00f40fb958201c40ae40dfa94605d204ac9771c8501ce1f99268806701cc0ad800d17ae00cc55a80c726961e6c449819480672f340198095022214241f88bd1156a2f3ca45808909da3d4204ac07317aa15340068bd70c3e49ac0ad4073800e2f62019cbcb156a00345eb800717b21d7c019883110fe46c45c0815b00e64e9c1f98bcf09f21072019c15b179601cc0068bd7000e2f643af887129962f54019800d17ae056c0038bd90c3e1dd41878653164e223417c882f179e139c20f40938f3a1ec419d81d5271900ce049815b17ae) (ReplayFast.packedGroup 6 0x2c462f80c700b6066c5738071269649a43cb87930f2a0fcc3d591d10f6a01542ab806b0242271c6378c2f142219f4b50800d12d207a4ac388ae80b7066c058850715ce0154637807126964b840354043803a064c008822b0162016c0038c7d1aa21d7c30f85590085016e00880b100b601c4573405b8022001c63e801d033602c402a855715ce048402d8c050ac205140b3892f0f4e30bc8e887f9066615a45cb405b800e31f402d805d18dd016e0908557033601ac3d387a9109e217c3da81b5138e31d40c78c2e803b024c0088b5100b601cc00e84c903465aa40f8819d03da450c14481ad04e6089a049c01116a201cc00e822b01622b9c102807118be467c934879707e61eac2648a110cfa15840a192ef03d9016e039801d002208ac0588ae7040a01c4472811506de016c62f926907e62844264405b80222b9c058807111ca04541b7807d16a2001c02d822680e700740088ae718aa13e402a405b9ca20e6c0c18072803b00441158b51000e31f43af80b115ce0814038801d18aa2474b118c5f172e016c1a8856111ca1acc2af85c700ff068c4bb81052351016e0388093106658fc20e401d80222d4400380b115ce01c400e88e5022a01f41b78e510736060c02d822700e722bc19b80c880b702c4102822b18be467c934879707e61eac50892a718dd007600880b115ce0814038822b00b6007462f919f24d21e5c1f987ab02d2050c0a3867d18dd00760088b5100e604d4057842f00fa01fc0d0801c815f00440038c7d01622b9c03881a3015e00144d640af8846037a039c05b00222b9c058807100e631bc05788ab016e045403e86db1c0d01ce02d8011000e31f411581a30a0e187c7b0405b80222d4457380b100e20154102822b0236016c0f696a90cfa01cc62f405b8236004463780af1156224c3ff8ae7028e0b9400380b1040a01c408e80b7254e04543d3807d06d2213c7288c0500b64dec19e881c816f00441158b51000e31f43af83510ac2015c1178c2f0dce013c340871b2a3902be0088b5101622b9c102807103461ebc3cd92a70ac2015c4bd80e90152028202dcc7d0dce08ac3af871b0c3e195438587390965015e0a7815303fa3892009c20d02b50046009801100ae045c0388adc80af01d40e140138022004c0058007015e045c010805b0c3e00e43298b4911261e6c4078c4f01d203b42a9844f03a64a6402b8c52815f002c1f28007011e064412a8e708073187c1874019ae32089a009c02d002202f4026401180220fc4003856b2c490046009850902221ac43ba80390022006426e85f90bea06644f2857b015e02dcb50849101c902de0478189237e2b5c12b8268815f17d42fc88ef1aae124432740978bf2067c08386188073004c3a28509003201fc05c86b1069e020c01c84dd2c4a05dc28c8097237e01c40804039817607aa00cc0130a12003c00c840502f5004e05c8007002603e40f5823903be078c03880af0ab200b409084ed01ce00341214013817207cc2848007017600e40518b5518e601c40578f210f2e1eac009825500d7051c09084ed02d1004e3ba84dd0b224aec738802503c2004a01cc0bb0eea02e40f9850909ba187c1138039016e02fc03580c1025a19242c8801d16b214744c3810109da3f4a060c0cb0ab2187c3af80c0817f02ec05c80cb0ab2187c113875f0a1202fc09680c18c621954445887d221e528c0a040bf8196089c3ba81f30c924e9c2c8801d16b20fcc28e8101130e2384276813f093a03441ac92c88073187c26e807100722d3488e84ed169500e630f875f015e11a42ac8f2100721e543cd88371126118432a84330c562d64a518c2881771dd405c81f3000e00cc5758a91015e11a4113803915a22b7c37d8649019200744c340b9842a157422f40a787fe037a050c27d044d027e18e8f87000102061918000809f1c2419280008087125444988ab2519010699e80868067029c00a8041014200cc060804f017101060b28007024e010407a80330182005405c83a30c3e4afa020c0a70082528c09b4041806603041ce817102ca005405c81f30cd500ce0208043000e00cc0934043800e049c0b2804101de1d9415396b301ea038c319861f039a4cba020c01502e2001c0938041000202e41d08081013e010c34480bb014214f446c83510c2e05fa05dc55d000e049c30680428103001c09386e7026e1b9405082190101010602080a7800e049a020d63d008200ce077854d02ca187c05c803310da21f413281370103027c0b8404182ca001c093861f2c7a1dd40b880430aa6020404f86b10a0a04dc17c86e70e82028445588a5008205f4407880108fa0dfc9ce9699080e098c219819d026a029a021c1650c3e03ac04f8137010208540b285530e8222ac4078851014215740c28043022606fc1f290b2813f020405c809f2946028429e80bb25d603ba05dc183271e1b7c37f80630002068c34480f111b1027e040816501ea18cc04f80bb23fa028205dc18326ce15740fc8d62813f059407a863301de06cc3704081817205943af8397026e02040d180ef0366152404f80bb0262162443591d10512098c13891f301e902ee05c8397026e0e84000822709a215a204fc08101de15240d980b9074200040b2861f0dc2232c07988950c660d443408131050203d419288e71b2d020605c8397026e)))) (q (q (ReplayFast.packedGroup 6 0x233200ec0130da2330a00dc01d03560bcc41f401980260c240eb4013820a004a00bc0351ca1004e00981750032005c0ba8013034609f414e8005009e043432b91388033004c0d18001000a006400d80dd28c20a2200dc08f1ac23ca4186892c8033023c12c8309004d005e0c680cd04a606941264013811e0014009813923ca0b9418980cf0f9e21ec00b807b02ea1b5c00c84130bea4b7400d829f0bba069401e401b811e018c731891b00c90066009836d00220014189801700f60d4400c8235005a06e402c876712bd0066003800500260c4c00b807b02720b94047801925ba00840318e630e0a019200cc24900260db436380070032023c002813923ca0b9418980cf0fa21e8c3e487db002e01ec01f8175004a394400d837104e20a2c04790352cde38c200dc2e31d5603f400d82472812064c09781da80330da400940178db6004e01d801702ea004c1538005064a1d1c50181250586569400c80239aaa450200bc03b058e05d40478013054e0044002832505ca0ad40038a030d66012c2af81a3002e01ac12d802502d6014c01b805527521b6200bc2a7021a014400b897a8027008c0098005064a0924161817504e201840ec80568027008c1638005064a004c1728175011e0054008800700b601ac12d8025034e014c0ee86d90aae41f2035ce511266390a02dc6b30abe1b5400283250026171c24b805b05120a7c13d406784e208b2032c08f1cc2095c80d4063811e255a030c08f2b950176031817480af068c144401780ae0d0400b81e480b70a5c1928013092d01564bb8af3021601c41b28e42808b168c4284041872e4a1a01dc08f020a0104011843080572df44de4019844e136c00c4023804600ec00284dd020a004c01588b08047010400a8011000e00ec047800509ba0414022843107e2139c00984970046270472185b10301011600a82270076137414e865704f90106002809f008a0054113800500761374086805100821e840004041802a00142118a03008a0fc4113803b032e071c020405186f609f2022c423024a0054113803b011e137402180892b96019c13e878900920b2c267809b012d010e002809e8083001421180150076023c2fa85f9020a027c11381252b4a280c00384dd04fa0a2400b82990422542402081e5000226a42cb8ce0808305540328a3d094200b471488ff0c3e014201dc005009d00ce33b819e802f005c11340138db600540098509006600ec113829f0382240410985628067001404f810d002600cc8be81fa806700cc002809f0026108c2c28693002a1b542fa85f9042219dc6cc4033800a004c26e803b0066012409a828904e2089c405856c806700ec002809f059e004c2118045006609e40cf403383f6358c4b881bb1d25004e01986db000e010411380050492004c2b3800d034600ec04f8d4d021a052c78240138daa001402082270db600cc0d1803b0376065c2f6850b02ae004a020c033000e1b6cb73856c8067583c02195370d8a00cc00a8227274e16340e789b30081010e019858d2c1e1b1400a8227274e15740dd84410083040c8d9403b8db6000400287a0807304ec01d8ad28067141428494091aaa01940308215147a22b2012c07500ee00ca00ec2710485004e56d8289064a027c14d8271036e093a008c01d0022004c00e80070022009404e8c6a804b001c00e8d13004a187c93540258022007408084f70065004e01684f703d50046003801d029a00440098025035e160c438887f10da20dc051809900b6068c30f8655044e18ac318812d023e10cc67f8087021e365a012c013004a31e402d801d278e00e4229804118c2037c0538c6b07e605446394041a78e21c43cc80c726962baa012c013003a1f7c02d801d00260094106814d278e4bf45ca887110fe1b840ca862b18ba0104054915515c901060d1811f19fe0a2201dc0710279009602d801d278e21c443f8043041a1e64036886d106e21ac42f814d0072104c0d186e1032a187c315862d0c5e03cc113805d008226c4005802500760152020c61f278e21b441b886b10be104c02080ab015a047c21985130b2a0f6409184af136d017630f820d0dc218bc31680a90502021c06a915308c602941eb843903a601bc091923a80b700e4009801d029a077c10f824b003a03e40ff805b22aa07aa02dc01d041a4f44438879900da104c056800b00ab4f44435885f0dca113c22d851325323ac404684af117500e6009801d029a00e4352800b0b0621ac438885f0f3221fc02d80f903be087c106807500aa03b422781d32531016e329861f08b6028c02ac07501d100e60088013003a00e40d840438c3a194a01cc425009a068c30f85632241004e009801d008600e40514043829a0834038858b10e221fc575840b03d5004e00e81a30026016c106822700ba015402181df2a0621bc43887ab0f3203b407481d5015207ac619816902de000408d835d1c4a08cc13e897a8087007402d93c710e21e64074805d0016068c22d804280ab068c11c805516a9017602d801d029a08342c588710f3203a4054807e80b7028c01c801c80ab187c021d11d085e39c201cc0f90c3e1534a6f40138026028c07c8193003a464400681aa802700740a68012803b004400e80b100863154115800718fa01d401c40438022010c0038c7c80870044115801d0086) (ReplayFast.packedGroup 5 0x2e09c8105000a479400a807d0db600340c9800b006a00c40958042801f04e40828026801b04e40028081020a000436d807b000e005403e8351001e006403780d3012a01640068016803301641238e50801f04e408286db000a01ec00a807d0dae1b1c0088351046a0284126822923ba00fc05494a72326234c3ec898b047e046440b94b0800300ec00a8000801b33ac01c400180fa041426e86d1000247941a88413008e00440068069010a137c050802f01ba018401b861100a61b6c36b819f0352000c00794410f062ecc19383e7103e1f0401681b90faa00f412085d90051003e08d835100a2015c00985bd0e9a003c4d588150f56251c00e400d80021b1c00680190046012400f94408033003400084dd00da0282006c6d103de0044000835100b60034011828100c607dc00980190485008e36881ef020a13741448037002605ac8d4400d80ae008a000c6db001a0414368835100f60004a5d9441087e1acc19b86d701ae012c03086110065012e2fc85f5020a13741448063016a034c4f2815f1e890006368810500f60044006832f00d20d4404085f9005a06e4ada88150fae012c01f82350002004c3a68071003b04241cb80fe801b1b440f786db001a041403d801d0025003600881f30da2041436d807b000e13741a8802d2b6a20543eb803f009608d4009816b034a0034032806f0bba543ca50807280cf0b940b9401b803605d2000c17500ce0002039c09702e90026172800880bb0174000401f85ca007a02fc05f000101be064817480db0b9421b406b82ea13440004065887a0002001c00305ad018e6cb817480c30a6c0ba405b8626000202bc3690001014e139817480a304d4000404f80063e52025c00304c1010e0018ef2807f000c12e403d80063dc201cc0031c3500de1388174806b000c70b403180063f12015c35f0021009e0018e94803b0b940fa40178006005c7d1401380063e82007c74d0cca00b2001c0030272003a001c003001f004c02140038db6003c000801300061b4419180850002004c03c8322800704140078001011e0a241e9800306da072c003827304e20a6c01386d10bba47948c087d1104e00740158031004a04f4b8687e48063177436b86d100020db4008808f25ba00c4124804d00421bf41cb861f05f200e428d912880631b5c36386d10bf217d40458201006100ae009808f0cf601940598e62804f004404783d30002004c368832323ca046c8c0801b0fa2209c00ec08f1ca2018c80694ab125900660d591750055003e009808f05ca007421b82890da2184400c878304ae0bdc14b8cf90bce45bc050867f242a003c0e283cb116a)) (q (ReplayFast.packedGroup 3 0x2b4c0228af0801700441b28001012200840268d6b1525001600080070012008402680110006068c02a80c50002001c0108011158e02441b2800500d62b4c4c78040801300940008977006900160088365259e2a4a001c6c7002a000ca2080050012003c0428049003e5bdc0334009800a000c03680050272000400380030dae092436d828900c200dc2ee80090df9001600080150006510403e80050db6041403d94bb066e016406b4003827204140058003010a009a001c00100ae09240059147000e005400286db020a003414080491aaa004cab4832b0006091a006c00b023604e4003801500220a2401b801b0025) (q (ReplayFast.packedGroup 1 0x40088009004200140058115009e0e5c1d181dd00ba2b4c038813a8017000c00280830002001c004802100222b1c048836515de2bb4005805d00be) (ReplayFast.packedGroup 0 0x540028003000200440158115004a001c02783a10041001600a80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33669 : (runProg 6 (evenMask 217) (s33669,get4 s33669 0) p33669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7339,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4684,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,Z5598,Z1798,Z1798⟩,⟨(R u49 Z2706 49),Z6739,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3792,Z7643,(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4885 u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2089,Z5767,Z2089,Z2089⟩,⟨Z2965,Z6879,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R (R Z7798 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1302,(R (R Z5036 u76 76) u106 106),Z1302,Z1302⟩,⟨(R Z2266 u60 60),(R (R Z6075 u40 40) u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3192,Z7062,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z646 79),Z4420,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5420,Z1490,Z1490⟩,⟨Z2467,(R (R Z6468 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3320,(R (R Z7191 u82 82) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R (R Z7370 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4739 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 Z1847 116),Z5647,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2775 u22 22),Z6767,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R (R Z7672 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),(R Z4920 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2137,(R Z5822 u106 106),Z2137,Z2137⟩,⟨Z3009,Z6931,Z3009,Z3009⟩⟩,⟨⟨Z472,Z4142,(R (R Z7828 u40 40) u104 104),Z472⟩,⟨(R Z1338 u82 82),(R Z5095 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2331,Z6136,Z2331,Z2331⟩,⟨Z3220,Z7114,Z3220,Z3220⟩⟩,⟨⟨Z691,Z4474,Z691,Z691⟩,⟨Z1513,(R Z5481 u106 106),Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z6546,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R (R Z7427 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z943,Z4764,Z943,Z943⟩,⟨(R Z1918 u102 102),(R Z5690 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6820,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3980,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u15 Z302 15)⟩,⟨Z1257,(R Z4978 u76 76),Z1257,Z1257⟩,⟨Z2153,Z5870,Z2153,Z2153⟩,⟨(R u124 Z3100 124),Z6997,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4314,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1381,(R Z5131 u106 106),Z1381,Z1381⟩,⟨(R u38 Z2356 38),(R Z6200 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3249 127),Z7136,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4534,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5525 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z7270 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R Z7587 u94 94),(R u65 Z127 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z4839,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5731,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6846,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z349,Z4038,(R (R Z7749 u40 40) u104 104),Z349⟩,⟨Z1286,(R (R Z5005 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2238,(R (R Z6004 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u63 Z3125 63),Z7027,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z581,Z4360,Z581,Z581⟩,⟨Z1406,Z5156,Z1406,Z1406⟩,⟨Z2390,Z6330,Z2390,Z2390⟩,⟨(R u63 Z3267 63),Z7165,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4636,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6682,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3524,Z7299,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R Z7345 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,Z5607,Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z6744,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3826,Z7647,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4900,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2105,(R Z5771 u106 106),Z2105,Z2105⟩,⟨Z2984,(R Z6901 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z434 65),(R Z4102 u76 76),Z7803,(R u65 Z434 65)⟩,⟨Z1306,(R (R Z5041 u76 76) u106 106),Z1306,Z1306⟩,⟨(R u124 Z2285 124),Z6086,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3197,(R (R Z7075 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4428,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1494 u94 94),Z5428,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2478 u40 40),Z6492,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3341,(R (R Z7216 u82 82) u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R (R Z7378 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4744 u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 Z1858 116),Z5655,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2800 u102 102),Z6777,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z247,Z3875,Z7683,Z247⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4958 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2141,(R Z5840 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3036 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z480,Z4158,Z7835,Z480⟩,⟨Z1343,Z5105,Z1343,Z1343⟩,⟨Z2343,(R (R Z6144 u40 40) u104 104),Z2343,Z2343⟩,⟨(R Z3227 u94 94),(R (R (R Z7121 u40 40) u94 94) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,Z4498,Z695,Z695⟩,⟨(R Z1522 u22 22),(R Z5491 u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2528 113),Z6566,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,(R Z7248 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R (R Z7446 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z963,Z4813,Z963,Z963⟩,⟨Z1923,Z5702,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6827,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3998,(R Z7722 u94 94),(R u15 Z314 15)⟩,⟨Z1264,(R (R Z4984 u76 76) u106 106),Z1264,Z1264⟩,⟨Z2191,(R Z5962 u82 82),Z2191,Z2191⟩,⟨(R u124 Z3107 124),(R (R Z7009 u40 40) u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4322,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1389,Z5138,Z1389,Z1389⟩,⟨Z2360,(R Z6212 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3253 127),Z7147,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4541,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),Z5531,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R (R Z7616 u40 40) u104 104),Z139⟩,⟨(R Z1044 u22 22),Z4851,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2001 u40 40),(R Z5735 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z6861,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4052 u76 76),Z7754,(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,(R Z5009 u76 76),Z1290,Z1290⟩,⟨Z2243,Z6026,Z2243,Z2243⟩,⟨(R u63 Z3140 63),Z7036,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z587,Z4374,Z587,Z587⟩,⟨(R u124 Z1424 124),(R Z5173 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2398 u102 102),(R Z6408 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),Z7172,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4652 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5569 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6719,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,Z7305,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7351 u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4712,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5631,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R (R Z7653 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R Z4910 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2121,Z5778,Z2121,Z2121⟩,⟨Z2990,Z6917,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u76 76),Z7817,(R u65 Z446 65)⟩,⟨Z1314,(R Z5046 u76 76),Z1314,Z1314⟩,⟨Z2313,(R Z6104 u82 82),Z2313,Z2313⟩,⟨Z3201,(R (R Z7100 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4454,Z669,Z669⟩,⟨Z1499,Z5454,Z1499,Z1499⟩,⟨(R Z2501 u104 104),(R (R (R Z6507 u40 40) u94 94) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3375,(R Z7223 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7387,(R u1 Z37 1)⟩,⟨(R u20 Z879 20),(R Z4748 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1866 u104 104),Z5660,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6786 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3881,(R Z7692 u94 94),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4966 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2145,(R Z5847 u106 106),Z2145,Z2145⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6978,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z485,Z4170,Z7842,Z485⟩,⟨Z1364,Z5114,Z1364,Z1364⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z7127 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,Z4521,Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5510,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,(R Z7252 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R (R Z7473 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z967 u84 84),(R Z4819 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1932 38),Z5711,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R (R Z6832 u40 40) u94 94) u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z4008,(R (R Z7734 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1271,(R Z4991 u76 76),Z1271,Z1271⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7015,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4330,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z5144,Z1394,Z1394⟩,⟨Z2364,Z6244,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4552,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,Z5536,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6651 u40 40) u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3495,(R Z7283 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3761,Z7626,(R u20 Z158 20)⟩,⟨(R u86 Z1051 86),Z4855,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,Z5740,Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4068 u76 76),Z7759,(R u88 Z382 88)⟩,⟨Z1294,(R Z5016 u76 76),Z1294,Z1294⟩,⟨Z2249,(R Z6036 u82 82),Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R Z7043 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z591,(R Z4396 u106 106),Z591,Z591⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6424 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4658 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5581,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6727,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,Z7324,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7358,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4733 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1827,(R Z5635 u106 106),Z1827,Z1827⟩,⟨Z2750,(R Z6759 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R (R Z7667 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z4915 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z5787,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2998,Z6922,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),Z4134,(R (R Z7822 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1330,(R Z5053 u76 76),Z1330,Z1330⟩,⟨Z2326,Z6120,Z2326,Z2326⟩,⟨Z3211,(R Z7107 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z683,Z4466,Z683,Z683⟩,⟨Z1506,(R Z5466 u106 106),Z1506,Z1506⟩,⟨(R Z2505 u104 104),(R Z6532 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,(R Z7233 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R Z7412 u94 94),(R u1 Z41 1)⟩,⟨(R u20 Z923 20),Z4756,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u38 Z1880 38),Z5686,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2834 127),Z6813,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3959,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u86 Z287 86)⟩,⟨Z1241,(R (R Z4972 u76 76) u106 106),Z1241,Z1241⟩,⟨Z2149,Z5857,Z2149,Z2149⟩,⟨(R u127 Z3061 127),Z6993,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4178,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,Z5126,Z1370,Z1370⟩,⟨Z2352,(R Z6188 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z7131,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,(R Z4526 u106 106),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5518,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6626,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,Z7577,(R u65 Z116 65)⟩,⟨(R u20 Z978 20),Z4825,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z1942 38),Z5716,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6840,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4024 u106 106),Z7744,(R u79 Z341 79)⟩,⟨Z1280,(R Z4999 u76 76),Z1280,Z1280⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨(R u124 Z3116 124),(R (R Z7020 u40 40) u104 104),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 Z1399 20),Z5151,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2368 38),Z6302,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),Z7158,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4622 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5541,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2607 49),Z6659,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3512,(R Z7289 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z163,Z3765,(R (R (R Z7636 u40 40) u94 94) u104 104),Z163⟩,⟨(R u86 Z1058 86),Z4864,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),Z5746,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z6873,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4078 u76 76),Z7765,(R u88 Z396 88)⟩,⟨Z1298,(R (R Z5029 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2257,(R Z6058 u94 94),Z2257,Z2257⟩,⟨(R u127 Z3165 127),(R Z7052 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4408,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1464,Z5187,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6454,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7183 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4664 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,Z5590,Z1787,Z1787⟩,⟨(R u124 (R u116 Z2687 116) 124),Z6735,(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,⟨Z3572,Z7331,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z7341,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4690,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,(R Z5601 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3810,Z7644,(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4886 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2090,(R Z5768 u106 106),Z2090,Z2090⟩,⟨Z2972,Z6885,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4096 u76 76) u106 106),(R (R Z7799 u40 40) u104 104),(R u1 Z421 1)⟩,⟨Z1303,(R (R Z5037 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2273,(R (R Z6076 u40 40) u104 104),Z2273,Z2273⟩,⟨Z3194,Z7064,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4422,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5421,Z1491,Z1491⟩,⟨(R Z2475 u40 40),Z6471,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3324,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7371,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 Z1852 116),Z5649,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u86 Z2788 86),(R Z6768 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3868,Z7673,(R u65 Z238 65)⟩,⟨Z1167,(R Z4952 u76 76),Z1167,Z1167⟩,⟨Z2138,Z5824,Z2138,Z2138⟩,⟨(R Z3016 u106 106),(R Z6935 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z475,Z4146,(R (R Z7829 u40 40) u104 104),Z475⟩,⟨(R (R Z1339 u82 82) u94 94),Z5102,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2339,Z6138,Z2339,Z2339⟩,⟨Z3224,Z7117,Z3224,Z3224⟩⟩,⟨⟨Z692,Z4482,Z692,Z692⟩,⟨Z1516,(R Z5488 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6550,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R (R Z7243 u82 82) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R Z7434 u94 94),(R u65 Z62 65)⟩,⟨Z960,Z4767,Z960,Z960⟩,⟨(R Z1919 u102 102),(R Z5692 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z6822 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3990,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u15 Z305 15)⟩,⟨Z1259,(R Z4979 u76 76),Z1259,Z1259⟩,⟨Z2154,Z5895,Z2154,Z2154⟩,⟨(R u124 Z3101 124),Z6999,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨Z1382,Z5134,Z1382,Z1382⟩,⟨(R u38 Z2357 38),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3250 127),Z7140,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4536,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1628 u24 24),Z5526,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R (R Z7590 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1023,(R Z4842 u106 106),Z1023,Z1023⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5732 u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2912,Z6847,Z2912,Z2912⟩⟩,⟨⟨Z353,Z4040,(R (R Z7750 u40 40) u104 104),Z353⟩,⟨Z1287,(R Z5006 u76 76),Z1287,Z1287⟩,⟨Z2240,Z6006,Z2240,Z2240⟩,⟨(R u63 Z3126 63),Z7029,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z583,Z4366,Z583,Z583⟩,⟨(R u20 Z1408 20),Z5166,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6334,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),Z7166,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4638,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z5559 u106 106),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6698,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3525,(R (R Z7300 u40 40) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,Z5613,Z1813,Z1813⟩,⟨(R u113 Z2732 113),Z6747,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3827,Z7648,Z194⟩,⟨Z1129,(R Z4906 u76 76),Z1129,Z1129⟩,⟨Z2107,(R Z5773 u106 106),Z2107,Z2107⟩,⟨(R Z2987 u60 60),(R Z6905 u82 82),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4106 u76 76),Z7808,(R u65 Z437 65)⟩,⟨Z1307,(R Z5042 u76 76),Z1307,Z1307⟩,⟨(R (R Z2290 u76 76) u106 106),Z6094,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3198,Z7095,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),(R Z4444 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1495 u94 94),Z5430,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2479 u40 40),(R Z6494 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3352,(R Z7217 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z7379 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4745 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1859,(R Z5656 u106 106),Z1859,Z1859⟩,⟨Z2806,Z6778,Z2806,Z2806⟩⟩,⟨⟨(R u38 Z251 38),Z3878,Z7684,(R u38 Z251 38)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4959 u76 76) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2142,(R Z5842 u106 106),Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z6972,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z482,(R Z4162 u106 106),Z7836,Z482⟩,⟨Z1355,(R Z5108 u106 106),Z1355,Z1355⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨(R Z3228 u94 94),(R Z7122 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z696,Z4502,Z696,Z696⟩,⟨(R Z1525 u22 22),(R Z5493 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2529 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7249 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R (R Z7468 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),Z4814,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1929 38),Z5704,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2855,Z6828,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z4000,(R Z7723 u94 94),(R u15 Z317 15)⟩,⟨Z1265,(R Z4987 u76 76),Z1265,Z1265⟩,⟨Z2203,(R Z5964 u82 82),Z2203,Z2203⟩,⟨(R u124 (R u116 Z3108 116) 124),Z7011,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4324,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1390,(R Z5141 u106 106),Z1390,Z1390⟩,⟨Z2361,(R Z6216 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3254 127),Z7148,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4542,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),Z5532,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2551 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R (R Z7617 u40 40) u104 104),Z141⟩,⟨(R Z1045 u22 22),(R Z4852 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2002 u40 40),(R Z5737 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4062 u76 76),Z7755,(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,(R Z5011 u76 76),Z1291,Z1291⟩,⟨Z2244,Z6028,Z2244,Z2244⟩,⟨(R u127 Z3151 127),(R Z7037 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z588,Z4378,Z588,Z588⟩,⟨(R u124 Z1427 124),(R Z5174 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6410,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7173 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4654 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5571 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2633 113),Z6721,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7306,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7352 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4718,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1818,(R Z5632 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6754 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z218,Z3831,Z7655,Z218⟩,⟨(R Z1153 u24 24),(R Z4911 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2125,Z5780,Z2125,Z2125⟩,⟨(R Z2991 u60 60),Z6919,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4118 u76 76),(R (R Z7818 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1317,(R Z5047 u76 76),Z1317,Z1317⟩,⟨Z2316,Z6108,Z2316,Z2316⟩,⟨Z3203,Z7101,Z3203,Z3203⟩⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨Z1501,(R Z5457 u106 106),Z1501,Z1501⟩,⟨(R Z2502 u104 104),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3392,(R Z7226 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,Z7388,(R u1 Z38 1)⟩,⟨(R Z889 u22 22),(R Z4750 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z6807 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3885,(R Z7693 u94 94),(R u86 Z276 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4967 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2146,(R Z5849 u106 106),Z2146,Z2146⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6980,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z491,Z4172,Z7845,Z491⟩,⟨Z1366,(R Z5120 u106 106),Z1366,Z1366⟩,⟨Z2349,(R Z6172 u82 82),Z2349,Z2349⟩,⟨(R u63 Z3234 63),Z7128,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z706,Z4522,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5511,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7253 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,Z7479,(R u1 Z92 1)⟩,⟨Z969,Z4820,Z969,Z969⟩,⟨(R u38 Z1933 38),Z5712,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6834 u94 94),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z4012,(R (R Z7741 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1273,(R Z4992 u76 76),Z1273,Z1273⟩,⟨Z2214,Z5982,Z2214,Z2214⟩,⟨(R u124 Z3113 124),(R (R Z7016 u40 40) u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4342 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1395,Z5145,Z1395,Z1395⟩,⟨(R u38 Z2365 38),(R (R Z6266 u40 40) u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3258 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4564 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5537,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R Z7285 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7629,Z159⟩,⟨(R u86 Z1052 86),Z4856,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),Z5742,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4070 u76 76),Z7761,(R u88 Z385 88)⟩,⟨Z1295,(R Z5017 u76 76),Z1295,Z1295⟩,⟨Z2251,Z6042,Z2251,Z2251⟩,⟨(R u127 Z3162 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨Z1452,Z5180,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7178 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4659 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6729,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3557,(R (R Z7325 u40 40) u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7360,(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R Z4736 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1833,(R Z5637 u106 106),Z1833,Z1833⟩,⟨Z2753,(R Z6762 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3849,(R (R Z7668 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z4916 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),(R Z5817 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3002 124),Z6924,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z459,Z4136,(R (R Z7823 u40 40) u104 104),Z459⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5055 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2327,Z6124,Z2327,Z2327⟩,⟨Z3214,Z7108,Z3214,Z3214⟩⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨Z1507,Z5469,Z1507,Z1507⟩,⟨(R u49 Z2509 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7236 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R (R Z7416 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u20 Z924 20),Z4757,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u38 Z1881 38),(R Z5687 u106 106),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u127 Z2837 127),Z6817,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3974 u76 76),(R Z7708 u94 94),(R u86 Z290 86)⟩,⟨Z1247,(R Z4973 u76 76),Z1247,Z1247⟩,⟨Z2150,Z5859,Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4180,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1371,Z5127,Z1371,Z1371⟩,⟨(R u38 Z2353 38),(R (R Z6190 u82 82) u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3244 63),Z7132,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z715,(R Z4528 u106 106),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5520,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7260 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z117 65)⟩,⟨(R u20 Z984 20),Z4827,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u38 Z1943 38),Z5726,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u116 Z2886 116),(R (R Z6841 u40 40) u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4030,Z7746,(R u79 Z343 79)⟩,⟨Z1282,(R Z5001 u76 76),Z1282,Z1282⟩,⟨Z2230,Z5996,Z2230,Z2230⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7021 u40 40) u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z569,Z4354,Z569,Z569⟩,⟨Z1400,Z5152,Z1400,Z1400⟩,⟨Z2377,Z6310,Z2377,Z2377⟩,⟨(R u127 Z3263 127),Z7159,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4624 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),Z6666,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z174,Z3769,(R Z7638 u94 94),Z174⟩,⟨(R u86 Z1059 86),Z4865,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,Z5747,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6874,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4080 u76 76),Z7768,(R Z401 u104 104)⟩,⟨Z1299,(R Z5030 u76 76),Z1299,Z1299⟩,⟨Z2260,Z6062,Z2260,Z2260⟩,⟨(R u127 Z3166 127),(R Z7057 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4410,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1465,Z5189,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6462,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7184 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,(R Z4670 u106 106),Z758,Z758⟩,⟨Z1788,(R Z5591 u106 106),Z1788,Z1788⟩,⟨(R u124 (R u116 Z2690 116) 124),Z6736,(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3575,(R Z7332 u94 94),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7342,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4694,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1800,Z5604,Z1800,Z1800⟩,⟨(R u49 Z2719 49),Z6742,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3813,(R (R Z7645 u40 40) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1112 86),(R Z4888 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2102,(R Z5769 u106 106),Z2102,Z2102⟩,⟨Z2982,Z6891,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),(R (R Z7801 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1304,(R (R Z5038 u76 76) u106 106),Z1304,Z1304⟩,⟨(R u124 Z2274 124),Z6078,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3195,Z7066,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),Z4424,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R Z5424 u106 106),Z1492,Z1492⟩,⟨(R Z2476 u40 40),Z6486,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3325,(R Z7200 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7375,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4741 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1853,Z5651,Z1853,Z1853⟩,⟨(R u86 Z2794 86),(R (R Z6772 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,Z7677,(R u65 Z239 65)⟩,⟨Z1181,(R Z4954 u76 76),Z1181,Z1181⟩,⟨Z2139,(R Z5838 u106 106),Z2139,Z2139⟩,⟨Z3018,(R (R Z6939 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z476,Z4148,(R (R Z7832 u40 40) u104 104),Z476⟩,⟨(R (R Z1340 u82 82) u94 94),Z5103,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2341,(R (R Z6142 u40 40) u104 104),Z2341,Z2341⟩,⟨(R Z3225 u94 94),(R Z7118 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,(R Z4488 u106 106),Z693,Z693⟩,⟨Z1519,(R Z5489 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6562,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R (R Z7244 u82 82) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z7439 u94 94),(R u65 Z63 65)⟩,⟨Z961,Z4799,Z961,Z961⟩,⟨(R Z1920 u102 102),Z5694,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6823,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3994,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u15 Z308 15)⟩,⟨Z1260,(R Z4980 u76 76),Z1260,Z1260⟩,⟨Z2155,Z5958,Z2155,Z2155⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7000,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4318,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1387,Z5135,Z1387,Z1387⟩,⟨Z2358,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4538,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1629,Z5528,Z1629,Z1629⟩,⟨(R u49 Z2548 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R (R Z7605 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1037,Z4848,Z1037,Z1037⟩,⟨Z1977,(R Z5733 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2914 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4046,(R (R Z7752 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1288,(R Z5007 u76 76),Z1288,Z1288⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z7030,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z585,Z4370,Z585,Z585⟩,⟨(R u20 Z1411 20),Z5171,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6346,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),Z7168,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4640,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1723 38),(R Z5566 u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6710,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3536,Z7301,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R Z7348 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4706,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,Z5614,Z1814,Z1814⟩,⟨(R u113 Z2733 113),(R Z6749 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3828,Z7650,(R u1 Z199 1)⟩,⟨Z1141,(R Z4907 u76 76),Z1141,Z1141⟩,⟨Z2108,Z5775,Z2108,Z2108⟩,⟨(R Z2988 u60 60),(R Z6907 u82 82),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u76 76),Z7810,(R u65 Z440 65)⟩,⟨Z1308,(R Z5043 u76 76),Z1308,Z1308⟩,⟨Z2295,Z6096,Z2295,Z2295⟩,⟨Z3199,(R Z7096 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4448,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1496 u94 94),(R Z5436 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2492,(R Z6500 u94 94),Z2492,Z2492⟩,⟨Z3366,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R (R Z7381 u40 40) u104 104),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 Z1860 116),Z5657,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u63 Z2808 63),Z6780,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u38 Z260 38),Z3879,(R Z7689 u94 94),(R u38 Z260 38)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4960 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2143,(R Z5843 u106 106),Z2143,Z2143⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6974,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z483,(R Z4164 u106 106),Z7838,Z483⟩,⟨Z1362,Z5111,Z1362,Z1362⟩,⟨Z2345,Z6152,Z2345,Z2345⟩,⟨(R Z3229 u94 94),(R Z7123 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z697,Z4510,Z697,Z697⟩,⟨Z1553,Z5503,Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R (R Z7469 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R Z965 u84 84),Z4815,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1930 38),Z5706,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2859,(R Z6829 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R Z7726 u94 94),(R u15 Z320 15)⟩,⟨Z1267,(R Z4988 u76 76),Z1267,Z1267⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,⟨(R u124 Z3110 124),Z7012,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,Z5142,Z1392,Z1392⟩,⟨(R u38 Z2362 38),(R Z6232 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3255 127),Z7150,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4544,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),Z5534,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6648 u40 40) u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3491,(R Z7278 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3759,Z7622,(R u20 Z147 20)⟩,⟨(R Z1046 u22 22),Z4853,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,Z5738,Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4064 u76 76),Z7757,(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,(R (R Z5014 u76 76) u106 106),Z1292,Z1292⟩,⟨Z2246,Z6030,Z2246,Z2246⟩,⟨(R u127 Z3152 127),(R Z7040 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z589,Z4380,Z589,Z589⟩,⟨(R u124 Z1433 124),(R Z5175 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6422 u40 40) u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),(R Z7175 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4656 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1761 u102 102),Z5573,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2634 113),Z6723,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R Z7321 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R (R Z7355 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4720,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1820,(R Z5633 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2744 113),(R Z6755 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R (R Z7660 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z4913 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,Z5783,Z2128,Z2128⟩,⟨(R u124 Z2992 124),Z6920,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4130,(R (R Z7819 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1318,(R Z5050 u76 76),Z1318,Z1318⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨Z3208,Z7102,Z3208,Z3208⟩⟩,⟨⟨Z677,Z4458,Z677,Z677⟩,⟨Z1503,Z5459,Z1503,Z1503⟩,⟨Z2503,(R Z6512 u94 94),Z2503,Z2503⟩,⟨Z3393,(R (R Z7227 u82 82) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7390,(R u1 Z39 1)⟩,⟨Z917,Z4754,Z917,Z917⟩,⟨(R u38 Z1873 38),Z5669,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2824 63),Z6808,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3927,(R Z7696 u94 94),(R u86 Z281 86)⟩,⟨Z1235,(R Z4968 u76 76),Z1235,Z1235⟩,⟨Z2147,(R Z5851 u106 106),Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,Z4174,Z7848,Z502⟩,⟨Z1367,Z5123,Z1367,Z1367⟩,⟨(R u38 Z2350 38),(R Z6184 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),Z7129,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,Z4524,Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5514 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7255 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7567 u94 94),(R u1 Z104 1)⟩,⟨(R u20 Z972 20),Z4822,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1934 38),Z5713,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6835 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,Z7742,(R u79 Z335 79)⟩,⟨Z1274,(R (R Z4995 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2215,(R Z5986 u94 94),Z2215,Z2215⟩,⟨(R u124 (R u116 Z3114 116) 124),(R (R Z7017 u40 40) u104 104),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4344 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1396 20),Z5147,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u38 Z2366 38),Z6272,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3259 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4568,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5538,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6654,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R Z7286 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3763,(R Z7633 u94 94),(R u20 Z160 20)⟩,⟨(R u86 Z1053 86),Z4858,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),Z5743,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),Z6869,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4072 u76 76),Z7762,(R u88 Z391 88)⟩,⟨Z1296,(R Z5018 u76 76),Z1296,Z1296⟩,⟨Z2253,Z6050,Z2253,Z2253⟩,⟨(R u127 Z3163 127),(R Z7047 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4404,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1453,Z5183,Z1453,Z1453⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6448,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7180 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4660 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,Z5585,Z1770,Z1770⟩,⟨(R u124 (R u116 Z2681 116) 124),(R Z6731 u82 82),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3559,Z7328,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7361,(R u65 Z26 65)⟩,⟨(R Z810 u76 76),(R Z4737 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5639,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2764,(R Z6763 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R (R Z7669 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z4917 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R Z5819 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3004 124),(R (R Z6925 u40 40) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z463,Z4138,(R (R Z7825 u40 40) u104 104),Z463⟩,⟨(R (R Z1336 u82 82) u94 94),Z5088,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2329,(R Z6128 u94 94),Z2329,Z2329⟩,⟨Z3215,(R (R Z7111 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z689,Z4470,Z689,Z689⟩,⟨Z1510,Z5470,Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7237 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,(R Z7423 u94 94),(R u1 Z43 1)⟩,⟨Z934,Z4758,Z934,Z934⟩,⟨Z1897,(R Z5688 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R Z6818 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3976 u76 76),(R Z7710 u94 94),(R Z295 u102 102)⟩,⟨Z1248,(R Z4975 u76 76),Z1248,Z1248⟩,⟨Z2151,Z5865,Z2151,Z2151⟩,⟨(R u127 Z3063 127),Z6995,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4186,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1375,Z5128,Z1375,Z1375⟩,⟨Z2354,(R (R Z6192 u82 82) u94 94),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7133,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4530,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5521,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3730,(R Z7583 u94 94),(R u65 Z118 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R Z4831 u106 106),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R u38 Z1944 38),Z5727,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6842,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4034,Z7747,(R u79 Z344 79)⟩,⟨Z1283,(R Z5002 u76 76),Z1283,Z1283⟩,⟨Z2236,(R (R Z6002 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u124 Z3120 124),Z7022,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z579,Z4356,Z579,Z579⟩,⟨(R u20 Z1402 20),Z5153,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2378,(R (R Z6323 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),Z4630,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5547,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6670,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R Z7296 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z180,Z3773,(R Z7639 u94 94),Z180⟩,⟨Z1064,Z4867,Z1064,Z1064⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6876,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R Z4084 u76 76),(R (R Z7777 u40 40) u104 104),Z406⟩,⟨Z1300,(R Z5032 u76 76),Z1300,Z1300⟩,⟨Z2264,Z6064,Z2264,Z2264⟩,⟨Z3175,Z7058,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4412,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6466 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z7186 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R Z4672 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,Z5594,Z1789,Z1789⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6737 u94 94),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3577,(R (R Z7336 u40 40) u104 104),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z7343 u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4696,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1809,Z5605,Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z6743,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3823,Z7646,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4897,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2104,(R Z5770 u106 106),Z2104,Z2104⟩,⟨Z2983,(R (R Z6894 u40 40) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R (R Z7802 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1305,(R (R Z5039 u76 76) u106 106),Z1305,Z1305⟩,⟨(R u124 Z2276 124),Z6082,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3196,Z7067,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),Z4426,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,Z5427,Z1493,Z1493⟩,⟨Z2477,Z6490,Z2477,Z2477⟩,⟨Z3335,(R Z7215 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R (R Z7377 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 Z1854 116),Z5653,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u86 Z2797 86),Z6774,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z244,Z3874,Z7681,Z244⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4955 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2140,(R Z5839 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3031 63),(R Z6960 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z478,Z4152,Z7833,Z478⟩,⟨Z1341,Z5104,Z1341,Z1341⟩,⟨Z2342,(R (R Z6143 u40 40) u104 104),Z2342,Z2342⟩,⟨(R Z3226 u94 94),(R Z7120 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,Z4494,Z694,Z694⟩,⟨(R Z1521 u22 22),(R Z5490 u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2527 113),Z6564,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R (R Z7247 u82 82) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R Z7443 u94 94),(R u65 Z65 65)⟩,⟨Z962,(R Z4806 u106 106),Z962,Z962⟩,⟨(R Z1922 u102 102),Z5695,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6824,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3996,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u15 Z309 15)⟩,⟨Z1262,(R Z4981 u76 76),Z1262,Z1262⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z7002 u40 40) u104 104),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4320,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,Z5137,Z1388,Z1388⟩,⟨(R u38 Z2359 38),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3252 127),Z7146,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4540,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1630 u24 24),Z5529,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R (R Z7613 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1038,Z4849,Z1038,Z1038⟩,⟨(R Z1998 u40 40),(R Z5734 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4050 u76 76),(R (R Z7753 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1289,(R Z5008 u76 76),Z1289,Z1289⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨(R u63 Z3128 63),Z7032,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,Z4372,Z586,Z586⟩,⟨Z1421,(R Z5172 u106 106),Z1421,Z1421⟩,⟨(R Z2397 u106 106),Z6404,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),Z7169,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4646,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1736,(R Z5568 u106 106),Z1736,Z1736⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6714 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3538,Z7303,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7349 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,Z5616,Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R Z6751 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,Z7651,(R u1 Z200 1)⟩,⟨Z1142,(R Z4909 u76 76),Z1142,Z1142⟩,⟨Z2109,Z5776,Z2109,Z2109⟩,⟨(R Z2989 u60 60),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4110 u76 76),Z7813,(R u65 Z441 65)⟩,⟨Z1311,(R Z5044 u76 76),Z1311,Z1311⟩,⟨Z2300,Z6098,Z2300,Z2300⟩,⟨Z3200,Z7097,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1497 u94 94),(R Z5447 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2493,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2493,Z2493⟩,⟨Z3373,(R Z7222 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R (R Z7382 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z878 20),(R Z4747 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u116 Z1864 116),Z5659,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u63 Z2811 63),(R Z6782 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3880,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u38 Z262 38)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4962 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2144,(R Z5844 u106 106),Z2144,Z2144⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6975 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z484,Z4168,Z7839,Z484⟩,⟨Z1363,Z5112,Z1363,Z1363⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7124 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,Z4516,Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5509,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R Z7251 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3716,(R (R Z7470 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R Z966 u84 84),Z4816,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1931 38),(R Z5710 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6831 u94 94),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z328 79),Z4006,(R Z7729 u94 94),(R u79 Z328 79)⟩,⟨Z1268,(R Z4990 u76 76),Z1268,Z1268⟩,⟨Z2211,Z5978,Z2211,Z2211⟩,⟨(R u124 (R u116 Z3111 116) 124),Z7014,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4328,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,Z5143,Z1393,Z1393⟩,⟨(R u38 Z2363 38),Z6243,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3256 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4550,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1655 u94 94),(R Z5535 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6650 u40 40) u104 104),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3493,(R Z7282 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3760,Z7623,(R u20 Z153 20)⟩,⟨(R Z1048 u22 22),Z4854,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,Z5739,Z2019,Z2019⟩,⟨(R u113 Z2943 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4066 u76 76),Z7758,(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,(R Z5015 u76 76),Z1293,Z1293⟩,⟨Z2247,(R Z6034 u82 82),Z2247,Z2247⟩,⟨(R u127 Z3153 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,Z4392,Z590,Z590⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5177 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6423 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7176 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4657 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u106 106),Z5576,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2635 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,Z7322,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7356,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z4726,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1822,(R Z5634 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,Z7665,(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R (R Z4914 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),Z5785,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z2995 124),(R Z6921 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4132,(R (R Z7821 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1324,(R Z5051 u76 76),Z1324,Z1324⟩,⟨Z2319,Z6118,Z2319,Z2319⟩,⟨Z3209,Z7106,Z3209,Z3209⟩⟩,⟨⟨Z679,Z4460,Z679,Z679⟩,⟨Z1504,Z5460,Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R Z6530 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3394,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7394,(R u1 Z40 1)⟩,⟨(R u20 Z922 20),Z4755,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1874 38),Z5671,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2826 63),(R (R Z6811 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3930,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u86 Z285 86)⟩,⟨Z1236,(R Z4969 u76 76),Z1236,Z1236⟩,⟨Z2148,Z5853,Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z6988 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4176,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1369,Z5124,Z1369,Z1369⟩,⟨Z2351,(R Z6186 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,(R Z4525 u106 106),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5517,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),Z6610,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R Z7256 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,(R (R Z7571 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u20 Z973 20),Z4823,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1941 38),Z5714,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6838 u94 94),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4022 u106 106),Z7743,(R u79 Z340 79)⟩,⟨Z1277,(R Z4998 u76 76),Z1277,Z1277⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R Z7018 u40 40) u104 104),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4346,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1397,(R Z5150 u106 106),Z1397,Z1397⟩,⟨Z2367,Z6292,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4580,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5539,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6658,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R Z7288 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3764,(R Z7635 u94 94),(R u20 Z161 20)⟩,⟨(R u86 Z1057 86),(R Z4861 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),Z5744,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),Z6870,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4074 u76 76),Z7764,(R u88 Z393 88)⟩,⟨Z1297,(R Z5020 u76 76),Z1297,Z1297⟩,⟨Z2255,Z6054,Z2255,Z2255⟩,⟨(R u127 Z3164 127),(R Z7048 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4406,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1455,Z5186,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6452 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4662 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1786,Z5587,Z1786,Z1786⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6732,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3566,Z7330,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R (R Z7363 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z811,(R Z4738 u76 76),Z811,Z811⟩,⟨(R (R Z1844 u40 40) u52 52),Z5640,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u38 Z2767 38),Z6764,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R (R Z7671 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z4918 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z5820 u106 106),Z2135,Z2135⟩,⟨(R u124 Z3006 124),Z6926,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z471,Z4140,(R (R Z7826 u40 40) u104 104),Z471⟩,⟨(R Z1337 u94 94),Z5089,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2330,Z6130,Z2330,Z2330⟩,⟨Z3217,Z7112,Z3217,Z3217⟩⟩,⟨⟨Z690,Z4472,Z690,Z690⟩,⟨Z1512,Z5472,Z1512,Z1512⟩,⟨(R u49 Z2518 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R (R Z7240 u82 82) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7426,(R u1 Z44 1)⟩,⟨Z935,(R Z4761 u106 106),Z935,Z935⟩,⟨Z1912,(R Z5689 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z6819,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3978,(R (R (R Z7712 u40 40) u94 94) u104 104),Z300⟩,⟨Z1256,(R Z4976 u76 76),Z1256,Z1256⟩,⟨Z2152,Z5867,Z2152,Z2152⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6996,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4188,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1376,Z5130,Z1376,Z1376⟩,⟨Z2355,(R Z6196 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z7135,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,Z4532,Z719,Z719⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R Z7268 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R Z7584 u94 94),(R u65 Z126 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z4838,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5728,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6844,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4036,(R (R Z7748 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1285,(R Z5004 u76 76),Z1285,Z1285⟩,⟨Z2237,(R (R Z6003 u40 40) u104 104),Z2237,Z2237⟩,⟨Z3124,Z7026,Z3124,Z3124⟩⟩,⟨⟨Z580,Z4358,Z580,Z580⟩,⟨(R u20 Z1405 20),Z5154,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2384,Z6326,Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z7163,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2619 u52 52),Z6672,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3522,Z7297,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3774,(R Z7642 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,(R Z4876 u106 106),Z1075,Z1075⟩,⟨Z2084,Z5751,Z2084,Z2084⟩,⟨Z2961,Z6877,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R Z4090 u76 76),(R (R Z7780 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1301,(R Z5033 u76 76),Z1301,Z1301⟩,⟨(R Z2265 u60 60),Z6070,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3177,(R (R Z7061 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4418,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z5419,Z1471,Z1471⟩,⟨Z2454,(R (R Z6467 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3318,(R Z7187 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,Z5595,Z1796,Z1796⟩,⟨Z2700,Z6738,Z2700,Z2700⟩,⟨Z3578,Z7338,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33669 ok33669)
