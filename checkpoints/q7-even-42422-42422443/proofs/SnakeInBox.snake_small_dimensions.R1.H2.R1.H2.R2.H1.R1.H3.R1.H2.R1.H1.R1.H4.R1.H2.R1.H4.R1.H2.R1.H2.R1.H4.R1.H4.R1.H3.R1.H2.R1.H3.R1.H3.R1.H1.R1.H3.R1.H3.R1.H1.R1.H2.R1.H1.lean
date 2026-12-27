import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s33897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1062930883168501780) (lf 57349)) (node (lf 1269903) (lf 109960827469840) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 109963645714490) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 945866978798223434) (lf 8255332435) (lf 8255332435))) (node (node (lf 1188963496369373188) (lf 107215269134360) (lf 9002839868166017318962) (lf 1188963496369373188)) (node (lf 61026049810471) (lf 981897974504865816) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 13691224148) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641107641) (lf 8117315064743311228936) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140973577) (lf 837769597188259894) (lf 972880880585080892) (lf 1140973577)) (node (lf 1405189058732695606) (lf 1671212) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778327) (lf 860280996711710732) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907))) (node (node (lf 1946378251) (lf 113260637421646) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 13423263798) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 972870984376451114) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473723) (lf 972854492306014220) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3285391) (lf 8117414160427787976742) (lf 1335431)) (node (lf 1319057) (lf 927827290380009496) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 1117004870659801152) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 1062964968028889170) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403029131) (lf 819744752848519196) (lf 7969840217733447778360) (lf 10403029131)) (node (lf 16174817455) (lf 13423050780) (lf 16174817455) (lf 16174817455)) (node (lf 1108004270019068102) (lf 9150566958536455831630) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846250203) (lf 9002812823478508863496) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 981886984287633466) (lf 8117513256112264724548) (lf 5570207763)) (node (lf 138001394393267) (lf 1080969471201902636) (lf 138001394393267) (lf 138001394393267)) (node (lf 13060808272824844976194) (lf 990896930777956364) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178773) (lf 7305676342096147333132) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 1117024662070427760) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 131954281152576) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846250155) (lf 1062954527366152242) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 8707628896098669903892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 3416479) (lf 7969822195638356869162) (lf 172037)) (node (lf 11745419399) (lf 95663149137944) (lf 11745419399) (lf 11745419399)) (node (lf 22549495824) (lf 119860459274330) (lf 22549495824) (lf 22549495824)) (node (lf 8121147447) (lf 134148204068959) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997286160605188) (lf 1335340) (lf 7969939296925250109496) (lf 9887652997286160605188)) (node (lf 133602945163411) (lf 7600923335263932383260) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711885001) (lf 134153237332063) (lf 16711885001) (lf 16711885001)) (node (lf 1056863) (lf 846751503716155400) (lf 1056863) (lf 1056863))) (node (node (lf 46730922074117) (lf 1080971125838446656) (lf 1098987168515031110) (lf 46730922074117)) (node (lf 68723570860061) (lf 113255335444524) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 909832138022010900) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 7969822179145682452492) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230797) (lf 702640712344371216) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 16644669560) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080994218402152652) (lf 945860937725395004) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3260753) (lf 7453331363877431509012) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4764917767) (lf 864780748316999696) (lf 8117459198623085019178) (lf 4764917767)) (node (lf 102816082649227) (lf 112163071459352) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369477) (lf 1117010368754810966) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077785) (lf 9002641686692668473352) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301739535) (lf 112163273687086) (lf 882808888037507132) (lf 5301739535)) (node (lf 101717107859607) (lf 7896134290838605381660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820175514) (lf 945830694914506760) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153058960071049406) (lf 9002920909869565952008) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12282159239) (lf 13691805780) (lf 9003002015344788996178) (lf 12282159239)) (node (lf 516143) (lf 11677958190) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 882810541465698342) (lf 7449944167) (lf 7449944167)) (node (lf 3457325) (lf 882782499758440460) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615890572) (lf 9664364560) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519692063694914) (lf 131956025983066) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 1062957277017636932) (lf 16040714415) (lf 16040714415)) (node (lf 3227993) (lf 8707754996888236507156) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 90119) (lf 3342691) (lf 7231889380094826070054) (lf 90119)) (node (lf 1564815) (lf 981896878617214992) (lf 1564815) (lf 1564815)) (node (lf 130306960629963) (lf 102262903570490) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846332147) (lf 990902975072010314) (lf 16846332147) (lf 16846332147))) (node (node (lf 13490004103) (lf 13691805720) (lf 9002857882564526833714) (lf 13490004103)) (node (lf 11142328850567594819598) (lf 981902372551442456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 117661435396182) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 7305676339897124077576) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10035172900632860393480) (lf 927841589735833654) (lf 8707854098070271393852) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 16107044908) (lf 16711622839) (lf 16711622839)) (node (lf 17248755873) (lf 860290892316508172) (lf 17248755873) (lf 17248755873)) (node (lf 3318163) (lf 666609717644263436) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957988797898440714) (lf 119859854393428) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 93465468461098) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 1062926485121990668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3309941) (lf 7748515307749944885286) (lf 1597579)) (node (lf 1466531) (lf 100059182366744) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 8855365002464456196160) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316500) (lf 990910671653404760) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 878307490923020316) (lf 9002857885863061717048) (lf 13624270987)) (node (lf 1974417) (lf 117658213859356) (lf 1974417) (lf 1974417)) (node (lf 1108003719927611542) (lf 1117005965608026190) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727732084845) (lf 7748461248061741924360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 107214866972730) (lf 9002983993249698086980) (lf 10134659219)) (node (lf 138001260109995) (lf 13422460972) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 1062954524816015372) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 8117333081340843999244) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569877) (lf 702640708586242064) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 13826064462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930605) (lf 882810542673657912) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260743) (lf 6936804515414115024916) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 7231970447087142141994) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1638424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 113263120121934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 6124949611188743929864) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720901) (lf 107215269134380) (lf 9002956965054864048184) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 927851484870721564) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626072694859) (lf 666607518017028104) (lf 67626072694859) (lf 67626072694859)) (node (lf 974943) (lf 8117450172732132589576) (lf 974943) (lf 974943))) (node (node (lf 85771907383428) (lf 107215269625920) (lf 9002956974950468698186) (lf 85771907383428)) (node (lf 68723570745373) (lf 131948912214060) (lf 68723570745373) (lf 68723570745373)) (node (lf 860261) (lf 972858889278578708) (lf 860261) (lf 860261)) (node (lf 3260709) (lf 9002839847275296391180) (lf 3260709) (lf 3260709))) (node (node (lf 103914654638221) (lf 819734300642869264) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486430125394151096454) (lf 119860592590926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 1062954528037240892) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 8707709960891962720276) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 89619862028304) (lf 7969903260431649685546) (lf 11208302727)) (node (lf 1053937981793255562) (lf 113263120072728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045651) (lf 119860190216282) (lf 64327672045651) (lf 64327672045651)) (node (lf 66527500640313) (lf 6789068426640514777096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956871) (lf 12483584058) (lf 7969885255928744820796) (lf 9731956871)) (node (lf 135801968320663) (lf 1116978477548601372) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 990896930509520904) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 9002956938666584981512) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301641) (lf 131955087138928) (lf 1062968266563846232) (lf 31337759301641)) (node (lf 1564847) (lf 109962840735790) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1062954526560845862) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 8117459182130410602508) (lf 3440943) (lf 3440943))) (node (node (lf 778273) (lf 136349106503696) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 16107143280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 909835989198389318) (lf 7584211053) (lf 7584211053)) (node (lf 3359067) (lf 9002920916466635718676) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260777) (lf 6936777503711955402790) (lf 9518817189505810874372)) (node (lf 2214830097) (lf 79173159387152) (lf 2214830097) (lf 2214830097)) (node (lf 121509793800333) (lf 963880284305670208) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 1062960569982378058) (lf 16577880243) (lf 16577880243))) (node (node (lf 900799099506311300) (lf 117658683621400) (lf 9002983983354093436978) (lf 900799099506311300)) (node (lf 11745419407) (lf 112160655376412) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 136353133068408) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 765686710423339016) (lf 2056315) (lf 2056315))) (node (node (lf 88520417976457) (lf 107214598537270) (lf 9003074060844199149628) (lf 88520417976457)) (node (lf 33539064487979) (lf 109963377033260) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181638816) (lf 891817738975625228) (lf 17181638816) (lf 17181638816)) (node (lf 3227913) (lf 6936723446222775697420) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 13087244372) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 860290894866645042) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 6936723450620822208532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1062940778773151782) (lf 1089541)) (node (lf 19596607492) (lf 13690568728) (lf 19596607492) (lf 19596607492)) (node (lf 130855776895118) (lf 1116998268757901376) (lf 130855776895118) (lf 130855776895118)) (node (lf 136355885498596) (lf 1098997064119607384) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7453250302387237781643) (lf 107212853379100) (lf 882806689014251576) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 10469998620) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882073) (lf 1117012562409111636) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419772) (lf 8707691939896383438856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013723795) (lf 927847087293972544) (lf 9003074065242245660740) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 136352864600108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 1098955282677751820) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 6936777489418304241676) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280084) (lf 109960826650640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 16107765872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429734148749317144620) (lf 972882535221231672) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195211) (lf 7748461254658811691028) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 846770195413827626) (lf 13221666949)) (node (lf 1515657) (lf 14362001432) (lf 1515657) (lf 1515657)) (node (lf 133605361377491) (lf 1117005970708299854) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 6936606350433440595976) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 10939433004) (lf 9002983986652628320312) (lf 702640716170477700)) (node (lf 31339772796967) (lf 109961632776220) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 860290892048072712) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 7453376393276635529224) (lf 2105583) (lf 2105583))) (node (node (lf 85771907383428) (lf 13423370324) (lf 1062960569982451786) (lf 85771907383428)) (node (lf 105565801365660) (lf 1080983764853276716) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564549) (lf 105013293416468) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 7748479264659274694668) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 1080943082922672144) (lf 121506572181645) (lf 121506572181645)) (node (lf 110514274869385) (lf 14630469716) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 909834889686761540) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 7748515297854340235284) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 945849387216158762) (lf 11208417415)) (node (lf 3020251149) (lf 131954818023448) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 981897982155374670) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643491687329514818043960) (lf 7453151213295266594824) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13892706443) (lf 688195) (lf 9002902924058358759484) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 11677319212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567303803656110108) (lf 1062954524547579912) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 17249018097) (lf 1098953083654569992) (lf 17249018097) (lf 17249018097))) (node (node (lf 31338296188937) (lf 113260637093966) (lf 9003074078436385194076) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 963865983540953134) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 860288695306485802) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 8117477196528920117260) (lf 3277107) (lf 3277107))) (node (node (lf 778267) (lf 900825488254566416) (lf 778267) (lf 778267)) (node (lf 129207314784459) (lf 963880283634581558) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 990900776048754758) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490139) (lf 8707809040083765051412) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 7969822193439333613606) (lf 1335429)) (node (lf 4362346513) (lf 819740897712504856) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 109964048695360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 990907373118521426) (lf 2007157) (lf 2007157))) (node (node (lf 5033287691) (lf 13087244312) (lf 7231970454783723536440) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 918829991964557340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 8043744299713359953998) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255266875) (lf 7305712368694143107080) (lf 8255266875) (lf 8255266875))) (node (node (lf 720655664502898824) (lf 112163273785402) (lf 7748542345840383574084) (lf 720655664502898824)) (node (lf 94905178124558541550665754) (lf 109964048203820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 945860934504169484) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 9002758782482003574796) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 1080983768276009050) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 113262583201856) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 909832140035276850) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 9002758786880050085908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 9002812842170206535722) (lf 4630585349)) (node (lf 56628540203047) (lf 131948911886360) (lf 56628540203047) (lf 56628540203047)) (node (lf 22549495886) (lf 1116998269026631744) (lf 22549495886) (lf 22549495886)) (node (lf 16645005540) (lf 1098999263142862940) (lf 16645005540) (lf 16645005540))) (node (node (lf 9887580933094851559428) (lf 1080953531236483100) (lf 8707755016679445807160) (lf 9887580933094851559428)) (node (lf 1378164161762451474) (lf 918836589034422300) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1549304248486494232) (lf 9150566962934502342742) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 114852675792886373586534460) (lf 7453331357280361742344) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161436819) (lf 963877535526600768) (lf 945864780378947654) (lf 14161436819)) (node (lf 35738222026781) (lf 117661435084844) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 860290892853379092) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 7231952416195958210572) (lf 3359007) (lf 3359007))) (node (node (lf 86322065875085) (lf 85771570872336) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 1671252) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507057873101) (lf 1062950674377728056) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342667) (lf 8707691946493453205524) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1543577607) (lf 734172510832263184) (lf 8707746001783609655338) (lf 1543577607)) (node (lf 32438747488267) (lf 1015832) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771729391762) (lf 131954818023508) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 7748263089678137262088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918820095354028164) (lf 136352529055788) (lf 9003074058645175894072) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 1080976071224852508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 891787499385962504) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 9002902895471056437256) (lf 2056383) (lf 2056383))) (node (node (lf 5838675991) (lf 13423108220) (lf 972892975212986450) (lf 5838675991)) (node (lf 1564735) (lf 13423198254) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1098983322371915796) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 8707709956493916209164) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 100065222246416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 110514207752328) (lf 119861129461846) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943823) (lf 972885278027612228) (lf 16040943823) (lf 16040943823)) (node (lf 3490135) (lf 8707745989688981749780) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 89620666875928) (lf 1062942977796407338) (lf 1122313)) (node (lf 7315365933) (lf 13690896408) (lf 7315365933) (lf 7315365933)) (node (lf 64327403610181) (lf 117661435084884) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554745) (lf 8707529810309797806088) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7600842263877932630150) (lf 16107462768) (lf 8117513251714218213436) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 12214255660) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733389981) (lf 860268902083624972) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105537) (lf 6789068428839538032652) (lf 2105537) (lf 2105537))) (node (node (lf 84628054252196339615170568) (lf 981897979403911246) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559201) (lf 95665833803822) (lf 12953559201) (lf 12953559201)) (node (lf 66528037642341) (lf 891817740988891178) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522871) (lf 8117513225325939146764) (lf 3522871) (lf 3522871))) (node (node (lf 1319063) (lf 109960827142160) (lf 1319063) (lf 1319063)) (node (lf 8634058124478226456770) (lf 900825491073138746) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 1062958370959122502) (lf 1990771) (lf 1990771)) (node (lf 3244381) (lf 8707836061681529323540) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1098959680724336660) (lf 90117)) (node (lf 1564827) (lf 927853683088670736) (lf 1564827) (lf 1564827)) (node (lf 121509793849541) (lf 112162668970042) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255332403) (lf 972888583004946506) (lf 8255332403) (lf 8255332403))) (node (node (lf 1188963496839159814) (lf 13423108120) (lf 8117414167024857743410) (lf 1188963496839159814)) (node (lf 11142112669538808283150) (lf 1080977167783411736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045589) (lf 981902380201885782) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956054201) (lf 6567806576947399835656) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1140957193) (lf 864791194952532022) (lf 8707836083671761879100) (lf 1140957193)) (node (lf 1405189058262908952) (lf 13825065004) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778319) (lf 765688908842614796) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 7748299120674179547148) (lf 3252619) (lf 3252619))) (node (node (lf 3959660571) (lf 113262784905294) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 13691699254) (lf 581699) (lf 581699)) (node (lf 1621361844068098150) (lf 990896932791222314) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506491) (lf 8707836057283482812428) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3482023) (lf 846767996390572070) (lf 1597575)) (node (lf 1581217) (lf 1116978477548142616) (lf 1581217) (lf 1581217)) (node (lf 5302214727) (lf 112163071950912) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582389332) (lf 1098993765584617535) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 8117414170323392626744) (lf 11476770955)) (node (lf 16174669969) (lf 13691486236) (lf 16174669969) (lf 16174669969)) (node (lf 972895731106496662) (lf 981897976786665550) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846250171) (lf 6936804508817045258248) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 981891933633462330) (lf 945863680867319876) (lf 3422773267)) (node (lf 103916399583387) (lf 1116998268757737516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 990868890211549196) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 7453250294686092181516) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 131952335093872) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649893058) (lf 136352327729216) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15772246187) (lf 1062947375842844722) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 9002776801278559600660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 828755796904312874) (lf 4630683653)) (node (lf 15503581351) (lf 12214255640) (lf 15503581351) (lf 15503581351)) (node (lf 1728595) (lf 131955087179888) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 1099008064269221996) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720907) (lf 548908) (lf 8117513249515194957880) (lf 86321394720907)) (node (lf 133603213598867) (lf 864776895999770652) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221000) (lf 860264503768612872) (lf 136354006221000) (lf 136354006221000)) (node (lf 1007735) (lf 8707709954294892953608) (lf 1007735) (lf 1007735))) (node (node (lf 10182728842672787832836) (lf 1116998271643877440) (lf 9003074066341757288518) (lf 10182728842672787832836)) (node (lf 35738221912093) (lf 1080977167783411756) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 8117396131735627300876) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 8043483056850111528976) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 1671292) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957302051020) (lf 972880879981101116) (lf 131957302051020) (lf 131957302051020)) (node (lf 3293521) (lf 7969840197942238478356) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4765048839) (lf 878307490117713936) (lf 8707755008982864412714) (lf 4765048839)) (node (lf 129205167022219) (lf 963875879145439256) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327403610195) (lf 117661166960726) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077753) (lf 6124985639985762959368) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154239495) (lf 95663149309998) (lf 8707746011679214305340) (lf 3154239495)) (node (lf 135802102669463) (lf 8043708243428550230044) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 972882532000006152) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105473) (lf 8117513223126915891208) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 117661435977814) (lf 1098993765584797778) (lf 14429642887)) (node (lf 1581247) (lf 900825490267832366) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 882796792805621798) (lf 7986815079) (lf 7986815079)) (node (lf 3522861) (lf 8707745985290935238668) (lf 3522861) (lf 3522861))) (node (node (lf 270363) (lf 117657408552976) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 136354072559706) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 1062957271447494724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 9002902902068126203924) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 7453250308979743342630) (lf 155655)) (node (lf 855771900466610318) (lf 7896134284241535614992) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 121509793849485) (lf 112163609378880) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662547) (lf 111063493050442) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731907717) (lf 113260637044760) (lf 9002893911361545863218) (lf 9731907717)) (node (lf 11745452199) (lf 1117024657037197336) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 119860458651738) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531563521802424) (lf 7453250292487068925960) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 79724190736521) (lf 927848737836482614) (lf 9003002003250161090620) (lf 79724190736521)) (node (lf 16711688377) (lf 16643981356) (lf 16711688377) (lf 16711688377)) (node (lf 17181671640) (lf 882810539720867852) (lf 17181671640) (lf 17181671640)) (node (lf 3350935) (lf 8707529812508821061644) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 131954482479188) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 13423296570) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1062954526829281322) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 1098955282677825548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3342709) (lf 8707745999584586399782) (lf 1335443)) (node (lf 19596148740) (lf 102258474057752) (lf 19596148740) (lf 19596148740)) (node (lf 113813078204559) (lf 9150512907644345892928) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798484) (lf 118754235899992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 927831143905607708) (lf 7748515317645549535288) (lf 11476885643)) (node (lf 16174817425) (lf 119857237147676) (lf 16174817425) (lf 16174817425)) (node (lf 1777753) (lf 981902372551442516) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 7969822176946659196936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 109964049014848) (lf 9003002007648207601732) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 117661166649388) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 1062926485121916940) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 765688909446594572) (lf 3490073) (lf 3490073))) (node (node (lf 51131384569869) (lf 79167790186512) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026932878448541828) (lf 1638484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792429613) (lf 882806688410271800) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293511) (lf 7231952420594004721684) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 7748479281151949111338) (lf 13221568645)) (node (lf 1515687) (lf 1671192) (lf 1515687) (lf 1515687)) (node (lf 102158438002440724053245970) (lf 963883583377424462) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 6272523563778688778248) (lf 16577880279) (lf 16577880279))) (node (node (lf 112709673787525) (lf 13423108140) (lf 8117540271112959230008) (lf 112709673787525)) (node (lf 1089973376418857106) (lf 109961632448540) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694811) (lf 860278797419986952) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138689183988937637950) (lf 882780300735184904) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 13691846819) (lf 9002983996548232970314) (lf 85771907383428)) (node (lf 106115557187741) (lf 136347495596076) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 972858889748545556) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 7231970430594467725324) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682637) (lf 864770297587662864) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466154191170060422) (lf 136353267253326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 1098983325056270396) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 9002857866071852417044) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355786375) (lf 107212048072720) (lf 909820590197129258) (lf 13355786375)) (node (lf 1053944578863022218) (lf 13422460952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995624981) (lf 1117024662405972080) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943320) (lf 6936642379230459625480) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11745239183) (lf 1638595) (lf 8117459208518689669180) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 85770229153820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 990866691188293640) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 990866691792273416) (lf 8658034801) (lf 8658034801))) (node (node (lf 31337759285257) (lf 136353133650040) (lf 9003074076237361938520) (lf 31337759285257)) (node (lf 1581121) (lf 927853685101936686) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1062940778773078054) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 891789699013197836) (lf 3457327) (lf 3457327))) (node (node (lf 221207) (lf 9664692240) (lf 221207) (lf 221207)) (node (lf 120410416455883) (lf 16644014200) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211049) (lf 909835982755938374) (lf 7584211049) (lf 7584211049)) (node (lf 3391835) (lf 7969939277134040809492) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 9002812839971183280166) (lf 1106053)) (node (lf 4362346525) (lf 981863891926204432) (lf 4362346525) (lf 4362346525)) (node (lf 130305886822541) (lf 981894682815184960) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315731) (lf 1098989372571549770) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 117660831105048) (lf 1062947375842918450) (lf 1138699)) (node (lf 96218744414351) (lf 85767544471580) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 963883575726997582) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615723) (lf 8707628889501600137224) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731940489) (lf 864793393975787578) (lf 8117459212916736180292) (lf 9731940489)) (node (lf 32439015923739) (lf 1116992771199516716) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 891789698409218060) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 7231871351402665394188) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 981902379597906006) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487139394) (lf 12483264570) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 882810542271004722) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 7231871355800711905300) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1098969576328986662) (lf 872488965)) (node (lf 160535408902148) (lf 5637505048) (lf 160535408902148) (lf 160535408902148)) (node (lf 130855776862350) (lf 105561438453824) (lf 130855776862350) (lf 130855776862350)) (node (lf 16645005554) (lf 120959097700444) (lf 16645005554) (lf 16645005554))) (node (node (lf 1155085) (lf 963877533110681628) (lf 8707746009480191049784) (lf 1155085)) (node (lf 63225878470707) (lf 918834390011133980) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426865689) (lf 1117024657037197396) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658288700) (lf 9002839845076273135624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161207443) (lf 927848738507571264) (lf 7748542346939895201862) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 13422788652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 860278798225293332) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 801717706465624076) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280076) (lf 112159849906192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 16644636792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314407980) (lf 972878680957845560) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244363) (lf 7969822183543728963604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 882786900221427845) (lf 3506559) (lf 8707709972986590625834) (lf 882786900221427845)) (node (lf 12349390984) (lf 14630469656) (lf 12349390984) (lf 12349390984)) (node (lf 120410953375891) (lf 113263120449614) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 13086916652) (lf 9003002001051137835064) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 927853683893977116) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 882810539452432392) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 7748524298456525225992) (lf 2105535) (lf 2105535))) (node (node (lf 10470203524) (lf 117661167542358) (lf 1098989367538286666) (lf 10470203524)) (node (lf 105565801365660) (lf 131949717749804) (lf 105565801365660) (lf 105565801365660)) (node (lf 958565) (lf 81370840555540) (lf 958565) (lf 958565)) (node (lf 3309863) (lf 7969840193544191967244) (lf 3309863) (lf 3309863))) (node (node (lf 121508719730837) (lf 1116971880478507024) (lf 121508719730837) (lf 121508719730837)) (node (lf 119310502125705) (lf 16107044948) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194343) (lf 909834883244310596) (lf 16175194343) (lf 16175194343)) (node (lf 3359063) (lf 7969876226739257507860) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 1116982327450206224) (lf 9002956957358282653738) (lf 13355901063)) (node (lf 7315234859) (lf 136352864600088) (lf 7315234859) (lf 7315234859)) (node (lf 51133264076869) (lf 1080977173957705806) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445145505848) (lf 7748299118475156291592) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222791) (lf 14362894422) (lf 909830485801779260) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 864786790262095916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846287716380) (lf 1062924286098661384) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105593) (lf 9003074032256896827400) (lf 2105593) (lf 2105593))) (node (node (lf 48932092846089) (lf 113262784577614) (lf 1099008059235991656) (lf 48932092846089)) (node (lf 11806492703664705601568) (lf 981880382318870574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 860290894329774122) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 909804097522712588) (lf 3359031) (lf 3359031))) (node (node (lf 778263) (lf 864770301614358544) (lf 778263) (lf 778263)) (node (lf 120410282221707) (lf 1117002670965456950) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194349) (lf 108864469794886) (lf 16175194349) (lf 16175194349)) (node (lf 3539291) (lf 9002956945263654748180) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 7231970444888118886438) (lf 1597573)) (node (lf 10805813393) (lf 864776894657298456) (lf 10805813393) (lf 10805813393)) (node (lf 1062962225558880396) (lf 927853686309896256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727597867123) (lf 115461539561554) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2885902347) (lf 89620667007004) (lf 7305757431078695960632) (lf 2885902347)) (node (lf 1581231) (lf 100066027552796) (lf 1581231) (lf 1581231)) (node (lf 119311441649815) (lf 9150548944137946316878) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255135803) (lf 7453286321284087955464) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 927848738104918074) (lf 8117477227315245695044) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 112163071459372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 945832893937762316) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 6789167508031340363788) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 1117012567442522202) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 12885590080) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 945860937054306354) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 6789167512429386874900) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 6936804527508742930474) (lf 1409392645)) (node (lf 1324114368627269638) (lf 136347495268376) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 22549217296) (lf 113263389507662) (lf 22549217296) (lf 22549217296)) (node (lf 8121147507) (lf 129755190755432) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887652990688889487364) (lf 1116999920441557020) (lf 9002902921859335503928) (lf 9887652990688889487364)) (node (lf 1378164162030886930) (lf 837755298235498524) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 14564384969) (lf 981902374833176662) (lf 14564384969) (lf 14564384969)) (node (lf 1056891) (lf 7748479262460251439112) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 981890282822516800) (lf 9002956972751445442630) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 131955086458924) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 7305739392490930634764) (lf 3408159) (lf 3408159))) (node (node (lf 103914386186389) (lf 7084252365015470014480) (lf 103914386186389) (lf 103914386186389)) (node (lf 113812943986823) (lf 14362968150) (lf 113812943986823) (lf 113812943986823)) (node (lf 132507057823949) (lf 1098979471933562936) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178833) (lf 9002839851673342902292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 89619861700624) (lf 9002893906963499352106) (lf 2617319431)) (node (lf 58827831894059) (lf 109963377033240) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 136352864600148) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393817) (lf 8117197971152999383048) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 918820095555379332) (lf 13087244332) (lf 7748515319844572790844) (lf 918820095555379332)) (node (lf 101717107957927) (lf 1117004868243882012) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241098) (lf 909832137216704520) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2023663) (lf 7748542312855034740744) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 113263389204558) (lf 8707836095766389784658) (lf 5838921751)) (node (lf 532543) (lf 13691633710) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1098959680724262932) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 9002857861673805905932) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939732) (lf 105562780467216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118760746303624) (lf 131955757547606) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040943791) (lf 990899676537126980) (lf 16040943791) (lf 16040943791)) (node (lf 3539287) (lf 9002893894868871446548) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13745036271623) (lf 107212852920344) (lf 1098971775352242218) (lf 13745036271623)) (node (lf 7315234829) (lf 117661435084824) (lf 7315234829) (lf 7315234829)) (node (lf 48933972254741) (lf 119860458373204) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 9002677715489687502856) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187857) (lf 16644333688) (lf 945859282820808764) (lf 1187857)) (node (lf 66524279136281) (lf 12482723884) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832738461) (lf 666609717040283660) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 6936642381429482881036) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210760) (lf 981897981551394894) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17248559293) (lf 8043744282121173909550) (lf 17248559293) (lf 17248559293)) (node (lf 13282196226605860044900) (lf 909832139498405930) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 945832894541742092) (lf 3277113) (lf 3277113))) (node (node (lf 1319055) (lf 963880281084444688) (lf 1319055) (lf 1319055)) (node (lf 8043708269824413548682) (lf 918839889582620730) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 1098987173548294214) (lf 7852679251) (lf 7852679251)) (node (lf 3277149) (lf 9002983966861419020308) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 9003074038853966594068) (lf 155653)) (node (lf 1237135) (lf 112159850397712) (lf 1237135) (lf 1237135)) (node (lf 130305886871749) (lf 1117004870257147962) (lf 130305886871749) (lf 130305886871749)) (node (lf 7718199347) (lf 972888576562495562) (lf 7718199347) (lf 7718199347))) (node (node (lf 1188963496839159812) (lf 13423370264) (lf 846774593460338738) (lf 1188963496839159812)) (node (lf 11142328850567594852390) (lf 131948912214040) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 1080981572004216918) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284696) (lf 6936741458422261956616) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2214731789) (lf 878307492667850806) (lf 9002983988851651575868) (lf 2214731789)) (node (lf 12953526455) (lf 688172) (lf 12953526455) (lf 12953526455)) (node (lf 17248788697) (lf 860285394758287372) (lf 17248788697) (lf 17248788697)) (node (lf 3285391) (lf 7969660049559096819724) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 117660831105108) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 12214501430) (lf 614467) (lf 614467)) (node (lf 1621361844068098148) (lf 990885382885965866) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522875) (lf 9002983962463372509196) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3539313) (lf 8707709970787567370278) (lf 1204363)) (node (lf 1368227) (lf 95660598984728) (lf 1368227) (lf 1368227)) (node (lf 7449731147) (lf 7896134310629814681664) (lf 7449731147) (lf 7449731147)) (node (lf 13724936103172250681444) (lf 1098993770618060882) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 837759151358033948) (lf 846777891995222072) (lf 13624254603)) (node (lf 1581201) (lf 113260167282716) (lf 1581201) (lf 1581201)) (node (lf 1108004270019068054) (lf 9150666037728258162766) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846119099) (lf 7305739390291907379208) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 1080966176089964602) (lf 9002956971651933814852) (lf 5570256915)) (node (lf 138001394393259) (lf 13691846700) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 105012756545548) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 7748398199865981878284) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 131954482577520) (lf 33537050976269) (lf 33537050976269)) (node (lf 918844288368394372) (lf 12885917760) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9224444023324234301610) (lf 1098983324385181746) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 8707664924895688933396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 3506557) (lf 8707691958588081111082) (lf 565253)) (node (lf 12282290311) (lf 12482723864) (lf 12282290311) (lf 12282290311)) (node (lf 50033618231379) (lf 136353133691000) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1099008059235991647) (lf 16712130791) (lf 16712130791))) (node (node (lf 112709673787531) (lf 100066497314860) (lf 945857083797553208) (lf 112709673787531)) (node (lf 837769598262853778) (lf 9150449837458353291292) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 630578720997998600) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 9002857859474782650376) (lf 1007727) (lf 1007727))) (node (node (lf 10182981044251920580612) (lf 1116999922857476160) (lf 8117513259410799607882) (lf 10182981044251920580612)) (node (lf 68723839311917) (lf 117653516222508) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 945860935041040404) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 828739304229896204) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 702640715028725776) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489772093634) (lf 13825114190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307833233612) (lf 105015977771068) (lf 130307833233612) (lf 130307833233612)) (node (lf 3342673) (lf 8117414150532183326740) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9597689991) (lf 109962102702096) (lf 9002902914162754109482) (lf 9597689991)) (node (lf 837765199679471754) (lf 1116998268757737496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369429) (lf 1080983770759037018) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305946681) (lf 6272559592575707807752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 107214061338670) (lf 9002893916859104002108) (lf 5301985295)) (node (lf 100617327796375) (lf 8855364982673246896156) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 972852292678778888) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 945830695518486536) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 119860459233370) (lf 9003074072938827055186) (lf 14429905047)) (node (lf 1564859) (lf 864786791604420654) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 891817740720455718) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 9002893890470824935436) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 119856431841296) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 14630748250) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 1098986074036666436) (lf 1974385) (lf 1974385)) (node (lf 3293529) (lf 7748542319452104507412) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 8707628905994274553894) (lf 548871)) (node (lf 1318945) (lf 981863889644453904) (lf 1318945) (lf 1318945)) (node (lf 130305886871693) (lf 927851487286640704) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 111057654505546) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004101) (lf 113262784528408) (lf 9002902918560800620594) (lf 13490004101)) (node (lf 11745452175) (lf 10469343260) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151174) (lf 1117024662674407536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315055288) (lf 7748398197666958622728) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9731956877) (lf 107214598209590) (lf 1062952873401057340) (lf 9731956877)) (node (lf 136352328261814) (lf 1015852) (lf 136352328261814) (lf 136352328261814)) (node (lf 14765719712) (lf 882782499154460684) (lf 14765719712) (lf 14765719712)) (node (lf 3178761) (lf 9002677717688710758412) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 136352529055828) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 13691732026) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1062942977796333610) (lf 7449960523) (lf 7449960523)) (node (lf 3440961) (lf 9003074034455920082956) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3252619) (lf 9002893904764476096550) (lf 1597587)) (node (lf 19596607532) (lf 105557411594264) (lf 19596607532) (lf 19596607532)) (node (lf 130855776895174) (lf 963875879145603136) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724936103172250566740) (lf 1062968272133914712) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 927848736091652124) (lf 7969876246530466807864) (lf 13624369291)) (node (lf 131954281660560) (lf 131951865233436) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882133) (lf 1080981565829988436) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366077) (lf 8117396129536604045320) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013707411) (lf 109964250579008) (lf 1062957271447568452) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 119860189937708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1098955282677489676) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 8707628891700623392780) (lf 3522841) (lf 3522841))) (node (node (lf 85835946946058649289785356) (lf 9663873040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 14362935382) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 891817741928415288) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 7305739396888977145876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 7969840210036866383914) (lf 10000375941)) (node (lf 1368201) (lf 13825064984) (lf 1368201) (lf 1368201)) (node (lf 102158438020455122562727954) (lf 981897981886939214) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 6567671468958578475016) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479126669) (lf 13691805740) (lf 972878681561825336) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 981894680399265820) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 860280996443275272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 8707745983091911983112) (lf 2105595) (lf 2105595))) (node (node (lf 10470203538) (lf 13691846851) (lf 8707854105766852788298) (lf 10470203538)) (node (lf 105565801365660) (lf 8322187308) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693637) (lf 990896931314827284) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 7305757406889440149516) (lf 3326245) (lf 3326245))) (node (node (lf 121508719763613) (lf 109960826814480) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486466157489704943750) (lf 13825441870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 891820491177246788) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 7305793440084505690132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 963859940119330832) (lf 8707773023381373927466) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 117661166649368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 136352864632952) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943288) (lf 7231790284410349322248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 1671331) (lf 891816087292264508) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 8043744272225569259548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 105012488110088) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 9003001974662858768392) (lf 8658034753) (lf 8658034753))) (node (node (lf 48929945329673) (lf 13691224131) (lf 1062970465587101788) (lf 48929945329673)) (node (lf 11806208975238779568160) (lf 112161863663662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 1098969576328912934) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 8707754992490189996044) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 900819990696345616) (lf 221199) (lf 221199)) (node (lf 129206509478091) (lf 900825490804703286) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194665) (lf 945864786217418822) (lf 7584194665) (lf 7584194665)) (node (lf 3440987) (lf 8117513229723985657876) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 6936804525309719674918) (lf 1138821)) (node (lf 2214797329) (lf 85764859985944) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629901) (lf 1080973874617516096) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846315699) (lf 1098989367538212938) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 119859854393368) (lf 1098976173398753330) (lf 2885787659)) (node (lf 131403384971431) (lf 1080949679992438812) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 981897974504915022) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615707) (lf 9002776794681489833992) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 878307492936286266) (lf 8707755023276515573828) (lf 10805715085)) (node (lf 67623924949035) (lf 109963645501484) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 909832137485139980) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 7748380185467472363532) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 1117010368419266646) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 13423345728) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 882803389875388466) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 7748380189865518874644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 9003074048749571244070) (lf 1409359877)) (node (lf 1368103) (lf 117653515894808) (lf 1368103) (lf 1368103)) (node (lf 1071970524325265550) (lf 8043744292016778559552) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136355885498596) (lf 120953259155548) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 24740957921293) (lf 981874339434151964) (lf 9002893914660080746552) (lf 24740957921293)) (node (lf 1378133375436873746) (lf 9150404801462079504412) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1549304248486510676) (lf 136347764326484) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792889672121417788) (lf 7231970428395444469768) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013756563) (lf 105564055699520) (lf 8707773038774536716358) (lf 12013756563)) (node (lf 1548349) (lf 113263388508204) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 860280997248581652) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 9002812825677532119052) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 79170474541072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 1638524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590572) (lf 105015709335608) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260747) (lf 8117396136133673811988) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 3539327) (lf 9002857878166480322602) (lf 1105927)) (node (lf 1400875) (lf 16107044888) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 117661166649428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 7305541231908302716936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918813498284261508) (lf 119857706909740) (lf 1062950674377801784) (lf 918813498284261508)) (node (lf 65424633258023) (lf 112160655704092) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 882780300131205128) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 8117459179931387346952) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 119860190535770) (lf 9003074068540780544074) (lf 1237015)) (node (lf 12685099164) (lf 136347764326444) (lf 12685099164) (lf 12685099164)) (node (lf 827461) (lf 1062954525352886292) (lf 827461) (lf 827461)) (node (lf 3326247) (lf 8117414146134136815628) (lf 3326247) (lf 3326247))) (node (node (lf 121508719730829) (lf 900815592649768976) (lf 121508719730829) (lf 121508719730829)) (node (lf 119310502109321) (lf 16643981396) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194319) (lf 945863686705791044) (lf 16175194319) (lf 16175194319)) (node (lf 3408215) (lf 8117450179329202356244) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 89619862355984) (lf 9002983978956046925866) (lf 13356032135)) (node (lf 59926403964941) (lf 13422788632) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672078421) (lf 1117005970976735310) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955257345633878072) (lf 8117233999950018412552) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892706439) (lf 14631067738) (lf 8707773033276978577468) (lf 13892706439)) (node (lf 1515577) (lf 109962840096812) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1098983321566609416) (lf 14832853197) (lf 14832853197)) (node (lf 17249018049) (lf 6124985642184786214924) (lf 17249018049) (lf 17249018049))) (node (node (lf 84628054144109948558278664) (lf 963883580894396494) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806492703664705568800) (lf 1080959575597416494) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1108016365720617126) (lf 882810541734133802) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424567) (lf 9002920912068589207564) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614215221262) (lf 112163608985616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 109963377606710) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 108858631249990) (lf 17248952557) (lf 17248952557)) (node (lf 3178845) (lf 8117540251321749930004) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 7305757421183091310630) (lf 1138823)) (node (lf 12953329821) (lf 109961631989784) (lf 12953329821) (lf 12953329821)) (node (lf 1062970472097464460) (lf 112163071623232) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528306159701) (lf 115455701016658) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033517067) (lf 10940022812) (lf 7453331383668640809016) (lf 5033517067)) (node (lf 1433745) (lf 102265050841116) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 963883578277150798) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 7748434226463977652232) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 102265520816186) (lf 9002920942854914785348) (lf 1812111379)) (node (lf 103916399648939) (lf 105558753935404) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 972882532268441612) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 6936741460621285212172) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 119857707188314) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342661) (lf 117660629778496) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943787) (lf 990896933328093234) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 6936741465019331723284) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106501) (lf 3375485) (lf 7231952432688632627242) (lf 106501)) (node (lf 1324114369164140550) (lf 8321859608) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 184725470298128) (lf 13691846740) (lf 184725470298128) (lf 184725470298128)) (node (lf 8121147495) (lf 129749620686943) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652997286160605194) (lf 89620667662364) (lf 7969903268128231079992) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 900825489059872796) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885015) (lf 107764958093380) (lf 16711885015) (lf 16711885015)) (node (lf 1056887) (lf 7969840191345168711688) (lf 1056887) (lf 1056887))) (node (node (lf 1220629) (lf 981891934036115520) (lf 8707854103567829532742) (lf 1220629)) (node (lf 33539064438813) (lf 136353133035564) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 882786897200971796) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 7453313345080875483148) (lf 3440927) (lf 3440927))) (node (node (lf 121506572230805) (lf 900805697044971536) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 14631403610) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152652) (lf 882810542942093372) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3211601) (lf 7231970434992514236436) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 7453376411968333201450) (lf 4764803079)) (node (lf 10994736874783114616842) (lf 112162400288792) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8929206034056095482002) (lf 13422788692) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393785) (lf 630578721601978376) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1171471) (lf 11678277678) (lf 7969876248729490063420) (lf 1171471)) (node (lf 101717107957911) (lf 112160656031772) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 909801897895477256) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023615) (lf 8117477194329896861704) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 113263389466702) (lf 9002984000946279481426) (lf 12282159251)) (node (lf 516155) (lf 11677630510) (lf 516155) (lf 516155)) (node (lf 134156258156740) (lf 860288695038050342) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375405) (lf 7748515293456293724172) (lf 3375405) (lf 3375405))) (node (node (lf 8117414157133615939724) (lf 13422952464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118760746287240) (lf 136353804124246) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911055) (lf 107764958167108) (lf 16040911055) (lf 16040911055)) (node (lf 3178841) (lf 7453376399873705295892) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13745036271621) (lf 1335320) (lf 9003074050948594499626) (lf 13745036271621)) (node (lf 11068532865973856059404) (lf 136353133035544) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327403610133) (lf 131955086458964) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283609) (lf 6936723444023752441864) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9346855575561) (lf 16644595832) (lf 8707809062073997606972) (lf 9346855575561)) (node (lf 66524816023577) (lf 12885426220) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510666272924) (lf 860278797688422412) (lf 121510666272924) (lf 121510666272924)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252200188107194376) (lf 1117005968225271886) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953526433) (lf 102266795671606) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860044900) (lf 945860936517435434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359035) (lf 8707809035685718540300) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 981894679593959440) (lf 1564833) (lf 1564833)) (node (lf 8634004080183119200394) (lf 864793388674187322) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1098987168514957382) (lf 7852679219) (lf 7852679219)) (node (lf 3293533) (lf 8707854076080038838292) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 548869) (lf 3195235) (lf 6936741474914936373286) (lf 548869)) (node (lf 1564823) (lf 963882480107700240) (lf 1564823) (lf 1564823)) (node (lf 112713566560397) (lf 112162669297722) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 990902981514461258) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731907719) (lf 13691543576) (lf 8707709977384637136946) (lf 9731907719)) (node (lf 11142328850567594852366) (lf 8322187288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1117010369023246422) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 7231889363602151653384) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731785) (lf 112163273752630) (lf 990895279094595644) (lf 2214731785)) (node (lf 136902151184567) (lf 14362001452) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832836769) (lf 860288693293219852) (lf 14832836769) (lf 14832836769)) (node (lf 3293443) (lf 8117234002149041668108) (lf 3293443) (lf 3293443))) (node (node (lf 6107389979) (lf 119857706909780) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 136351656640566) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 105014769811498) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 9003001976861882023948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3277173) (lf 9002857875967457067046) (lf 1335435)) (node (lf 1400995) (lf 360472) (lf 1400995) (lf 1400995)) (node (lf 5302214671) (lf 8043708263219759530048) (lf 5302214671) (lf 5302214671)) (node (lf 13724936103172250681428) (lf 1098993765584724050) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 8707709980683172020280) (lf 11476787339)) (node (lf 1974465) (lf 10469670940) (lf 1974465) (lf 1974465)) (node (lf 1108004270018969750) (lf 1080977168588996686) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1130536563082215610) (lf 7453313342881852227592) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 5570453523) (lf 102265521143866) (lf 8117540277710028996676) (lf 5570453523)) (node (lf 102816351084699) (lf 113263120072748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 76972794044428) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 7969759128750899150860) (lf 3408153) (lf 3408153))) (node (node (lf 51129237020685) (lf 136352529088632) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412634141899923931268) (lf 1671368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 860290895269298232) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 9002812830075578630164) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9002839863767970807850) (lf 9463472261)) (node (lf 15503646887) (lf 12885426200) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020456222141603906) (lf 13691846780) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479093899) (lf 105564055535660) (lf 8707809059874974351416) (lf 112710479093899)) (node (lf 1089973376620322978) (lf 112163609083932) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 7748515291257270468616) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046450943836164) (lf 105564056027200) (lf 945866979402203210) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 119852807913516) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8707691942095406694412) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682645) (lf 9664036880) (lf 121506840682645) (lf 121506840682645)) (node (lf 7896134315035445444742) (lf 117661569302606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957302001868) (lf 103361073111100) (lf 131957302001868) (lf 131957302001868)) (node (lf 3162451) (lf 846758100785922068) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 112161125957648) (lf 7748542331546732412970) (lf 10134560903)) (node (lf 1053944579064422562) (lf 13691846680) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 1117012567778066522) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621024313) (lf 6567707497755597504520) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 9731956875) (lf 107214061666350) (lf 7748524327043827548220) (lf 9731956875)) (node (lf 135801968418983) (lf 9150512887853136592924) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 990866690986729480) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 8707809033486695284744) (lf 8658067569) (lf 8658067569))) (node (node (lf 963870385950048390) (lf 131955086876784) (lf 9003002018643323879512) (lf 963870385950048390)) (node (lf 1564855) (lf 109962840408110) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 105014501376038) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 7453376395475658784780) (lf 3408175) (lf 3408175))) (node (node (lf 270351) (lf 131951059927056) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 136355548954736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 1098986069003329604) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342681) (lf 8707773011286746021908) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 9002776811174164250662) (lf 155659)) (node (lf 2214830105) (lf 1116971880478834704) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629957) (lf 109964048367680) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 1062960575552520266) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490069641) (lf 13086916632) (lf 9002920932959310135346) (lf 13490069641)) (node (lf 16040452267) (lf 109961632120860) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 131955086557296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410180837560) (lf 8117333079141820743688) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731956873) (lf 1080963977066709046) (lf 1098981670956892220) (lf 9731956873)) (node (lf 1531963) (lf 864791188308672556) (lf 1531963) (lf 1531963)) (node (lf 17181671584) (lf 891789696731439116) (lf 17181671584) (lf 17181671584)) (node (lf 3211529) (lf 6272640659568023879692) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 10939760724) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 12482936890) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 1098983323848310826) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 6789149498030877360148) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 9002956955159259398182) (lf 7158066364012550996100)) (node (lf 160535408902148) (lf 13422133272) (lf 160535408902148) (lf 160535408902148)) (node (lf 113813011087502) (lf 1080969471202066496) (lf 113813011087502) (lf 113813011087502)) (node (lf 136355885498596) (lf 1062968266563772504) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13624500363) (lf 89620667334684) (lf 8117450199120411656248) (lf 13624500363)) (node (lf 1466419) (lf 136349911810076) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 117656066375764) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419804) (lf 828737105206640648) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161191059) (lf 112163273834560) (lf 1098986069003403332) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 131954818023468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1098983321835044876) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 9002776796880513089548) (lf 3244315) (lf 3244315))) (node (node (lf 85837127537679366701088780) (lf 864770297587499024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 14631370842) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016824881924623630630956) (lf 909832140437930040) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162443) (lf 7453313349478921994260) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 8117414162626811232298) (lf 13221601413)) (node (lf 12416508041) (lf 688152) (lf 12416508041) (lf 12416508041)) (node (lf 102158438020456222074355730) (lf 1080977173689270350) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 6789032397843495747592) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 113260637044780) (lf 8707836081472738623544) (lf 112710479093893)) (node (lf 1499191) (lf 1117002669220626460) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 860285394489851912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 9002893888271801679880) (lf 2105591) (lf 2105591))) (node (node (lf 10000416900) (lf 113263120769102) (lf 9003002010946742485066) (lf 10000416900)) (node (lf 12886450362) (lf 1080981565829988396) (lf 12886450362) (lf 12886450362)) (node (lf 893029) (lf 990873288258060308) (lf 893029) (lf 893029)) (node (lf 3162407) (lf 7453331359479384997900) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 112159850070032) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 14362001492) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 891820484734795844) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 7453367392674450538516) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 981874338628845584) (lf 9002920928561263624234) (lf 13355835527)) (node (lf 4094009387) (lf 119860189937688) (lf 4094009387) (lf 4094009387)) (node (lf 46734814781461) (lf 113263388557390) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 7305577260705321746440) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 1671363) (lf 8707755018878469062716) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1116978477817331740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287716436) (lf 74773770788872) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8657969217) (lf 1062924286098735112) (lf 8657969217) (lf 8657969217))) (node (node (lf 48932092846101) (lf 13691805820) (lf 1098999263142936668) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 927837186387722286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 860285396771553322) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 9002902897670079692812) (lf 3227955) (lf 3227955))) (node (node (lf 516123) (lf 900822189719633936) (lf 516123) (lf 516123)) (node (lf 113813212455051) (lf 918839889314185270) (lf 113813212455051) (lf 113813212455051)) (node (lf 8657969257) (lf 972886377539240006) (lf 8657969257) (lf 8657969257)) (node (lf 3473755) (lf 945837292588253204) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 7231952430489609371686) (lf 1204357)) (node (lf 4362346521) (lf 10469212184) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464516) (lf 1117002671636545600) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16309182643) (lf 972892974609006674) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 136352529055768) (lf 9003074055346641010738) (lf 5033271307)) (node (lf 131403384971407) (lf 1116978477548273692) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 1080977167783460942) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615675) (lf 6936777487219280986120) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 112162669617210) (lf 9002902928456405270596) (lf 10805715081)) (node (lf 67623924883483) (lf 112162668757036) (lf 67623924883483) (lf 67623924883483)) (node (lf 942181) (lf 909804096918732812) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 8707610877302113878028) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 117660831416406) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 13691781184) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 891817741525762098) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 8707610881700160389140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73733) (lf 3539321) (lf 6936777505910978658346) (lf 73733)) (node (lf 30239724199943) (lf 119852807585816) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583948817) (lf 9150548936441364922432) (lf 7583948817) (lf 7583948817)) (node (lf 16443654372) (lf 1062970465587028060) (lf 16443654372) (lf 16443654372))) (node (node (lf 80999653353768227677749252) (lf 981891931620196380) (lf 7969885253729721565240) (lf 80999653353768227677749252)) (node (lf 1378164162030911539) (lf 900822190524940316) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 1549304248486510616) (lf 8855419057754612645974) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 114852565098911132447113276) (lf 7305757404690416893960) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161240211) (lf 107215269298240) (lf 9002920943954426413126) (lf 14161240211)) (node (lf 35738222026797) (lf 13690896428) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 860285395295158292) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 6936804511016068513804) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736230924) (lf 1116971880478343184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 13826097230) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314358828) (lf 1062954527768805432) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293515) (lf 828743702276407316) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006706695) (lf 89619861536784) (lf 7453367404769078444074) (lf 1006706695)) (node (lf 32438747504683) (lf 16643981336) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380672499858) (lf 119860189937748) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379338) (lf 131952334995500) (lf 1098979471933636664) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 963882480913006620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 891817738707189768) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 891787499989942280) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 136352865214584) (lf 8117540285406610391122) (lf 3691192343)) (node (lf 12886450332) (lf 105564793733166) (lf 12886450332) (lf 12886450332)) (node (lf 16443613413) (lf 1062930883168428052) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 846753702739410956) (lf 3162411) (lf 3162411))) (node (node (lf 6936696433977169445004) (lf 918829991159250960) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 1015892) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194287) (lf 945863680263340100) (lf 16175194287) (lf 16175194287)) (node (lf 3424599) (lf 882786897804951572) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 107212048400400) (lf 990885383489945642) (lf 7305658333200028598407)) (node (lf 4094009357) (lf 113263388508184) (lf 4094009357) (lf 4094009357)) (node (lf 51133264076821) (lf 113263388885070) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554777) (lf 666607518621007880) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892968591) (lf 14631329882) (lf 9002920938456868274236) (lf 13892968591)) (node (lf 35737953558553) (lf 95663149137964) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 1098953083654496264) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 6272559594774731063308) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210772) (lf 963883583041880142) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559225) (lf 1116988373153251374) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642343) (lf 882798991828877354) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 7969939272735994298380) (lf 3473719) (lf 3473719))) (node (node (lf 1319067) (lf 927851484065415184) (lf 1319067) (lf 1319067)) (node (lf 129207314768011) (lf 1117004869988712502) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541484) (lf 1062958376529264710) (lf 140753663541484) (lf 140753663541484)) (node (lf 3195229) (lf 972858890352525332) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 7969840207837843128358) (lf 1204359)) (node (lf 1319069) (lf 112160655245336) (lf 1319069) (lf 1319069)) (node (lf 1062970472097415308) (lf 963882483328925760) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727329415253) (lf 1062964973599031378) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9597722763) (lf 13087506460) (lf 7748479288848530505784) (lf 9597722763)) (node (lf 1974447) (lf 105563585773596) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 8855419053356566134862) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 8117369107938839773192) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 107214866645050) (lf 7969939303522319876164) (lf 3422724115)) (node (lf 103916399648923) (lf 963875879145439276) (lf 103916399648923) (lf 103916399648923)) (node (lf 942147) (lf 972854491702034444) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 7231889365801174908940) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 119859854671962) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 119859653066816) (lf 125907571875973) (lf 125907571875973)) (node (lf 16846250187) (lf 105015306682418) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 7453250299084138692628) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 7453313361573549899818) (lf 4630618117)) (node (lf 12282355879) (lf 112161863352344) (lf 12282355879) (lf 12282355879)) (node (lf 184725470298128) (lf 117661436018774) (lf 184725470298128) (lf 184725470298128)) (node (lf 8121147479) (lf 134153237332072) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997285959254020) (lf 107212853706780) (lf 9002920936257845018680) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 918839887569354780) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903762043081) (lf 129755190755423) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056879) (lf 8117414143935113560072) (lf 1056879) (lf 1056879))) (node (node (lf 46731190542357) (lf 1080969474624847936) (lf 9003002008747719229510) (lf 46731190542357)) (node (lf 68723570860077) (lf 13691224108) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 891794096455729172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 7748461250260765179916) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186381) (lf 918820095554453520) (lf 103914386186381) (lf 103914386186381)) (node (lf 118210990497927) (lf 16107798640) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957302051044) (lf 882808887433527356) (lf 131957302051044) (lf 131957302051044)) (node (lf 3244369) (lf 7305757411287486660628) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 837759150552727568) (lf 7748524317148222898218) (lf 4764852231)) (node (lf 10994736881380184383498) (lf 109964048203800) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51133264076883) (lf 981902379933450326) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926621122617) (lf 8707493781512778776584) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3154255887) (lf 878307492130979886) (lf 8117450201319434911804) (lf 3154255887)) (node (lf 135802102669491) (lf 927827290783072284) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126020867820241050) (lf 945860934235734024) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1958079) (lf 909801898499457032) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 13691543636) (lf 8707854110164899299410) (lf 14429642899)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 860290894061338662) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 7969876222341210996748) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 13691387920) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 14362312790) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 107759119622212) (lf 16040911023) (lf 16040911023)) (node (lf 3211609) (lf 7748524305053594992660) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1188959098322862084) (lf 107214866432024) (lf 7969822200036403380274) (lf 1188959098322862084)) (node (lf 1433647) (lf 963883575726948376) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 136353133035604) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283577) (lf 7748380183268449107976) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973581) (lf 1335420) (lf 9002956967253887303740) (lf 1140973581)) (node (lf 1405158271937331224) (lf 1638444) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778331) (lf 747674510333100044) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 7305577262904345001996) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1117005970372755534) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 105565330604086) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445551800420) (lf 972882534281707562) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391803) (lf 9002956940865608237068) (lf 3391803) (lf 3391803))) (node (node (lf 1269911) (lf 1117002668415320080) (lf 1269911) (lf 1269911)) (node (lf 8634058123378647646346) (lf 864793391358541882) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896947) (lf 945866985240674378) (lf 7986896947) (lf 7986896947)) (node (lf 3342685) (lf 9003001981259928535060) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p33897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac4b646ff8f46042c75591f721a21504294852523aa42b42ac90cf23ce0ff46d88f41009e08c42f685290a4a1e8c1fe84210e8a1bfc3de843d23eb03ec06a4db1884209ec11787450dfe1ef46d851e78806101c8658f410d5609ec2f6822f0b66478e9038746a3ab47543cf87090e9647ea83fd1c70b5936c608187cd8bda10f23d1c10b1d5602947a08033015e410413880930a821d3e11787058e8e1c0c38c849e8a3f1aac2da449f80660e6608180ba821747dc868852b0a52149c2918db10216007401280930732146c28e85fb0bfa430483f8705215a156486791e90a3e42f405780a520823d0401e91f50e861bf43a7875704be09341879019059a0b3c11e8063216e0f441e5849f093a0bc228fc10b0e0a42b42ac90cf23d247dc86883990bf6430428f851d012600942a085290a4e116c26285ed07ce46742d8470587221c148fb855c87330e6486787058a8247dc868810b0ab242b48f1879f0e121d2c90582308733169c08591f70a8247a42ae8399070a16241d283d1216e17b42b285b10a42205c41c8804874b16248f34399a17a484c08580a51e8200f405790410b16169c8fb855d23d2007400a85410a52148c2b3822f0e861bf44028521070642dc1e883c907de0e92085d1f721a2150429585290a4a1e8c1cc90ad0ab2012c867802f02163ecc0209215049a40642b391fb0e861d2437e8705100a209c90790cb0f9a0e142c485208f9b42f420187cca42b17ec2fe90c1027241fa907c6ab090618aa3e6c7cd07fd042e3d1852b0a5247dc8688399215a012c017811b0ab2433c2a08525025a41fc2fe810b0e861bf43b682bb061e4854820826d241e0a2c80c520f8a4a47dc86887a30a5614a41cc90ad009600bc096907f023617f42a08559219e042c3a186fd0eda0aec1879215208209b413f812f2182483c23490cb100a1d3c1c385670a4208ec2c48063217a42dc20183d1074948568fb90d10f4614ac2948399215a012c017812d20fe17f42a08559219e042c3a186fd025e430440283870b1614842b39213849a4062085cdb124223d04116827902164282908c03d04f608ca907c3870e861d1c3a486fd0e061c143e3881b104e11343159201098a1aac85090cb03a613f420884031e8242f413d920d8bda48162c485b0901b011c08980d4873301141c091f721a215041cc80491f6620348f04399808a1e8c8fb90d10a8214ac294802f073220363cf87090e9608c21ccc38123c20e647d9846d025e4302085c111039e470408580d08f471e8c01e8f41101a4814850520b8ab20114856480d8f46150402290ad0ab2433c406827904590c8e191820aa4131e6c903c82d10351e8e3d191faa40b019c03280131b624812088c1c902220342902c11301a2480e0e481bf04151e8e00f805500d642dc3d190ad0ab2433c3a186fd100a1d5c3a78069203215941c1801323ee43442a0852b0a4e08f416792032082162c13985210bfa41fc166830f04be025404e8f41217a044c20380d48f471d2c384879f0e861bf43d18565070647dc86885410a52149c1da8397090e11b422c90c0a40701ac85b856500d240643a186fd0e9e015411d827f0a561494134480d8a822032900c6ad0c5520363a286ff101a01ac85b91ff8aca47f62f6857ea3ef47dc2ad90ad008a47ee2a08230a3f31d2c11751f78e961c243cf855b215a01141c091d58a820e523e6c7cd090611c486584d121811f363e6882723aa18ac35590caa3eb150411751f38ca6059417751f18f5e1bf48f7c743045d47b63d788390f2d47ae2f685b0a3cf156486791e9219a15042918093070a17b48f385b1233a0f928f4c27304f641040518f40a3cf00a400e842108460f2485b51e5807e09c42aa822ea3c70e048f08fb3004a00541c9839508fe00fc8658f4103a2052a8f0c551008612141cc51df8a76149c8eec4110755476e2388121028d47662a98232a3af194c0b284a4a3ab131426890c1070e17ec090844c8e471d244108722a3a7013c1d341538e56200c41a414d82a6005c0a651cd814603422dbc38d239916ce2db85150b6547468e08148a39f16242da51cd8b4602bc1fe51cb8c52146c2c051c98d460cb28e3c5190afd471605191c3851609a28e0c12b0252082a8dbd1b70e9d46c62b291b1235146862f084308eab0e241d24007800e000c8d0470b8e161d523d5c8010f5546fe41c87aea37b0e241d551bb8dfa1e8a8dcc0010ace08ea8dbc8391015466e1c4919aa36b20e43ab51b3804a05428d8c7ab0b021c2440951af8f4a1ec28d6c58b0b12415a8d5c7050f9946a60038001234f15941d951a5881e0eaa8d1c6ff10191dc638287708f4b1bfc3d251a18b120f928cfc7b3105a1f2a3dbc38907511d6e1f287b70eb546763d78839102d1d4641d8750a337156c1d547b78e121eda8ccc8390e9d1dbe3b78759905a1d628cbc5670b01465609781508b8f057c0b1802e8b87171c29285c2a32705840ae802ea323064426f518f87d610c28c6c77d109620f21b9c35b06e5462e09682c88c73021c045802e8c6718e42938632a31308941498264a30f07e40ff81dca30b06340c883fe838f06f40e3820aa30707ec10081dca30311fc23390c8a2ff0b6c186517d844a14bc15f8248a2f71b4c366818f065d45e60368071041545de0268150a2eb00dc020803d1c8d) (ReplayFast.packedGroup 6 0xf92142c36105090dc61ad837086df0d6c1b7436d86b60db23cac38107290e4e1c0839288970e1c22543b187060ec21d9c3830765111e1c38446889f0e1c2274449870e1122267c4ff099d1ce63ca87388f271e543c947858f2a1e123bcc7950ef11d8e3ca87628e5b1e5439641f5900607d239ac8030e691e1e40187f08e3f200c38f472b90061caa3a6c7870e991c763c3871c8e2b1e1c38a4011900200423fec8010ff91f9640087e48f8720043e1471b90021c6a3e7c8010f9d1dae411876a8ec3208c3b047d790661f5a413c841107d1fae42087ea8eff21043bf475f90821d7a3a0c84b0e811c1e42587068fd3212c3f447d390961f4a3bec84b0ef91dce42587729043208441347fb90421fea3f1c8210fc51dee410877a831320b40c447f9905a1fe23dfc82d0f7d1ece41687b28e3320b438c47df90761f7a3dec83b0f791cfe41c873e8df720e437d47c790721f1a365c8510d95212642a86ca90132134365480790a61b2a402c84f0d951d0642486ca8a43201c290473f900a148239ec8090a4107d639f81f48e731d040fa472f8e7a07d2383c73903e90626397818880231c1c00847018e02004237dc6fb00210e662a58398a4c701448de431986ba0c6218dc35d0635133627f84cc891b1404246448f8a02123a248c50109210f8e1c283e287cf0e141f343e1870a0f82226c3870899495e1139256a0530e2481443a987120ea28eec38923b949161c79244a3430e348d051e98c2e47a23d7c38d0f5d47861c091e0a423153c908496d871a25b237ec3830df9477e02791dea3a70e248e951c986ca472214cc36905310996113826484d3089c1344267844e099a1d3c389074d0e8e1c483a288030e3420043fb871a0fea1fcc38d07f1462e114918a85db0d9c17642f186ce0bc2179c36705e511561c7845486670d94199432d86ca0cb2195c36506550926112824884d7089c1355189814e4622162c22905890b2611482c888bb0e3c22e4457871e115a1e5c38b07950bae1b382ea85df0d9c17742cd84520b32163c229058d0b2e11482ca84db089c13643cd87160f321e4c38b07910f161c583c4878f0e2c1e343fd871a0ff21ffc38d07fd116e1c7845a86ff0d8c1bf518f8baa463a8c2c38d23093f4e1c58fd2a473089c91c470984521c228f9c36723e54986028919aa4bf04fc5ea525d881e171292dc1d302991ca641987288e771cec0fa47d990061f623bac8330ee949660c781d6a05b18a41cb879f10513e4e7c9902ca4af0a340538268a34b15c434350298ab246927e9c0750ae60f32077c0f301de00ba1cbc381072d3e567ca846308fa11e47e84f959f2a11c42368fd29f2b3fac242911e88b30e3c22c4f939f263e5424290289f2711c42368f92a4ab11c48905123890a11c489147378f2a1cda929c1870d36111426643a980960ea2928c5d30ba214fa418c8331061493e9279251035206ac72352519cea069472d524f9cd639440d38ebea49b0a2c133524b8eda1e5a924cfff225611bc8b044598c2e1162817c64f077a129a816cf99205e11bc81650ff9f9643fc23790e488b304e422c5247809a47328eec04f23b90cbe1b2832e8757100c1d55245825e116a2b6c5710ada1b82921c38f025e1162920c38f08b148fe409871390021c4a88bd1170846447291ec0df05110cc61b28330a477063c0ee52398b4602bc13552378a8e16022efc5df0bb614fa91ac09504bd48ce37b8510a46327d456380b516492e1e2a383969487290c9188b7f05fa2e1a918c2f705f62e8a521ca5714860be4523522f8dce1aca3adc3850b221d6c04e825e8f3f20043cf472590021c92318c5570c6148b610f86cd245713ec2874ec99dc63bb42368ec8a45348a4241846b1dd148a677184711dd9489e0768430a44b0d8c37c822306fd488e37c850ea44317341b080df050d487e3748370a43b0e042a68394a437025424f52198a961ab42da52178a9e162c04a921104ba48568da8742a4171be4905520f813a09723b6c8390ed9482e1118510a3f703b408c51f78aa6153c89851e98272117216bc35f05ad479e1d28798a3ab00e41ca51c3871601bc07b83cc858300bc8c982c105dd46860c8818d07f543062e3802f0316082a6d8c7890ecb212c3b2473383fa082408c40db90821cca06bc0d7002a036a4b6c0a507f9206e07b91a08f5f02941ff47a3809a4704017475786ca1a8c2e886e08e1f0d9435286e08e13185c09c82c883c3181c29f86450c69077e0ef81f703c11c0e242811f028d1bfe2a482308dfb15a403183b48d1f08bc2d7c07f0a3f1d141d2c83b0e1d0e6613c823282174334085825302163aac01b85410d1e15648678709045e1d1c381881b0e321d0c37e87570dfe42f42c491f721a20e94820809d04be0c3c28f86ab0d5a432c85085af07323d022d7c04f0822075406d835304421be4288451f8b1217b42d743a582163aac01b85410d1e15648678709045e1d1c381881b0e321d0c37e87af0dfe42f42c4838523ee43442958525238a0a2c7a08269012e147c1d280bf07ce432c1cd819f098a13f2384c52b0a4a09cc8f491c320811a3e0858eab006e1504118810b1d5642b401b86ff217a0e142a0874b0e121e7c1ca468b8d1e1b3c34546ff8f4647dc86885410a52149437f8381070e42b48608559219e479c1ff84d12196)) (q (ReplayFast.packedGroup 6 0x4cae040851f04614ca61d683d8a64f066c35284de8d131bcc344532581ce03a4017526da4da0dd218cc1830d2e0c62911c22324454c8e32882f2a643088428852c18692095c960531f82b218fc247531d8d56441a3d1c0a3044e1e8a16cc2fb02ae190416c531ba63643543329172a637198433490d8a633059425453178c7e19ba98ac1370266082a917c69509ce48ba989c365031e082a988c4f70a1d4b9e07a85d525cd4c3e0c78330a59f007c0108023003a086c066863901d204628bed17d259d4c3611f8298a5434a843c6529384d21764949530b8bc203dc219528381e24a0a984c33704ae4a6a983c0c707de1062982c051029d4c0e18d83730f1f1dfc3c5476181461d762cc82688d7f095c19b827d0eba1d843b2878f050e1afc1b953018c1a18d297fc21924421bbc3b2878906e94bf6100925706614bee34d8bc0a5f3011c06852f780b608f297ac5a104d54b2634a86b497972f2c0d8528780920242940c15d05d548b609682c4a1bb1de44244beb871e0e3426e4bc184ae48845e0831a97cf0fcc0cc84e097c70fac5eec6cd0da21384100843097ab4a740d94bcb8e6a1e0a5e0c77f0ecd1cbe394872e9767151c3ca4ba3a53a1aca5c8c04d01a12c2e10084e093d302ec38e87a08fdb468c3cc43798fda43741bc88fd843e4af21bcc37921ba1fb410f850f17d61be4585437997ce23f44f487ed043643741bc8bc1250a033436981df23064704978811891fb43743f6837911fa10dc5e08bb31796087c916850f0a1a2fac37186f909762e8c5ee8bd504320dcc3c88787250e2f8c34a844509ce43e4266884d23d205fc1978b90a4fb03b42ea83b70865437686e8bc0a4bf49f41ba524d809e40a286ec4fb0fd92d7e1b292c896172e8c1a28b0a955f0124907802e94af44147e1848521b91fb65e08aaf0fda2e8c92f8a570442143c5f583470dee2f9c3718213249a0a745858b5f0b524adc55787ed1746084c92f8a570442143c5f592950f121d9436683790d2e1a545c88be32502066c5e5833101ca095496352f380961d52974c7290f1a0dd292fd25f17814a4e2d18430a4bf2abc3f68ba304262fac1a392e894af2fac9498aaf0fda2e8c10992950f221cd41a38a57249a4bcc059925f036d4bce4f483791eaa02d45855293955e1fb45d18213252a1e2c41387910e6a1e1c374834725262f023f6c2a5155e1fb44f452a381b606ca3f6c21106f22f045d98223244a1be4905850f09ea0bd425584bb09ca2fac5f18bd514ae2f7409f926502b24a8c3f652f18092053a977c19109ee0772976c5250a6a18d2975c2a90b854ba694a86e90f221e2c3c38735104e4a4a973c3bb08654b9625d8454a5c70a9c2e152e18dae17da96fc13f035d4b7620a850ea5b7087c27d92bca5b30dcc0d992d78e6a1e42955d2ab072d4b5603c83d8831b062c0c68638a5a7032486052bf83064afa968c18b031a00ba95fc341257d4b3e17282c8a59b1c7440f52cb8c961b82964c69f065e184630886e0a58f173c14352c58b024b0e8d18744a3df1bec8f75295868e4a52960c183257f1a5c18d52bd8dee143a95dc59904cd23ee2ad87b686f323ec1bc86f7043e143c27d8bc0a5731ba495bc373256b1ad4959c8270f154ac612b831a91f723ec5e052a18fae124247dc379043e2f9c19a88fd11f613ec287850d0da21b4c37c84ab17464a844f480cd053a2d7c1a7818f03b2295c9588bcb01ca2ecc25d808f17ba056410b813d0b9a49c43c687890e521d94144823502ee0bd412952b1a44e03b48fd83ef238218e2950c37909f6087c28786f917462fac36686e317ce0cd421b8219179649c43c58bd5104e2c2c1a785a925422f8c34a84e70d694a1e0c89286a55f468c40c52ad809e1d52955c74d0f414aa61b8927da4d205ea1bdd19305e10de6557833506ae0a9414d837b06f227a45af821106c2037c905850f17822ecc25d91d909ea295c5ee8be324fa14040ac8185253d4a9e35284e2a54b04fc0bb42c38d3e064c1618332a5471ca40bb52a187d6066c270529f81b61cea94ec737108d4a6e0c3869b06354a662ac83a2a52f05640bd52958dd20dca915c21f24554a4e27284f517c62f540c28695099a06c423886b2a5230644270528f8ae60f2a946c20102314a2e0c284eb0d2a133a944c78710894a1e1f584e0a3c7478c2da52858442143a941c3ef01614a061f5927f83361a94270527d89ea2f8c5ea818524f704fc0d85279876e10cc93bc6db094d49d60ba872d0fe549ce10992718dde0dca937c5c9050d49b638f8790a4d7029406c48258f262092934c72b0f21499e0ea850ea4cb061434a9253888a1332926c4ed17a948f62e78288a43f46ac3ce521b8d2a133290bc0a7015e10c2907c06500ce082a8ecc4e50a1d47560fa8806a05b154481651c58baa17da8d3c3b7094d2e1e09c8617059521560098853803e0542428c6b30a961ad21cac54307290b061b382c0909f00dc347484d89fe494a425c039170d1d6e04e875a9083089492643ab871a0eaa41fc361247920ee1ad921e907309ec90b483387024752416c591241d208e13a921a90070e0c8d3480180824762088c04702211c0e02187028fe3089c8e2437586b60dd2143c361050d0fa61c283e8875f0e0c1d743b587060ed216cc35f05b10a261b0828885070d8414143e5870a) (ReplayFast.packedGroup 6 0x15faa05d3a119954abe2a185650bda15fc95785b0a8131c5ca03d1bf07c95016661805d1a21500e669805d1b9950062c8880327ff46bc1f2533580ba159499a53fd808200dc66353fb85ee27225f6cbed05f6305a9fcc53504d94fde04a80971aea37ec6e853f580720e5c8f3807ea7e700e43d087990e2a468c04082fb246d2c3e17d82fd161d4f7e29685c4a7430d941b3836904ce4e8413247cf8f9e4f7c9f8c5490aaa37729efc7cf27be332a9f7d1a30af94fb62f285c2a7d714b42e053e986ca0d9c09682cca7cf054c0bb496d8b2e25b29f2c5350b894f8e02e8080a7c301040b5932aa7bf4f649d28dcd1bba4f242b2836706c600dc11887452346160432b8a43061a36a29eec013003e053a9edd2ab04614f66022938b04614f5e02e816b01014f5623792aaa7a70d941b38369058e0b14297801f049137961b283671bca359c6c953d1814609b29e7c045279b08bc3a5879f10654f2e04a80baa793093466953c7849a33c29e2d1a30afd4f0e3a6822ea7834e941b383690abe1594124806919ad4efe36c83650dbe0d9c1b493bd0a5a1694124801d04c94ef61b2836904e6099c9ddc24d19994ee63d093b38e9a1bfa9d3c7430e961d148dd871323464cd6401807f086e15fa6fdc36506d237b62d180af04d928163ec88068f9f332c9d2836506ce0da450285230a821494293855b0ab2092402a801d003e01a413682cd1bda1f3c6fd8e3f1b4a390c6c783830aca00dc2c58273045e1d0c8dd873f076a181424392411c491f3e1b28367059a0da413693a71b2e367c6b78da10706159401b858b04e608bc3a191bb0e7e0ed42fd933488971f3c22553a786ca0da413686df04124ecc9d38e3b1b0e00dc2c5843304620ff43a18e0b237e108c04e83e4a74f0e0c2fe836506d209b42b293b723761cfc9d388031b1610842c483fd1af54ede3a193b5806e1bfa9d3c56507064e9a9d9c36506d209b46f98df71af217b401b858b04e61bfc9d7c747240e16c29d3d1bb0e7e200c2c8858b08420ff47074ded99ea33c466b8ced199a333c2c583830aca09cc2fe873f0e8608b2671d2c30afd337e2c5873e940b332c5028ce30dba4e9410384ab094e0d9c1b491bd0026005c028804b0492331c66b852f2482337c244846518f1338e5028ccb19c60e8c1ea8ced274a335c10486df08660d941b38369237a004c00a8031009e092437f8cc30a5a1d0c1fe826d237e336c6668423012e36b62c883e499c709346714d4194fa30866108bf69413005c8de4a078df61d0c1184a0599964e9436f820906ce0da42198a05237a004c00a82490a5a0ff2502cccb274a082436f8433140e121c03c86d906ca080c1b38369237a004c00a80170062014402782490e6614b4297826d059a49049d384e31a824ecc6f68103140a11145044a07a75e01e466593a506ca1b7c104836706d20d8c8de83a30026005400b803100a2013c12484330e6614b429783fd04da0b349d38d41140e12fc1258a431b59308617b82fb184136b610486df086636b49d9c1030846280a503c103140d4ec63a691bd00621bfa9d7c6dd19964e9410384a717754b162a492c50dfd4eb628f822ea757140c07281f4a753154c71f47cf8f9e1d2a99ac4872482366a6a0cd411bd235ec66d8d99070609c404a805d023e004499a53a79a4a33e46888d051a2a330c6808383023e017404e86ff002300443a553a586ce0da49d1c57300ea09220a2c04102d605129d0c52d003a09229cfc5970f5d4e762ac91bca7370f441d453998122007406953978e9a08c29cac5b1103e4e4e3a6822ca7231d0c3a58747237e1c6c90383e5017610dc2d8538f8aaa01149c6c23327171d2c3cf8794a713025c9c3c74b0e3602fa9c2c565075d4e0e26887aea703124c9bfc06b07954df604b849ea6f7025c05f4c0986720d1c6045379833e0d4a9bbc55b23b94dd63a488210c494dce20991bca6e3182c317536f86ca0d9c9b6c1390c2e0b322dec5970b790e9e02583a6a6d7013c8de536984564d9e69980ba8edf104c1d340058006001412f876f05754d9626884fca6c70d941b4935a96272c8c17b8b12a6c30d941b492baa6bf073c1a64d678c1a0b1a6b0c095017d34ce38c87469997359c2a48ccb1ac2011437f874b0f3e34ca6b4c36706c6357e340830c9abb07448bb4d338f2a358267ec60b0c6d332e6ae8ccb19fa35a46b385491aba0d9c1b180370dfe1d148d193590bda161267ecd3300a2013c67e4d338da607f4814850e99fb34cc67e836503fa080c1b1935d1abe075c0d28a9d953e2a7419d8ab0a6bb0d941b1834ea6b7028c1324145828a1c8c37f53598cae0c32665c25119954d5e2ac840f07454d562b2805d07694d4e2ad83a8a6a301040a2934f8e4608c29a6c5f726970da41b182aca68b124c921534380923596097814e9abb0d9c1b18d5d14864d0c9a286d30dba359c34682530dfe1d148d18d651ac24d262ad934787aa0ea26b2c36706c6290c32b8d6506ce0d8c5c0cb8114920bdc5ca4d6587a648dc2b28d64a68b1b4c36e8031006e01146658d610ab61edc1ea868ca6870d9c1b18d5d2683290c99fc6d30dba1a1a99ec62910421d2299dc60b24894c7e258931ea6731dcc3c446118c2a184299bc6970d694cd6020822aa6671bdc94253318d9e129a997c1ff09c54cb6066821b03b9))) (q (q (ReplayFast.packedGroup 6 0x195c2c052af88164e0a900c6ed0cde20dc3c98374a3e31bb41ba4b7f898e2f425becb7d16fe0cdc57c4a9b86ca0d9c1b18b7d16fe0ce454d4d79825e35725fec34117f935568cc823a8f9f4fc46bc8d550f9e4dbc6a88e1b08de389602293da9c1f005c01280d49bef162c2d84df3808e02446f2c01d01a9377602393989ba3005c01280d29b9b005c6cbc02501b1359e1b283671acd35e63e78ddc9ab311c42fd920084b708e412d873e9aab0d9c1b2922c90574e5c4154d458a4e4f9266bc36506d24f423e7c36506ce48b43e74ccb8cc618a23e7cccb26de0d941b38cd71a8a33e43e7846d1ace3562425c23500f2094a3e7c04507021f3c66393b910951f3e02280070ace0e5c3cc91a30f9d335e66580450dfe1d2c3cf8cd7090a0e5a66bc0450dfe4dbc1b2836727aa359c7124ccba6de37541c38d0b000e159c157836506ce0da4162922d058e379408d80251a7617e429a804108e209b437f8d750e861f1c39f844d0b1616442628de11ba2208e206939e8f9f15fc2f2836906c6044c156470586ca0da42cc93d081fb131c1f340079996208c0038045006e4eec9e4400799964e8407e8e0f1046001c07e8ccb0e0a4f4c6d0470584e21f3c3828413279d1c16382854919961bfc3a1874b0e8a46ec389879f2346335c3ca93c899af1c142a48ccb274a4cd44198dcc90471c142a4882319ae00dc11787430e961d148dd871323464cd266bc0070e0a152466b80411aaa4f049c987ac9aab03f4665836706d236846788d5500d24fa4297824899af1c1400388230aca1524665822f0e961d143cf91a30f2a15fc2f293c9278e1f3c665836906c6104c12687330559208e07e8ccb274a365a003c0fd19960d9c1b48df31bf6001c03c8069049214b49de88230b16383a411c70501fa332c9d292af1b2d001e6f983df1bee001c13d8273281d001e2d38df31bee001c6fd87050a92332c9d2822f0e8a468c8ff8cd70e8a468c3a5871b0e0a152466593a50bda47fca0288231af137de6fd80fd0f9e332c2038df704e6383e9e98d6e9bef169c00387050a9208bc9c593a719a537ce07e8ccb274a37cc6cbd3d31b2d37ce07e87050a92332c8ff880b237637cc957858927a636626f9c7050aca169c6658273277e4e846bd8de980ba37ca07ec7050a9247c49e68de9045e1d148d191ff01fa1f3c9bc84070826332c70793c69bd303f43e79379080e104c9e691f10e0a152466593a51bee37a49e1c5ed0b12207e2d893c3103d4de69bc93cd23e21c142a4822f0e8a468c8ff93cd23e21c142a48ccb049a08bc3a5871b0e264e9466b8d1127c7127c081800900fd4de69bc93cd23e21c142a48ccb274a34a46fb824d27c633c29bcc0fd0f9e103c9e691f10e0a1524665836506d20d8c12687332742500415685e5045e1d2c3a2871b234650146b0937928055016382854919964e94a068d10a8074f2c6b0810319d206ac6685401a79a47c4382854919964e946808d79199a4f8e02e868f82061a3a9e6c0fd0f9e332c36981fd27424f349e7827104f6362c207850ea79f4eec03c8ccb27421c143e793a51a223404a0282731a52101468a8423013a50029e6c70501fa4eec66593a123e215243e793a50dbe1b4c1b483630826101c2fb82ad01f6383c1398d790aca01742f693b780fe48fc2bf4e0f8e0a332c9d28df7276e383c2b2805d084646ec1d953bb8f9e332c9dd93cf0826101c9df93c681fb332ca0380fd27c64f349ddcccb274209c49dd53e3a80e03f466593a106b21c142a4940b10650d6668582711ae903f6a0391f10e0a152466593a506b2505403c822f0e861d2c3a291bb0e261e7c8d18833197a37346859403070615949f193f7076a01fc2c0821502b21bec07e8123024e505e39c87db263d50568f887050a9208bc8f887050a921d2c3cf87952792332aa09c6690b01501e8f88ccb280e504c9e493a78e0a332c9d28dcd0aca152402e93a7045d504ea0391f10e0a1524117938b8e0a15249c55407a3e2501c38285490f2a502e3d0874d23e21bfc382540799964e8438287cf274a37346ba82731bc210346e886ff013a164421194070e8547c66658045007a00dc9e791f127914f3e66593cd849a330a8f8c7cf1996104c8f853c199961c1401b93c1007a011400087cf274a4f346e68d0b081a37cc6e853cd99961c1401b93c1007a00043e793a5082610146888df31a2947c61268007806e00f402287050f9e332c9d28cd31986335c6788407000e336a6f9c42307651c16665824d0f9e1b4c0fe87051be64b7471d4df3999637cc13994169be733b438293cd1be64f3c6ee4df3a35e1c149e68ccb274a37cc67680370f9e101c70584232816361c04e827323e20f929e6c7cf27e2153c2098e3a8e0b33b469287051c764f3428a9414a79b3494a0c87051c7633b401b87cf2826502c6c385911c1610149e68ddca833332c1389417a742361aa0acccb274a37cc02e87cf0a264fc42028e0b0846025c9ff83b2a8271c1471d8d2519da00dc1178ccb274a37cc3e787430e9646fc3cf88331bba10147058423012e0f92382cd2519da09eca098e0b012e1c1413d854f006e08baa09cd2504f6153c67680371bf6361c11780950e09504638d849ea35f162c2c48d871bf6382a003c423000e46bc8d4534d8dbe1b4c9a6540f9a0237ec68a540d8aca) (ReplayFast.packedGroup 6 0x1bc4346528d8fda15fa91ac547282547e698a9240a3d707dc94650d78de64a127d2c063047503f604b80fc9f2f09ec4004f7584e23a4a716c51d0899389604b85892721387e29a826a9c271c6c8fc4e038de21a146fdc6db0bed127e13d849e9bd313049194dc18cc212d268ec5990b892d5e2cc85c090730a2c3ae47cd8a9208ba3a8c59707f918ee37b85f6893f150c8ff92c3045d0b6e027804b00a200c400b80150026148c2a085250ab615641d0839f187a0b6c235846508e2127c31d8ef31cc209ec9088747240e1d4428e91ea8ea348443a291a30e8e481c3a187c704f604849068ee107fe13142278487079647fc76c463b8026005400b803105b611ac2328471093e18ec7c684710a8214943a8822f0e8a468c2918d1d0ea208bc3a191bb0e961c4c3a291a3266a3dbc1e584870e8e481c3e38121089e13141ff920d1ee91d46090827304f23cbc7ad826b061e0c743a88f348e9f2d5c15d463b8026005400b803105b611c429285410c761f34117874b0e261c6c081808500fe00243a747cd824200c400a827704e2444483e826b061e0c7484b87518c0a1d4415d474f827e18f603d80b68c77004c00a801700620b6c235846508e2127c09085410a460e1c13d822f0e861d148dd91a30c7a18ec2b2805d1ad20ed437d8657090e025c261914a8c7700c413d822f0e8e481c3a587c30026483489b83c9020618ea347c103018118f6018854104f608bc3a587c30206149400a83fd0c7710843e6449f8a4a150429191731f16127c77845b3812e02ea24fc01324221d0c3e39199024200c400a8387093e40cc02d86fb012a025c83d915307fe13142d9827f0476146c2b4844f2282121c1e545b3802a09a224fc01324221d243bd874b0e4a1d0c3e3812100620e1c24f8249059e092c86b816b05fe050c18182130dda06940d083730f1a1e4441887870cd61b0c31f863b0c7a113c39f8589099d127e13f828b107241ea16dc2db200239dc784827b24221d2c389871b27c63c2216dc2db1cf239ec723827b24221d1c3a29207234616ca16dc5270a4a15042918dc105b61d3c2a0849e8b6715042f685b30c42161224fc27b045e1d2c38d868f0012127a347c27b0d1d1d3e8028fe70bf64ed41ff83fd0e861d2c262842123761f1c3898da11fc20f2c243844f0206002c03f42db870e025c3a790050bf64ed43a1876d1bd214642c88fa105b63e9409382bb0df60c3c02d826d05163e5a16dd3b50e8a468c3a1919905b6365c16782c885b740142c08f970cc60b6c7dc4de9a76a1d0c8df85fb012e0e1c39f85651fc20f2421083e48e9f025c13d874e9b8314942a085231e163c3423193b508d23c143a1874b0e8e1d1478391bb0e26481c8d18dc1266a3bfa6e0d1991b8233e41e483cb0936483478083ff1b97135c2158507041537061398ef704d209fc1458ef51b6f159c02d823a889717ec093844b276936be04b858907c936862b2805d0765366e2b28de884eb162c13a92349b2f159c97b4d698aca160268ec51b23f90b6e16d82c89a234e5c3e84b8f890e195c2614b85815a02bc1984b7f8ca64c623b8c3c5079a01ac1ee425f807a00dc7294005800a145c1168743236a1db412f4005856e00143b88749045505460268d9702a1096612c8d048ea32d5c11842599b3634246d08d210aaa01140038b7f281e36bc68c860b04b211cc68e8d69268a341c68882d10ad2018c118823d0ea21d1212cc36506ce2e145c782b104b136be233812704b12dfe69086d904060f7c270933b1a32119c5bf4da186ca0d8c0e983529b3715540228d9b27193646268924484bf0adc15a851d001e097a6afc555008a08c267ec6ed06e220dc3374b7d819a170a5abc76d0e8508e69ae823895374a54383878884b3001c1b2836706d22e145c7825916b929161e98090940f084c96c425984b215540228381046e281a39ed34f028d096e093825a872b155402292ab0465096e302844c84731f3c11c8dbd1a12096c6e480450aaa08c43a5879f07020e546e24705a756201a12dc0450aaa364469c82310e860e043828d7304b611bc2428dc119fa372a381c5570c6d096e003836506ce0da45c28b8f16ba0acc12d42398f9e07f41018b7d1a16341467c81d7008a15546cd82330e861d2c3a68725023e0e040038a9b05a2341c381873d062208e4680473d86ca2e3c09f8a448473001c1b2836906c60acc19c8b57047208dc39e86fb0b0e024c136470386ce0d8c553870308f634bc6af8d1c9b3709bc13c8d0126c234a25bec7cf16fa36841378d9a9b431f3c6c9836526c64e0c6ba4d9ba6c635d26c5c16d010135fe2068d7d8b2e171269bc5551c492df65be836506c6335e5c78b9b066e2c125becb7d1a6e12146d2846f1b36182c2aa804504621d148d18cd69a6b162c2da4cd7800e18cc31b86570aae367c6d0857d8ace17b42be4b7d800e0d941b38363271634d42378485090211ec66b82d116f9335e6be8555008a0d941b18d7f19ae09e42c482330e8e481c2da8afb1b070cec57e4d7d8e0a363c6be8cfd8aae33f266bce431b6e387c7168d8b0c161a049cc8cd69aff35fc6fd8cd71c26380c6d785250a6a1a0431a4d7f9b1e35f46b88d831afe35ec30592af0d024e662928634a7271a043194d35a6c634d29c5c36504de4e0e1888afa906f1e4c41b5379861a)) (q (ReplayFast.packedGroup 6 0x5482a93c5a91785548610784b3027e1884a9052a5841e4a92a92c22905e51dc63b883d6aa1f084c1a3883b106e543a2f1c52f0a6a178aa5ac20f296a0dc2a91c13f042e0d1c276883b296b1e343c887290e6a52d2a90c1570c8253aaa8fc1f9094951e61969479065d4a76276929caa3b1304990551b8b2616faa8cc22504520bb2a8bc59d284552d6a5a8176aa2b20f435955138a02499434a8bcb8fd6202218cc3190682060c5e55511806e16bca3a54478bba511aa87c6e50c4219baa86c4fb2509542e5988a2f09662ca2290c0350a420e9403f550996320bdc5884b13871e0e2c2504b0f961e2c4aa83c229071e185c29f550583820362a0fd41f144d19d62e384a68ce319d435e8670aa07064422d550186761a5c31086b2a9ff03e4105415f894e057c25054fd814e09a2a7dd24109c553e63108a4ea9ef1a540c2929d8d664a740d854f582b24aa2a79c37916bb18845ae532980f24ca2a78cafd05fa289aa77c1210e7953b609f817ca9d74f9c33754e9863a099aa73c025003e03e2a72c4bb2465538e0b282f2a9c32ab409f8bd2a9b31b4436d94d8a83f2a3409f8b04906b01749aa872ba83e01fa393c6e50e4e1cac41388350d621b0c33747ab8f563e92a6fc1f709bd5376222848ea9b731ac2598c58a9b31304342415f82be116aa6bc1ff05e553560ab82d6a9a7138426d81952481534631f8490a99f1594962549780ba525ca0654cd864e082a9c1c03727051cbe3978176a99704d410554c781da531aa64c2f715f1531e05080a5289a126c21754c58336064c22d54c3806e51d402e85ae82a705ec0a9866ea983059417854bf897a1a326aacd550e8552f600f80909f4b15a47d254bb83f2129aa5cc1f90a2152de109834710751d3e3f5878a83cb00f470993ca817b00f470980bc836f06145ea92c8836b17f43a7417d836a078c0db417982fa07940bc54b583d606c2a59ca6718160bf462254b1832618e2a57c6ed2553085c95454ad88221d52a4ec0a1293952ae2d48c46a953066c19951e780b6479aa53c5671b6e46de8db857ea94b130418653398dda085c99c54a3842e1c061b888370ce506260c48700893701cc24d83caa9431c3403f549f8c82055c8ea53a580264e92a4ec1bf01a11eae3a987ab0df9522e00a948aa6730b6499c8370a9372d2c17e8b1c94530be4514549983aa035aa4bd23f00fd5256331916aa927009406840c1847e0bc205ec0c1000602f28f3c03900fe479c41954918f3e51aaa47c0a301a952360e88150a8f72cfc58b833b16351dce3b9947aa91700740485427a84e01faa44c04701a940b602184850bfa40b2a43c06b079152162fe811f0575520e9468794a903051c00780bea8ff047ca20547d8e8251ee417866ea8f302ac1344295852a099a9cac54f27290b0629d82c09997151466554558432515212cc7cf04b1127e01e849e8d1f00cc347517d80e245f2933c21f24cd48d62b39234a3ff150c8ff54738a9a473a906c54324194eae1b093aaa4cb13a493254578aaa51ca0b0c16128ad51de1a19272a8eb00dc3e6425f808a097a18cc34106314c4610f9310a52b084c94a52ef843e4bbaa39c0450f29249ea399475124e0ce445e547586760d1c45254739226251c1a088a6a8e308a4113946f869e51b61ab818f066551ae2a38832a8d3013c203926a8aa315441cb546789a20ffa31ec385012e18f437d42d78c820b5aa32c4f711f9518e10f850ca8c301cc1e3545f83fe07e40ec545d8b361002a2dc4f908b55166037820aa8af0914178545586da36c441f5453843603a41055451823e1cf2002c0071b6a361c6cf826f06220b44002425984b2342aa27c61105955136076820a9127085c0bb48919122224c29f49a98426086410b89a8a8971fe43e55449953e2e6c09f8a46a88f176429f4be389ea0fac5f1850f03ee07ec27086d70861135e05684d707fd5116051826aa887086c06691fa9413115c2938a08a397198c8e554418bfa0ae2a1fc45f195550f609093508e7b010439e543b839e491aa1cc31d05dd50de98b94358fa620ba90ac5570c6238b629a85be905b131c71680fc9003200490a882ca8671eac3a553d7806a4f5a0a2c549028a002c9f0543199c608c2a17c041046150b62388628a857481c2d6542983a20532a13d1990e195096026814ea847028c13454218b321fc2a0fc7150f594cae01b805b26551dbe2ac804f0edd507602787b6a837202c2bd5419879e1eda66fc54319bd505615485bea397151c23f83930f3a1e6441091a32395502e0128015029548de0d580be8fdb1fb491b540780b6213aa02c2ad04960a62a01c27727a1500621193c0a3fb150c8fe53e98ace15fa9f2c1d327c70ddc1ab53df8b3209aa9edc5910e7d4f5621183e28e231c4405c53d38b3216fa9e8c549279f00f4119425b898e096a9e6c60d279304b416553c78cd620c440247118e2201fa9e0c0630ad20eca9b9c04f0ab24dca9dfc5272379017e02f86faa77b148c9ef53bb881e4eb62ac9262a74f02bc2d18400a74b0074068539f8a4a46f29ccd2b30d614e4618e834ea71b04b40a752c781ca4b1a3efc7df0f311c4638c8710a7171bbc1b75383a75a02129a7c5e50b7d4cee0978456a3d30e3c8f453198b2e0fe296cc06b078d4b0e352819b06614ade3748695256d4a3e03a928ea557) (q (ReplayFast.packedGroup 6 0x1434367919503f2389c252943e996f4f646f384072c7a3914028850309fe140472085ed196e326464f84bb25b646ccafa4cb7ac7a39149ec8de71c8217b420384ff0a020fbc6609641196d3306b1e8e4527b2379c72085ed1a6201441c48cc109761edcb22852b19ee592421583c3005e024408b91c0ac9313fcb158c64ac8f1bdc285564589fe040c632933313f9590e6218c3b2c831bdc8e2563f8a061ef421c85ed1c8158f69ec8de700a2156420291bcac771efc407479b8a061e6ab1cc1d124d558de30282b8ac6b19a42c256338b120f9ab18c03300fd4fce2b3805b0f2e4fcc8cc92f6a42f175490b875cac5f0d9c32486e0ac4b01d4b12562d8c8e1a1ab15c6f70baa143c0fd8432ac53006401380d4ac4f45e412456258ae60f22b11c64f094d4bd619292f4ac432ed45d5961f8c420de2307c6130c1e1b82b0ec64b0dc2184c254561b8ace46da3cdd4570f3610e28c6d18d06351e6e3df879aac33182430386e0a62f0864376931706e9585e1088349016a06cab0ac69509ce1abab09c34506e55846197813b0d4a1a7c22a523d81ca48f2b07c1b101b61e2c1b6560d8c8a190c29f560b8b325112339c63f096219cab04c6472c0f0edc8d39605840a10cab01c1590c7e1bb41ba878d0e521f5c4188893263e11c433754d182b212c4a68560189760edc1ed5269a4d25632affc5cf06c213fc3c687910f121f5c9d587410996123aafec02707fd021632384a6810702140008082abf71bcc260850aabf3165c200554d878a5534afbc56f0dc157d6afa84010a4a165c3db841eabeb107420c95f38ab21edaaf8c225053157be5d889dd2bdb10dc5d455eba4460ab2af4c21906e51c8e02082310e46050a338c2190ce1579e1c683890a6e14a42df8416abcb182c22a5163a2c644baaf1c4fb28c5578657f8b95068a2ed2aefc69703cd5776291852d0b7d360e57d8d831619576e2f486aeabb308441a480b5036d575e0288754a60716542df41ed84960bca0f3c33704ae1bbc2e695d7050e079c0f69302abaf1d9c3b2877f0f120c6c0f19270abab1bcc288543d8aaa11bca1e55d397a6278421b8bc4aba3016c008c0110455573e1c595ce9ab3152c6ac517d826245f2ab7c2152add535617d94d4852b167414a551d8de65472a60c653298118f6019863cab9f15ac29f5369807a4da2acad5cd2b2949ae205926a9e3f09ec1398f1eab9b09e4ae65079a0f23e22ae6c27b04e63c72ae5cf5704e24142ae4c04b2051571e2ac83a8ab8715ac21494869e4b570c13b826f1e4a11b479753d98aaa4f62ae2c4711eb9458e8b1846f2005570e13782771e3d20061388800ab7b56f4ac655c18a9201742d754b5827e52d2adfcf4704e24112ad3c27b2b4d56f641285f0ab7703ac08c4dad813a36b2adcc5532b491196232847722c156de23e847508c63fb2adac27704de3c3a826cf5304e24132725c26f1c9556ce23f84671dd13ec67d58fbb08da3ec2ad8c54922e556be237873cab5b15242a7855522594326ad6848508de4322ad6d0b508e242aa736d5ad1cda39cc2368e7aab5b56b4242846f1dd156b676784711d8d56ae2fd862aab3b0ce4ace55a98bb21ebcaaa55a784e6392a83cc27120f13dd67ba8e5eab4b016c2d755a180b65682ad1c05b0a9216baad0c54f0b5f00dc2d78230ab3f416413790e2aabf08a4aaf556b8c2e55aa9b4c09504e24da29dcc0411cd92fe62a78230962b3b0c88690e300724ee4a354ab7956e2af458c833d17f12c3e5878a2c956f2adc1a1833916292ade5478337156d56760c18a0694532c3c5148a3a944709ec86a4a199432288aacdc7810ed64b1aaccc21705fa5632acbc27b1ead56567ac827120a519c6376867106e9564e36f9591a62a115a50cc2fd1431553e00c802701b13186110811894d729acaa78c5b095e31827eacfed08da3f528f3c55523cd563e2a481e4ab1b1bbc1ba4a5d85f20bf452e4175842e05d2ac5c22504a5562611091faa5bf083c96f5587882a04622f8c6ef0be156160b68fa8ab07159c9625581818a032c8c941e584e20792abfc1f9040a0462246c63f091955f6517813f16512ad610b82131439288e55a82f7144555ee10b8213144519c641b8670aaf313f4287557780c608f293dc4ed24f554c6a9892beaaeb40bc29f5573a41e559aab8c4f725211dde3b58776a62f20dc98b556f842e083c4dd556d879212a2aafd55f005d55ae09c845aaad30de44ed82fd135952eea5d85108e03190417c8700aacf011c048556583ee143aab1c3c300ed558610f851087770eec03b4a1994360be450c4f05807a3c12aafc6df299704c4a6554b1832e52c2aaec6ef06e1556e3768370aab315ac1e65557a332365aaaac0ed085d1c063768700aaa7153c9f054a38dda528aaa8c0370b5e08aaaa7c4b309623152535ca6b14da12b4539554d8ad60f12aa5c021003a004c122919300ed2fc60ac815717e155260b082c08ceb2c4c33a554785fa2922635c6ed0dde31aaaa2c0a1013e082aaa1c04f01a1550636f952b29fa0c8aa9fc06f079154f62ce8268aa7702ac10555398ada0922a9bc1b901b154d6009801d01b1548617d9520aa67089c114893b2952244aa97c2fd2a5d54c68c69336aa5f12cca91552d871e4c9c4cf552b8b3a099aa94c7d90f211c2e3858db6a7cf4f9c33955218dca) (ReplayFast.packedGroup 6 0x362456483eb159936260d387f7a32a354a3fac1c50ab238f42a08a830a0613fc02787f50822101c71a8e0d0d5646cc3da87b1237e1fec3de881709e610ec8e7819f01f609cc8e68d888feb071402785591c7a2a0c27f8d91033e36ec71a86ab0fee13cc04980a50fea38348df96329b7713fc0ea8dc70d5a13dc64547f78a0613fc35584f30fee1ef48fa843a9b23071402785591c7a140c27f80d901260294706858907d21ec43de8d5b087534c61e99286838b07149ec8a830aba34c46df8d911b7634326c8cd311b7e377c65e85270a46140c27f94030e861d2c8dd91bf0f861f9470a8c970876373c6e981030812364466a8dd907a630ec620849b1b9536ee6ef85250a82105459a826f0b8635dc2f280a30ec21fc4406827f1ac6529c66a4b358a06140459c8b251b762cd2698c5410a06140469896391a1a1054a4c8b39164a2cd493e85c2ac73140ca7587430e9646fc3e184390bca325c2e184091ba534c628196391ba610242e185e508721eec3e38d311a1a09c46bb85b7053e485a698c5251a6158e629285410a0613fcb1c8c9707c20f8c6868591012610546bb826929320a8c2e156398a061ee43d8874d0f7a10e42f285c3082a3434a75c03d04614cf62f68ddea55f09e490c4d31a55e34c46eb4d918a02198425a847d08c634f46c88dd6838b4f640e28dde9ab703ec06b41c5a7b2071454144d98cc64b1437f851b2679111e23484831bae4d1469e41c59bb6149c2a0850309fe1404a758de3038a37643308475096a1f743f387e10fc646fc3a687bf0ff2204421d843909e217942e184471a1a02d49e844478a0613fc2068dd307c214642c041c58a4e376ca758de30a4a150428184ff0a0207146eb85fb08d2111c3e887c90f961d343de87b30ff210ec21c84f101f61794b1c85c309b23434206964b1ab6374a26cc0b5045d07162938ddb29d6378c26c9645038a5952b29d4331c29071629385030a02071470a8dcf092650fc22a41c58a4e53ac6f196531a1a140c27f87a90f4e1fec3df84f10876069c0e28d3cacab140c6e184931b9e38543d387bf27da10e2b29c40d2ca3370c25d8c3cac8b13646e996451a1a106464b8dc30f62124cb27c7a52c9b38546e756459ba6136429285412c8a34f4b2596491aed592ea22927f1bcd5926020850309fe02741f193970f7159166e985270a4a140c27f812f268a116c6e7927f1c2a51143d38d770f6658f604e83e289b3149c6ed94eb1bc6149428184ff090634f492293451b9e38543d387bf0f6610ec0e28dd324fe325c1f18d0d013a51146bb41c58a4e4d146e78e150f5a1d34922812f197a14ac29484d92c7a10341f98d0d0206500c66a8dbf00922abc0e29194ac7b03ec097963d1a1a58fe08192f119a958f6052804d01a958e628184ff0062000c01e83e31a1a374cafac40d2aeb029406a54eb8a0617b468884391bae1eec3e091bb0ff638546148dcf090611d469e93451bb1537e3cb879923761ef470a8cb71c6e38846fc847f1c5e124c22a944b8a0614046e18417287f0fac6494cb78a0632da9c2c7a123971d349da4dc38a0231e26d9c4ff1c52500c23f91cb09e2370c6d9819f27c5487e3d391bb0f661e5c1f180030f291f7e28084790cc20e4c3ef84b49c8b01346e8814a9c8312ec9054e3999ba10242e14c978a0613fc64b4e319a3633ec68993451a3d37f62428de78a0613fc2808c57192a32ac6ddc3b709760f5a614c4ff18510e5e2368397243e35726b6ce371a5638449578e209abb13fc28085fb088d356e1f085911aed35660e881d51a7a35646df4d318bf613fc280844f023604846ae8d3c9a2313fc28085fb08d23444a2584469a2313fc355846909dd112623884490082344267bc0a5005d330600f924098531aac2774a839c8230a467b8d6d1b764f646f38a831ab6140466083d507a238c46fe816f0cd2385425b87e30f5133069ec8de7185233dc0258a831ab6140caf98e450bda150c21c8cc10f8930a67208d6d1b762a0c6ad816b27b2379c61487c50e2a1d3404181031a624dcc7228543285d027e04f80a5086135b66b68e38a367140c27f858907c138e6720825119ee30a69ec8de70a0610e421d85ed020630a26b6ce39049635b271cce410f7646ec70a8dfd0f86204c3e287151506356c1288cf7006a4f646f3805b0ace01fc04091fd020605b47228d311c620f3c3b74e278e2a1f1270ac5030a024e12660c74d285d329e2498c54992f025c1f1444989fe14040908448950739049ec8de71506385464b87bb0a06329c7228cb78bda10e2653d3d91bce2a0c70a8c970f76140c27f85010ab24dcc698843b012e040c1f18cf70f624e6c3d293851bf9329620980d6992f140c27f91bf07c20f8c2c48097185339149b98d3095074f646f3805115064eec722963f0e8a4844b1c8d3095074f646f380510a0613fc71c963d1c8a2a0caeb91bd0a4e39042f684390f7646ec6148e31198231ec922845f1c4d30a628083d5079e33dc9aa8dfc950758f465b83eb15052b961c4839b2ae92a0e7228e3927b2379c0288e410bda33042559223027a1b2428181e903e61b0457288fd245630a454186f3194a0bf4a754ae5a32a052c09584df0d9a1b5c2fb8ae5192e13b46534cc18a16518c28686cd232a537a65bce3927b2379c02884ff0a0232dc718850b28c6))))) (q (q (q (ReplayFast.packedGroup 6 0x34fc08188348fcf179471c44b587460f3c66c443f820610ea1cbc149038a2a0c1cb8e37087e38bcb288483237a01446ab443f950614041cb8e3708ea198425a8149038a10fa1cbc149038a2a0c28092631aae0e5c717866108fa12d421fd3b10fcd0e5e1d191dd268e349c695810319e50526541854509fe14040a4843f1ac600fc3ef8cbd072e1e547178e111c421e5c63d91bb1c6e38542688df90926320a6b1c149087e2a0c2a28d63008a0e5a6b1cd2b0a8a38843ef8e2f18f638dcb2884851b2131ee2a287df09fe139423f83931b86537c2288c7a9a230f7c7108e371ada134429a92451bfa355a65ec03f192e47b43ca44ef88f2121423684ee96af17cc3704b359a3638c46898cc50a5e347c3d4c3d3270113be29a85971c0237ac70293451a8510fe54185450fbe071428184ff0b8a170c2c385350b2e179421c87bb0f7a46ec8df87991c2a0f848f083931bd638146a1846d268a38020a4cde3029210fc68681c509de1eec8df8c971afa374a277c1c50a062cd41388d7716ae179421c44b78a0613fcb1e443f838a2a0c28184ff0a0217142c385950b2e16646e98d77013a0fa43d887bd087e087cab885c31bce53946f48cbb0c4232e221fc50301ae03ec9f6843e849f17549134149829233549da8037150614043a191bb1c2a373c1278dd9096e375c2498c3e896f1d2c38987430f8e13fc28085fb1aba113c23484710016376c69e807f02065234686424f8e8a468c3a587e5150615142808661096e16040b985671b56092c6b141499bc62a0c2a281491bb219841278745234616042b384ee849f2a0c6f181491bb21984127868b06f113be1268d62849f112469e86610a8a093c6b185670b02204c3f28cef08ea118c6ed8dd71af2112c68644498a8a11f40208cef272e1f9a0a4c1491bae4d0c69e83990e8646ec70a81331b9d052654184ff0a0217ec2248d3d0292373c70a87a92356113c08d92f088931514224414980d62a0c2fd81c509fe1404024809109de113c08d814889df1f443a684ee829301240358091071632f40938d9504524c940a4838b04364b44105849b05524faa099c06b197a4e04249852f25b211549208195002e04cc0488221289913be22581131a19112e2a294ea8733010437f41c5838a2a0c1cc84ef17ba112a654c5032366323621c87bd0f6130ae21c87bd0f862064409907e97bb17b4281843923961f12277c1c50ab22a0c1cc8d1117ba198425584ef089602cc28181f10d821bdc90585f70a16558436d85d509ca1a146548ae718561ab45034c858de217da639c6f1189f191c3424bdd87322a0c25581c5089617b42778c730a0613fc1cd8411080e313c6328bdd0a1531ce1cc8a830cc212ac0e2844b0bda156428185010fea32146398c8d29b258226adc51b0af534462ac84ef089617b46888ce51ab6140c21c87f50f760f448dd8db99c2a37ba6adc503080e10e470287bb237e46ca688c44b0bda13bc29185031ab60e6c208840708721eec8dd91bf1c2a46cc66e8deb1c124dfc68884931c01356e0278d5b1b470f543aa4d5b8bda013c6ad8e1519b20f3c3aa4d5b8a06214e3d388118f7e10e23ffc7c310261612225c55909de15044088e2f0ffe112a408c6611b721f9c3f1874d102232fc4298cf2997f00dc1184853849a16042b38d6a8897156428184ff10a6112c6ab92ad082238dc2418c5717c63122429c5590736356c693444b809e4ab42088e3710a633cc28091950296388409684690896368a429c11310a6559a3ffc559197e13bc2938541033e36ec7178dc11c6e1ffca178d570372070c9da8cf302260f54ab94dc1809e10443aa83d5079e33cc6fc8dbfaca64ed26ddc19f1b721f743f387e123761d343fc8e151bf21fdc71b8411255a0f449da8cf28fef13fc3fb4db999de11d4231847d1c6e38846c8cd791aad349e28083d5079e33cc6fc8037106933be2808dc08fff13fc3a1874b23761ff470a84f11bf2120c23a84691aae38bc9a28e208fef11d427847f58a06590a277c5590a4e150429184ef1a5617b43fa801700960b6c6628d1b24824ed43a187452376468c70a85851a2619842498d1e8feb34ac2f6850309fe1fd43aa84390f761f148dd91bf0e9a38548d993b51a26345c66294872b860fac31d8c648feb1fd4662803717f21d0c3a291bb234638542c28d130cc20f3c68f47f587a20f546898d1f09e7159470a86612376506a277c5590a820ec428184ef0e961d143e191a30876040c6798251049a36e46b58663232d13be01e86fe8763140c2f684391b221f121ccc1c515061fd469384f3076238d42ac83991c7a13bc028839f1aa6120c61e44ef9a223874355850309fe1d543fb874b0f861ff421d84ef020611d467783d51c551fde7cb87f6876315641cc8e3d242200f42ac8e3d04f6150428187430e9638948dd87c70f86383421d810319de012c3aa850309fe14041e88df5075e0ec428d800b089e4d9470e4399807a38f413d85030a02067c3ff8e3507321d0c3a591bb0e3602fc347800919de0ec40258df51b130f443aa4399807a3e5c1cc8d5303a6371a3ffc27b0d562cfa279cd270ab238f42a084ff07360e846c4819f09f638d435584f30ffe36463a692109b13349c01e8e3d04f636242018e0d1c4a3e5c0a68d529b13349c71e850309fe38d420e8d111c3a) (ReplayFast.packedGroup 6 0x38443ca803f1a2104be097845709a235e420d43938a8a378c3ef8e2f07261e5c8dd87c71c2a35746fc8e2109260f8427a944a87c313fc2808caa8007052400184150e16112421f8ddb081a374c541850309fe112c25a85870a6a0f84223964f0f6112d638581490892000c21f8415081a374c0e284b4889705243858003089210fc2068415038a2a0c2258dd3096b140c6268d77096e1efc3d8444b881a374c2a2850309fe161c29a859907c235dc3da87b123561e946ae8e151bae373c9a296491a7910fe206841515061514281843f07261e5c3d0879923761f1c3a687bd1c2a357421c85e5089637ac70095dd0f524ed466e444b8a062a0c2a2843f07261e643de84390bca1e5c8df81c509fe12d221fc54508fe12142368e091a9e38640998e151be24d1429785350f5231346758d85106647b425b41338a0613fc90f400388921c2c54185450a0613fc3ce8133087e112c3d58e150f4e46ec3d987970f2a000c01f83e31a2d112e541854508da12142558503075a112c2f284390f7a1e643ca8833007e2cd2225ca830a8a11b424281c5089632f47168e3088972a0c0e284ef0b7d10fe6868dd3192e112c3dc41338e161e742248a830f9234346e98c970f6a1ec48d587a50f7a357421f8dd719aa04ccb2647c98f3a11245418545038a140c27f83930f2e1e648dd91bf0f8e1ef470a8d5d087217943d58c7b07261e643de8797237e140465e8cf31c020f4c65347ab9a2632f46f5479d88921c2c0a48a830a8a071428185970f3a1eac1c987990f7f1ef43e447ab9506052438584490f3a165c0e285030a0234343df8dcf0f56335421f87bb0f8e35746eb8493287e379a3dfc5031c2a32643d347ab8f56375c6ae87d108971d3422547ab87a613fc280849325b20fac655479d88121e746ed84691bae120c69e812f1a1a140c28087ab08761eec8dd8e151b9e124c9a284570a5e0fac3d48a0b0442046403783cc8f5704bcb1f413387a604ca3cec5450a0611fc2428d231a9e00fc3ca87970f3246ec3de8e150f9610ec6f8804900d603ec52244498e16052454184490f5610243ce87bf1bb211fc71447bf8a8a1f7c23a8dda8f57151420c87ab0fbe34346e98c970f6a1ec43f187bd19de10fc23e846319aa34f46eb804909f64652224c545082a10343ee87df1bb611d43df804d089234f23eec5450a0613fc6ec8e051c5211fc6f3839324fe1e5c8df83e3096e024c9ef8d808f7f151428187df19de374c6ed87dd0fc246fc3df87f9096e10ec3fb8d7701f636aa3cec70b02922a0c2a2840919c2376468f83930f421e743a687fb1b6533862cb8a83038a140c67787e119331efc3e4d34f08711eae6ec8d1f197a3812385c149038a36443d58413081e10143858d1f1c0a325c3d887a50f7a10fc672939b1b711c2e0e28a830f921c2c3dd91bb237e338464b8d2309063262670d3470a02382466e848326aa350c6f5805128311c2e0e287c9268e2a0c3e584830e161ec43d28c99087e332402887b7079e385466c4c99a68e14046628cfb26aa0144a0c8d128e174d1c28184ff19e6345c6628cfb07c612dc02880931a061edc1e78d131c2a1d7441c87ad04fe1c2c67f47cb9a4610fc67547c9838a2a0c9a38c991aba1f243e587bd0f663384679c43f192e3372670c50319c1326628185011932346c6b58d131c2a1e9c3df87b319c310e42f28d6299334d1c2808c99192e380466e843f0f7646ec9aa8d6b1bd532669a387b50f621fec3de843f19c233ac9a384ff09e2067c0d38cc900a2465221fc503087d1eae64c8d2b0f56364471781c51506140c280934719e6040c21d87bb23761f1c9aa8d5d1bf238846b5c3cf194d32666c88e2f038a14040278c990f621e949a387b719e60f3c9aa8df89933052420884071b2238bc70884b71b1a140c27f83e10b0e313628184ff0a025114a11927f1036326425d8c4c8f5736447178149038a140c27f85011b2a34ac02784070f6e38441e78df91c2a1e9c3d983e1096e161c6c687f11ad6508c13f87aa9b2b07146c88e2f268e33cc0a48a830a06040c21d87bb237646fc70a8c971bf238441e784030f6e38dc02884831aad36460a481c51506140c6c88dbb08ea38dc20884031a56384464b87b10f4a1ef470a843b1b2a37e26ddc1491b220714541850309fe33bc3ee87e1237646fc3df87f91c2a10ec6fc80fb1b2a34ac02784070822384471b84b709e236346d5c19f23993656081939b19e53646209840f080a071454185031b2211d46918e09192e1ec43d287bd1c2a10ec6f88103273633aa6c8c1c51506140c67787dd0fc246ec8df87bf1c2a10ec21c85e51ac6325c0818deb273633726b1c50309fe31ee68b84b587c2161c2df43978de6142a0a4c149072e071402591bc872f05241cb93ad02920e5c25a8c7b1ac64a6454186c709fe07a42808d9118f2320c9058d6d183e13dc56b8c89068e4ae26c8c503076e31bc63b862118ea1bcc6274d6d9a9e11f47144d639506140c28092991a7e31e4b008c6e9a7f11d42418d4a9a4f165c29f4c7b896a07141ed83a2896b07145419651237a4a649b993ad268e00c41e78d2718f6120c25a4d27998a36fc68947e78f7e1e9a25ac1c5268e140c3f38e15096a4ed4081874b0f8610ea3f3c5030f5a1e9c3a687bf0f664ed421c8c970fce33aa63dc5011992)) (q (ReplayFast.packedGroup 6 0x4cf463241c5810a000c2188433038a0edc1e083f707d6169c2fb9561241613fc5378c13159a3194634813f0bda54bc6a98c67248a1f2221fc4ff12a90fde1c6855b0f6e0e8c00c87b487d70e34001850b07c2155c2cb84090fb90f866f18e2f08f611846ab92451c410eae1c685571a4d0716b0c860b07550216042843107d610cc1db81c508660f041db843107ea0fac1c6800307c2252c29f864b0757181c10384a4838b000c2ad85570bee07141d58dd91bbe17b428584d114e21f24a6d43ab8006156c2ab81c50fea17b42858e2b09a2118470e41c59bc638bc23084731c42134471b4085838a02141d583e189a2142a042c003038a182c36d8b130bb21774042853e8757000c2ad83ab0266374c21f8dde82670f848d981331c190f868df879728ad0eae00185570ab615047088de31c5e11ec2398cbd1aae38dc6bc8d2a838b1b6c25083e0810b52e436d91a717c6252a001ca83038a000c224808507ee142c27a83ab0ff21a221d5c3ab08920fdc28881fd03f607e4042850b09ea1f840e2896112be12dc32586db288e1144252464b8d3a1b84218864b07ea14fa1d5c08508920fdc28584f50a0631bc22483f7010a142c27a87e11506140c62783aa87ef1f8404284490006071454185030d9e1b3458987cb0ffe20a4a31850d03ee07e427084df205e129c22883bf14161f041fb83b10fa1282e4b8853f07e231ba414c0850f96140c27a8c6f010a13d43e586f31506140c1d547ff88921f2c0018a830a061ffc3448c488fff11243e58003038a2a0c28187b700a21f4462447cb88921f843e587f78da21b3cb0344b78a5e14cc1e084b68f9707140428be31506000c22487e10da230f43e5842d076e0e8c34447e1810a140c28087e10fee1bcc64d87fb97c6321a3fbc0850892142c27a850118f21124042850b09ea558490587f703e207a42808c1f15ae29ec1a3929525ae49ea3fcd2630fa11fde22480850a1613d43f1c50119111f8654187e10c4202142818501193a2f8c64447cb8f961f023f0c5030a02324c04287df97c6370a3e8ce2b08fa354a3e5c3eb237a014469f8d6d09a21f2c23e84711c2d1f2e6a584631a8d06560ca802e87ef114c22884d10a7e0fdc01780511a7e35b23e0c7c108f211d42318ddb09a2375a3e0cdd908da11fc70b84d11c511a263e08e2a896f511c216843307ea0814b11853e89431b5c214932f09490f8625184a1040a1b6c2194149843647ea042c44909fe140404287cb1975021634484490006071454183e1010a1f240a483b7096d1f26aea86472a3d0f86224868915061f4425284a103f257541f04371a56a0dc21f0c4ff0f920edc1f047d18892140c27f86cf0db614440fd87d1086232523e8c4490d121b3c28881f909460e2c28595610c9e191c32581c50fa22a0a3eed5fd0a7d1f4627f87c909fa261c3da468989fe14043448cbb0892140427f86890f972a0c38586f319721884655470ba416140427f8c352ac22bb41a3870b01b61e2c94a470b89fe140454481f103d249ec655468988921f2c90580031506140c27f81f103d202141db849d184e32543e48ca32baa1bcc344821f0a162a0417a8ae309ca04fc1a3960e810b482c28184ff0fa207e40fd821f094e021436d8433192a309c6508a8115c604fc259870a8fa3575428886cf0da2129cb0287c88f9713fc5d747c98a0613fc0a48c948f8311e46ef47bf811e55fa3dac3ed0a7d12de70e846d08e212da3d8c42d085e1b6c10284a88f5710b421786d7161513be71292108897066c95344498a021eac22484c118aa11242608003038a2a0c225850709dd112e3d584490de6112c28784f50a022eea225c44909821eac20544498f56112c3d58a830a0211245f187b08893140c28084488f63321c644862118f1052628184ff02911eae54184bb097a58823d2c4f518791a7634e86a10a7d1e762ea84308f37140428184c118951c2e17e86c903d207cc36093e689e703b421944ef9c6a11fc24184b79bbe354c25ac0510f6d113e3078454889713fc2808bd88893324c64d86211939111e8e09176881713fc2808c5e87c3315c634862118cd0ec600c802b02950eae63b862118e905266508621194504be24984d128ce14d422a400388160f841d581491506000c09984ff0a020ec4686843f1ba632dc3dd87c10f8e20840978dd70bf635742278d5908e2046c8bb8d3c825f124c097443f8bda32a21d8c3b10005102e1f083ab000607149cd91dd07622f7466243e187c2102c1d58003038a4e6c5ee8cea8817000c5ee83ab02920f3c0e28a830816120c9cd87b700a23322205ca830a8a000c2f686ab18521fec3fe881d105216b428e862a87c3000c0998ddb1506000c35585ed0a8a140c61543ab800604cc2f68503075610fc6e743ab800617b40a481c50a064d1c21c87bb237638545ee8cd882932a0c00181330bda071428181491952102c1f083ab087f214c70a43ab9b9e37ac20183ab0746012c1ed440b8bda140c21c87bb0f8246ec3fd8e15185211d46f743e18a8a38a42798df082932a0c00185ed0a8a140c0a486610ffe10e21c9c7bd0871052600181331bb207149cd8bdd19c904ce2f6879a825f13fc280840b09a2320a001ca830a8a052438580031bc61f7c717839308fe12142368e371aae388409784931bf238548dd81330f2e) (q (ReplayFast.packedGroup 6 0xd0c4e242e585ca5332637d4e114a9319e0e89462827304e48eb4c658de6558262fc60b08b5315636d86d10d1931463a2851927893136a4a9168860f1bd41834a5794ae312e6258fbd08f23f2a625c47b08fa439261fcc3f1ff211e48024c3f88f612148b54c358fc23ddc2368f84985709a41328c298b420cba613c56f0c8e0f32612c03f0f2927a601f89e8983f0f342968400983710241ff496d881a25b2603c0ed01ce0ff25eec03f17ab151c2b3948297472e1c8f94b938baa556216dc75505b60e8a59ac6f3097a4c8258fc65329c51fb63f6946a962f159ca094b0f8ae6092c8f98248961748fc2c04afb8b3e13541ff4af3815e168c1344af18c1e116a576c55b0c6d2b9e885848521bd06de27581b695c7149429a8636866f2e4c5d2833716192b86208926295bf025c91b4ac986ce0d8c3e04ac18c220b32544c1650ca608fc1794a83a382053a540c32f0d3e18da53fc221014a489c36886df0bba531c9904a7b86be055c39c4a798dd206142758a0694ef13049054a698a4614bc31b4a4584ca28a6053953a860f0c1c512c6490d192886269845494333ee423790b28fbb153c3ee4a0ba1923ec24afcbb92c3e2f0a4aad56b16fd22261ea92f2910f2224443802e9297094412694c091870de417e8a4a82f305e410b92e8906f049cb1b482b8b2e0ffa414c5390a5617123ffc26f1e591fee5928c0b068a311a3fcc4192bf2107a3fac7f5167e0cec58b47f5868a0cdc60347c18f822c3a3f0c46108f23dfa3efc03d046634cc05b47dd807a09ec27747d18fa21f7464384af14f91f7625684b314f51f4653c8c79096231fa1acc2272be10ac696881d6846f3c7c82c82711ec500461b383590fba1f7c9fb803d046e34ec0088d930fa22be2008c00706ce004211bc7df007a4fdc3ee8359000e0d941b3922d1b2600463f08af9056208dc46180108fc30da457847df86b20d941b18d0b0f9e08e49b18d931aea0c449af8dbc8fa30d9c1b2936d1baa0e1c00387cf007a4fdc09095d119a60da41b1822b0e861bec11b8af304a236a417b8a2486b31f4411c835906ca2bea3e8c36515f60d941b187d106b236f49af8d0a86b302cc13d835926c237823eec7d126ba36f23e8c27904de37849b08d748f97153c9d792108f930d941b382c48f830dac514479b8226559a364d1c125e11b1e04a86fa8d7b040c0f245bd8aa620acad5443f824211c42fd844c885315642de40d3880e013c06943f79aaa08ba0f9c21f246507a60c8821f09ee076a0ccc6bd0d76111424784cd02a71fac3ea400380060fda042c4bb2481000e0018085097a1e6a001c00302a606640f984f503d107ce2ad850d0a1607dc37993710f8107a600181990fc6482c04286190d8e140c0f881e90d821f2a0ccc003010a1b1c28184ff03e207a4360819918e232549058c270c3213ec2148ca282a7482c04280030c321b1c28184ff03e207a43608153184e06646518c9503e613ec214cae308522a020f9c0850a0613fc63841998a06021427f920b184e000c30c86c703d21b04a31850b15022b8c37986f71942327c21f8ca282a7482c04280030c321b1c28181f103d21b040cc85290a56155c0a986c903ee07e40f9850b0f821b3c36686f309c21f7422987d1094e107c3e48c4918a63034628952f14d11f261ee83bf0f6907ce04280030c321b1c28181f103d21b040f946c982a6000c90580850c321b1c28181f103d21b0428681f389ea1f420a9c7e3010a140c0a987e10a19054e00180850a061f8c56483dd00f2482c560850115c2186436481e903e61b040fb8a210fbe475c3e48a1915ce054c2598ade8fbf14043f180850a062b8422987df0fc313d456947df8006066404285030fc62b241eb83dd00d6155c29585290a161b3456984e10f6a107a3eed20b010a000c30c86c70a0607c40f486c10a021f7a0ccc7e32416021400186c70a0607c40f486c10a0206643f08c250fba2b823f1c4f728c51f7664e8c930c321f723f0c0030c0e182c304920b010a1864363850303e207a436084a503fe137c27b84f50f971f4456941998d8207a40f885030d8e000c04281992416186431786f30a1613d43e887ca8fbf324c6128c9d0fbb10a453f47d1983631dc53b842918dd1f2e10f80850a062b4a3e0c4df0d9a142a0ccd5d50c5d06560cc81948f6b011c67b470b87d61ac2344cbd50d6510fe17e8347087e4e64aad466d84a20f7221fc0030c321b240f486c10bda10fa325c2210a19021604286f307ed12de1e783e087eb1a7429f83f509c1021625b864b0a2207e40fd9279010a13fc62b8be31879192e25d808509fe315c5f19650896f021427f850119561f7c042c0850cae0fda224c2f92a1d102e0cd86a5065d0fae423879306e5021604284ff0a02102c224920b2ac20fac3858cba87d702142808be30fc629ec04280030d8e07c40f486c10a022aa430c83eb068e0d2458f444989fe140426087fb1971102e0428449081512860fe850e88932f8c2808c3e88530d1c1f5440b8816021604281fb0852144221fc375106e19b2042c085085312f41fbc63300050fae2768ba324f50f862ad83a2838b06f40a5413384a25622042c003010a071436d81330c1652e425241338db62c4c2ec800302be0edc21481330ab61edc00c95ce8267175400184ff087e511c2ab83e10266) (ReplayFast.packedGroup 6 0x14ec294862f071e0e340f1914908ce0664251914b035e13ec4b2894d088a12ec4b141e3835e14ec294862f0eb6188423f896f09f606620d7c02d00360e341c781af08da12140a58fe4835f14ec294862f005a006c1c6838f229211bc0a58fe883330e241c6838f22364514236914e81d7190417c866e81c3052c924402391de122c011889e8053078c8c640238eb60d7435980eb132223340c1819f061e128c016802907160e3c15180e10d821bac37689a5112a06bc66a893711ce088c4c184f501ca06744cf8023132e2dfc488889905f61cdc107813f0e5d008e1b184a3004600a40cc815505550a8e1c6838f0d221a6c4cf84f509b503863ad835d0d6603ac4c888cd12920e2c1c6838f01c2260c21a8cd517c6239c4d287b11326267c2e68957132d03863ad86b301d626444668949030603844d2893709ea267c28188e7112a0a8c19c88771272236a281c50303060d741c5838f0b9e039442488070f0e21344cb8b7f122222641078a7a81c3140c3ad835d0d6603ac4c888cd1292128c1c5838f0b962124403872d0f0e038443b897709ea267c426899716fe244444c82fb0e6e4a92070c5030eb603ac4a4835d0b96060c10880e123aa1cdc44c48cd871a0e3c27284e9119a267a075c38d071e03ac27284eb09da2624466cbeb10d7136c0fb86cd0a1d03ae46680eb111d1c1e1c5838d071e2f8c3d8842d132617248ea40eb919a22ec1a0875b0dca1a5c0c1835d11a61c1c4728435112a25cc4a989390a061e24435874101d6326c151898a8e0f2614107818325821e0c39a93ab2c2e25cc383886a919b0d043ad86b3033e14ec294862f061e00b41c4801b071e18840a590ff06a614a401485370712006c1c682a70b7e0a94068841a908f1ec44c146b38d661a5c4b746b38d6625bc27689608d671d6c4b789610dca0d0431086b3107a211c3be8793252a225447092c1119925ae31f895797962132486c2172b19236637682fd296922ee3ad838b071e22ea3f7c6eb07160e3c3f788070c7e19046698962917718fc320890c912f108c45d475b8a7614a446c896b126e13d4317899b0eb6225c4ca4937a66632da3adc8d912d64b6c4c684a3005a006c0a5875b0976255a45dc38907163f8c2368fcc912f23644b592db1176263466a897f088a24dc4a2813f112d25161c5838d071e3f942118fde926f23644b592db126d23664b58cab128a269c46c83491956269c27a899b162625144d085290a6e0e241c688d90b7e16a420d80b3036e083c44b4cb98b4e4ae2655d5e712d525261c5838f0c7e2522654c34b1259329e1bb8fca993f08d491e4b138dce1b944d049938a0213fc4c94977a666579a4a9c2fd296d21fe1c6838f10fd242e1c5838f12162dfc4bb473787160e3c0ac81570e6d2526320873691470e2c1c7863f0c82228a382c5cf0e0922161a38a788947128c4a48885095e25424a4c4ab1191128e25184ab1192254a4a2c8bb09f625aa443c02d004600a400d887b09f6221a251c4ab16261b3c1c5838f2972128a4a0d04704e23d220d8c213030a06c249ec6950dd21aca155c2ab29fd24e605a8a06926f00b400d814a926730d47af492f84f63d02496c18f0655017e04c805e922b00f404b91ee920b112c27e48df83f61442464c38907160f5a454c037103f153c40f4881a7e651aa431d20b055920262368d368fdf17342e588e1086a25723bfc5692aed1d6e1c4838f1f2a44a47fd846f22b91cde4888b7f132d1c1e1c5838d2aa906be4a481af115224bc245c4fb192d06be39b889511be0d8449781af128a32f4372870709161d6c404877f258223223adc4ff0a0624f45f189328917122c107888089171cdc1c7838d122a112c49e8185035e25143728cbd112a237c1b0870709fe212424587390eb624e4a8989368eb70e2c1c78b7f120a055c4404737871a0e3c34b8ca68e0f225446f838b071a17242e7842d1265122e44a88df07160e3406f80e51956218a0d7c92f035e25046548939126e1c1c49e848b125a218a383c6f309ea327a245c18509fe084444a88df01be1734373836107160e341c79265088a544c3f787eb0e6e1cec3b583410916488421b913306921d6a0d7c92f112a237c1b0838907160e341c78cd51266220428180e5041e24b44318cb709ca13d465c893d083624dc0c280b3027e06bc39887e90e0e49940ab8cba925b54744964cd587160e3464c4cabaaaa24ca44ac29d195521fe44a844b10fd334e5bf8906999316a499b4cab853632aa451c8a316fe22ca662ce4b1ca11cde3f9873724f6220265ec38b071e190431f8cbb920a2dfc49c4cab853e32aa65cc94909ea24f434a92db1152061449b84e5005a0e2400d85a7082a23241a480b52c2e1cc439a87e9108a133435b814b08e211b477e4cb7a5b600a41c4801b071a034420c4cab90c610d44998437128132a632384bd162510d62f08434994f245434a844b127910d61c5838d01ee10d2651c1ff03f2076a650d157224e11b48b34c9faaca2faa64ec19117d5326e1c5838d0b92172c21a8972993317542164c97a5b6579a4c2c38b071e055c0ac890d921a2dfc4c24c95853e09a2649c69524ca1b9431087e92a29321e31f82fd263e50d43374c839f6e42c423790c498ff0cec99b4c7b815a100263cc2212ba931de2c985950dc131d6aa294fe98e3)))) (q (q (ReplayFast.packedGroup 6 0x8a41128227065a0cac36a94d68d73401c139902486ff0d64112822704ae0cfc80341f1854a0d64114852b0a72089c1bf88ff03e20a9c48786b9195224042df88c50b520cfc12b90528d7323fc0f8837f054e228429580270a72089c00c85bf01a223141a4959483e3489447f835906c20c2c39685cd0dce21741bc887d01be190410a86b90e0e23a434b872f03e21b2c424876b0ef2488418994d48e5f0d642e680df042a1c1c4748bc111811c1e1ac83610452089c1c5832d06561c1c47a46b991fe1ae444e834911811ae6114822719521ae2396c2a711f10dfe1148225060a0bb417586cf03f20dfa383c69102fe13fca4f47059052565235cc8c111d20cfc47f4677805600640a745f18be220949c5435991ba0a741ac45e18bc222e44d18a791331178637785e1117a26740c28a068bc316a444d8a7911a90d6635c8359044e089446e86d1053208040fd8677005600642f084fb029e076a358c8c7128e0cfc48945e18bc2009c00c80d08bc31ae411483590d9a089c11288dd0da20a6410083330de61be43718677053e178436089270d6614ac29c82270b7e565435846c189f6460a35cc22906b21b34113822511ba1b4414c820106661be41a746b390e2218442c887510d221cc42f927309da4acca80435991ba19dc14f85e124560a6c359835706b11ade4c388af11a224d44c780b514f10d66114822706560cb410086d706b11ace29585390b7e006401380d1044e249c1a9959510b61ac6467843711ad19f627a84008cef237414e886711ba19dc14f89668cef23742f0843712b5178607b85e106b119be13d92b68bb7033496d82ac8b834b6c2df453b8552170229bc2a901a114c637385a90d6114a63738cc88717066c1c545038bb60a62251c6b90d761ada247c13f1545122e00d91eb01924b4223cc32f06561684a1144738cee19f4370445f8ace15242c044358db61b4434244258c8a15d21c7c47908c644821c6c47508e6117c892438b8452089c35283328713084c108886086732f5c1a38aa6855726a41b642a3a3d6075a0f1c21724d2224a00dc01b11d5038686782732081006e070801a835f1bc43434199ab4e3dd2070c4c11191037637984c10d19010e1ad8185153500b606f929f2c2d008e222848f03d6486a00dc01b13222584001848b116225441c7838d0046247c2258989030a1a543ad86e51176258425183890716223c4c2820f005a25cc02188e5112a0d1c17e92d5295d010e1b08704805b083c4c2838b071a10d421788e501ba0d84383401b8a7614a4317875b033206bc15580e1084a0a8c02184f50036108c0f188f7088a23ca00dc46f005a006c1c5814b1fc5010e3ad8339035e0e2c212853b0a5218bc1c7913b0332108c15580e10546078c02142a380460e341c782a280870e3c016801b02963fcc021875b0dca0e2c89d84231c461394011853707120e3427a85310d2a140c26687e9107a58542d3921d08361e5c8dd91bf278236b47c987f120e514c645b813f10fd140e372800307160e340c28695115a21ec45188b3085a4c7c2e48a0486730e2c212853b0a5218bc1c7913b0332108c15580230eb60e3449488bf0896267c0c28338884b0aac3ad8621117e0e3c1c680231252112c4cf8185035e1214236802d00360ce40a58944867322fc001838b071a078c4c18997086a555421788e710ee03741b0821111321cdca0b40e1855606bc29d85290c5e00b41c4801b071e0ce4212846701c11096016801b071e4584240814b1fe50ce6016801b071e11fc236848502963fb2155c1af033214ec294862f07160e341c782ab0672087c47e850f0da210b421284232276119c89f4425abce257219cc3390557067c15584fb0332000c29d85290c5e1d6c251838b071a0e3c4b789650dca188434a8503088a258c5bf87b1120e2574443835f0c820bec212947c8a07000c3ad838b071a0e3c89d8e230846257466a87b112d2258c44387ef0fb24c7a155c023071a0e3c15541af80460e341c781af0a060aac28181af0eb614c431084fb12dd14c628181af0a7614a4317838907160e341c79117224a14c4222866f12ba1ec44b1466f835e13ec281453189f62592281c1af033214ec294862f07120e2c1c6838f193a0ce48959117224a131c4b2897b19aa579a19cc75b0c42325c4b741af833214ec294862f0eb60e241c5838d071e06bc19c85030a62188445f952d09d2448488984450846211c4cb453187120e3c8959125098e22dc276952c8a0714ec294862f00461d6c1c4892912461884273912a867314ec294862f00461d6c1c4838b071a0e3c22587ab1252246c3109116835f008c1c6838f035e0a8e4828918835f14ec294862f0eb600b41c4801b071e06bc8928621117e052c44c813f1fa106be1c4853b0a5218bc0d7838d0716445c011875b005a006c27a81e30672111445b814b054621fa19cc3890a7600b429485370a62006c459814b11220a8e09f8fda83c70e2c1c6838f090e1ec44858983115a548444641af833214ec294862f00461d6c016801b07160e341c7862108e224a4225899f088a265c3d889830296225a0ccc53b0a5218bc3ad802d0712006c1c6838f035e446488e862108d211c44b781991f9e13ec0a541af8a7614a43178023071a0e3c0d781e32292119c0cc82a3055713e422589188547) (ReplayFast.packedGroup 6 0x235410c86e906e6221427586950f221e2c95c8787104e4a2c428885880432f8c96d85d500320cd401085330d6a1f64453893b042202d40c284eb2c2e1cc43f4928b07be11944a186e50d12188449a46b580320d4c37b83350452089c10c86e906e61e2c4138707116a1adc49c86b502fe1a4419946b590c21ad235bc019066a13b435b470784321ba400c83350dee218495b887f0e0d21862d391c490b336bc8ce920490af51d43a187452332468c6cb82cf26f11ece25894f48e5b13ac43844658de610c421681fb0a22130425e83ca81d703ac00c846511f223b4359d2db06ad119639680eb81d6219c432887500320cd4232886110d21acc43986f309823194285885710b21ecc27284f5027e1e44437873503611ace32b846510c21884359885909f6215ca31821705fa12cc25d960310d91ace43085e50dce006419a819f252a1acc3c5838b104e48bc437446580320cd4911920b09ca13ec27a84c1097621a442c886f10e6324c43640eb80320cd421b895b129e260437380eb1262488c90584fb09ea13044b888ab12f225f4445813f0c42084423240eb80320cd410c95e90f1a1e444188735111603ac255889712fa1bcc44a4897896625c2075c98100320cd4075897d0de6130444ad22b0a1625c445584e509ea04fc0d8897881d725c417e8229044a580c310897501d62c7c484489184ae566c960488f854e0d5a446c6f92455221e039945890ff13acaec487d83361a949938459065d21ee41e81d890f31b34970487781ea00ba438c18524361d3ca5b444d8242113242fc0a12a6d216e36d86d10d0d161606281188b0701446b245138b0a144c2c1484d806a362a2b5c56b2bed1ed62598445190d006e00d87b487eb006c1fa469d80361a720cac01b03290ac600d82b0908f006c969483d80364b42414c01b2c190dee00d837a904b006caaf47ef803656023d1c01b2961063600d818c8f1f006caa547838036511a3c0c01b26491dae00d87a28bbf006c2ef472f80362aba382c01b24a11b2e00d90c083c3006c0f046b18036464a2e3c01b0b8d18e600d8638805f006c017453f803614fa34bd2b3094519be20493188bc309cc13d8f0e8bb740341388f168b8313ac95b45ab89be1fe21c7c475071d14f603a8b0e86ff0a3c1bf42d38a7a0b4a29bd47100310a0629e82808a53184c51040d3814a034a214c4050851133e20a949881df006c13f835901dd119627594f6877756a42794389841e49ea1bfc59d2a810b5617e94a285a71934aa442c185fa52ba140c64d0581093e23e846483e303d41dd41e785ee4ce20c3c18725f500ae28781f905e500a61ac827f055900660f888c100520064013802b01a2079c35888ff06b2089c1c482571e3a093c45380b510c1093e1ac82570f661e243b2877d258e4c2496088b517c622aa014c02b0052139414088ff11820d64999824f04ae1cbc452424f8a5614e446085bf00560a0435888ff03e2089c82985a9124a22e449f92bf0f1e4a520f3c02b0d622304113954f0e0900ae01583591182093c12b86b1044e20a4aca905303ce58a2127c281122e00ae29585390b8223041ac81f10d6209fc11385db2b2900a614088e900521ac447f88c106b214ac29c822704ae0dfc827802b20a616fc414840f0bca41242aa90510ace4a34a2b402b844e1ac41ac88c104ae08a481b819f11fe14f401595cd0b5607447ce811f03ce58a4208945b209256bc82541e7844e230447f95cd0b520334154896680530a0435888ff118207c41ac8027044e006412788a7114a095c34b81e7117200a429b95cc80531a5c3748c7f00524ae2127c2d305021ac447f88c103e20d6411384cf1226095c0c192c1209e1e0c3c0877d0e6a1dac41e96170a52218449f824f05a9133e460835911fe4a543c4877d25820e2614088e8849f1ac44608227003203b4127918f24d61c12169c1f1118223fc358828105a60d6445388b5114a1a5412b9309030e079c3c187810efa22e43c3876b0f12133c96387b307be093c45542d385021ac447f88c103e20d64169893b12421ba412b953104f65672169c2810d6223fc46081f106b21a540c282d31226095c96087830f021df439a87870ed620f4b0b84cf0a5221841ef893f049e0b56963893085a7061435888ff11821ba4109866f140d0a061698229044e0cb4366828109ca4a12140c229044e0cac0c782d501660b4c14088ff0dd205fc196869107161ac45038389055217821c4d2b9042e21e216ac7ef05a7230414088ff0dd208a4113832b03ee0cb43668691031e1ac4013801901a21eccae6878b104e476435a42818452089c195817f031e1b2c1c586b111fe23040f8835906c2009c11280191276240c45384ff09d60a0443080d1071202d40168f1105a63cc2140c1f10452089c195818f114e23fc1c5893b09d613fc3658903065a1a4435888c1044a1fbc41286b90d6223fc46081f1044e0a0482985a9055224fa140c1f106b21ac447f88c106c208a414082a9127e1b9c2d486b5210e0b5441e48258452089c195818f2a9e07dc19686cd25b91fbe35888c10a5614e411394152b291ac647f88c103e208a4113834506921ac449688a68fb31a4434a86972a651ece37495e9252a21623d8c21f09f61d6e379850e85ab0b543a047378f6636b2397c4ed12391c1e27388ae8d97)) (q (ReplayFast.packedGroup 6 0x31fe79b8271207531c6198819311760cb2627d04f04e23d5212cc25904711a9635294fa989b0d9c358802f041604d41794c23a09a09dc1378f26984334241388d7297ff03345fdd1eb12d125ee8f5873323f625ea5fbd2170eba00741e6462fac3218ba5f9d61d2c4614fa327c64f0ae9251e29f864f128d065e058883d032e0d4a5f7d03d04e23ce21d3c559074d2fb61b2820a97d743848879085205a3f1a5e5cec51d6a39ac8168e96978309e413990509747159c8db8d9696af09cc13c90069627152447649d393a63a4a587d03b04e6429a557c6cf1bf52a76ad0901e953714b41e64a7b808a2f5253cc27304f63caa346c68726921a32510c5491441297613982791d090c7e0df831f06a5288601b9496940b00dc47647ffab2a09dc3ff48b391663d4a4f9c8af06a5274e1378ec29393479c80647e7a802108c3f349bb8b22027421193ff2801269e822826f214d2696806826f204922c645891029347393c13d8eb0934309dc7a3499f84f209ec79b499d920e58b4aa6499b86ce0594a6691f2932f56fc13d82731e3524be49790ce867b0cf454e47f58fea2fec19f8c22867b0d0c1a4833d17fd0be64cb8a7314b60be452f49998b2a17124cbcbed05ee0bf45f942fb9a820bec52e8a6085f70bec61049958ca20bba4c9c0512be51c0610b87009323107c27a93a68d470ccc34f86a2931f22b4485485f809a217a4c6c16b2879227e2d4889e931704e48f9494d86ca1b843abc7571299081e36e8207094d169636a85a486470c8c5224989a0f636b48a9498790521a124c2c55718ee16fa4c1d1a50d0e192412448478186211a192c5a1064916962d2865093031a94a54497faa8a03624bed6190c6114e629c852b0b7d25ee44383cc92f34e8c8f9928e864b0c9413349778c1e49024bac3ef086125ce5d191d692e302d4556496f910e0f2a4b4c21b03b1259e36a832105e525962b69626889319042244963a74207eca7e852d2c4d258632886e092bb1b5419082ee92b7221c1e3495787b20f7425f95588e5f47043974953890221ca4a8c873090a49224a7c595129b1a7c29f4949a596193c29f4947877a15d2351c6a30a7d0b0e16183330d4a11524a2d31b1899250e23784851efd24fe77e8f0d08da3c0a453cf410cc23d1217dc8a705f62fba49dd30b274d24e67da90d308e2430a328c6510c9a14fa49bc69d126b0654270493189323f4a2cfc59f0dc119fe33c867f0dc124a618689278cf61a0c370416f82de245e0b98916923b029c07c4665923a249c88786652201249e33186692209249633190e4924703b4a9f4921a856203a44dc89b214d247e05a8abc923b42a485286612141246e63b85c49233028c23c82648aa33bec7a58f5b1e6251fc242924b0aa123fe48188fe91d323a47ab416f9cd605bc75e491782d63f0a489cea32b0a4282488c235000e18441738c770a7d243e05095049137226c886490b846a001c10586b12c4d242610081fb03b5241e36a86cd0d0d24160e581c104152406480834506862baa481c34518e124066198349158523fe4dd834913e5219e8dd91bf10ce1cfa3f3c7e7087923de2ab85c491eb1594479c547290523be2a3928d184923b602d8567276d23ae7a784231e9923a63318f5a91cf551406a48e5a5561a2c2ab882891c304b401748dd822a043410548db93c226b409f89b891af15242a78f8891ab086c0c781d891a70af4131802e91a3272c4e482f913a5137e0ca84de919f1a7426d48cd80761c9438d948091934e1c11548c78db21382462c553285d230e01e8e13117d23062cc94e8917f00f42d948bd84f616243e548bb8c220b2245cc8b91eda09c483148b984e609ec79048b78b3e1002416c69d09c11c8609081a7007620b43908146916b025c43048b384f222c613b8f8287e706541f980b0915f065c456c193005d0ffe8d18512815b02b41ff48ab8a1a142c0fc9330914f0bdc17e8bf68f031e0408c48a5a8da0cb2451c21b262522860818ec4913f0614373834909d64b24944921a8947188427684a281df03bc14c489d85162bca2ecc201234246142ec843291373f2476190ef074b4f5c1d28745073122662a29196912f108c21c4895822e082a445d4c108b121d60dc820a90e721cc43a8ff308fe3f4243ac46708d23f6a439cfd51ffd18262ea8431103653f21fecb252956310a1fdc3fd07f6167c26f46078aae1c0c57186070c1214cc2df48718c8e12fc346486f90364a4a0d0c6f3097a313a08ec11d0342051a436c59904ce2bcc93f48698a320f92433c51d0a360f9400483b290cb4d9c9e847df834a09dc3ef4861a42200f49b3485d8e8a468ca0646058c0a0aea42cc037258921461679358908b0094135482da37e1f1c416462b89121bf2116c279045a1d243a38821240e18ac28e92189087010496247e9802a00940a747d991862e5a383c0131bc91ade65c85f68d6b1d541d180130a460f22344d5b5200e09c47884023908a1e1c42187d7004514ce2fa8b5687173e34138907c830f16e42dd853e81d7066c35292c3065e2bcc384844a8043008447f4029850e1b14958402190ba23b40758019066a0d6401082a700520d2c47c88c111d2061c5f188f480530a9c00c88f911820d5444e86e70b520e2c43f88f4804300a42f288ed01d6108400c833525b62f8c01088c71136) (q (ReplayFast.packedGroup 6 0x38de26084bd078d328662e8acb09d6315a1c7d52929a10e361c6838e98eb2ed42768aa088cf56cc76384691d9d0e361c6846708fe31d2233c38d08ce44a2230d2c32ad638da1c7cca1071e44ac23091609c6f0cb4195861329892b9e5738fc49c6338c4ab54e3583be48ec9e44e31a5862e1a19ccb9b154e2f5c5e8821306724ada704c6d50db61b744a440ad8b2e02b2098c131059131d6234911e9583070c47341cb8396070463a45b19c1216c2422d16322463fbc2368fd68653168419488451581250e2c4881e89c71a74271493f927e250cae28f649c5f008cb0a4e2d9d8239f45ee8eb49c5719a47c54e159c2a33c2714d42b0e8d388e00b94929c4304b4a2746478c8e52fa59fc4c107b92a460818e6c94232c6c5188a91167e2cdca978b3c941b1bdc62a85f69383270450684eb1421385670a8ccc867b0cf46c14e1da482282a48fc91f13e1385e70b89aa8e171ba43854e1995e6106270bd3fb13953836a848a2e93a729744e9416382c6383270ac58b103d384e5ca8e11aa8e0de2706c0f52ac538269048794993b081464e40a98152082a702c29f15e538062ba894c9bfb526c51947f58fea51ea417c82f0cd5286650c90c6961f4f6485749a7934e09e45874dfba7b242626fcc1d3133d1cb63968baa9beb040c7a44df180260f2a6f7c58b115137ae9c790ac9bcf03e48e04de5894e29aa511ca231e89378e11095ba9bc3074406b4dd5ac4a37526efd4cb0591376e20a80d69bb30e5484c4dd78ca20bc26ead4c1078a51842b782f098471d746114dd39b6e1d4ea4887529b771944176450383f6140a445c88b26d92e460e9940a934345dca05812b025223745c8499f933e26846dd462d94e216a453a4627814603622f8c3450be1145e31685170c4d373e2d486e710fd229e4538f489b9722cc3814dc78146370e147953c9b831e0c9134dbf8c8e4aaa6ded4cb059536ee79b827b214d22b6196832f04c222b26dcc2771f1130265868b0515fa3024513489f888a227a6b6cf8104f645a261bd597221930ce20f841b09aa22da50acb0d142a2c1457e8c09aa462a325fecf6104f644b2459c5351ad90cee604833b17fa30ca396cbaf176a2e545d68aa1088a1cb2458c8b104f622ca618c1a7119926464c8841a9077188441d4c0998120cea616c54914cb159ca184a6394c6299425684b1149d299653284af1861298e61b8a63096630b26d9c5a9186536be2a991728fff57343ff4daba3764f024ddcf9d1f223efc4dd8fc097272e4c2fb4aa3972e2a8c1a38bc288c7118c7ae4da992022d346cacb1d068e2a4a66cccd90835364e37281b687db0ee41f6853e9b231bcc6c6cd630a1d362e270845a9a9f08a441e45a58db616924a9c18712a3174c2ba487392a221cc241895297db1bcc3194a258de628922cdc59b07f10b1e6a78b7e826304d40988bed058d167e27a90d68b37166c2cf4d8589a2115a6c0cbc5086e2f4a4f4c9e9184935e696c937f0bba489a6bbc2fd06f135d61a48343174935ce2d0859d0cfd35c61b3864918ed2fce93b8bf2969f2cac51784b116612bae5758af295870114561496186ce2582166c32727f20b32575d30b0b6d2b0e01e80411df928e651c8b4f095e2d22342c6d50d9a1a1255dcded083519f633e841e88cf119c8ae40bd8a9202f20c9c193005d0cee55d8aeb06762b0a6b6c5270b7d35ae1d5841899631e0c2194ae98dae10ca3d9c6ed0f65283e5078cb515d221fc65848d3844e234a3d9c2fd0f651ed637687b48047139c011405f8706017a021c21300850ac600c82b09ab3085c6ac4963aa4e2c0208ec29312c500ee01d811c8b0b039c2c24d238c2a348a6b1c04f2959061e0c382a9004135760468089011e0084017456d846a15b2016c211005924561c28914808713fc0214a81831e2a026acc4ad2c05064e0c9961091b312cc46c4c9389d2324a172c36705c91f2e13d87ca9aaf1c142ba4d55952e2c8a33ec67d0835354e09f86212539265617795190d610bae4ca822505d5254e23589532249353e30b94c5170d352e92184e286f754641bd4d47aa8e2e522d9c5b3259a48126a1c60d065d0dc637483709a834b5c0be4d3da2023af4ae090e88f471e8c69e483b8dd24e6441d48cf8c1e233a69fc5c7094934f6055826c92a349244a8925510e534ee5508b95068e2ed2695d4f106f1349e38286e0929325243704d17961a345c57e4d2386420b1a68fc0c3019200ba68dc321289d285650a8a2c91470d5c451834e99e733cc5a54b55aa520dd254bca97068e2d5268bc3471519344e10b86ed06ea0564b01863f2bfe2d1a688c6ed0dd22d52686c15924bd285651e83471429342e10d80cd0231340e99680cd23d533fe2e486b699f7121423890da99ef1bb41b74cf3947604fc54b4cef809e10444874865807a21924f9c83d13e533ae9938459130115b6003856c99cb06fc46e496f8ad625ba670d523165133765998b19151e221459648d591aa0d3a66cc5f7238a517266ad1eb083a2bcc1994cd3a846028c2969293079933262a288ec997b00640ee81df009220f265dc19509b9231e10188c6997309c47424cb784ee09bc794472188d61c82655d0a104ee3d02654c329257532760ff80b10d61326e54f8345156130869b08c208917006424581da992f369c1378d70990f426c75195c12149) (ReplayFast.packedGroup 6 0x2f7685290991e6e2f7480a4cbf843249b40844b558dc215d434e491d829e359486d42938526247257cc829035d2a467e38f9d1cd63bec2a486bc942b0484235873c90af152442b499d8e26002c0404945849a0f72488d40b1bce052a116c14d08c10716356822c825704ac0e242cd81560b32281c6cd0a050b0e22c82c29217154c65f48b584f622d247fc2fd1ab123e62ee8f268c8f1bcc323459d8dd2584a08ec20102390a5e2ce829691c308a447048ad80420aa447c48ab85fa344a0cbc01d032d200634e8d4a805b0d8401646a5a67e2672245c21b091516fe112890a8a9708a4488422d8a9608b2281c6d71a3511760cd86a4877f0bd44a242c3826e0b0a194ca151eb5062e6e183288183062c90585c3077e1014209855911fe062c15680c1049614342df93d30a05030613f9463029a142c28686cf0d9a4f4c0fb81f901820cc4521833d10010efe0c5920b031619b447f85c3077e103428595e30a1a117436786cd1c4622cc0fb81f91b1612921dfc2ad031619b447f85c30042142caf1850d08ba1b3c36681f9115642c425283dd22260efc384808d115a0cf250ac27120a923fe47f818b241523fe0c585c3081e19b415685c3082a103c272818b0b4e578c27a814d08ba42c41bc83391486295c82c88ff151a2be45139521161927664a7930e93773e4cad28e6c920324046ca48c988320f3c21647ab83fe081476341a9a1d206ac0d48ef88a133c1c7c384711ef1090e01e88c8836f00cc41a418b8b8612ec0c586f9244a488c915830509ea103c20a8251029a22cc22a837913b206dc5828aa717a62f5c6e78bd0836f2a4449f418b8976170c0c58559081e104c1ea83cf080a3e0c0db94a506ce090c17a88b326064f4ca698455049626ea121c21f218e460c8e09304836f170c0c58405073a0f54209840f0ab212ec01090c504a60ab4120828b04fe0da41218a43116616fc32a8c770a1206dc0a68fff100106de41e81dc831712ec22e94a50b8600840c5814d043e13ec91586cf036e01341258876836f22cc8c38e3503d9062e45984bb08ba529417a85c30b4e00840c58a15016610542068e23248221cc6d48379154e2f4c4f08b9b16aa2f5c3768211036e10dc1d68bd10f562f1250ac0210b8612ec22e94a51166062c17a8a1506f23e547ff825111420f647d883ad16a92c3e12882ad1e3e0f6250ac0210b8612ec22e94a51166062c25585a709ca13d422a82f506f20ce4767893f1fca3ec412880b5142a22820c5c21f09f648ac8638ca303b61b3c067818b031e20f4165824505e511762e188b308ba05343f49243043e13ec91586cf221601340a7812d025245ec1778a43161e37ec8648cd6a217461c71a923b05de4f7c5218dfb10fb335c7928d8288bb22cc2e1802108ba21f420a8e2324820de44398a4f173636a417e8dfa90fb00842e188b308ba22cc2d3910b222636a419e887310fa1152889c3791bf6414ca789569016a23a2885c37909ca13d419c8455141624fc82994f1016a55a222ec21f09f648ac86381db08ba1b3c067818f107a21cc0b08cd7148637ea882cdc30dc111760ed818b0322117247fc8ff016a326a874cfa92146069c79b50db825212a2864cfb1216b460485a50c789f6077a64ecc9d05dd249649290e086530ca437040f781ee0ab2544c30d15120ab2862c253218308fc156482b816a2c0214bc29729f902a605680a9105532de5218a0a989f32dc62750b1847e5302843c663113141fe9c790b49c131b3c704507b8ab20f72764c94f0661119e2338ec89c732a8c71c48019e6e3ea481d90a910024272814c0132051418e3328378a0b33d2477c847d1e810bc612382f0a0a72a7c17e8a16a09b2e8417e8a54a0970f649d18252a08b532c162503d8982319281bca59095e2f7a817c1032aa126ee0a683791f2a3ffc4dd901f2ba611ac8164fff86f205346d48fb11dfa3f94276834728923ffa816cebb02063d427c1c42d085e1b447c1501f9eaa040c75f4299a3863f4c14c500d84121b7c21848cf8772177421648c78a5e231c46750078b2a0d948e48c711feb0d9c16f8c76914322847ad47838f0610c27f6d105203e56e475e4491896218fc0ac943709213f965548a171ab22a7a7efcff522ce11c48ab447f890611fa7ebc0172979057e367815e9fab12c45544fd185be0c8437047b5977a2eec52587b5172d3f3e1b282c4832b06542714fcda816465469f4975805e03c44ba46c98d92075a4add44d12b53ec61bc8f97ac3e3bf27cacecf13c1389e0418e2708753e0e0fd850e8f1f1e3c62649d9935a27644dc89eb2a4227827c0cac7187a13a46204f77859e0c327bac14d14ad261e37989869ec731d45d54f618b32089c2b993a3129e25827afc1c710a93d76249845888c336a419e846110e511fe23f8fbc9e633f2c24090e49e5b08040fd81d690ef1fa40a786b1025a0bca1cac25f1c7a0e52363c0630d8d03c60788876872b08bc1ca874321c2406caab8eb49e5310cc078882a9e4f0f043274f1fa3860a62787ce6d108a365c7c94b5586f2293c5e98bcf173655bc3758b5529a13bf65d28bdf1ab22962767c9ad13b635644f14ec78162171a74bcb1f23ae13d4ab547df812a03ec3ef43f78ace0fda749d22d231618549874e3992be38e2725c493089d38f62aa85530a9244ba71cd38f21c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d6051929281d70a944d5830501d6092c11680b318f2192c990830d0dc60b7446e817f19de0f747ba813509ea281a09ac3dd187d03ae4d5830504520bd415480eb018a032c09a83090d0619ec125829d021a04540c5813129964114507869f005e4b0c0b1833103fe07c4396413581d6032c06289ab060a08a4186917f05ba0b7c46e810d022a1e3c51d8055064e08b405980fb026a066c0ce8e3d1c62188c5eb8aa7173622145e8419d81660f3c5ca8aa1176a22145d74135826a031415480fb170e0b2c0ce88b30c2a13d426d84071c7a21cc35c8b0481d726ac1828dcd09220c2434182c5053a04540759578892326ac182830d22fe0b7446e810d022a0c9c4bf804f1c7a08b415485c301f61ae45804305854a26ac00c83050496124463c9321061a1b3c3f782f2892303ec1168fed18f20c3458f87d0860b0aa418289ab0032170c20a82a5049612443f784bf85e61b3c9424491882a256a182c4ab01660bd44d58019097e0b3c1828309045a092c14e810d022a2c7c24887ef05e61b3c32684c314720f641d68e3d01f6143c8fc84f5137528e62089284892312441168e3d2a6a03ec5d383d91602334c35cc9d32b4a1ae2248c04f01b2028c11682a901f62e9c1e791bd168e15044b18491161112fe4d584ab05ea0aa425f82a5061a08b432b8b1517d617b45d08a5517d22ab4a918bd2897f12fc20882a512b7435c18644bf809e54d46e680d901420a9418688dd02ce12fc95646a1819a0a8a23ec2a901f6256c1ed83dd12f6307c207852d0d421abc13487ff147211f42f68a6d10c9256eabf80fb12b629ac69e4b51abba4f4c51e4ac5ab46493a54ad01b2b4a3ad2311c5af1cd90a8e10d82a28693188c61c834915892a3e15485c318692a1e1e484bb07991a8eaee85590a724f4c351447d951e2a1c23e85ed16422d4c54a888516a111f6785847d1f192a1e784847d1f152a16a9f8de485572a149ec82ab26d256947434a85a7b20aacad28e5286ff0c941bf86e0937726ec07d8a8f183a0aa46178a850f1a0db467b957a950b0aa43eb8a870b522a146568cb3042e14a260ecd3718392a7654e916c987f38f415480fb0b860ff461f8c1c98fb01cc0b34c1da05656947664c0399022cdc60e8c7d16da577c6014c078b4e301a68bc5ed11d930fe61f8d36996b0b74193820a961722e444381990aca017403f8549161520d645c8887106a0662603c8b9110e57040cc41e796622c4458c81e7145d2a6e07480ed1536301a5f8c49723f129b604b809520d9296ea138d9682b72fc4536815b14b532be2b3823c985f36cc6174c35855203ec1fe8d3b168d30a6a7e8c291489118e61a8462995318dc3454c9b8ad60f2a5a6cb1f26460f324aac95523e52c36b0f8b0c9243150c2f6892123fd2d1e761910d2b8243ba549c07504a52a3e5a68b1d168e2214549444996522c4458c8b31151e11245994a07981e2b2c6508a06989b15548fb4b0fa13e42a4236909895df089403a802e953b09cc83b4a979de657048a14a798ab612d251ec0191d910b1e16391f2864f02ac1938e1f1b79283ea658a0e94775494626422d845a345a507cddf0bc622ea4d5c2a506ad256e8f5873312b5261636a86cd1309240694782528c472a5c1a2834315dd15162a286228d433af454e910284d74c9c91c826b0d42136a45ac8b10d5e1984888827b1eb5221e53c90788e4f08c45fc8dae8c47198431142cd8416532c16646afa1e6443445a8f568a531ca43eb92972652534209dc205027603c2248ca5d0d722e8c5e0446795e61ffa22ec2731e5d0e5620592c3057a0afc2db845c86df383c79640cf84e64122015c25100560c2418594a507b900ae067802b2429098690585c302ef578c1ab40cf8cda00ac25d80c106ee52941b383350956169c17a80211166170caee834f06ae48ac27d821f031e1b8c36786d104960ab458783d92386095413083ad110e082c8fc8c4d079a0554067842100a604f40bb8467072a291c4d5836f0f161d7c13e81031c4d0e561bc8fb109223bf4393889282ef2e6c4da836d0f1a1ca40bb8a4e85573c4c1389008845b35d464d402b967e08b42dd85b907b20eb41ee85f50be60a7c12582a70bca0bd401084bb25b618cca52814d1c7a0b3c32889611a9600ac51e8da9072a0aaca948a8680571164294802a872b0bd42f292db06ae0b3c6a589a90dd20dd43c687d7004216e42dd89610ca218cc25585a7160a240435784e50a1e00ac0fb845919520e5420684dd1aca283a1cace3d14760e52116cb3f1a8a4ef41ec83dd053e092c15385e50c6238f4a5284bb059e2fdc65784e511fa0d5c06b822d147638e2657c2f50b4e0a9c1ee84ab07b20eb46ac84bb0d5d2a1e65a8a8729a232ba357c3791f2a1bb410c83750f1a1e2c3eb88271aca3ec477e92010d861aba6b2cbcf29a2293a6acc2f5054e0f641d683dd0976352e2488b9a947b3e4c422961b1e1d12461bc8a47174a2e747d8849094771a24ae585670afe202c8cc92f71c5a33124d5ca3d147626ac51a8621262d26d610b82191369299671e8a6486e30d141b84d1b868a4ae241fd23d107e280a45dcfcf11752b0606b804d15810fee1fd84dc9a270de45588aa915562a9c372961f0c7e38ba248c6e5092129964228a651f25286e4d48a1a8adb15b412449c389ce270a357c6e50d5d) (ReplayFast.packedGroup 6 0x420417f8f350fc24254a3a874b0f3e1c4ca6187b48fc30bfc79a824d02063a823dad08d08f242440b9808288f342542a48c250a7a4a3c1e7908a85ff093475090951b4a1ed423c93b50e8a468c3a4877b0e961c4c3a191bb006e42242a489a11f4e1f8499a908d04964e8c84082cf02d6289c1a182fe88f3067c3da90890fc206e448c8479207209bc12592251b051f861268ea1212a3e9c3ea816b049642023eac0410a924ed439187d1933a1d2a3dac24b210242541268ea1066a15243c78fa7073205ac3a587490e261dec9eb908d274614f41678a5105fe0c0c31f86ed0cd24f840418059254257a23d6c24d1d411e3e0e78da513411d6604b8095211e227481c44cf899e1cb620a92ea8e33103c2e146e3820623422d8c54d0b611b0620783a68d73043c44a4341a4221f2c3a2851927dd09d620391d2817f02543ac8719240e09d405f83411a691a7e2c5858920dd19369cb87ac8c4709bc13b827920b63d943b091308c2b162c2c4906683c31b8423992ed03c1175e527837905fa2e6a2e6cfab29de42aa2e3c3a30eaa148c6f8424184820ab2148c29104a516ae5f8820a83db07b418645a1807a4e249e74537a5ea0a5c3704503964e273421b8b2e89f3154c9ba823089c71bc404d41bb837624ca26dd37f1201132e13890428923229c7158f84888f08b43324433892210ca18bc18524a507d62eb951a83130744223417b84aa08d41414125842e12c431f82fd2401026e34385f70c8619140c3407d85fa1bac31f84b10b9a037c10a836102b21404acc92ff0f1a1e443c487290fae07d43a0817b263e026c2658125062e01ec03e8188899312bc7d9443389760edc3fb88df086512fe27184fc83df18fc34a8445263e1f543eb87eb100a07bc90d4491876e1b4436d84bb29751206399811882c7058c370447d984622c2231d2f52209113620d83e995e6265a1cacef704e63c2a1bfc2f717050c166538fba85e7120469b40a9885a10cc10280a885bb074ca3142ab8b1e1324226919f07d103e603280f88277080409d41dd98b2312421b89f883771f842318f64833b3314098c277197104660c5811902920c2415280e9055203ec155829d033a03346858d0301ce4eec27c824b0eba22cc749892d248a21f4098418b833a04640c581bb03b9062e074819d03a604640dd82a5069e0a74a218d0b259e107c20e80e70b0601444709327116e335208cd2eb033a0a74155814906120a940dd8c790436046407391eb0d0619ec0c594a505b9062e0c58c2a85bb1ffc59242ab81d206740e9864b01d206740e981490d064a120ddc0e9033a086c0868151a38250920a4c14902a206ec0ce81dd8d82342a0ddc2a5061a03a414e824b02a207740a4814d0fd24f7492d9443037655fc15584bf025a238428180510b5619b47ae83d885571fa43ae80fb132638f41558afe854703344d041dd854a05440a480e904960c340a684fb2456107c36786cd00a214dc43b4151829203344d080e882930aa42e1819d01d205448f5957f28a6086c08c80e7054607740a482a5061a0a7416e8b010ffe09a4a9e8c290a5a168416f86e10a0a0f7454288b085bb046407391eb2afe01444708c290ffe2c02151c151033a47acabf9453054a0c34074824b03a6086c08c80e72afe03ec942834f0d9e0bcc09688e1063a4c140188e3d12be0b745808199046e079413d89c8833b053407441638b4209a20a8c19d003203a4026815110be030c152816311b9067607481cf02a1058e358830c8273084c1078a46826338f40b140eba56e2eba074c13101d60a940ce829d0496318407480e72b120884151822d003255fc17a83052a3a0c341bf864b07ba0f6c27a839d169a11f409c878086ff0884a8e8c6101d2039cac482a3045a00648f5957f055203ec25584bb18120dfc2d395dd0eba2a1c34495cb07b2103c2148559073a24dc5628d1286ff1ffc6148991148a53f41ce88d2860b0a8c11680fb060a31e43258fed061a3a5c535430585460bd42558aa1176a2e545249523175504c607582a5033a0a741258c6101d2039cac482210552170c15180192afe0c14186813100a61e045d383d9169a2c0415e82650ffd0c1663c951d1c6e2a3a098cc6101ce562415485c3054608b407d830d06f20c1458087ff04ca2bcc45a84bb072a04c2182d58905461ad4547419d81d60a7412582a506ae2fec27d819d2afe228c8ba82a90b86195c07680e903f655fc07d8c790de6547433d8e3706fe2c2c592419d86ae2fec27d834f2afe0c344b38537114603b407481fb033a014c3c082bd169a0f645d342dd91ae3e347c58f191a2e39820cec30d06ae2fecabf88a301da0d3c17a84f7033a0c74ab582dd0d6a0f3c8eb813085bb0aa42e180fb16fe2c04603888717723ec454b419d963e04c61bc895f0f6a2ee2075c0eb054a092c14e8131033a0334162d51d174d08a648c818f26b507c6a8e8d90833b006408682a9019a030c064821b061a1ac44829313033a12fc5c388731805067625f93bf1b7904c6086829d054a03ac06180c9019a086c45181d503e20c24098819d04521c24a6585c710e631f41ec8c3c833b07c40ce83252a2e24a46324131821a0324066821b058a06749df8130858b4e7ca11419d869e067445241f1821a228c06180c9061a1ac429b819d8d9a499a0b1d3d91529)) (q (ReplayFast.packedGroup 6 0x13a418b813f24e90ad647b8d450b26083431842b384ee00f4211809715be1c5c38d91bf0e960f9428a8232841b155c4cc8472837708340dd8d450dee14440fe956124160aa427e84d3187a0acc5128c550c8e0a7c4bb801f1fae54e412942b3a6ae0ad42ab867905650ad669d8c7324860d5c62541bb85521bdcab08ddb0a2207dc15a9357246206ec61e42b5a77a351415480210aae0eac25f42b38552008430584d31a4d097660c8c131b262af2106d20b0dee558469d82a92462144410684e52a1609746368a7318b6305c567859d027e350212ecd3b09ca2b1c5338c3d11b2302a0e5c7070396035a11fcf29263105c6202929880f7002c03d872282d3156ca0e4123824605a4125900a824741ac81f81231f3e05a480580fb049a03e474541518a7a4a3a091c1692016048c1268e8a824740fc835815120ae01440b4900b044a03ec6bd93b52b821d2c82e87130ae601d4041817320d20f3c1e4928f01da048a0a8d06b02a205c47458f230aaa4e146124151a0d605c408a810d1d1605a480580fb02a23e7c07c824b207d03e61cc816b01f105466bd815082ff347ca05417182d20934805416982e205a482b906b0a9208fc3d0874d02fd08fe0898c251e4505fe0b881691abe415a0b8ce8b20d603ecad14169811e05a49a9906e82d341ac2b3811304a23c8c81f803d0cc64b12091c14d27ba1fa410d86ca81f3147c0414081806a16f202bc5572606546c33f9214801b4ed43a191bb0e961c4c2a480370e8a468c99a87490ef61db4001807900c60ca40a2823f001a157c28d85610ac6015c03f808101f6040c0838101055a03e41258d2d1ede0dac7a493a302d20b3c18082b70572199c18781232576475418a8f2e80af002c02a82b905760b3c18782492576403c1388f18801b0ca40a2823f276a1d0c8dd874b0e26152401b874523464cd43cf876d0006169c03188590afe09742f785eb07ee0d642d78083001a002c02b8059056a0d7418792bb05660ae42fc85ff0c06201442487d70f0a53440b88271184a4194807929b0636416c2b9853d16f605fc38c855907ea3f4a0b8c76306ba3c6413e824b062625040b8873885670d7415982d90c821cfc3bc869910910ad615a82bb06be0b64320860321b90ca613b826f1e5e4aec3ae80ab0d464f64311425d828a08fc12e8549006e018c9da88590e861d2c3a291bb0e261e7c8d193350afe17ac1fb80830652095c7979065201e3094125853d20b6411c9478173079e41d21fbd3b50e8646ec3a587130a9200dc3a291a3266a01e407d810301f2092c2488f6f27b214f47b283cf251d0ca69da874b0e261d0c3b685490b5e020c0058057056a0a243bb82d884bb05142a4806304aa4aec18793b510b21d0c3a587450eda1c4c8d1857f0bd60a143b487670eea1d7c13e81032c62020c00582d9056908fe19493d30ab24f6487241458a9201e40a288a12b49051611a854900f203e407d95a481f30ab41bb825280c7051480990950a9203e4750803700b6018c79a810306065444476908b04e209ec2f29039212e15649e9406384ba3e9c84a81452026159c07c8ea10a921e3c84480630bca15fca53881504fe1d34a3a827904de08fc84b4063a12a03e475081452026152403194a704fe10f2031d09501f23a8412e8fa7028a404c01b878f2112013402d80630a9217b484b843d04fe0fdc13790392c16491ca47917b245510f612e8fa700c6369415689a103a2488a12ed095028a404c07c8ea100b615249f08567276a4cac42c87430e8a05b48cc91a325ee15fca6a86410bde1dca0a4c04b087903e60a48045007a422c79a825d029200f479a80411f4e011484580010062018c0108145202642542b385491b4a17b42bf880b237646648dc827f087a4234a0083b3211e1084052840701a603e42ec81c30e5d10f603583d1012105260a29013212a159c2a48149212e17b4a18414982923cd49b993d92115052684a81452026159c2a49431212a17b484b82512102051480990950ace152437f92c50e9619a43cf9091184a422c074c559268d018e0a29013212a159c2a480fb01d242340318149087a1bfc3a1874b0e8a044c8dd879f23463cd41d99401184a47fc210908f2116425c20293690b6e40e221ec149007a044c79a4149a12a051480980fb0a92569475040e9a7b2422c0a4804b00a23e9c0a29013212a15246d28ea100b64f840749080829303ec84a8549028a404c21e8ea1029200dc84888ed079e17b4af99096887b051480990950ace1524035939b07a2148c2ac83c9212e10842f6857f2c7610f20a4c0fb028a404c84a85670a923694750803700b601fc38a88150b022c5c32b814921010c0e08191e684bb4dcc84b423f8ec240e20a2d095028a0a2c81c827f0a920934750824b21020a6c14e823f06063cd43ac8271279e1d0c3a291b52346097428c85810cae1b8a181c145053a092c840824d1d420a2c81c83031f4e11e4137878f211111e60a2824b210208fc14d8afd2992289a181c037207205ac1cc87d50e96067c3cf946b2116329406990970d3e09cc2f6881e85ff152442e9474828b1eb43da8fa705fe3cd484a824b21020e640b5874b0e921c4c3cf877b27ae42349d1853d08f20b3c5289091060612b40a247b585fe3cd43da827b04e2425c81c87e910711ed61268ea10496) (q (ReplayFast.packedGroup 6 0x51cc66f940e807f004401f80bf0f9a1d2c3cf85478a8e309205fc01106ca0da41b18dc51c760fd42a6804504f208bc3a39207255e38fc12c87f5016602fc55d8d8684b3096423c82388f0b09dc6108dc8819f033cacf412f89263614012812e834b24fc0d2864199f643fa127c641049e120c235915c8ef73bec7e385d91f211de691c8af3081624ea274c9c1138a13a450940cf84f2033a3bbc3091a46249a33cc05d0cf115163308d5b0a891dce9a385230f510fce02088c50fa24d420f4c1e925c90d7601383f2841308241ae431789d20c5a3b5c479158107c611081f08db711e43b542df8db60b7a149c06d0525161604785848ed3166492b40eb855203aa3b3c1c308f221d20cbc015032d1d8ea8c8c9c8b27164c80343b187623f3233bc67710ed1d661b28c708ea7086c42343f3803a0fca103c20717e5089e11387a28e5f11e44d0472398ae328495b46cba71e3ce20a9c4cd02a64c7a31bc6f3044255e2134ca2904d115561078211042626ba284c5090aaa00342358f7e8aab11a42418f02848311a47394077848201da09cc357065d03ae14e85c315e61d849e9855908321664a7e85c30ec2155463084e50b4e023c152822d176a2a845ca84f5027203aa0d4c1a921d23d0c0d28fb48aab0a742aa87610436166411385c30eba4d84a7e8015003a561c541887a8aab18dc04795f30d96170c3ae84fb260e1552365c4f710d918de00a875c88cf119c20d45dd866a077c6d44471968228cc58e8af7169622ac5a2442d8bda22a2040c47101010f0629185dd085a09441e0856f0a5e1bcc31b86868d3f277405a8aa08d331bdc5c943c18bba489c218881b03f60f0491988628783177421683c1119e130a320c24f1fbd18b602381132be90036006869887270a2c46040d1806e08bca038743086e36aa006c0d11e1a003434f8e7a847b17b4211920d07262062068c00d1cf602cc068862d1fd103460688429200a400c0a2c5ed0a92484462887ca801b190480280d1001a10a47f4400da0060034a3a874b0e36051411e86cb1e19003680181450c82401411e8f0d01a209c413b8fa31f96166414594e9001919e604b803302060ecca504641a00619043a98fba8c83400c2a1823d1e1a00cc06882f5020617b4a4b872f1fc60f3c391423d8c8208f48014641a00619043ac875300f203441298679082640149da8bb10e8a0f3c8d191ff1fc519e62a4804f0cf20f3c7f18a21281a03ec40580d5237602946d084231fd11d66801872f0ea7092c0a2472f9ff6400c0688fbb0d1619a40b98a8a8cf31dbc80291d30a4a1fc41398fa28c83034459790030c823f8c1e78ffb28ea05142a48745234658d41258fba8c830bfc80140d18d32034478686411f4619e480285e5053e2bcc45e8fe881a319047d182a9009e028ca4792db01a1190633c90050b16190473d85e504e622a233cc6411cf6400c0a286791e1a0a7c3b08fa3054e400c3208e7b0bca092c9da87452346144c3978fbb1f9609bca78472f899e1b8e47e83568cf3400c3208e7b0bca05140818a211fc615cc3714641855219e43208fda8cf3179433c90028e4717b413d8b2e8e2f02741d946e3a0061b8c059827104ee3e8c7e5828b200609344608e7b0a7a2fdc00646e38a924f3c3a5871b0f3e30947ed86e30d47101435146e39fd21b2e12688bf020639ea351c5591af91a6e2a485ed238e1f2a316cf0d007a400c1ef824d1f32188c7f1869b04a23eec31682a51af253045c046238a92188a34fc1130c811a6e3208699a7b23f6a33cca7b049a3e62320c62d2006152432081491fc60e0c2b286791e1a1dbc20390051fd216248ff842310ce202a33cd0031fc6012c24f95f32009190602587550c5b4f647ed83d507a23fec7f1862d101646ec8cc8251049a3eec7cc86fd0c561dfc24386031fe518b680193d91fb60f447f1856507aa3fec2a485810cd209447dd46238c9a5002301c45905a2018a2ffc0472ae908f62f693732009051601b8f990ace152402d823d1e1a040c476951100fe179413b870d233208ec13f8144847b3e642b3823d200a47f4182d1cb102908f67cc823d26e63f6a11ec0370ace016c3a98303047a08ec78682cf04fe4e3c4408bd50fda3eec2f68657061a4014182876104de3e8a2f7d5671bba019403389048bb3040c664456383a613f22aad3a70146106229bc20103f6076228fd1f30a9653021d9d1bf237601742118869076513fe2dd8d57030d0bb67e982ec897f1bc44c1446d88da42d4869446d897e430c23690ae897f460423490aa89435884af090a889231b4c25044798da607f40a681d10a1d10f60e88dda885f4dcc01543f7a5b61c1a1fad1af1c750d7e32b845e80930d7c1fa83d525e6033410d93470a56148c024806b290e126c0c68cbd289a100c806404987aa4bcc06693470a4a0124af984fb2a1a4bbc996841d0da213cc63d43f586be0f549a3852303a6086c024928521ae1b3c36984c31506248c48e435f87aa3f5c982433f855218b45174337866e360c19f834517110d76053853686b310b414b842e86530a2c1294327811e0f7218dc92521310c5663f8dd886030c0413d82791e210c4e00c88af16bd0c0681282771e2d0aee1ae82ba8327082c00c8a45064e28a40c942df8d9e0b7c45d42d98bf650b215dc69b09fe25aa15cc159041e) (ReplayFast.packedGroup 6 0x80e7e181191f92092c7d485ed2c6905861398df6803704647e480fb00363ef4a2b87990f7a3f1c2f684408037058400d810d022a023c735803701f604647e48fc70bda2c4c5108f911f7e0f3c10182731f3a028c44e828b049621bc13293a313363f4a101c1191f92153c07d9383122e092c7d4416182323f242a7801b011e39ac01b8efb04f60a7454893cf15e638947e0401b82323f240b0801b022609ec77d401b9cd6058415480fb02323f247e385ed188629c435082a50406305400d8fa8840704647e48543049628147c84161855204647e48fc70bda2cba08cc11902c239ac1158203035a3bec01e8fc707a210147df8fc1049a188c7c8422b82c239acae38118840708ac7d4820302c239ac046939d023108ae0b082511cd5080e7e381611cd606b477d803d0a920e9c7de879525c61e6412694b323460d7c7c8416182c23bec0d6d3730231058605980791522058400681190ab206b47e086791f7e4f4c3b48033016617942fa85f30f3a1dec7e9828b0ae6092c0fec51f274506b6702842882c3040c7e381190ab2152401980b300f22a440b08fbf292e19e42f284291f8105867e381611f2223b42f293d282c3166400c88390ae62104055853f129e350a08cd3d91f79036e002811880370bd40fe8efb042e0dac00c8aa11c262e04324816101b62e2c10183730f221cd40be81ad09ca06145d7840b24fe4b0c15e889d0036094a101c6e91769036e0c181ad0e62036c3be878b28ee0dcc5d886bb053e4ac45ac41fd84f609c47e48f9d01d61a7a0ebc1d704ee09ec88841d79f1a09e47ad41ab800a09a20b8ca59068e285a0b1cbed0a1d018e028804d083d00fe4c58aee800f001414b8162800b001c11a806304a6001403186dd0da61a3401f836506ce0d8c0eb403f8922018c01f8005000e08d427d92f304a5051e1cc87491042198c24186ab0a2d050e3a4882105b1018e0a18063000a00fc53c855b26a61edca0e83e119da4ff400a8cc30a9208c43a5871b02e2330c002803f14f2331c1b2836904ca051c1c08ccc82e30c0c0b84143800a018c2ad803f06ca0da43db941d002a050c181826502e234a4680935d04de30820b8d35d0f09050e01f800500c60f842ad941d00f2359c53c836503fa080c1b1814703b2050c5468cf91a9a06ac1a68d38828f00142078258828700142ad803f283a0f840a194750e961c6c2a4803706ca0da40a38d9d1a0a069c6b085a11ade37b46cc4147a8ea1d148d187430f8e001c2b3803f000a0f842ad941d028e05c420291fd1a5105c6002855b007e507469087b7002e1b641018d1509c2317c68c846b04b5051e08f94750e961c942a48005007e156c3db801707c2507401b800700b61b64101891502e2381c27081a718be051c2358dfe82e351d43a291a3000a101434d8238828700dc002803f14f20d941b48d511b3e349408f822b0e861d2c392871b02e238cc0d38d61028618f46c38ded1c1505c6002840f080638ec3ee8e0a80c70d941b4806302e2094467a82b71c8609ec1398d2f26b6363a0b8c17104a233d20b8c2b702e2390a15bc33b007e00149b0876f1b1e1af469741719c7e51d43a291a3000e159c8fe40638676018c0b8825119da00dc15b8e3b07ea11bc188822e88df0d941b4827b04e634949ad8d8686230cec01f80050eaa1d1c903874b0e3600142da86ab1c6610442018d2526fa382a15bc03f000a4d843b782b71b0e079469242b7807e00143b781031a4905c61288063056e05c41888cc2870335840d38ce8862300fc00283112be633c2188c03d06ca0da42d385ed04f61f7470a8ded19b505c601b800700b60cec0b88230856f00fc00286d303fa36320b8c5af0e8a03ec8d193e90bca4d2a031c2b7000a00fc36f86d30bee05c40188005009e012c02885e506221b4c36f85f726c2018a188c00719f2354466385d90019018e19d80050096013c01880070622018c08f82310e8a468c9f480050096013c0038d2519da382c6c3805b04e2245219dc5492751018e0038d05199e367c2ec80628623005c3e44303800a013c00a836506d209ec13982651a010ade002804b009e1ccc9a541d786a2075a12cc733269908e6003805b205e34a20ebca43067a369a01fc6d3000a07f428883d5007e001c11a8252807f1b4c0fe851106ce0d8ca5240118aaa55bc50d400586ca0d8c1a7803f26c2001400881d7047211e46848d0104de4e3a0ebc0110606001a002c03f26c2001400881d704b2325c02287cd0e961e7c2a3823908f2341a12cc03f26c200140eb801104a201146688ccd04de1f343a5879f04b211e42a38cc284b3334401f9361199a00140eb93f1002208e466387df0bf9075e67682511b69001617a93f100220d940fe820306c609646e28d8704de011411787430eda00149b78e1b0f9e02cc564933f279a35440eb846f067500166c382f5000e367c00282d10622147415b425987020bd407d80110a9a4cfc12c85fd800e159c9a585e511dd15361b3836314850e0601f85a70a9a0e042fe836706c6385a2fec2f5000e08d41b3836304a6023c706454d85ea0d9c1b1825926810e060598784817f016c52d403f807e02fc059827b0f0902fe11c84791a1209e4694403f800e02fc2b38011070200fc3e78259047201143e684790e861d1c6978d091a0a34a490386ad0bfa)))) (q (q (ReplayFast.packedGroup 6 0x10fe462874b0e4a1d0c3e385bd087e13ac8ed4367845a4c3c19b4111a916011cab3949d02220d9a038c06d00e1145604b85a126f61454a0446f1933e269c371c0a325f11ade5ab89a48c6b18d41848ca88cf71ae4129464584a60a7c2b64611821a1842147c2a900421c120f7c28f2a55000e00181ee8c87000c8ea402d800600b22e7c003278d135e001873a897f000c39c447f800621221fcc003100d0fde001874085c70f54aeb41cd80ce4a1a0d6c96110520c32097c357045a04bc23f8f30825f0d5c1168ae6815304bc0549646825f165c09783d301522bac37b962b035a0fe2054c88f0be604bc17183d3039a519405442e385c6073491942e3a4160d5a097c2a90d4600ac2cb93bd1a8a23dc2f9833507b20f7412980750bea0a9c16481cb09ca135c09782e309c21a4426a84fd03a61f641548a0b17362f5c4da86b685c7094c24c89310caa10ac171850704150b2614f84be83970a9c37141ada446519428584bb19d60d4a054c0a92631026e28f93730be61bc415481cb035a0dfc1fb809b06120b2496d8e2287ef0dfc70783f7061222ea1fbc6870c920b220e5c29f0de20aa4125898301361c1a0d6c2a9035a0fdc0d686450c86241c184829f05524b6c70781a111fa059c0e541ad8c8a190c4838251055200ac17a829f054e195c3978357045a06b44ee8ba916b22fac5ca8bcb006a173cac194548c8b0aa42f9867b0c8a376c06b840d086207ec95e467b802603d4afa84308c8b1bc49158643277a0aa42f9890700560a7c3b082a70b4e02cc322898110461192322caff13ba2d645248b951716037c10a86be8c870aa427086430c8a061c06b867b0d16094c40684c1291519ee33d8c648daf05ac090846b26a11a4e1e788fa8a77165cafa840d0a7519cea8d84732429076627b8191043e076231ec06700ca1d9a174d43327690b8e17482e304a5186e379950c8247025404b8122859b258c5df4245a62618f2038c071048a0b322f8ca0908a90d2e0c7834b03b515e698582ac8aef108c3954529ab26539c22b4521ac420032280c6d715f610c226fc5011735114e017845309bd0dd614e83748a032c141a28bd686eb0dd4a8e8b6686eb0aa45ba8b7716ce17c42bc857716da2bdc3c782a916ea1bbc520821705fa0dd43c688e301f608845bc85a9068a186c942850d0da212ac25d8b710a0214a429083cf0b9613cc5b7461b89ca13d495b8b728a43085c17e83750f1a1f5c394878906b612c431f812502b24a5ca6887410c36224c02e86930a4117c65b38a410f1e2ddc17e82a916ea1bbc10b83750f1a20c433987850b962de41548b750f1e2bdc2d485f08f1f0a9414e8b648f0b1e14219829d16dd1e1614e8b708e57368402e872a8ef31de43ff47838a9e478c117477b84a245d22efc021055a177ca024753a17e19e485d424f8ea6093cadb800c8eef09ec1ca47278dfe1c9a3abc3d529150906914800d048239d23a9c24f1fbe00342348fea87830f049bf8c98800b00143bb4733800a47420c9c0050325062e002818a8bdf00142f74189800a06220e5c0050395078600281e08d73001435c42b5800a0ad2151c0050545118e00284628153001405446e1800a326a36fc00519691b760028c288db300147e842cd800a0b32369c00512211b260028b548d77001436446a1800a3d7a34fc0051c95071e00281c68d370014710444f800a113a346c00511cd19fe00289768c7b00146de462f800a532a308c0050ea5183e00289848c0f00146b945fd800a480a2cdc0050b35178e00289488647001419145d9800a18ba2dac00512dd16ae0028ce48af700144be456b800a25922aac0050cfd153600289268a8f00148bc4545800a246a299c00511b9147e00286068a2f00142b544e1800a14ca239c00508e512460028c7688f300145784475800a2a0a237c0052b21102e002961c87eb0014a2743ed800a183a1d3c0052c310e06002962686ff00143084369800a4c521b3c005241d0d9600291c086c70014370420b800a082a1afc9f9165202d45654359800a16aa1a6c32915c6508a19dc0050bc6183a106c6d50ead06be00292ab041a06ba188c21314c10c0e1bf8b9685b30534319848f00190af60cf814d056e257c319800c856f292c09f8bb884b7005c15e899480af001402b425987da1e0a101d3a323ae3f4a0b0d30b15e60d6200dc01b1f8d046620395748037058473593b502323f240a28efb00363f142f6854f27b23ef43a38745240e468c8ff91fd27d23efc28c8f910b5a080c35583cf02d2003200dc1191f92006c0a28efa803704647e485ed04b2096c7e093d91f7a006c027957484b704647e485ed02c239ac9ec8fbd0036162445487cb04e63bec7ce804f291d09669ec8fbd0232096c7e44161a7b23ef408c8fc902c217b412c825b880610447e088bd1df509669ec8fbd04b20f447df81191f9217b40b0849f23fe3bec40984070f86225c7e0425982c204647e493d91f7a3f1412c8efb080e3f042c4825b001a1aac00d892102923efa134c4750a89096e9ec93531f79096608c81451f9105869ec8fbd0096368c9ec8fbd009636247e181191f9217b49ec8fbd0096153c7df856502c215ec11cc661233600320b0c1191f9217b42a7880f240e08e40b08f9c84734f647de804b003604647e4849f291e3bea115c5ed14f5) (ReplayFast.packedGroup 6 0xc8400d40b9879e4ab41e7849d047a02e444482db0d6a4d5c7738f7d2b12111a05cc3cf25320f3caeb849d047a12dc27f850d22ca02e49798ee68173154c7be803d1fe2120c0d388c50e7a1d2c007871b020602e2286c3cf05b513fe24e823d079e0b6c8af449d879e124c2e34447820627d21e6c0db04a508f61e784b7255a0e8c3aa82db2bae22248ba852300260f2c249823d079a051472c43cd8bda05147bf93b50e8a30b48d18f150a26198c1258f3e847b3dec772817784f61192077c253053a13fa058c23d128a02c407792330446176c128821f0be61bdc0bb8021079a16ec2dc88e50533176414c43cd816203bc91982230bb6022411e83d704a2087c0fd81f70dee591c0bb82991a8a4ef46ed85e50042155c1d585451a3a28f43ce8c27067a0f345ee94c105f50d261a48d5485331a2c0fa423d81de02c4ae4964683eb111c1bc40ef8162176c0bb81f5244a0934044808d055a0a641eb80ef0b865774204881b079a191c11e40ef8bb6008428595fb28c61b4406080ef082f170caee88b31ad50a662ed80b102ee5724afd823da42a03020fac251016105de11e80b12b9208f490581770b8648cc10f8353015207ec3ce85f30dee4ef41eb877109fa112c24e870e82ef482c0bb40b187b641ec1ee80b12c8e103c91981fb0dee151414f86a30f3a13fc12983db241641ec1ee80b12c8e103c91981fb0dee1514351879d0ade07d461383cd0ca60c320fad02907b902c690585db055a07d42ed842924160ab440d8021082e145c38c850b0a1a518c9b986cf0d9a07dc0fd85c327a657741a9882d01620e7414c83332ad634fa20bc5db0852482c156881b0b864f4caee88b3242a105c32382988a2f176c214881b00420304379898703421a1428b85990531176e04783dd0c96103c97544ff9fa6127410144e9807a2c4a1c3c5f30bea00ac202840f0ab200841c388c7082d0e1e12585f30bea00ac2dc8559004213a41ab838689d3113c1f68946870f08b412582510be617d40158413080a103c2ac838709d2413c8838f55203e563a274c3912bf6591c81685d90956232425d88a108d211c21c3c02b0bca104c202840f189e0674ae586890722040c2a4856727d240b420b8f4f1e3a202c1c385f927b5105e015840f01e617ccb2383cf0b7217d42ac8021082e1b5412584fe882f488c010896129490e464e084e909da270a079c02b081e488cafd8413073a156401088b327a6485406082ad0496177c0fd80f306ae143c43d86cf0cee0c3208cc04f02310c8621f90fc81df388c8e680ee84d30c841a942398bc2176a0aec2391df20e447d593731f6e3ee42a185ed04723be41c88fab04d214942ad800d02ba101c2088faf1f6a162435585ad1032468c20b87f11f3610b41268e68882f3edc7dc85430bda4fa47c7415d87223eac11c8ef9009e1d541c8815d1f5509a611c8ef907223eac9b583911f563edc11c8ef9080e1044134941c8473105c73482391f7205147db44179f6e040c03c83911f5605147dc855904a615243628a211f5a1af420b8f9b053e17cc2fa8f6125751b162f284178a920e447d581451f72156435e93d31f350e461c886c484d33ed47dc85ed0a863ebc20b841d0f5a3eb41e883cf1f661f3c40e88191042468c3e487c704d200323e3cfb90f8e39a23e4c7c91cd11f3e73485890bda150c2d687c98d5600343e3c34d085a3e6a3d6c5ed0b12108c40887a71006002464683e48bff541c17542398d8a156402582392b8e0f548de840f08263be413b8fa9047b591c1304239ab8e3edc2a48239279e4dcc77c423987a23eb47db85490e861d148dd91a3281a17942148faf049a50047c7415d9f7208e47348fb70bda051477c804f047a3eb4129958b00ea13247d78589085a22a47cd8279291e0ca43138fa902ba4e8a11ec2ff144209cc07d948f1f3508e67dc8fb700960f441ea808f1f5a08f477c827b047108f6a4785ff1f363ebc139823c84733ecc7db8fb90bda2cec55792ab04722cf239bd2150be617d42bd46c5a7b23eaa1a5c21d06951a866cd84230e6e1e9a216c59104e610b22cec14d0019048e09186a11439135e0c380a88993101c02780a500ea15cc112946901aa184441e811515360a742df44658206153c9e7884f0e960024a0842ed8352055a16cd1f3079a15bc176425782b253720c1c1c10192030c358853282bb16ac0ae8d1e8053060c12b802883c74a8c26b415782ae287c32b82d915b9055e56d815703c62b1a07ac43101ea11920f1c2a9137e0a7c54c80df151a37a41118abf0982591c2728a1f042a1bcc56e859d068a1e2427e876503c60a1c3628cfe83c72a3412a825715720d5c961415795b6055ca8e8ac682af2b6c50f8ad909920c245598157137e2b1c0f18ad5095e2b5c219843715a5078e17a87ad157e287c0f1848f15a9132656d8ac70982287c3d68abf0de621c45128ad715660bdc50f8ad5029a123c26447b58b52346a16ccadb15aa188416c47ad94ee2b1a3d4c45929821c22350c13f1491048e09f8aa080cf019403386a0817703ec09180ba8f472bfc5da85a917611e3eb17854d0ada094a3c2d3530d151d9e72f82791ca11d063ec899f16011cee867892f11511ce686890cf0e57153c46286ab1c511c1601b93b88b7b0aa4010834f041a51ba21fc041087d11ae234846b0019)) (q (ReplayFast.packedGroup 6 0x30dc172c2791b710b6e33194ce85431a0431840f385ee0b6c17280f325b60a821bbc10303390a86015805128161a8c64c82a1053e1d741c342a190aa0a841be86d286ab09441ed432186ee51ba17bc2db00560f3c05842e585b64eb401542db8552170c151808f0552372c24042cd90ca4da4828427585ee27b2115c14d0257057408dc123175503860a680e0821714042da40e1a83e34ac0ae40958c66587c006403380663aac8668095215a08ac19090cd2032038404a90ad06aa042ca2b8a7b0f4210dc3a6811b1e8247941fd411b812a42b4a2b8797237e00cc755810b008e14ec16d90bd1b5a4102070c5e5012a0b948564095825617940198eab0216025413a90bd27360b3485b409580663aac866810b1e82025486783a907a2127c85b409580663aac025810b0f6e04ac01e90cd0a9202540198eab07a242dc2b283830bca00cc7558d5d053e09342bf811b0eba406440586c72081025609585e5012a43340198eab029242dc2b285490afe202c8dd839501c2093480c94010d4642f21cac0331d56484c04a80331d56052485b812b0bca43342a493e9101620548dd874d28024f3c7a082752179038649780a301c104ae08580331d56012c09587b6859b0934211881120321e9ca00412b80663aac1e8804b012a02c490582cd0af204aa166c095125e0b34070412ba19a02c486785ed00663aac1e890b716762d0caf1842316922d4c54690bd09da04aa1aad0cd27b242b41aa8549072a10a485e93731e82230c1ca810b06aa4f6485693731e8209c41fdd3d320810e561fd90bd0bca00cc75593d9215a042c126839487f70d549ec86a321590d560198eab049a4f64856835504ea42f486690cf0bda00cc755810b072b40649cd87e7216d0d5686690cf0bda150c04a8f41125e27443e5886103ca161c0498c9520810c86019824d1d5508ae867822b24250b960198eab219a29ec90942db80663aac04a8047059b0b6ca474095a19a00cc75580fb02263d04172854901d641041388095059a27a485642cd859a0b960198eab02263d0401e80fb219a433c2a185ed125e16cc85e829d03ca0b92174c4372b1d0b6eaf191cc8257100c8654033a19a00cc86785ed05b6212c80c81451e820ba485e8589085a22a4820827901460a2c8508265063a054409590b685d3227413a80e11bd50b6e03c8033219e0b6c85e83dd04ea05147a042db8066433c2c482db00f2212c80c810b07ba0f6c2f6873b085a22a4027904104f2523c3f891cd051642842088535039e4e8c865815d0c6a1ce2019c0b105d23d04081803300f2212c80c85490642410444e832901d642f44e68577195642dc460897886431af47a042e980f2212c80c810b0a920ba43b790ad006e5084820946b0f2e1e843cc91bb237e1c548d19335216e58942108dad1afe42f2174d37307b909d6085811905b609d2172caf320810b6e866808f1d560f6c1ee8253053a01d49d182db219e05147a08115021a132485e842d2082028c09a826505ca0b6216dc08f07ba0b3686680fb01d641049b9958f1e810916521830d02b907260a6801a832323540ef41678eee0e541388fa0825b04b4982413790d61372061c0c30d6217f2094cbd31742295447f8bda81b304dca814035809e22248cd804f02ce00d40e1942508ea04a4086876a810b23fc5dd403582ce02149b5852703d2013c0c8803508b6009400f848b01a900d605c804f255a07a49b9936b0a82021429287af032212ec26080d9177248a401a8320837f087c122419182ce02149b5852703d2013c05c81bf03920b6c1028359032108f6235823c83234dac29287af26e62ee4120819108d623f4166823da2ca120c7f84191806e013c39387430e8a46ec8d1823d160209cc0c887f1079a523a0c8ca9d23fe41820b3c14d02ce26ac06b416783d24dcc04282e9009e4dac29287af0a824ab405c84ab02ce090401b84bb0982036417f961f032245c42768d1285ff2ac409f8a58847b453489e8d9b22d9059e9118da9047a13044af816685d34dac29385f108b6125c6e881370a6507a604284fd03aa074404291dd0a4a1ebc2a091df249a013c8cd92ad017212ec26081e901b2010419040d9801a006c17486ad01b23fbc6408c8b088a322206cc6ad0bda036473882ff1fb903662c48c811916322464785ad088a0aa440b948f01b10ba67f390011cf20ba47f043218f5e257c0c891551de645cc8a182e985d2366a0c8c1670322454c8a08279084608cc3a191bb237e50044c487f1206506462f6819105c20c8489b82ff84f20bfa190c58904f2207a170cee108463b620c8c5ed08721eec3de91bb10320b846d081911dc10b8689b819184f248320b3d0f7221e43c4762812b884617b44298d9a81b303648a391391dca1c5c83840d98c2a03641c185650e7e187c30e8c9081b33b4c899842d20bd028625f87f2810b021427b80d7009e02144878085009e47740508dcd022a0434154852b23be493495680b90a660d6406c8547005e029422584bb02ce0b841aa9225045a0b3444d40d9809e466c1e640a1829604ac72281290a65021695680a1009e02e49b585270a56036408c87071c1e021465d40d98322043408a80c306b2464457483fa8143013caa780d701b254d4a34810d022a028449a8cbb0c260d6216dc5ab03921a3211ed1112212) (q (ReplayFast.packedGroup 6 0x55a029c05302750c9e2a484d285d717cc11f42bf830a078a14ad2950e9e4a2a140c3cf0736254429f4263806a0f62077c225011e0c9c1ed839b073a01d42b980ef018a101c577829d021a04541b4824904060a046e040ef811e0f6c2b98075064e0e741cd82250f7e0a74124829505b203bc7e98203007e25ccab585ff01ce098c1ae4295811e47ac3df8075044a03b412c853505020bac0129283057e0a544ba41cf98ce074447e842f0fd201340e780d524561b3c37c830d218219da0e7c1cf03a2070c0898163031510be34181d10386143a0e7c4bd039e07440dc81c3085e1a0c287442f8afa130c217932d0b8515f6154809b085e130a25ec1d10386013425e938d08ea0814086876b25b6488c54445799e921d4c75944e390b6138a274cf5b1142409c76284e9221d159e2b38856877f4c6c1df80328ae32bcc7b9456f9d46427481d90a50d42426a1c6c14d11b6006c4ed8903138d093e1c68993049d14ee6368c1917ea1c0453a446984f2565a21fc7b1029907a620881e884af11a421f40a7895e095a003c0a7000d0836366820c86bb00541ae44a1808a1c12188c20f0621096e012825a83270c8c0c941978c661282013c027032d000e27380028a571b7410542b9895e0ae228bc0390b610aae30082aa8a1b01ac54945018032276227fc5990b250eae2fa85f307da116c1d5867e89a7338c1cc43ab89a6125427043a7855200842398af887470e9c1d543899056277a1a1d295068e4b5c1c4432d8eca327a15bc157029a0ada181cf7717450b7e26080b084130d0c05a827c83b30a9c16f8001065a00d40ec84bb091608243ec899e84130c0c00086f7065a076416f82a70976122c557803507460824231940b043e14021d1c7d9132d0c0e00086f7065a07642fb85d10b920b7c153829f1112094c25d848b046a00d4b2082a9074646f400a8c95110e1ffc1818997066a29f44d98a3f14c2199c41f8db12bd10e8e000832d03b20b7c15388890976122c01a82a90ab6277c3ec895f1bea268a0ecc29f065a22241298035054e13fc16f80010eaa575c1d184c300261d04291824912aa07641ab450180a211d227fc0b9065b0b7c37b9561057a055a181c199132e05ac0b342df974e13043459261174e29dc6328a2502ae0c0c15bc2b702b9000619685c30bea156400085c51ae216548de801300961912000c32d0b86026c16f85e50ab24eb48de8001002a0a7c125875d160213761468c2d0d110cb616f85c3055217d42ac82a7053e0cb412891bd26d600543ae84dd0b8a164c4af87f51142277a26ec5c30ab217d42f985d8896f30b4788432d8b860a7c15382df055217d42ac85a7237a4dac00980150096277c5808b9716b61d7412980df033a086408186bf171a151436a856d05ce0cb224fc2a9085d125e4cc84e086433fd419042df8b86156468e8497133213848de801700960b7c129449d897602c224bc55913321384153829f0ae215644cc8d1d237a004c12482e728dd122e58d8b3d16722cdc47f8a3085bf0b7c19044898146550a240c76704f609dc761447b806611ec0ae446b808e1b8ca1d863d035510962cc947904cd0c0e1818a4a87a348ac0a643b5874e1c0a111c6f90446496c2874001958645d400080e908d50006000877b09562b0c3c2917480031dec020803d09562b0c8ba80010062195c04783d100423bfc62a868b1e1215942ad85490b02202c8dd83b52352121c24484231e063c0430595e523360fc429f824d084911ae0208f04887308b41ab8048851f156c306828e87f7005400e87e905610fae62e8c0f1596221462b437d84320df21cacc6f0246236ca0f8c571596373c62e403fa98200fc33a433b8676116a1c3d41f0b390e0e37686eb16410df637483eb1279076e10f84fb03b50d065868b04851b572c13782771e5509ce85490a3087e427a0ebc3d50161071e57587fe8357006492380a30372070c470802f12320a341b2414f8b4a1d8a024c04907aa0944032863318aa2fb41d38aec80cb1a2c831404980964d4caf987b70a461494032801b0092053c0eb937f0226045c12882a5053a1ffc4a5899f0356290c24d868a829f09cc02482a901f6019400d804b0eaa57cc9a981130ffe431c128829d029e2bcc63781c70bda1aba139c04900ca006c02581d7822e044c04382b1283d01261288048839b4c7488741c780ca006c02595f303990126032801b009657cc0e38657029201240e6d0ef221a159442140498096071c3aa81cd08064d4c3458d6300923d5c3ee90f28093358c025865700ca006c3db854107321d148d185ed23fe0d040248f4c839b019400d9353038e012c3db95f30a82195c0e68273220e075c85142738d56120c5eb41d780ca006c0209353009657cc3db8541038e195c0e686ff028e050c3a190f9049a40843d4837d21050736888910f07321d148d1824d0afa409a0e3c06526a6006c02587550f6e1494af983790cca071c20384110eae4be44848ca32c4244440e6827320aa511410f9312839b444488790f70bda01044a141c7a6a6012caf9837915fe053e0eb899f0cc630da032c14d00961d5403284fb070501960e6804b012201940e3804b0eaa0e0c7eb814e870700640c6932c80934d247ad87731ea201240a1c1431189012600d804902990df63b6919905a251040058cae85ef) (ReplayFast.packedGroup 6 0xf42a982310e8646fc8dd82db1dbe3bac04b842307ca0f8c28c84c5098e0ebc7728487267506860008405082615640028e611c9e395c2a981a1096a39741e786631caa108c8d882da834300042098e61000a393c8ba840f1cb6391c2418e5d0aa61362038c1ab08d601c412940d5809e035209bcd37213104c609f815c81e700f427740ab81561bd49158bb881572f5c5538bd313c22c146e78bb917a210dc02bcbe31789001602b800501e600ae2fa82a72ac20d5a002c0ab04a203cc09b84cf04be015c9f284e500560a7c12585f30bea0a9c15485e505ea169c9c981a5000a15341a78691064a26040d0844f02610696055802b0986015c079824b0be617d4153830d069e1b6458f413781e6072c02b413194ca303c62e8b29136a0dc2079c05701e64b6c055802b174d03ce0a680ab04a204c409b825f00ae0a7c57980f30056092c15385e50a3e11841f5413780ae0aa420680d68263015c055802b054e34ec02b82a9015603cc015824b0be617d42f2801b008204c404d857b00ae0aa42f2824b015600ac079801b008204c406b85f5078e591c287857d03f206942498873026e32820d2c0570b7616e415480211c12092c2f985f50816254a098c419034903ce09880f304a2015c05582a91bb6097c015824b0bca10240d2d23106a904c602b80ab00560a9c69d40f384a2015c05582a91bb6097c272802b054e004414f824b0be617d42f285a70a3e0fac2cc875d04ce009407983ab08f2295c3d240f38036112c1af81a5071d02ae0798599049615642178057055200842f985f51a3a117414f82670eba02ac5af80b105021b540d640f384a2015c15482a1194a10bc079917508ba092c15385e5045a0e3400d8355283e040c098445d80ae0a84447442f80ae0aa41508ca50ab2092c15385e525321edc25a85b9002a00c464a8d3b06ae0fae00d84dd070f55f45464355896e3d5a190ce4d04e23a0a150c05705424d5c47e411f8e7a53bc08f8e9c85430fac2178057081e4ef42ac89991a3a17d42f985451a8a0e1c12582a704a2179417a845d06aa0a8425d854d0caa0c8427f833709d23ec45dc445d80ae0f3c0f9442f893e015a1f5c8fd00ad06b602b85f30bea0a9c1548021035a1382091c1230a410f462498388872b198444c423b839e1cba07bc09707ca0f8c28c84c7047639fa02bc0f704a2015c06d40f780ae03da0eec7b12bc648acab8945f0a6e130c367845b086255b207bc5c301ee103c91185592a364f4c20981dd07a20e5406085c301ee103c911835687a3170c07b840f2446104c2ac93d32a3607741e88d3b07520d5c1c68f63203d0f4691183958a6e50120eec55901e612d207bc0f70b861be41e8802b01ee170c1859223111a13d41ca852081ef03dc18686f30056170c0ee8be3245610fc1ab822d072a006a0eec0f7061a170c0ee87b106ad077607b830d00560fac116814d0036048c0ee43eb8f62170a07bc02b2bde0fac01580f72bc210ba07bc165069e0d5c10f80f7262510be01583092c424394887825104960ab4762902704fe374a1f5c30900560de45d58b95149223fc5d640c18162130406043cd8bc6130a1e2cb1916664adc596438f957a2b4495b8acc86bf0d7c1f543878ab24972195c06b0dc102b696180ad06550da608080a084c7098c1ed42e98bd21aa423f423d86820e1a113c1cf248d07960c283428293085c1c791f080cf019c94340b99a661a3a015c0e10055024627a850a808b09ec22e401f82920da48b983c5003e3e3401e80452286159412690350c4619348aa93c101224a1c00684d3086e2772048c2a9053a2bcc83e827105d22c22022c3691f1a0f1400f83cd008a4d1c29185250936024494380fb03ca41f414e822681230f141e6804506d24d1c29194870842126c29280b9003e012c006823d22e2100c8aa881b285e1d0c8df8dad20fa0244113c2270d7108f602283cd0ee6459400681211f1a08f40d3873c8293007c1e2879a803f007c006804100d240d40359143008a0f142b4917306d219349628b8f0df9007e00f92f0808b01147c6803d22e609441df824d2b0640d2022c04504a20f14089824d206a0da48b9916b21b20efc3458b17188a202c20391bb22aa50040a49142808b45cc8b59131008a31343ca87992346093481a923504a243621e2c3c5079b4f6489843c584a2436404783d5029245ac1df914322e60da46b4880b2376466412690350dfa18ac3bf84870c0645921b4c54f2b6109ce047818a82df05bc489412f8c4241fa070c2a5011e4bac15482df242a03849b983d9018a032c29c95dd078a04bc1e6850d053a043408a898e825f023c97582a905be4854070937307b2164c1e280cd06a60cf406280cb079a043408a82a315de04bc00d836904e5038615495dd011e12f42ce92eb0b260aa416f9215078a03ac2ac840526060e74152808f079a10bc19b80ef1a060de41e7814d01c215bc47490530036069c627459d811e4bac15291eb0b260aa4075859d0ab20e74981842f16a1167604782a92bba12f22c9c2a92bba4bac047840f082a12f625e83d8862b2c3c18a4535928241fa25ec08f093a08844bd442f86ae51bc9c68bfe85db077c17643c5811e0f1406d43c7a7b2437a1e2c2a900ad09ce2eb827287130f141e3852f19810d761528a4284b30964658413b8712))))) (q (q (q (ReplayFast.packedGroup 6 0x42a213ac2a70d65093e0ef800504a60f4c0584245869e0cdc09b41df8b7216ec1548021055617d42f9857b00ee0a9c14f8005049a25141ec81df209607f42b9865112c22fdc29f854b129a184c2de8337062a0de4695956906ee23a2120cf5721e63b0433c90ec80ef103c03b80b083fb15cc00285f30bea0a7c0fe41df800a094c2b98075081a10540ebca87257a07ec3ce407781c2002c47e80e105be002c1ea8737029a077a009c33d06a623aa005c55900ee1edc00b899303224d5c21488b3001649fc165400b80ee264c0c8956b26ae1564a8d930303ba488c0eb800b049e0d7a005d5dd0ab201dc3db801308524d5c91182ad10360f244c981912ad6546c98181dd27a60ea40eb876f000a002c148930d0a060d7c28482410206247c13a89b083bb4854239839683af170c20795dd11661564981951b00ee1dbc21489930f6e004c00b81dc80ef00842e1839d081e104c15980b105be488c10f83d5079e48540eb945f0a6e01dc43d41d7a71a075a120c241127209141c842b38b86103c16f9223242a0d5c060424582063d1479d8f3d0d423c6a0ebc24503ae06449dd85592446053447e930327a60aca122c9930321075e0c880e1132506a64f38971161106460d481d7032206a4002851f0ab217d40ef83db0d16094c2b982a7053e14f45fb85bd00ca07d4280833683bf0aa435185f50be615640028001079e16e4207841309c6326414f82a704a6002c11a81df0206041c12282c7001a15e47c583a51edd09162f288ad17ae14241f6853f2456091c17f8244858f0de4372961f16ba2f142ee8b9b247a36c41b941df93d627840ef961f22de570489f41df93d62784276922b137106a63b781910552001428f86f7054e4a64207922b06ae10e40ef8aa113ba34ec0d4924f1142407c00d855318ea05ac1f94191800a156498185c327a6103c20982c705a2488c86b8191114a0cdc1bc8aff1a8e31fa168c2c72bde170c2078429103657aa163c5c3081e15649e993030a3e038491182b3a8de0302155c0050a3e2be2150c9bd13e2280414a89fc8503190400d4271a9821164940924084db156c0a68ae30fd22a041364267866a335c92c8da884af0d4419e801a84870c241784233845a063c19b420b891e292a0e5cdd502ca0b1c10541ad98924b1c1ba41ab803622c40b68480832306441ab41a786ae07d20d2c6ef07062c8a0d1c4bb0d3102ae15280aa824f049c30241a1822611aa034c06900ea0f6a0a1c54f04650486642828f1c0503f69768607069903de30785570ce5017e1548b7c80771d8470c400b8ab24d1c000840f080a104c00281a1034a45d4005803b0aa608c43a5805f01fa3a2c13880f681fb45d42a982310e8646fc1e780fd024209c474781a709061c84a288e8d1eba3a0a090c5a1034e3a3c6d68421023f589412940fd9cea39946d68591084203f40308e7281ef3b7473884831861017e0008413034a45d400281a1001600ec2a982310e8a468c3a48821079e103c202805f2c4a018412081cb01ee3aa473f90871dc903de00285fb01ee1c840d6815c81ef3ab46658eea80c30f3c1e8405f8b3210142ac860927a500ee1e78001081e1014776800d1dc2069c390809704863ba413884931d2a57cc1c48769002a21ba005c001082606948ba81a1081e10142ac800b1dda3b6400682e11dc2069c28a82711d2a166477885490aca4d3c269400b8002104c0d291750342103c202800b00763b742418e7080770904002855304621d0c8df876d012e00ec2418ed50502108c6d683e507c63a3c2c384c5108255ac18794851d3d00ee04b80050aa608c43a191bf02ba39d4737842307ca0f8c28e84e709f2198c73b400b8002104c0d291750aa608c43a191bf0342103c20281ab0396025c0058e751ce639bc26393d48017025c1c2855304621d2c3928743237e4664002803b00163ab46738ed51dc6108c09091db02860aac1f286fb00be068c32e865f0b1a0184321400b8aa6069c390873d119a047c769800b04ee09c42118ebb1d1a230413f828b01ed072e76e8e7104ae3b6a0d5c001082606948ba80050aa608c43a581a1081e10140d58edd1ce2069ca2888cd1d3609c4ab58e8b24fe1664420888a835745d4002855304621d0c8df9199012e072c133828103560574731842305663e943bf8dad003609fc1688e651182399a140d1bf23323ab474084230efe0f8c16884c52ad63a7a133ced51cde069c121945104ee09c474c8eb71d120c7444541cb812e154c00281cb1daa39bc0d3824328a209dc1388e991d6e0e4c74441cb812e110c8ba855304621d24410874b0e4a1d0c8df81cb1d5a339c73a803b08460f941f1851d0b1a163c26686290f0e197432f83f88397025c8ba855304621d244108743237e06ac0ae842307ca14740d6cccb1ced06ae04b91750aa608c43a587fd034e090ca2881ab2ad6131427841ab8642108c0b08bc4834b156425a83cf034200042078405000a00f40d28ea51d5e3ab47538565012e108c37f8743237646fc1d783e3090e1314263933b1d5106960d0803d0ab212d41e78001081e10140d28ef11dc2025c0d593b30f7106ae00084051dc2156425a83cf05c2103c77683e3098e160c77441a5807a154c11887430e9246fc41081a51dae3b547688663012e4b1428c851b07ce332c2738624834b) (ReplayFast.packedGroup 6 0x22444f7403980723d3206ccea3033a3832016c01300ce011c20c83df053e00ec015962b054e34ec03582a90ff20a84a45802d02060d5c0ce938f1d6900b669d802b0b760aa401085e509c2097c01680d911e623d42af8f4d041a0d4a06cc3571ead00b609b8f4a8027011c1538d3b00d60aa42d384e5081213d407885f309c21a44082801318d24ae46094013854e34ec2d382a901e204141c780d90056326414f86f70b760084016818518a62da40d980130e620cb470041058422086455e402d8d22001415385a7055234ec07880d919ba00ac64c829f0b7600841c792b904ba06146068b63182e004c0168647129e0554121815a81e326f44f88a0113fa084c95b40d99a7604141c780b5078901ae02385b90b760aa40108e091052130a033c0470b7612d42f985f500ce0dfc0c84067854e17d402385bb096a1a8c074876f005617940c3855f2456019c0c882691a76006c193824080cf17d402385f30b7616e41548021000a0e9c1e64047800200ac15382a9008e035c918806700d63264b1584d1056a34ec1ab8f4b1ea220247ad406b854e00ac02382a901ae48c403385f300d635140548013187502a637b927f03361c3c2258507092a0d641d58769058501ae00082a70056011c15480d72462019c2f28aeb0ea2522c1ab92c300722adc7a64039a5862adc7ab8e511e9600e447a406780a64c640158f8109fa3da47b884231875014e01585d5047e3262023c6f700564c44175804711fa0ad46a2821f0dee4c44000802b000a0a9c64c8c3d00a606f492281d30a8e019c3fd8b0e80cf1bdc9888005054e00ac16484c312aa0be2029c005054e0aa4000802b187a011c15a8d450dee4c4412680530136383c261845b12aa32da029c0050552000461e82b51a8a1bdc988821f00a6036422d83590522539a029ce6d088e24fa023c2a911fa0ad46a286f72622000400285e504a63f5c2f7806708b630f45618a64805700ac0238559079e4d1c02940478a3e011c01582a90bca0014078825300d60f4c2f985f5054e0f246ea80a90d4a4ef49159567148604dc08fc22d17b903c6023802b015b15cc03a8a8680a7011c002811e808f014c126802b00a60f4c2ea80050bea02a40748047015a00ac03583d3079614bc38140ad920e130a023c0ad0056014c00294c10baa17d405486d5054e0aa40358d31004204ec0df879d01e2011c20c8537035e0bec1ab82ec837f001401580530bea530447c80ad0276124c2ea80a9054e0aa40358d310042179431683a3120e21cc52185dd11fa0d5c5ee413b8056175402980a90b2a0f4c154813b0f3a522c26a8c1a8277139401584930baa014c05482a7055201ac698802103f603c402386d5000a04ec1da868682771a4400285a70af6290c5058267173627845eb8219257102b6015805305520f4c7eb40a987a60d8c24c832a80a70014129802b00a64a3c24c857309361754002829f0bea0a9c0fe84e12746124429385bb0ab2155c0d780a906ae25740df40a986f2578409d40538bea001412982a7053e4e8c02980ad00ee26642ab80050baa00ac36a81af079e075c054822d03a20de20ebc2a9002201dc00285d5005606bc1db83cf0f3a07ec10282ef055e075c22c92bd09ca13f43878353067a0a0409d813d02ae324418c8c0483af01dc5dc41bfa6221a9a056c0050552175403b83b704a60a9c14f92172746014c36a81af1332155c056879d040a0bbc0cf8541037e075c34d836f07e9075e1bc800500560f3c12993a305de0a9c03b8d4505521c3c12d91e90276075c3b584df1e4a2c020ebc379000a075c69b85d70b99075e70e8e6d108a34ac331826f20e600344c6905a837f25741a740ad8baa01dc02986d51332155c002802b035e0f3c129829f242e02a4215829f054e35141bc81d1066e02b48be81be83a3001409d4053800a00ac1e78253053e4e8c2ea9217054e01dc97383630f1e0b9c029855703ae02a4056833703a1075e3ce820106660cdca3781d186f204ee9ec831a80a7001401583cf04a60a7c9d185d506c60b9c90b80770b8a165c3ce820106660edc973878f059e0a9c6a283b9055200842ec81d700a6035c1ab833d09fa097c400813b0aa1014e1d6800526221a7c02984cf03a20de419b8281179e175c5cd8149149d014e02981d3066e1f6418a41d7805601dc2e2859707724b9c0eb402b816200aa04fc09f291100ae00285f500564a3c0fa825325b2077c1e041f5800a00ac9de84da80570a7c0158005054e36fc0fa94c1048a093c2dd8274849f00ac0fa8245000a53046df829f054e093c13ac2a9000a37ccb2381bb291600cc23e87c0849f00ac0028dbf0bea17cc153922b05310916002825283eb001401582a703fa155c032d5e100c9077e204850a826f1b34063d22b06ad01de2dc85bb0552008415585f50be615ec153800503be094c046824506fe1acc03b86511bae0dec4a981ff03f208141e981f5018e1aea03bc5bb0b7201dc2f985f5054e0aa401082ab0af609141bf86b3000a1c24521918b141604dc96d822c848b001403b81df04a6023404485b90b760aa401082ab0bea17cc2bd82a71b76290c127853f0d660fb41898337161e0912127c24f0b7216ec154802105560a9c0ef80051b76290c2fa85f30af601dc14f864f0aea1b5413a84250eb20de419b82451f2e)) (q (ReplayFast.packedGroup 6 0x5142069c0d304360a74024808f1c260aa40878997064605541d4855b0f462ed45d88a49172a0de4373931b2551034e025808f03221b046a7896881a3023c709812a81930fa420e40c3870e057205cc087022e0cd4025808f056234ea04ec0c9018501867a98145220501561528e1280a7063c0ed400b80160124082404d84a20222005c0010032002c08f910c80173b0402a800b04a63b04811805b020a153c01b8001009a08bc3a5871300a6101c0698035039e4404426801a80a7153c0058ec1006e01341178747240e408c08290f3240a473c06890ed00a60f3c0b481e90399014e2a7800b1d8200dc026822f0e8e481c87992050e961c4c3a191bf2046016c0009101280e213421b801b1b5a014c828404d820a013c0058ec12046016c2a78019006e00045e08119291e12246e38053046210440cf801b0e861d2c883890923321c4c50a843121f62234156827f1f4a43b4030884d2201002e08280191d82000402a804f00162f04a47848901460a2c208822904ca03c41a582ac801704147608055009e0064000800b0146092ca47828b239a013420882ad06960992005c54f1d8200dc1178747240e1d2c389874300aa041482891bf1d82092c85280b921e602746d69205076610dc00590ed01060f3c0b991008173000408c40559eae11a42324019820a00647608013221a179414f805520a22f046f74055802644342f2800115e643cc2c488a905ee08a4244401980264434760829f003216242c590f315e6414200cc001002644342a785e5006e22a45e082f71b8e028c64a8231190a035429287470822481c88385ad0d564c048874001820a00047ab8019005f03843b7401980023d5c08280491d82443408a810d0246006c1b280191782013436d80b910a900662a7810500923b040008f57009e03ec00c884f00aa05fc01741238a9e04140248ec1006e2fe43a58713020a012476080fb010656940b5902304964292000c10500923b04059800105ee1194886400b8842108cb1290ec8003012476080b30026000420290f3012e002c08180eb051a0b32026c04d221a03ac091404d83423b0401b804d0a9e04c43f8828b26b60c3c09b823101e21d0c84282290eda049c8ca90fa826f14942c3854f1d8200dc11787830e961e7c41990e115c2441c35580fd221d04c60d0825282475084029411f801604169ec90e081e3153c23480a3009a06844708ec100aa03c407d85ae81e3028c02688e1248e070c0dc854700a503762aa92ec817300dc002910d033e073c17b8f570172050a06ccf3304f6424a067cf0904f64002054c013190902960098a0c811b004c43c4089811a4b6c04482a7013f0534af0809b82360d5c00d408d974e0226044809b054e004c55780dd0fb1022604d807701120a9c37b801325b60a7c0468879155e17dc06e809f0b92174425d80a91aba052c06c80a50836107c2728357045a119c5c2801b151a37f4679813f146a28b451b8a2b1a220aea052d2db0296004c2f29423014a0d5c116801b00824f6487180cf235a207a04dc013155e0374319809b011201dc0468013013e12ec37b85f70ba202a443c8d5d01b2115c96d814b09562abc06e829f054e0aa4505847106ae1bc206cc4f517cd02a696d801305520094711867c813f1bdc00985f70ba62abc06e92db054e0aa491980910ee207e425281a718be00947118cd881372ee4525807701120a9c37b80130552179414f808d049a2abc2fb80dd0ba6174404d84bb0916027ca32821f11fa14a4054815d190605049ec8c2d202d02a600982a91bc237e204fcbb91496004c15480d702ae265c09f8c952816057204dcbb9149655843b88157076204c2044c2a703b24b6c21c406b894e01aa03bc6f700264712035c033132e2d3a033c021126a4a449d240538342491c0e78252808f070c038403b8026170a01cc633024500b6070802b8016004e15480210056004c03b85f30bea00b42ab800107ae125c36a81e0805b004c03b8001054e011c24e82df1772122c0098077055200840168039049a125c04680890bca00146a293bd0b8a347432a859704e206542368a0b007610f47928bdc808f004c03b82a705be1f6201cc01300ee00ac00083d8805b004c16f802d054e01dc3ec402d8026156429380770552001424e802d01ae383c47e94291c3a2ee2016c02d002600ac2ac83d7093a0a9c29385f300ee00145dc8039007651940548352807711542368563141500e6009802b0ab20f5c03b802d000a2ee416f82a7093a0f64245808d049a149c29285f30bca2f743fa80a908aa11b47928a0b0a0e495c23a402d8072004c015855907b20a9c12685270a4617cc03b85e5000a25b4016823e8073004c015855907b20a9c12685270a4617cc03b82a90bca001464c8053013e00b626b9465023d004e0098005005a147c345402d802617d4b2382a92ac2376c1538d3b005a16e40dd923106ae3d4a016c02b002617d428880052c8e0aa40fc8021005a00cc0dd85bb040e29aa016c2a71c25004e153804700260aa4016948b25b64be2016c02b081a026c2dc800504a61fc42fa922b1a76384c1ab856e8027011c96d8067008e16ec015806b0dee0a9c14f80132c5600ec016802b1a760aa401085e5000a17cc270870f0d921a741a9824d048e036401c8103139a27dc4de8a0113aa) (q (ReplayFast.packedGroup 6 0x78a016c5892c660f940c2842703c500660208e51007a0064016802f09020124761800b0a920344712829f15e63ae2020c019005a00bc02480470082002c76185ed0a92013ca478dc7091204641138411190a067c75c801b1d7e16243958ec50ab64dc450a8eba8093011c020800b003200b40178ec30bda2c24240804f291e122408c822708223ae400d8ebf0b121cac762805301fa5112023c04100160064016802f1d8617b40238b0906521204156804f291e12249ad821d082208a4038834a808f3a8c020800b003200b40178ec30bda094c194889d1d7216243e581d91ca2104402784891d7e08a4023809a80830aa40058019005a00bc76185ed1612002c0178ec30bda12040868049049639f411d801b008230b2024c1150146013c751829d04a6508c9ad852d0b7e33bc0c78ebf0c4e0a8c04d402f81d600aa00cc019005b4f6475a40199d0a002c00c8ec3005603ec017958f1ca100660058e850b1617b452e939480130514016803d016615240248ec30206002401680491d86040c01e80b30ffe01fc38691bb00320f3c87781610aee4d5487a84870ef2071c05785a30806100422c826a80330124059802d00c23b0c03f8715102a1c348cc8083020602dc05f87ff0a92117c2c089b700320c042af80690516092418382ac817f195c3308633222102de3ff80491d8606ac0b990a704960c0422f8db7072a195c13f91110ab64c041364083816e01fc91f8082816f0124059802d1d86040c01e8549001303449c1951129861d2c00490ef0e3602dc1e7819f00c205b40e44083809202cc0168ec3020600f43ff8083079e43bc2bb90f51bc62bca041c0b323d655fc7618103007a018404182a504960c0422f8851017d020e853867b01de05cc525407f816600b40248ec3020600f4041807f00b6017418090ef04960f3c853817300c103462a49475279e394204dc00b003601045fc874523461d2c3f2814705e63b1475a804f0016006c17a91ff1d6e1a4c75e816f08ee19a425c40198bca144c00c4045808a0e2a043c6210c7e12b467e4007853e001c96d8ba6800f021c1b58357010e03a404d808706d6384c00985e50016034400389a704a2092c4e986b70a920c0a003c2a90136021c1b58e1301e21e2c3af80d10016001c059825501c609f42a18105010e0aa4009809b06d6384c07887890eca2754963964113ed041612a82a90136021c1b58e1301e21e243b287910e3e002c05985e504322d6406f810906060a0a071c2550552026c043836b1c2603c43c487650016179404482531d46152401b823516b20a0c14280df01c615849db40f199ee0db410c89fe81a3002c00380b30136021c1b58e13055227345988af504321bb48f880df0f1232fc3b2807901e2094c0bd80d081e3002c2f2854928ea159c3a28289234615842bf40d180260aa42f290a72076162c2168517213a046484c40078136021c1b58e130026179400380d101d23cdc853903b0b161f2a074c36b2bc10346043836b2bc2021c1548013000e1ffc4e6821901360dac7098b3123e21e243b28af501be17940058549020a4f3c3a291a30afe4fa42b08288800f021c1b585e515e6001c69d800b01d2152408280d124223144078410580161524043836b01361794128824b1ca20c0c78840f18bca1f2a074c08706d634ec04d8e130026179479b90a7117a4272003c00701d10346009800b010e0dac04d85e504a2092c76183032049001e009809b010e0dac7098007133e0342003c18f002621e41978aaf010e0dac04d86f7043e001c36f830c81d3004c0f7863a81ab075447e40d3a7c64b0a068d2db1649021e15395e118164b6c043409b854e2e9c96d8d3b087e026a064c013155d030e0448252817b092c86c40bb89da53b205cc02704a5023e7a390d51d6206dc85c408b8bda16a429d404b804e412c5c0402784a2023c013804b0c360a9404f4087829a026a013c0270097023c5d34027811e0a9470980270552012caee88b3010e521c019864b264229ac27a815e8097023c1528e13011608840258113053a107c27d810f0e6602e2043c113004e023c15495dd290e14e407584ab054a384c043808b017613ec27a84c30cde34ec4aa87ab08921ae44f98c7e81770aa40258539011e105c07582a51c2602ec5988b33025e2ca205dc08f2c42250205cc44d0185009e076808f05520a947098113053a02ec0139293017214e44cb88ca8177023c709804b05520ff42e193d92165009e04780ed054a384c02583ef083603ac01381968173023c076822102260a741528e130842012c07d863925260d9456180c917c610ec3e287bd0e3a1e6405c8b190d962ccc9e580bb165a410c05e83df052902e605c8bb317dd03260478e1300960aa41fe85c32166265c9c7404b80f20a9402540b99e8a132c0758a228097012c08980b88097023c53c8e130552043c08b8113053a012c1b2892b182e2c6431c80c9114e09ec3258719077d032607482e3133e2e44064404b821e045c1b2829d027a023c1548c6b009600cc0bc80e905c6220c517899f01922e4431c404b8956043c08b83650096023c4c9950b02960b744cf40b9810e023c70980b902ba0aa4068819f01a62cbc4658b19166206940c683a90a82023c517821706e61e343ba87b31656093435c94c102aa2c4495482d70966) (ReplayFast.packedGroup 6 0x4c13080648183004c07b402b86c2037c25f4001800200aa05fc0012bdd02f600081a880cf000403340b98002030205bc001135102be00084888147000408c409f80020442008c00100210276000829281370004711409980021c1a047c0011bb5022e00093a48107000446d4017802e2b9203fc00101ad01d600089e080e300044f5406d8002276a035c00113b901a600089e280c700044d640618002272a02fc00113ad015600089cc809700044fe4049800227ea01fc001140500ce00089e6806300044ef4029800226e2013c001139d008600089e4802f0084000c017055200045d84017802e0006a8e8001000a18cc1394017802e009c0148bb4804f000400280272bc64e4c0c54029802e000417a803f006613d40248031009600a46708a2e80970004152800514be303c276813f029a3ff2014c001007e0124018801700662f8c2cf82a51a760bd455a955d0f121e2c3b2877d104e012c1ba81ad18920394014825501a63002025c00105ea548c2518a728093005c019859f007e00041528d3b05ea2af45658a8d159e2ad42d4862110761b0c9004033807e0a940198abd159a2b2c5468ab50d2a139c3da403f8002009c255932117da036a019c001054a34ec37382f5006200fc1078033166a01246098c0f182e1a540c28d528093083ca918722807f297c5378ab50b8100ce69d820f00661c8c6074033841e13b4a9183c51822227c609403180020a9417a85a9067e338458c40178552311c1fe8017006600fc6228a4b042e000417a8027164a0d1406d861900621c2c27286c30c9612ac67e403f9496000417a86f318f24c442558bb92a46055a019c0170dde0d6c110800105ea00cc623803f1496310461d8217121a1a542e587890f1656f41fb8827164a0d143da853109ca19643ad8c44807f0aa41fe4033855200fc1fe8032807f00fc000813307760eb4059801705ea256453a8c6918da24340a4879118c61cd41e186111f022b440c292df18b900ce0198c4109ce2ee201fc00102660eec53f80ed04421bcc59a875b0c6e07040854033804e0004152801705ea036c30c95e100631a5c9c54017854a302a000c0b9044a0a741528001002e4e8c01880330992013c01f83cf0c96060c9bb81a6807f043403a82212c4a054453f8825244d00ce05c8001004e088414e810d002e4e8c15280332c4a24040a88e1314fe04d40b2862f15de14cc06592eb164a0c7c4d340338172005c03a894500fe0384000810d04420a749d1822500661614065863305a6157412c4033854a02e44a282250002005c03a829d2746043403f81350976038424587d9134e027415b401780020a9401382a9002e038413180cd05460d5c116801b006631ba00bc03f002e0a94af080311c26088428786d109e6000408684ab017208d426196210456058c0e5805f017a01c40f3403f8062005c00082a5004e07a41ec8e1300922e9a018c001054a088414e80b90de654743ad80310daa19242b581c1013d00c600081f104421d6ca8e86f3054a0a7405c86870062012c534822b03820e02019c027001617b444d4031844a060c04f40178c96000499086cf0442575415280b9044a043401383db0e5a0aa407d8189002e4ab4ad68e1307fa42e475890b300ba11ec9fa4017804e0f6c06580c50cea005a000c2a5004e0a7405c958918c255fc03680e700c2000499086cf007e129c1ed801794d6384c019400180c6088401380b9044a015400b958918c201b403f83d9073a1e0425d80e100c20a9415480fb000200c42f684410f86204c09485128063009c112878100d218cc1ae837904b6198c1a7833722210006018825b069e0cdc0004031823a221c3e0803100d1018e11080270172089402a80172b123184036807f07b20e741cd80e123d655fc152829d0d9e1b54942922b0ada100c173814f06ae14aa018c02705522c242f68f4508ca3aba00bc0610172009c630806d053a005c36786d50986194c2b640178172009cac48c6100da01fc03080552afe0a9414e82a9002e1b343688505006203acaee824905de018c5ff81dd025a384cb10853480c7009c07d8357045a384c643403180c2130c01380b9002e141402a841d113a107c366958918c201b403f84ab00c2039c8f5957f054a088414e822501f6121c254806b07e2114c22880310742018c41a853f0a6e091c224406b92aa10042968380802f02e4013958918c201b403f806100aa039c8f5957f04420a741549285098613d4254895506760e042b580170a4657743db8c3280c30154152951d0f62027a02ac2c5004e02e463080e700da5624152829d00aa4c843678061007e0f6c709403f844a3f4cb1293a304060b6401f89452ad60e7c9b887e3034d018602a93210d9e009c97580b918c2039c0369589053a08940358fd32c4a4e8c10182d9007e2514ab580510fc60182035c027006655fc1ed84a700d62d3c8c4811d2872267a02ac0b9004e5624630806d00fe4bac15480fb0106130c243805507fa023a041c083004e02e4ac48c6100da01fc1ec804109764bac0458997113a257c2bc408b854a122a041c2a50fb101fe7e99625077a2a1a038c2a901162ec2034c02701f6435475895c1217101860ae805384162ee2024c4fb0455011e25d848a80830f842608632807b16a4017c007176100b601681810132)))) (q (q (ReplayFast.packedGroup 6 0x4e3c7ec4027807a2ed2003c007017d00960038bd28047001c584401f800e31ba00ec0070251006e003904c8033001c5564017800e00ca00ac00714a9004e0038bda801f001c5f4400d800e2efa005c00717c100260818884800f0a9c00781f306ae003c003804d07ba07ccb2380170dee14440fb8015011a002c0068331067a00240094017882201fa009c0130bca1ffc7ac8def1e39003637b805d0ba2003c28881f903ee001c0f9804d07b60f7400a808d0192004c00580af03de370c197801d281604841478045094a185c00b8019001a05b4525400d803600343308348803322c4508400f801e0224007800700ee094c00c80ad07b1006600c803525b60064027872f015e026c003808d014607a403383cf001e005400f800b0976115c116835721ce43ac2a4801b0dae15ba00fc00f00161794061824d002a152400f4019801e006404480148033002c2f285490032007e182940c8033008c0058549000e01e400c83d9001e094c03b8013053e179479d8d0f1eda0094579809d1ece009c0ec8f4d083a007c2728eff0732554c07c874300b2041c03d91bf0059007e028801e804b004c7b685e51e4222e46f7402380161524003807900320f64007825300ee004c14f85e5020605dc51090b901f23f840118af3117251d49c180610e8a0bf41ff402380a2004c89a88c303b222e413b841d013a43bc00fc1d30a0e1cca00cc00f04a601dc056400f804a008c00c800f003d00960118019006e094400a824b0016004c2f28549061a0b3c5d19025028a3c42011c019006e094400a824b000e0c3411d82cf0046002c2f2854900362e8c0128633204d0096462885d004900de00384c1011a1bdc02e85d1066a0c341168233066e0d9c10f832f25fa1b7a012d01d27b20f3c80d400f800e12ec18682cf27220944125800b0dee031c2a4800f0915007e18682cf06f20294128801504960bd4255808d01920a7c00585e503da2c7c0ff81f9040a007c19a835728de33dc12a87890eca008c31980b90a921bdc95e93110202040c5d1805d24b611bc9378f1929e600fa011c0d506ad007e0528251002a092c17a808d00260a7c00585e5065e0cdc67b85490f1a2e8c3eb9011204a00dc9da81450e861d141aa876d2346246441b940d16ae123458340198982001a00ac007002a40f400c40158dee011c00c800700461bdc02e805b00260a7c00588fd2ac2087c06984bb002a370c0cc848a802b12ac0208015003a009498283fb22ea0cd400f8199052e064c0aa801106f20b04525401f8682007a02dc6f700b601fc01a956080b71bdc023d22b003308b41ab80188047001c03b801307ba0f6401186f70976068c02e801d0ba2370c02380992456022a023c1990cfa122a011c00707b2004c03b808d0016179432b80a912ae144c00e807300de4f7440a8dc309421d3401181990f99008e04585fd06ce006200fc01f00463b8201fd175007e30b4724403f97463c6477a80811e29003e00985e504722e8c0cc400b801e0a9c96d822d06ae002a013c58904f24e52007c0070196003c01382510132004c0624027804e032c3368006804f0344007c027001e004c9ec8bfc804f003c065801304a200fc9c7912d02ee3b2a007c027000e003c15381f3207a011a01fc251053e017a007c0cb0026033417b8251053e0c9401f8e5d00b6003c0498dc3192a0994187831d01b201b406e8f8a80db06d4485405b8196094401f8e5d000e01dc06685b71ee6009c0f98041079e3e2c7b5890b07661d0a01fc27b0196004c128824b00ee03342db8027033e45448188eef006e025c02d81030e21009e065825100260a7c03b85e5007e009c02f81031dde1f2c036858b1dbe16dc748405f802617947c48e5d1152162c2c485711e5500fe15381570622004406582510192004c14f800700ee0bd444382f705ca0954579836d0f121e2c3b2875f007e02d41048e5d1ee6040437b8a4b00ba118c2e4801d050e2dac2118f6b034635b4b23925b019d00fe02f92c7007d033e13d80cf02da3972069c6f700ee13dc064859a81a301fc01a81f2819b004c44340cb8112001c0ec801307ba0f6428681a2818b068c13140bd8cb60ba2036c54f01e5008e2a193c280071b9431f80a70006008cb0a87d30bce20ba008c06d014a2e8421b80a517422e645ca8b9708662f8c5ce8b9f00220de4375863f148e2e945cd8a630d2a139c001961f0046576a008c06d17322e5c5f18b9f172a10cc5ce84c1207a10fc5238a9f00222e945cd944902b2061434a84af24ca35241b482b8814b2e540098b9725b60534a248ba51736095c04a8de9098202340fb80a504a22cfc0908138800b001411b40ab854e02aa032c2fd0291017600985f6803f007c779404580261a62001c6e5000500ee02e93e0800b059c242804480030004009800500ca4894911803b2bba22cc27d84090e0602f4b1082230236003205ec85b01e901965d580010b4e01ac5da8ba7172a08645f18baf09ce578495b4001802602fc00985c300ca130425d83790002223409480c501730de4038806900da01d4031961f0249000600980650982485405c84bb1166170c0008357029a08f4911808f09ea115405e80710106025403a40bd817a24fc6c040bd817a02d421b8aa4818b10dc5268b99178e02c647f8bc480cb147c00280b12416) (ReplayFast.packedGroup 5 0x10cc7ea4037975e2f24529843309622f6201ad2950f260d1c377835b09d64adc05e837c806700b41bc80070dde0dac21b8bc3174e2edc0ab8aa308664a545dd878d0f1620c44138bb90c7e128cb0f84ad0bda19aa016c00706d610dc02095fb09ca00b45258bc3176e055c5518433252a2eec3c6879102b21ca439a8053177205f42578032805b0104afd84e5000e0dac0168035149e2a9c5eb833917a217b444280ff007500d60168041000e086421b803514b205c450b8a4d14a649c421986950f2229443c38316806b10fc02084c105be001c21b8035179a2ac4219813f206e3fe42f6803c806b00b402084c105be1bcc0038437006a00e40f285ed154a10cc55484af088a00dc8ad4041800e29245d38aa1176a00b45d581e5175d001e003803fa07a1ec45d340078dde0d6c21b8379000e0104af1803f095612ec2f685e9008618fc02288ff024a071416a404594b22934a7c8be30b9e1a54529404386f22f7c5288bcf1aee587c338404194962edc5dc8433010900fe1bc819f0dde578c25584bb007e296452694f9149e29445f1863f1c5e294a01fc3790dde35dcacc878b104e00fc98b88ff00ca2f5c4788bc5075a01f498594f2807f2f7c5e38bcf17c6587cb0a8bd8800f0de4377835b14922e9c0038e11176a5664af18be30f121e2c5d788270d2a00fc2f585ed07ee1964b0a8baa807f12ac1bc96210ce100f60a68bb5179a2ac45eb84c1086604fc81b8ff6807710dc01c8aa717562f445e28043086605645e74039886e00d40f28aa515421bcc2608433155212bc2229159006f579421a844e806b2aac5d78bc9252a0d1c09f834308661e343c881eb17b21ca439a84af017600ce0818174805b2f8c27a95fb2bd9009e0a68657012a009c09f8083047a373c21b8a5300a62f8c5264027829a195c04a961f142e12cc01c8053241612ec9118aa909ea000c5554005803e02540074001a4460c2c323829b14ee02ac01984f509f600042078411006a2ed40028027154200bc0168049113e012a016c02f0dce02d443f8f0b027e29ba000d223006613ec27a80ab14ee0c2c3239225006a0004047809f0136240422b802d004e2864ad693d9222a3f6401d8ecc805b00040599223006613ec27a8a7706160a6c2728647244a0cd45468b2b15ea01545968a2f02b20d8406f8215057d0006911803309f613d40558a7706160a6c3238bb5000200165468b2b15ea01545968a2f02b20d8406f8215030a02849324001806a488c01984fb241629dc14d80270002030420d8af3023600b2000c035006602ac53b829b0002106c5798004806b0c2c1119224806729dc5d3402d82ce)) (q (ReplayFast.packedGroup 4 0x92004c003002900160a68004800f005c001c00700060de4000802d0021001e03a807100060de4035800700421bcc26080910061001e035800306f2000481e801100c6079401440038056001c013806900e2195c00484ab00ea018cb0f8003004213d491180b880130024015c0070061009e0038031000e002425d806a8013001c03880752bc6482c01480112a5e018a003c0370cae001c5e180331776004490592230956292c5dc895f057a000c0ab84f71779001e013800700722f8c01b80090056294c0b88a1714a2324c52c402b91fe2aa45ef81e517b10026003821906d600e45f180370dd6195c5eb80350bae293c5e78aa717a20024686402780722f8c01b86570022482c44684ab029a18cc0138bd7154e2f446e78b04804f195c013802b17ca2aac09f80948057085401d8ab117be061431f8159014e1f6c015829b16c100ee32b80952c3e04fc0018aa8804f009c52c4039806e10dc5e68bb7178e00e427284fb09ea2a945e48bc50d2a06142228153149900e601b8437178e488c00880b1149900de21b8657006e57b45e68bb71c8212ec00895e3154a2f14a978a4c806f10cc5d38bb517c62ebc01b8011111a053408d8095175500de5da836b000e34ec55084eb2c420df201ac4370956578c05b8057006e00d45508aa5142e) (q (ReplayFast.packedGroup 2 0x24009800b09ea57ec00a837880271e4439a834709d6007c0d84007802e001c81e837908660dac001801c800f001c009800f086e2f32009c003007e0de40108017000e08641b5801b001a578c25d8025010e004a010c021179a0d145814021800e008421b800e80430d140018022802f000c0174015aa5e) (ReplayFast.packedGroup 1 0x1c00892230002000c012800d09f60012003c003000e00240064007801e001c94a80188013005c0038019001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33897 : (runProg 6 (evenMask 217) (s33897,get4 s33897 0) p33897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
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
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7170 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R Z4867 u36 36) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R Z5665 u36 36) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2929 49),Z6607,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4080 u76 76),Z7577,(R (R Z165 u20 20) u36 36)⟩,⟨Z1142,(R Z5031 u76 76),Z1142,Z1142⟩,⟨Z2154,(R (R (R Z5801 u38 38) u106 106) u126 126),Z2154,Z2154⟩,⟨Z3113,Z6775,Z3113,Z3113⟩⟩,⟨⟨(R u40 Z360 40),Z4422,(R Z7724 u116 116),(R u40 Z360 40)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R (R Z5331 u26 26) u38 38) u86 86) u90 90),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6042,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z620 15),(R Z4646 u126 126),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5511 u26 26) u36 36) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6331,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3594,(R Z7028 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,Z7349,(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4913 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1977,(R Z5723 u38 38),Z1977,Z1977⟩,⟨Z2977,Z6667,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z225 65),Z4138,Z7638,(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5105 u26 26) u36 36) u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2236 u111 111),Z5830,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3164 127),Z6817,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4494,Z7755,(R u1 Z415 1)⟩,⟨Z1480,(R Z5370 u86 86),Z1480,Z1480⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6086,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3412,Z6937,Z3412,Z3412⟩⟩,⟨⟨Z676,Z4724,Z676,Z676⟩,⟨Z1757,(R (R Z5539 u26 26) u90 90),Z1757,Z1757⟩,⟨(R u113 Z2744 113),Z6442,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,Z7080,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3875,Z7429,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u84 Z949 84),(R (R Z4959 u76 76) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z5756 u36 36) u38 38),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3025 63),(R Z6707 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4258 u26 26) u86 86) u90 90),Z7673,(R Z273 u38 38)⟩,⟨Z1277,Z5140,Z1277,Z1277⟩,⟨(R u112 Z2285 112),Z5951,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3235 63),(R Z6836 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z474,Z4544,(R Z7795 u116 116),Z474⟩,⟨Z1510,(R (R Z5390 u86 86) u106 106),Z1510,Z1510⟩,⟨Z2541,Z6138,Z2541,Z2541⟩,⟨Z3467,Z6977,Z3467,Z3467⟩⟩,⟨⟨Z706,(R Z4761 u106 106),Z706,Z706⟩,⟨Z1808,(R (R (R Z5557 u26 26) u38 38) u90 90),Z1808,Z1808⟩,⟨(R Z2802 u86 86),Z6510,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3692,Z7120,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,Z7457,(R u1 Z103 1)⟩,⟨Z1063,(R (R Z5003 u38 38) u76 76),Z1063,Z1063⟩,⟨Z2138,(R Z5777 u36 36),Z2138,Z2138⟩,⟨Z3085,Z6730,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z309 15),(R Z4336 u38 38),(R Z7694 u116 116),(R u15 Z309 15)⟩,⟨Z1375,Z5166,Z1375,Z1375⟩,⟨(R Z2345 u111 111),Z6007,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6862,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4596 u38 38) u106 106),Z7839,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5430 u26 26) u90 90) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z6254,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3531,(R Z6998 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z723,(R (R (R Z4819 u26 26) u90 90) u106 106),Z723,Z723⟩,⟨(R Z1892 u38 38),(R (R Z5578 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),Z6562,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3727,Z7143,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7297,(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4871 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1958,(R (R Z5692 u106 106) u126 126),Z1958,Z1958⟩,⟨(R u113 Z2943 113),Z6615,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4088 u38 38) u76 76),Z7587,(R u84 Z177 84)⟩,⟨(R Z1154 u24 24),(R Z5042 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R (R Z5806 u38 38) u126 126),Z2191,Z2191⟩,⟨Z3120,Z6784,Z3120,Z3120⟩⟩,⟨⟨(R Z374 u24 24),Z4438,Z7728,(R Z374 u24 24)⟩,⟨(R u84 Z1429 84),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2499 112),Z6058,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3326,(R Z6898 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z643,(R Z4656 u106 106),Z643,Z643⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5521 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6339 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7034 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,Z7356,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4939 u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z5729,Z2015,Z2015⟩,⟨(R Z2989 u26 26),Z6675,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),Z4148,Z7642,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5109 u26 26) u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2241 u111 111),(R Z5837 u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3182,Z6823,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),(R Z4512 u126 126),Z7762,(R u65 Z434 65)⟩,⟨Z1491,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6094,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z6942,Z3434,Z3434⟩⟩,⟨⟨Z690,(R Z4733 u76 76),Z690,Z690⟩,⟨(R Z1762 u106 106),(R (R (R Z5543 u26 26) u36 36) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2768,Z6454,Z2768,Z2768⟩,⟨Z3647,Z7107,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7434,(R u65 Z63 65)⟩,⟨Z969,(R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90),Z969,Z969⟩,⟨Z2105,(R (R Z5761 u36 36) u106 106),Z2105,Z2105⟩,⟨(R u127 Z3051 127),Z6715,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z284,(R Z4272 u86 86),Z7677,Z284⟩,⟨(R Z1285 u90 90),(R Z5149 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2312,Z5959,Z2312,Z2312⟩,⟨(R u63 Z3242 63),Z6844,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4552 u126 126),Z7807,(R (R Z506 u76 76) u90 90)⟩,⟨Z1520,(R (R Z5400 u86 86) u106 106),Z1520,Z1520⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6149,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3493,Z6981,Z3493,Z3493⟩⟩,⟨⟨Z711,(R Z4786 u86 86),Z711,Z711⟩,⟨Z1814,(R (R Z5561 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2806,Z6526,Z2806,Z2806⟩,⟨Z3699,Z7126,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u106 106),Z7463,(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R (R Z5013 u36 36) u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2142,(R (R Z5782 u36 36) u126 126),Z2142,Z2142⟩,⟨Z3091,Z6736,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4374 u26 26) u90 90),Z7700,(R u79 Z331 79)⟩,⟨Z1387,(R Z5176 u106 106),Z1387,Z1387⟩,⟨Z2355,Z6014,Z2355,Z2355⟩,⟨(R u63 Z3268 63),Z6873,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z573,(R Z4612 u38 38),(R Z7846 u116 116),Z573⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5472 u36 36) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6286,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,Z7005,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4824 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,(R (R (R Z5585 u26 26) u90 90) u126 126),Z1897,Z1897⟩,⟨(R u40 Z2862 40),Z6570,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3733,Z7151,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3797,Z7321,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z760 15),(R (R Z4888 u106 106) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1968,(R Z5711 u36 36),Z1968,Z1968⟩,⟨(R u113 Z2953 113),Z6623,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4098 u76 76),Z7626,(R Z189 u76 76)⟩,⟨(R u88 Z1161 88),(R (R Z5079 u38 38) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2214,(R (R Z5816 u38 38) u126 126),Z2214,Z2214⟩,⟨Z3124,(R Z6790 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z390,(R Z4468 u126 126),Z7732,Z390⟩,⟨Z1452,(R (R Z5342 u36 36) u86 86),Z1452,Z1452⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6066,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4672 u106 106) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R (R Z5530 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6406,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7057,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7395 u116 116),Z35⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R Z4943 u38 38) u76 76) u86 86),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5736 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6687,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z244,(R Z4164 u106 106),(R Z7649 u116 116),Z244⟩,⟨Z1247,(R (R (R Z5114 u26 26) u90 90) u126 126),Z1247,Z1247⟩,⟨Z2252,(R Z5845 u106 106),Z2252,Z2252⟩,⟨Z3199,Z6827,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z446 65),Z4522,Z7768,(R u65 Z446 65)⟩,⟨Z1497,(R (R Z5380 u36 36) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6099,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,Z6960,Z3451,Z3451⟩⟩,⟨⟨Z694,(R (R Z4741 u36 36) u76 76),Z694,Z694⟩,⟨(R Z1787 u36 36),(R (R (R Z5548 u26 26) u36 36) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2776 u38 38),Z6474,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3663,Z7112,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R Z7441 u116 116),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2121,(R Z5766 u36 36),Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z6720,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4286 u86 86) u106 106),Z7681,(R Z294 u86 86)⟩,⟨Z1343,(R (R Z5156 u36 36) u126 126),Z1343,Z1343⟩,⟨Z2326,Z5986,Z2326,Z2326⟩,⟨(R u127 Z3250 127),Z6848,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4564 u36 36) u106 106),(R Z7815 u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5409 u86 86),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2549 49),(R Z6158 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,Z6986,Z3500,Z3500⟩⟩,⟨⟨Z715,(R Z4796 u86 86),Z715,Z715⟩,⟨Z1848,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1848,Z1848⟩,⟨(R u127 Z2834 127),Z6538,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,Z7131,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R Z7476 u116 116),(R u65 Z128 65)⟩,⟨(R u18 Z1082 18),(R (R Z5018 u36 36) u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2146,(R Z5791 u38 38),Z2146,Z2146⟩,⟨Z3095,Z6740,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4395 u26 26) u90 90) u106 106),Z7704,(R u79 Z341 79)⟩,⟨Z1392,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1392,Z1392⟩,⟨(R (R Z2370 u38 38) u48 48),Z6022,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3295 127),(R Z6882 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z582,(R Z4622 u106 106),Z7851,Z582⟩,⟨Z1629,(R Z5488 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6302,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,Z7012,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z734 15),(R Z4849 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1905,(R Z5611 u36 36),Z1905,Z1905⟩,⟨(R Z2881 u24 24),Z6587,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3739,Z7161,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7338,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4908 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),(R (R Z5716 u36 36) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2965,Z6659,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4120 u76 76) u126 126),Z7633,(R u1 Z207 1)⟩,⟨Z1181,(R Z5093 u38 38),Z1181,Z1181⟩,⟨Z2223,Z5823,Z2223,Z2223⟩,⟨(R u63 Z3139 63),Z6809,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4480 u38 38),Z7742,(R Z401 u104 104)⟩,⟨Z1470,(R (R Z5363 u36 36) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z6078,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,Z6931,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),Z4698,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R (R Z5534 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),Z6418,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,Z7067,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7422,(R u1 Z39 1)⟩,⟨Z935,(R (R Z4949 u76 76) u86 86),Z935,Z935⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5752 u126 126),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z6699,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4178,Z7658,(R Z269 u38 38)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5129 u38 38),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R Z2268 u36 36) u48 48),Z5855,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3203,Z6831,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z452 65),Z4532,(R Z7784 u116 116),(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5384 u38 38) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6126,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,Z6972,Z3460,Z3460⟩⟩,⟨⟨Z702,(R (R Z4754 u26 26) u90 90),Z702,Z702⟩,⟨Z1797,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u106 106),Z1797,Z1797⟩,⟨Z2782,Z6487,Z2782,Z2782⟩,⟨Z3670,Z7116,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3978,Z7451,(R u1 Z90 1)⟩,⟨Z1037,(R (R (R (R Z4978 u26 26) u76 76) u90 90) u126 126),Z1037,Z1037⟩,⟨(R Z2133 u106 106),(R (R Z5771 u36 36) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,Z6725,Z3073,Z3073⟩⟩,⟨⟨(R Z298 u86 86),(R Z4308 u86 86),Z7687,(R Z298 u86 86)⟩,⟨Z1366,(R Z5162 u38 38),Z1366,Z1366⟩,⟨Z2339,Z5995,Z2339,Z2339⟩,⟨(R u127 Z3256 127),Z6855,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4586 u36 36) u126 126),(R Z7834 u116 116),(R u15 Z519 15)⟩,⟨Z1553,(R (R (R Z5421 u26 26) u36 36) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6166,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3521,Z6990,Z3521,Z3521⟩⟩,⟨⟨Z719,(R (R Z4813 u26 26) u90 90),Z719,Z719⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5572 u26 26) u90 90),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2846 127),Z6551,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3722,Z7135,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4050 u76 76),(R Z7486 u116 116),Z141⟩,⟨(R u18 Z1094 18),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2150,(R (R Z5796 u38 38) u106 106),Z2150,Z2150⟩,⟨Z3101,Z6746,Z3101,Z3101⟩⟩,⟨⟨Z349,(R (R Z4410 u26 26) u90 90),Z7719,Z349⟩,⟨Z1401,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1401,Z1401⟩,⟨Z2383,Z6030,Z2383,Z2383⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6889,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z589,Z4630,Z589,Z589⟩,⟨(R u88 Z1646 88),(R (R Z5493 u106 106) u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2658,Z6314,Z2658,Z2658⟩,⟨Z3579,Z7023,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4861 u36 36) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1918,(R Z5653 u36 36),Z1918,Z1918⟩,⟨Z2912,Z6595,Z2912,Z2912⟩,⟨Z3745,Z7165,Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7171 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4868 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1955,(R (R Z5673 u38 38) u106 106),Z1955,Z1955⟩,⟨(R u49 Z2930 49),Z6610,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4082 u36 36) u76 76),Z7584,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R Z5033 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2155,(R Z5802 u38 38),Z2155,Z2155⟩,⟨Z3116,Z6780,Z3116,Z3116⟩⟩,⟨⟨(R u40 Z366 40),Z4426,Z7725,(R u40 Z366 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5332 u26 26) u86 86) u90 90),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6043,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z621 15),(R Z4648 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5512 u26 26) u38 38) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6334,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3595,Z7029,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7350 u116 116),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4919 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u40 Z1978 40),(R (R Z5724 u38 38) u126 126),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2986,Z6669,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z226 65),Z4140,Z7639,(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5106 u26 26) u38 38) u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2237 u111 111),(R Z5831 u126 126),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3165 127),Z6818,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4496,(R Z7756 u116 116),(R u1 Z423 1)⟩,⟨Z1481,(R Z5371 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z6087,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩,⟨⟨Z682,(R Z4726 u126 126),Z682,Z682⟩,⟨(R Z1759 u106 106),(R (R Z5540 u26 26) u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2745 113),Z6443,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,Z7081,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z7431 u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2083,(R (R Z5758 u36 36) u38 38),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6710,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z275,(R (R (R Z4259 u26 26) u86 86) u90 90),Z7674,Z275⟩,⟨Z1280,(R Z5141 u106 106),Z1280,Z1280⟩,⟨(R (R Z2292 u76 76) u106 106),Z5954,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),Z6837,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4546,Z7796,(R Z480 u26 26)⟩,⟨Z1514,(R Z5394 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,Z6978,Z3488,Z3488⟩⟩,⟨⟨Z708,Z4763,Z708,Z708⟩,⟨Z1809,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u126 126),Z1809,Z1809⟩,⟨(R (R Z2803 u86 86) u126 126),Z6515,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3694,Z7123,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,Z7459,(R u1 Z104 1)⟩,⟨Z1069,(R Z5006 u76 76),Z1069,Z1069⟩,⟨Z2139,(R (R Z5778 u36 36) u126 126),Z2139,Z2139⟩,⟨Z3086,Z6732,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z317 15),(R Z4343 u106 106),Z7695,(R u15 Z317 15)⟩,⟨Z1377,Z5167,Z1377,Z1377⟩,⟨(R Z2347 u111 111),Z6010,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3264,Z6870,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),(R Z4600 u38 38),(R Z7841 u116 116),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5454 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2596 49),Z6255,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3534,Z6999,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4820 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R (R Z5579 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z6563,Z2855,Z2855⟩,⟨Z3729,Z7144,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7299,(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4877,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1959,(R (R Z5708 u36 36) u38 38),Z1959,Z1959⟩,⟨(R u113 Z2946 113),(R Z6618 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4090 u76 76),Z7596,(R u84 Z179 84)⟩,⟨(R u88 Z1156 88),(R Z5054 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2209,(R (R Z5810 u38 38) u126 126),Z2209,Z2209⟩,⟨(R Z3121 u116 116),Z6785,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z380,Z4440,Z7729,Z380⟩,⟨(R u84 Z1438 84),(R (R (R Z5338 u26 26) u86 86) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6062,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3328,Z6899,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),(R Z4664 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5522 u26 26) u36 36) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6342,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7035 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,Z7360,(R u65 Z31 65)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26),(R (R Z4940 u76 76) u86 86),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26)⟩,⟨Z2016,Z5730,Z2016,Z2016⟩,⟨(R Z2990 u26 26),(R Z6679 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4158,Z7646,(R u65 Z237 65)⟩,⟨(R u88 Z1228 88),(R (R Z5110 u26 26) u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2242,(R Z5838 u106 106),Z2242,Z2242⟩,⟨Z3194,Z6824,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),(R Z4514 u36 36),Z7765,(R u65 Z437 65)⟩,⟨Z1494,(R (R Z5376 u36 36) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6095,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z6943 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z691,(R (R Z4735 u76 76) u86 86),Z691,Z691⟩,⟨(R Z1763 u106 106),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2771,Z6455,Z2771,Z2771⟩,⟨Z3649,Z7108,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7438,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2107,(R Z5762 u36 36),Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z6716,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z286,(R (R Z4274 u36 36) u86 86),Z7678,Z286⟩,⟨(R Z1286 u90 90),(R (R Z5150 u36 36) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2314,Z5966,Z2314,Z2314⟩,⟨(R u63 Z3247 63),(R Z6845 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4554 u36 36) u38 38),Z7811,(R (R Z507 u76 76) u106 106)⟩,⟨Z1529,(R (R Z5401 u86 86) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z6151,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,Z6982,Z3495,Z3495⟩⟩,⟨⟨Z712,(R Z4788 u86 86),Z712,Z712⟩,⟨Z1815,(R (R Z5564 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z6530,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,Z7127,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u106 106),(R Z7465 u116 116),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5014 u36 36) u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2143,(R Z5786 u36 36),Z2143,Z2143⟩,⟨Z3092,Z6737,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4384 u26 26) u36 36) u90 90),Z7701,(R u79 Z334 79)⟩,⟨Z1388,(R (R Z5177 u106 106) u126 126),Z1388,Z1388⟩,⟨Z2358,Z6015,Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z6878 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z579,(R Z4616 u38 38),Z7848,Z579⟩,⟨Z1606,(R Z5473 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6287,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z7006 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4825 u26 26) u90 90) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1899,(R (R (R Z5586 u26 26) u90 90) u126 126),Z1899,Z1899⟩,⟨(R u40 Z2865 40),Z6571,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3735,Z7158,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,Z7331,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4897 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1969,(R Z5712 u36 36),Z1969,Z1969⟩,⟨(R u113 Z2955 113),Z6626,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R Z4100 u76 76),(R Z7630 u116 116),Z194⟩,⟨Z1167,(R (R Z5081 u86 86) u106 106),Z1167,Z1167⟩,⟨Z2217,(R Z5817 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3126 63),Z6791,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4470,Z7737,(R u88 Z391 88)⟩,⟨Z1464,(R Z5350 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z6067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z6922,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z656 79),Z4676,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5531 u26 26) u90 90) u126 126),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6410,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,Z7058,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7396 u116 116),(R u1 Z36 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5737 u106 106) u126 126),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z6690 u116 116),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z247,Z4168,Z7650,Z247⟩,⟨Z1248,(R Z5118 u38 38),Z1248,Z1248⟩,⟨Z2258,(R Z5850 u106 106),Z2258,Z2258⟩,⟨Z3200,Z6828,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z447 65),Z4524,Z7770,(R u65 Z447 65)⟩,⟨Z1499,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6106,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z6968 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z695,(R (R Z4742 u38 38) u76 76),Z695,Z695⟩,⟨(R Z1788 u36 36),(R (R (R Z5549 u26 26) u36 36) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2777 u38 38),Z6475,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3665,Z7113,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3885,Z7442,(R Z87 u82 82)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R (R Z4974 u26 26) u76 76) u90 90),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z2122,(R (R Z5767 u36 36) u126 126),Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z6721,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z295,(R (R Z4288 u86 86) u106 106),Z7684,Z295⟩,⟨Z1355,(R Z5157 u38 38),Z1355,Z1355⟩,⟨Z2327,Z5990,Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z6850,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4568 u36 36),(R Z7816 u116 116),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5416 u86 86) u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6159 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3505,Z6987,Z3505,Z3505⟩⟩,⟨⟨Z716,(R Z4797 u86 86),Z716,Z716⟩,⟨Z1853,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1853,Z1853⟩,⟨(R u127 Z2837 127),Z6539,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3716,Z7132,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,Z7478,(R u65 Z129 65)⟩,⟨(R u18 Z1083 18),(R (R Z5019 u36 36) u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2147,(R Z5793 u38 38),Z2147,Z2147⟩,⟨Z3096,Z6742,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4400 u26 26) u90 90),(R Z7709 u116 116),(R u79 Z343 79)⟩,⟨Z1393,(R Z5316 u86 86),Z1393,Z1393⟩,⟨(R (R Z2372 u38 38) u48 48),Z6023,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6883,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z585,(R Z4624 u106 106),(R Z7852 u116 116),Z585⟩,⟨(R Z1630 u24 24),(R Z5489 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6306,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,(R Z7013 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z737 15),(R Z4858 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1906,(R Z5615 u36 36),Z1906,Z1906⟩,⟨(R u88 Z2889 88),(R Z6590 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3741,Z7162,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7343,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4910 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1973 u104 104),(R Z5717 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2966,(R Z6662 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z211 1),(R Z4126 u86 86),Z7634,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5102 u26 26) u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2224,Z5826,Z2224,Z2224⟩,⟨(R u63 Z3140 63),Z6810,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4484,Z7744,Z406⟩,⟨Z1471,(R (R Z5364 u38 38) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6079,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,Z6934,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),Z4704,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1750,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2738 113),Z6426,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,Z7070,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7423,(R u1 Z40 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4950 u76 76) u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R Z5753 u36 36) u38 38),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3019 63),(R Z6702 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4184,Z7659,(R Z270 u38 38)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5131 u106 106),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u112 Z2273 112),(R Z5856 u126 126),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3232 63),Z6833,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4534,Z7786,Z455⟩,⟨Z1504,(R (R Z5387 u38 38) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z6973,Z3462,Z3462⟩⟩,⟨⟨Z703,Z4757,Z703,Z703⟩,⟨Z1798,(R (R (R Z5553 u26 26) u38 38) u90 90),Z1798,Z1798⟩,⟨Z2791,Z6491,Z2791,Z2791⟩,⟨Z3689,Z7117,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u86 86),Z7452,(R u1 Z91 1)⟩,⟨Z1038,(R (R Z4981 u36 36) u76 76),Z1038,Z1038⟩,⟨(R Z2134 u106 106),(R (R Z5772 u36 36) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3074,Z6727,Z3074,Z3074⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4312 u86 86) u126 126),Z7691,(R Z299 u86 86)⟩,⟨Z1369,(R Z5163 u38 38),Z1369,Z1369⟩,⟨(R Z2342 u111 111),Z5998,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3257 127),Z6857,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4590 u38 38),Z7835,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5422 u26 26) u38 38) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6167,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,Z6991,Z3524,Z3524⟩⟩,⟨⟨Z720,(R (R Z4815 u26 26) u90 90),Z720,Z720⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5574 u26 26) u90 90),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z6555,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3724,Z7136,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z146,(R Z4052 u76 76),(R Z7487 u116 116),Z146⟩,⟨(R u18 Z1095 18),(R (R Z5023 u38 38) u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2151,(R (R Z5797 u38 38) u106 106),Z2151,Z2151⟩,⟨Z3107,Z6747,Z3107,Z3107⟩⟩,⟨⟨Z353,(R (R Z4414 u26 26) u90 90),(R Z7720 u116 116),Z353⟩,⟨Z1404,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1404,Z1404⟩,⟨(R u112 Z2389 112),Z6031,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨Z590,Z4632,Z590,Z590⟩,⟨(R u88 Z1647 88),Z5494,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2668 u36 36),Z6318,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3585,(R Z7024 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z744 79),(R Z4862 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1919,(R Z5654 u38 38),Z1919,Z1919⟩,⟨(R u49 Z2920 49),Z6598,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3746,Z7166,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7172,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R Z4869 u38 38) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1956,(R Z5678 u38 38),Z1956,Z1956⟩,⟨(R u49 Z2932 49),Z6611,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4084 u36 36) u76 76),(R Z7585 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R (R Z5039 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2156,(R Z5804 u38 38),Z2156,Z2156⟩,⟨(R Z3118 u116 116),Z6782,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u40 Z368 40),Z4428,Z7726,(R u40 Z368 40)⟩,⟨(R u84 Z1425 84),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2492 112),Z6050,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),(R Z4652 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6335,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3596,Z7030,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,Z7351,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4937 u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1980 40),Z5726,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2987 u26 26),Z6670,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4142,(R Z7640 u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5107 u26 26) u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2238 u111 111),Z5835,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3166 127),Z6820,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4502,Z7758,(R u1 Z424 1)⟩,⟨Z1482,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6090 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z6940,Z3418,Z3418⟩⟩,⟨⟨Z688,(R Z4728 u126 126),Z688,Z688⟩,⟨(R Z1760 u106 106),(R (R (R Z5541 u26 26) u90 90) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2750,Z6446,Z2750,Z2750⟩,⟨Z3644,Z7105,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3878,Z7432,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z951 84),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2084,(R (R Z5759 u36 36) u38 38),Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z6711,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z277,(R Z4262 u86 86),(R Z7675 u116 116),Z277⟩,⟨(R Z1282 u90 90),Z5146,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z5955,Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z6838,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4548,Z7804,(R Z483 u26 26)⟩,⟨Z1515,(R (R Z5397 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u49 Z2543 49),Z6146,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R Z6979 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z709,(R Z4767 u126 126),Z709,Z709⟩,⟨Z1812,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1812,Z1812⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6522 u116 116),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3696,Z7124,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4010 u36 36),Z7460,(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R Z5010 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2140,(R Z5780 u36 36),Z2140,Z2140⟩,⟨Z3087,Z6733,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),(R Z4344 u106 106),Z7696,(R u15 Z320 15)⟩,⟨Z1381,Z5169,Z1381,Z1381⟩,⟨Z2348,Z6011,Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z6871 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4604 u38 38),Z7842,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6258,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,Z7000,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4821 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5580 u26 26) u90 90) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,Z6566,Z2859,Z2859⟩,⟨Z3730,Z7146,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,Z7305,(R u1 Z11 1)⟩,⟨Z758,(R Z4884 u106 106),Z758,Z758⟩,⟨Z1960,(R Z5709 u36 36),Z1960,Z1960⟩,⟨(R u113 Z2947 113),(R Z6619 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4092 u76 76),Z7604,(R u84 Z183 84)⟩,⟨(R u88 Z1158 88),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2210,(R Z5814 u38 38),Z2210,Z2210⟩,⟨(R Z3122 u116 116),Z6787,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4444 u106 106),(R Z7730 u116 116),(R u88 Z382 88)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R (R Z5339 u26 26) u86 86) u90 90) u126 126),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6063,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),(R Z4668 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5523 u26 26) u38 38) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6343,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3616,Z7036,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7361,(R u65 Z32 65)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),(R (R Z4941 u76 76) u86 86),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5732 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2991 u26 26),Z6682,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4160,Z7647,(R u65 Z238 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5112 u26 26) u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2245,(R Z5840 u106 106),Z2245,Z2245⟩,⟨Z3195,Z6825,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),(R Z4516 u36 36),(R Z7766 u116 116),(R u65 Z440 65)⟩,⟨Z1495,(R (R Z5377 u36 36) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6097,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,Z6944,Z3439,Z3439⟩⟩,⟨⟨Z692,(R (R (R Z4737 u26 26) u76 76) u90 90),Z692,Z692⟩,⟨Z1765,(R (R (R Z5545 u26 26) u36 36) u90 90),Z1765,Z1765⟩,⟨(R Z2774 u38 38),Z6458,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,Z7109,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7439,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2108,(R Z5763 u36 36),Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z6718,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z288,(R (R Z4280 u38 38) u86 86),(R Z7679 u116 116),Z288⟩,⟨Z1287,(R Z5152 u36 36),Z1287,Z1287⟩,⟨Z2318,Z5970,Z2318,Z2318⟩,⟨(R u127 Z3248 127),Z6846,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4556 u36 36) u38 38),Z7813,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5402 u86 86) u106 106) u126 126),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6154,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,Z6983,Z3496,Z3496⟩⟩,⟨⟨Z713,(R (R Z4789 u36 36) u86 86),Z713,Z713⟩,⟨Z1817,(R (R (R Z5565 u26 26) u90 90) u126 126),Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6534,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,Z7128,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,Z7466,(R u65 Z126 65)⟩,⟨Z1075,(R (R Z5015 u36 36) u76 76),Z1075,Z1075⟩,⟨Z2144,(R (R Z5788 u36 36) u126 126),Z2144,Z2144⟩,⟨Z3093,Z6738,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4386 u26 26) u38 38) u90 90),(R Z7702 u116 116),(R u79 Z335 79)⟩,⟨Z1389,Z5178,Z1389,Z1389⟩,⟨Z2367,(R Z6018 u116 116),Z2367,Z2367⟩,⟨(R u63 Z3271 63),Z6880,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z580,(R (R Z4619 u38 38) u126 126),(R Z7849 u116 116),Z580⟩,⟨(R Z1627 u24 24),(R (R Z5474 u38 38) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z6291,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z7007,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),(R Z4828 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1900,(R Z5598 u36 36),Z1900,Z1900⟩,⟨(R u40 Z2871 40),Z6578,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3737,Z7159,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,Z7332,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z4905 u76 76) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1970,(R Z5714 u36 36),Z1970,Z1970⟩,⟨(R u113 Z2956 113),Z6627,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4104 u76 76),(R Z7631 u116 116),(R u1 Z200 1)⟩,⟨Z1168,(R Z5085 u86 86),Z1168,Z1168⟩,⟨Z2218,(R Z5818 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3127 63),Z6792,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4472,Z7739,(R u88 Z393 88)⟩,⟨Z1465,(R (R Z5353 u36 36) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6070,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z657 79),Z4688,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5532 u26 26) u36 36) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),Z6411,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7062,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7397,(R u1 Z37 1)⟩,⟨Z917,(R (R Z4946 u76 76) u86 86),Z917,Z917⟩,⟨(R Z2029 u111 111),Z5738,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6691 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z261,Z4170,Z7651,Z261⟩,⟨(R (R Z1256 u17 17) u26 26),Z5125,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z5852 u106 106) u126 126),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3201,Z6829,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z449 65),(R Z4526 u106 106),Z7774,(R u65 Z449 65)⟩,⟨Z1500,(R (R Z5382 u38 38) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6110,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,Z6970,Z3456,Z3456⟩⟩,⟨⟨Z696,(R (R Z4744 u76 76) u106 106),Z696,Z696⟩,⟨(R Z1789 u36 36),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2778 u38 38),(R Z6482 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3666,Z7114,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7443,Z88⟩,⟨Z1023,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R (R Z5768 u36 36) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z6722,Z3068,Z3068⟩⟩,⟨⟨(R Z296 u86 86),(R Z4294 u86 86),(R Z7685 u116 116),(R Z296 u86 86)⟩,⟨Z1356,(R (R Z5158 u38 38) u106 106),Z1356,Z1356⟩,⟨Z2329,Z5991,Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z6852,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,(R Z4570 u36 36),Z7817,Z512⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R Z5417 u86 86) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6162,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3506,Z6988,Z3506,Z3506⟩⟩,⟨⟨Z717,(R Z4803 u36 36),Z717,Z717⟩,⟨Z1859,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1859,Z1859⟩,⟨(R u127 Z2840 127),Z6546,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3718,Z7133,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4046 u126 126),Z7482,(R u65 Z130 65)⟩,⟨Z1086,(R (R (R Z5020 u36 36) u76 76) u126 126),Z1086,Z1086⟩,⟨Z2148,(R Z5794 u38 38),Z2148,Z2148⟩,⟨Z3097,Z6744,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4402 u26 26) u90 90),Z7710,(R u79 Z344 79)⟩,⟨Z1394,(R (R Z5317 u36 36) u86 86),Z1394,Z1394⟩,⟨(R u112 Z2376 112),Z6026,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u127 Z3297 127),Z6885,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z587,Z4626,Z587,Z587⟩,⟨(R Z1631 u24 24),(R Z5491 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2645 u116 116),Z6310,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3575,Z7015,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4859 u36 36) u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R (R Z5616 u36 36) u126 126),Z1911,Z1911⟩,⟨(R u88 Z2900 88),(R Z6591 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3742,Z7163,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,Z7344,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R (R Z4911 u36 36) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1974 u104 104),(R (R Z5718 u38 38) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2968,(R Z6663 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4134 u26 26) u90 90),Z7635,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5103 u26 26) u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,(R Z5827 u126 126),Z2229,Z2229⟩,⟨(R u127 Z3162 127),Z6812,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4486 u106 106),Z7747,(R u1 Z411 1)⟩,⟨Z1478,(R (R Z5366 u86 86) u106 106),Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6082,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z6935,Z3380,Z3380⟩⟩,⟨⟨Z669,(R Z4706 u126 126),Z669,Z669⟩,⟨Z1751,(R (R Z5536 u26 26) u90 90),Z1751,Z1751⟩,⟨(R u113 Z2739 113),Z6434,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,Z7071,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3873,Z7424,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4951 u76 76) u86 86) u126 126),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R (R Z5754 u36 36) u38 38) u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3023 63),(R Z6703 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4186 u126 126),Z7662,(R Z271 u38 38)⟩,⟨Z1273,(R Z5138 u36 36),Z1273,Z1273⟩,⟨(R u112 Z2274 112),Z5915,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3233 63),Z6834,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z459,Z4536,Z7792,Z459⟩,⟨Z1508,(R (R Z5388 u38 38) u86 86),Z1508,Z1508⟩,⟨(R u113 Z2538 113),Z6131,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,Z6974,Z3463,Z3463⟩⟩,⟨⟨Z704,(R Z4758 u36 36),Z704,Z704⟩,⟨Z1799,(R (R (R Z5554 u26 26) u38 38) u90 90),Z1799,Z1799⟩,⟨(R Z2800 u126 126),Z6494,(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3690,Z7118,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3994 u26 26) u90 90),Z7453,(R u1 Z92 1)⟩,⟨(R Z1046 u17 17),(R (R Z4982 u38 38) u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2135,(R (R (R Z5773 u36 36) u106 106) u126 126),Z2135,Z2135⟩,⟨Z3075,(R Z6728 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z300,(R (R Z4314 u26 26) u90 90),Z7692,Z300⟩,⟨Z1370,(R (R Z5164 u38 38) u126 126),Z1370,Z1370⟩,⟨(R Z2343 u111 111),Z5999,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3259 127),Z6859,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4592 u38 38),Z7836,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6246,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3527,Z6995,Z3527,Z3527⟩⟩,⟨⟨Z721,(R (R (R Z4816 u26 26) u36 36) u90 90),Z721,Z721⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5575 u26 26) u90 90),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R Z6558 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3725,Z7137,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4066 u26 26) u76 76) u90 90),Z7488,Z152⟩,⟨(R Z1100 u24 24),(R (R Z5027 u38 38) u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2152,(R (R Z5799 u38 38) u106 106),Z2152,Z2152⟩,⟨Z3109,Z6768,Z3109,Z3109⟩⟩,⟨⟨Z354,(R (R Z4416 u26 26) u90 90),Z7721,Z354⟩,⟨Z1413,(R (R (R Z5329 u26 26) u86 86) u90 90),Z1413,Z1413⟩,⟨(R (R Z2399 u106 106) u126 126),Z6038,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩,⟨⟨Z591,Z4642,Z591,Z591⟩,⟨(R u88 Z1649 88),(R (R Z5509 u26 26) u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2669 u20 20),Z6326,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3589,Z7025,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R Z4863 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1920,(R Z5656 u106 106),Z1920,Z1920⟩,⟨(R u49 Z2921 49),Z6599,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3747,Z7168,Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3767,Z7296,(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R Z4870 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1957,(R (R Z5679 u38 38) u126 126),Z1957,Z1957⟩,⟨(R u113 Z2940 113),Z6614,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4086 u38 38) u76 76),Z7586,(R u84 Z173 84)⟩,⟨(R Z1153 u24 24),(R (R (R Z5041 u76 76) u106 106) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z5805 u38 38),Z2189,Z2189⟩,⟨(R Z3119 u116 116),Z6783,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4436 u38 38),(R Z7727 u116 116),(R u40 Z371 40)⟩,⟨Z1427,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1427,Z1427⟩,⟨(R u112 Z2493 112),Z6054,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3325,Z6897,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z634 15),(R Z4654 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5519 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6338 u116 116),Z2700,Z2700⟩,⟨Z3613,Z7033,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7352,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1981 40),Z5727,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z2988 u26 26),Z6671,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4146,Z7641,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2240 u111 111),(R Z5836 u126 126),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3175 u126 126),Z6821,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4510 u126 126),Z7759,(R u1 Z426 1)⟩,⟨Z1490,(R (R Z5374 u36 36) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6091 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,Z6941,Z3433,Z3433⟩⟩,⟨⟨Z689,(R Z4732 u126 126),Z689,Z689⟩,⟨Z1761,(R (R (R (R Z5542 u26 26) u36 36) u38 38) u90 90),Z1761,Z1761⟩,⟨Z2753,Z6450,Z2753,Z2753⟩,⟨Z3645,Z7106,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7433,(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2104,(R (R (R Z5760 u36 36) u38 38) u126 126),Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z6713,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z282,(R Z4270 u86 86),Z7676,Z282⟩,⟨(R Z1283 u90 90),(R (R Z5148 u36 36) u38 38),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z6842,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4550 u126 126),(R Z7805 u116 116),(R Z484 u26 26)⟩,⟨Z1516,(R (R Z5398 u86 86) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z6980,Z3491,Z3491⟩⟩,⟨⟨Z710,(R (R (R Z4785 u26 26) u86 86) u90 90),Z710,Z710⟩,⟨Z1813,(R (R Z5560 u26 26) u90 90),Z1813,Z1813⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6523 u116 116),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3697,(R Z7125 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4014 u38 38),Z7462,(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5012 u36 36) u38 38) u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2141,(R Z5781 u36 36),Z2141,Z2141⟩,⟨Z3089,Z6735,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z328 79),(R Z4368 u126 126),Z7699,(R u79 Z328 79)⟩,⟨Z1382,Z5170,Z1382,Z1382⟩,⟨Z2354,Z6013,Z2354,Z2354⟩,⟨(R u63 Z3266 63),Z6872,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4610 u38 38),Z7845,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5466 u36 36) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6282 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,Z7001,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4823 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R (R Z5584 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,Z6567,Z2860,Z2860⟩,⟨Z3732,Z7150,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,Z7306,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4887 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1967,(R (R Z5710 u36 36) u106 106),Z1967,Z1967⟩,⟨(R u113 Z2952 113),Z6622,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4096 u76 76) u106 106),Z7611,(R u84 Z186 84)⟩,⟨(R u88 Z1159 88),(R (R Z5078 u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,(R (R Z5815 u38 38) u126 126),Z2212,Z2212⟩,⟨(R Z3123 u116 116),Z6789,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u88 Z385 88),Z4458,(R Z7731 u116 116),(R u88 Z385 88)⟩,⟨Z1447,(R Z5341 u86 86),Z1447,Z1447⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6065,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4670 u106 106) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z6346,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,Z7056,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,Z7387,(R u65 Z34 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R (R Z4942 u36 36) u76 76) u86 86),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5735 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6683,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4162 u106 106),Z7648,(R u65 Z239 65)⟩,⟨Z1235,(R (R Z5113 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2246,(R (R Z5842 u106 106) u126 126),Z2246,Z2246⟩,⟨Z3198,(R Z6826 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z441 65),(R Z4520 u38 38),(R Z7767 u116 116),(R u65 Z441 65)⟩,⟨Z1496,(R (R Z5379 u36 36) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6098,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3445,Z6945,Z3445,Z3445⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z693,Z693⟩,⟨(R Z1786 u36 36),(R (R (R Z5546 u26 26) u36 36) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2775,Z6462,Z2775,Z2775⟩,⟨Z3661,Z7110,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7440,(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2109,(R Z5765 u36 36),Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z6719,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z291,(R Z4282 u86 86),Z7680,Z291⟩,⟨Z1341,(R Z5155 u36 36),Z1341,Z1341⟩,⟨Z2319,Z5978,Z2319,Z2319⟩,⟨(R u127 Z3249 127),Z6847,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4558 u36 36),Z7814,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5405 u86 86),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6155,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3498,Z6984,Z3498,Z3498⟩⟩,⟨⟨Z714,(R (R Z4790 u38 38) u86 86),Z714,Z714⟩,⟨Z1846,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1846,Z1846⟩,⟨(R u63 Z2826 63),Z6535,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,Z7129,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,Z7467,(R u65 Z127 65)⟩,⟨(R u18 Z1081 18),(R (R Z5016 u36 36) u76 76),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2145,(R (R Z5789 u38 38) u106 106),Z2145,Z2145⟩,⟨Z3094,Z6739,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4388 u26 26) u38 38) u90 90),Z7703,(R u79 Z340 79)⟩,⟨Z1390,(R Z5192 u126 126),Z1390,Z1390⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6019 u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3273 63),(R Z6881 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z581,(R (R Z4620 u38 38) u126 126),(R Z7850 u116 116),Z581⟩,⟨(R Z1628 u24 24),(R Z5481 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),Z6298,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,Z7008,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z733 15),(R Z4839 u36 36),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1901,(R Z5599 u38 38),Z1901,Z1901⟩,⟨(R u40 Z2876 40),Z6583,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3738,(R Z7160 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,Z7333,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),(R Z5715 u36 36),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2958 113),Z6655,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4116 u76 76),Z7632,(R u1 Z201 1)⟩,⟨Z1171,(R Z5086 u86 86),Z1171,Z1171⟩,⟨Z2219,(R Z5820 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3128 63),Z6807,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4478 u38 38),Z7740,(R u88 Z396 88)⟩,⟨Z1467,(R (R Z5354 u38 38) u86 86),Z1467,Z1467⟩,⟨(R u49 Z2511 49),Z6071,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,Z6930,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z658 79),(R Z4692 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5533 u26 26) u38 38) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2732 113),Z6414,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7066,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3864,Z7412,(R u18 (R u1 Z38 1) 18)⟩,⟨Z934,(R (R Z4947 u76 76) u86 86),Z934,Z934⟩,⟨(R u40 Z2040 40),Z5741,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),Z6695,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z268,Z4172,Z7655,Z268⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5128 u36 36),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R (R Z2267 u36 36) u48 48),Z5854,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3202,Z6830,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z450 65),(R Z4528 u106 106),Z7775,(R u65 Z450 65)⟩,⟨Z1502,(R (R (R Z5383 u38 38) u86 86) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2535 113),Z6118,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z6971,Z3458,Z3458⟩⟩,⟨⟨Z697,(R Z4749 u76 76),Z697,Z697⟩,⟨Z1796,(R (R (R Z5551 u26 26) u38 38) u90 90),Z1796,Z1796⟩,⟨(R Z2779 u38 38),Z6486,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3668,(R Z7115 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3974 u76 76),Z7445,(R u1 Z89 1)⟩,⟨Z1025,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1025,Z1025⟩,⟨(R Z2131 u106 106),(R (R Z5769 u36 36) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨(R Z297 u86 86),(R Z4302 u86 86),(R Z7686 u116 116),(R Z297 u86 86)⟩,⟨Z1364,(R Z5159 u38 38),Z1364,Z1364⟩,⟨Z2330,Z5994,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z6853 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4584 u36 36),Z7833,(R u15 Z518 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R Z5420 u26 26) u90 90),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2572 113),Z6163,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R Z6989 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z718,(R Z4804 u38 38),Z718,Z718⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R (R Z5571 u26 26) u90 90) u106 106) u126 126),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2841 127),Z6547,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3719,(R Z7134 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(R Z4048 u126 126),(R Z7483 u116 116),Z139⟩,⟨(R u18 Z1093 18),(R (R Z5021 u38 38) u76 76),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2149,(R (R Z5795 u38 38) u126 126),Z2149,Z2149⟩,⟨Z3100,(R Z6745 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4404 u26 26) u90 90),Z7711,(R u79 Z346 79)⟩,⟨Z1400,(R (R Z5320 u86 86) u106 106),Z1400,Z1400⟩,⟨(R u112 Z2378 112),Z6027,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6886,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z588,Z4628,Z588,Z588⟩,⟨(R u88 Z1643 88),(R Z5492 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2652,Z6311,Z2652,Z2652⟩,⟨Z3577,Z7022,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z742 79),(R Z4860 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1917,(R Z5623 u38 38),Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u116 116),Z6594,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3743,(R Z7164 u116 116),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,Z7348,(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4912 u38 38) u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1976 u104 104),(R Z5719 u38 38),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2971,Z6666,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4136 u26 26) u90 90),Z7637,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5104 u26 26) u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,Z5829,Z2230,Z2230⟩,⟨(R u127 Z3163 127),Z6814,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4488 u106 106),Z7754,(R u1 Z414 1)⟩,⟨Z1479,(R Z5367 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2521 49),Z6083,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,Z6936,Z3397,Z3397⟩⟩,⟨⟨Z671,(R Z4708 u126 126),Z671,Z671⟩,⟨Z1754,(R (R Z5537 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2743 113),(R Z6438 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7074,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7426,(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R (R Z4957 u38 38) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R Z5755 u36 36) u38 38),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u63 Z3024 63),(R Z6706 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4188 u126 126),Z7666,(R Z272 u38 38)⟩,⟨Z1274,(R Z5139 u38 38),Z1274,Z1274⟩,⟨Z2276,Z5947,Z2276,Z2276⟩,⟨(R u63 Z3234 63),Z6835,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z472,Z4542,Z7793,Z472⟩,⟨Z1509,(R (R (R Z5389 u38 38) u86 86) u126 126),Z1509,Z1509⟩,⟨(R u113 Z2540 113),Z6135,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z6976,Z3465,Z3465⟩⟩,⟨⟨Z705,(R Z4759 u38 38),Z705,Z705⟩,⟨Z1800,(R (R (R Z5556 u26 26) u38 38) u90 90),Z1800,Z1800⟩,⟨(R (R Z2801 u86 86) u126 126),Z6495,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3691,Z7119,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4002,Z7455,(R u1 Z101 1)⟩,⟨(R Z1048 u17 17),(R (R Z5002 u36 36) u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2137,(R Z5774 u36 36),Z2137,Z2137⟩,⟨Z3084,Z6729,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z308 15),Z4328,Z7693,(R u15 Z308 15)⟩,⟨Z1371,(R Z5165 u106 106),Z1371,Z1371⟩,⟨(R Z2344 u111 111),Z6006,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3261 127),(R Z6860 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4594 u38 38) u106 106),Z7838,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5429 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6250,Z2594,Z2594⟩,⟨Z3528,Z6996,Z3528,Z3528⟩⟩,⟨⟨Z722,(R (R (R Z4817 u26 26) u38 38) u90 90),Z722,Z722⟩,⟨Z1871,(R (R (R Z5576 u26 26) u90 90) u126 126),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6559 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3726,Z7139,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4076 u76 76),Z7573,(R (R Z164 u20 20) u36 36)⟩,⟨Z1129,(R Z5030 u76 76),Z1129,Z1129⟩,⟨Z2153,(R (R Z5800 u38 38) u106 106),Z2153,Z2153⟩,⟨Z3110,Z6773,Z3110,Z3110⟩⟩,⟨⟨(R u40 Z357 40),(R (R (R Z4418 u26 26) u90 90) u126 126),Z7722,(R u40 Z357 40)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R (R Z5330 u26 26) u36 36) u86 86) u90 90),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6039,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1655,(R (R Z5510 u26 26) u90 90),Z1655,Z1655⟩,⟨(R (R Z2670 u20 20) u36 36),Z6330,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3591,Z7026,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z747 79),(R Z4866 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1922,(R Z5662 u126 126),Z1922,Z1922⟩,⟨(R u49 Z2927 49),Z6606,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3749,Z7169,Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33897 ok33897)
