import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 111055640854564) (lf 57349)) (node (lf 103914654638221) (lf 12886237256) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118368) (lf 15033958496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942187) (lf 882810542673657912) (lf 942187) (lf 942187))) (node (node (lf 40134926016521) (lf 3342663) (lf 882808885621522480) (lf 40134926016521)) (node (lf 56628540203047) (lf 95667175669776) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 8265123246295321624660) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 1098993765584724050) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 8117513251714218213436) (lf 7600842263877932630150)) (node (lf 61026184060967) (lf 15033171992) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929206034056095482002) (lf 891817738975625228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 7453286321284087955464) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 123156241842200) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 864793394713935918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 120952655151140) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 1098955282677858316) (lf 974943) (lf 974943)))) (node (node (node (lf 1204363) (lf 3309861) (lf 936856480001851428) (lf 1204363)) (node (lf 221199) (lf 119859854393416) (lf 221199) (lf 221199)) (node (lf 11953940565910847266882) (lf 123158188195936) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8929278100447367282850) (lf 909832140706365500) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1812045835) (lf 3178833) (lf 108858899480624) (lf 1812045835)) (node (lf 8486322021408760414342) (lf 9664266256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8191291231262545068174) (lf 860268901815189512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 666607514057605128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724190736521) (lf 3506553) (lf 1098999263142969436) (lf 79724190736521)) (node (lf 1369155862660497448) (lf 105563585839132) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16443416787) (lf 860278798225293332) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515448) (lf 9002857859474782650376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759285257) (lf 107212853674012) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 11677925422) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 945847187588923430) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 801722100888240148) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 936839987327270950) (lf 4630814725)) (node (lf 1564815) (lf 983107) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 116562057658446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892519) (lf 990899676537126980) (lf 1892519) (lf 1892519))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7748515314347014651954) (lf 7453250302387237781643)) (node (lf 10920724719606218129416) (lf 1134992876326060056) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12396644407632502259728) (lf 882780300131205128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8255348851) (lf 801715503818375176) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 113262784528419) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 6715398561528040243240) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426781003847) (lf 936853735786283028) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 666609713080860684) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 11678277678) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 119858981978166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 1098983323848310826) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79187223900077411688054791) (lf 3522875) (lf 828755797172748330) (lf 79187223900077411688054791)) (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 1477224663142154248) (lf 138552827412566) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8255283307) (lf 945866978798223434) (lf 8255283307) (lf 8255283307))) (node (node (lf 1140973575) (lf 3408225) (lf 7674737348549831868472) (lf 1140973575)) (node (lf 15772115115) (lf 113262583201816) (lf 15772115115) (lf 15772115115)) (node (lf 102158438002440724053245970) (lf 666609717040283660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 7231889363602151653384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 1135014318145765392) (lf 15944596496389) (lf 15944596496389)) (node (lf 134153036562580) (lf 1135012670488936488) (lf 134153036562580) (lf 134153036562580)) (node (lf 15034138836) (lf 105015306240036) (lf 15034138836) (lf 15034138836)) (node (lf 139105067245757) (lf 882782497342357516) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237020685) (lf 954870335600754742) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 12483231802) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600452128) (lf 120952655151152) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293453) (lf 9002947938064399990804) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 7248150564) (lf 155655)) (node (lf 121508719730837) (lf 1572931) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119008) (lf 954876383585796174) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 909832140437930040) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 3539273) (lf 103361341259824) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 102264245534736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100948774286038799349235726) (lf 105013293342740) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 1098999263142862940) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361898509) (lf 3482023) (lf 8117513256112264724548) (lf 44531361898509)) (node (lf 96218744414351) (lf 981901273039798296) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 936825694683004940) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 7453313342881852227592) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659591) (lf 138551552344088) (lf 5838659591) (lf 5838659591)) (node (lf 31339772715033) (lf 12886327342) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 134148203995172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 846758097832935444) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1098986069003108388) (lf 1597587)) (node (lf 778255) (lf 14228414548) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 138551351017592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 105015977803836) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3342673) (lf 945870276460675120) (lf 5033287691)) (node (lf 31338833174565) (lf 113259361976336) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 74773166325768) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 6789068426640514777096) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 1008911880117026844) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 81370236190740) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 882780301003620360) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 878304193193394216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726983196) (lf 91266713640998) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067553) (lf 891794094777827348) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3227955) (lf 7231952430489609371686) (lf 10000375941)) (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 131955220676686) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 1098986069003329604) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206973497100812292) (lf 3359067) (lf 9002947954557074407474) (lf 1206973497100812292)) (node (lf 12416524425) (lf 11274616856) (lf 12416524425) (lf 12416524425)) (node (lf 132505178595473) (lf 936853734980976648) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255332435) (lf 891787497707962376) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 10134659219) (lf 10134659219)) (node (lf 16443187379) (lf 819747495990444072) (lf 16443187379) (lf 16443187379)) (node (lf 12618104422856248573974) (lf 990896931314827284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 7748299120674179547148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 1008913530592428078) (lf 14698111123) (lf 14698111123)) (node (lf 173726931304476) (lf 138550679928886) (lf 173726931304476) (lf 173726931304476)) (node (lf 1135028616763703452) (lf 105015977410608) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3285391) (lf 7674692292762348781588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 882803388063301680) (lf 13355786375)) (node (lf 1368227) (lf 138551552344184) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 131956428636256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 111057922941002) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3514795) (lf 8117504242315940200504) (lf 3154239495)) (node (lf 8633913991695749628042) (lf 123158187999256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 860280996711710732) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306045013) (lf 9002776794681489833992) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981044251920580612) (lf 107214597963800) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633258023) (lf 1008898681950765096) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 103360468844580) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 990868890009862156) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127537679366701088780) (lf 1080971125167358006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548445) (lf 113262583201864) (lf 1548445) (lf 1548445)) (node (lf 15101305041) (lf 134148203995184) (lf 15101305041) (lf 15101305041)) (node (lf 3522833) (lf 1098959680724369428) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 891813885987192868) (lf 1138821)) (node (lf 8117414157133615939732) (lf 119859653664858) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 1135020368680943694) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 105015709368376) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 3260747) (lf 936856480001851440) (lf 92918464454789)) (node (lf 96218610196615) (lf 927847086018904080) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967755) (lf 105015709261880) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 630578717038575624) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398541) (lf 3228021) (lf 9003002007648207601732) (lf 44533509398541)) (node (lf 1071961176664260750) (lf 864783497901178908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 990896930777956364) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 828737105475076104) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 878304192388087836) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 1008911881324986414) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 860288695038050342) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 990873288056274964) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3506473) (lf 990906273405468708) (lf 1409359877)) (node (lf 1319055) (lf 15033720928) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 14630469704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 891820484734795844) (lf 2007269) (lf 2007269))) (node (node (lf 10403029131) (lf 3277139) (lf 990907372917112880) (lf 10403029131)) (node (lf 31338833174537) (lf 123154966773776) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 74773166424072) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 7453151213295266594824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674566190327676371080) (lf 3539325) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11289920815357025861650) (lf 10469572636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443482325) (lf 860290892853379092) (lf 16443482325) (lf 16443482325)) (node (lf 8255266907) (lf 891787500258377736) (lf 8255266907) (lf 8255266907))) (node (node (lf 1269787) (lf 1008913530189774888) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 981890284097585206) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 860290894329774122) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050865) (lf 990873288056373268) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3359031) (lf 882796793678037030) (lf 1105927)) (node (lf 6509830161) (lf 1135020368882270286) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 119860995244116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16108011748) (lf 945864779774967878) (lf 16108011748) (lf 16108011748))) (node (node (lf 9731940491) (lf 3539291) (lf 7231970454783723536440) (lf 9731940491)) (node (lf 10994520702000933650442) (lf 11677319192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131955422773392) (lf 990866690986729480) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 74774038741000) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 10939924496) (lf 12013723795) (lf 12013723795)) (node (lf 12685090965) (lf 105564391145512) (lf 12685090965) (lf 12685090965)) (node (lf 16577650887) (lf 1098983322371915796) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366109) (lf 76969035464716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 105565330522147) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 954868686601748538) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 108864469516336) (lf 778331) (lf 778331)) (node (lf 3408135) (lf 7453367392674450538516) (lf 3408135) (lf 3408135)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 882806686598234160) (lf 13355901063)) (node (lf 1315106069458231330) (lf 864776900026007568) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 129207314800843) (lf 138554572243056) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 990906273606893648) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3260771) (lf 7674728343549600366652) (lf 9731956871)) (node (lf 1392780) (lf 589848) (lf 1392780) (lf 1392780)) (node (lf 133605361377491) (lf 860285394758287372) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 891787497708060680) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670547) (lf 12885450776) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 116559507521576) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 108858027065380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054572732) (lf 8117396131735627300876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86322065875085) (lf 13087752250) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 123158187999304) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 891810589130145842) (lf 17248821457) (lf 17248821457)) (node (lf 3293461) (lf 936839987327189028) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 101162317971492) (lf 1138823)) (node (lf 270359) (lf 13087801464) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 1008923977160851542) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 882810542942093372) (lf 1925315) (lf 1925315))) (node (node (lf 92368641532038) (lf 3440975) (lf 1098986069003108400) (lf 92368641532038)) (node (lf 100617059360903) (lf 1008911879311720464) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 134153237332063) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 7748263089678137262088) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907429028706310520840) (lf 3252619) (lf 990906274479308880) (lf 82209907429028706310520840)) (node (lf 62125695688745) (lf 95667980976156) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308438262509879364) (lf 1098983321835044876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577650871) (lf 7453331357280361742344) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897448) (lf 11677532206) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 909832139229970470) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 9002758786880050085908) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 134148204101668) (lf 2483134469)) (node (lf 1564827) (lf 16107044931) (lf 1564827) (lf 1564827)) (node (lf 56630687899719) (lf 16912449608) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 936856481008582724) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3391829) (lf 1098999263142838320) (lf 13624270987)) (node (lf 31339370061833) (lf 105563585478680) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750363153) (lf 828737104602660872) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248952529) (lf 9002677715489687502856) (lf 17248952529) (lf 17248952529))) (node (node (lf 936836693155217544) (lf 3441023) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550824083) (lf 123155772080156) (lf 12550824083) (lf 12550824083)) (node (lf 16443416725) (lf 891817739512496148) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 8117513223126915891208) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644179) (lf 878301994572759086) (lf 3959644179) (lf 3959644179)) (node (lf 138001260044443) (lf 1135012671428460598) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218709) (lf 945860936517435434) (lf 139103322218709) (lf 139103322218709)) (node (lf 17248952513) (lf 8117369114535909539860) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 936842186350526506) (lf 2617368583)) (node (lf 12953329809) (lf 1008926176385433690) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453641) (lf 119861129461846) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108011688) (lf 108858899685446) (lf 16108011688) (lf 16108011688))) (node (node (lf 10537246853) (lf 3293533) (lf 7748515317645549535288) (lf 10537246853)) (node (lf 12550791339) (lf 105565598990360) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 74774039224328) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 7231871349203642138632) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 14161436819) (lf 14161436819)) (node (lf 103366442500244) (lf 981890283158061096) (lf 103366442500244) (lf 103366442500244)) (node (lf 9076798001593970114710) (lf 105014769303588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 990868890009763852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 107214598111286) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 1135012671696896058) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 114355585286192) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 9002893894868871446548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 945857082320945200) (lf 13745036271623)) (node (lf 1368103) (lf 7600815242275805528080) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 8265105228598277226574) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639371844329750628) (lf 990907373118521426) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13892706443) (lf 3195245) (lf 7674737350748855124028) (lf 13892706443)) (node (lf 1433647) (lf 138546787188760) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 860290892316508172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549861) (lf 990866690986606600) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295474325) (lf 113262784528408) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 114355585286180) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 8117513225325939146764) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 13825998926) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 990889780932476978) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 101158828245028) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 114354578391076) (lf 90117)) (node (lf 121506840682637) (lf 13087801416) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231151800) (lf 16107700336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 882806688410271800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926082057) (lf 3375433) (lf 936852081955274800) (lf 40134926082057)) (node (lf 56628003266567) (lf 864791193677381648) (lf 56628003266567) (lf 56628003266567)) (node (lf 61028331806791) (lf 8265123247394833252438) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211051) (lf 120959097733212) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 3375473) (lf 9003002003250161090620) (lf 1187857)) (node (lf 25841409253391) (lf 16107044888) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 891789698409218060) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 9002812823478508863496) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910023) (lf 123158389325848) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 102266258800686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 12818677796) (lf 138003407855771) (lf 138003407855771)) (node (lf 909407) (lf 747678904554389524) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3326245) (lf 945863679390810148) (lf 1335435)) (node (lf 778267) (lf 123156241842248) (lf 778267) (lf 778267)) (node (lf 11953868501719538221060) (lf 1135030264285593696) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 945860937725395004) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3211601) (lf 1098987168514752560) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 954842291477479440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297806) (lf 666607518017028104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 6272559592575707807752) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 3539321) (lf 114908697059469) (lf 114908697059469)) (node (lf 11216124826914795094032) (lf 12886179868) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916693) (lf 747678908379611156) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583224) (lf 7674728314962298044424) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 31338296188937) (lf 1135014318951071772) (lf 31338296188937) (lf 31338296188937)) (node (lf 67623924949035) (lf 138550143057966) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 990896932522786854) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 828743699055116308) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 945847186716229670) (lf 9463472261)) (node (lf 8191210140627507527822) (lf 1597560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 117661569302606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 107764958199876) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3424599) (lf 9002893911361545863218) (lf 1155085)) (node (lf 101716168335497) (lf 783718697226534936) (lf 101716168335497) (lf 101716168335497)) (node (lf 12396716473473078771728) (lf 891817738707189768) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679251) (lf 828737101985251336) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 107212047581200) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 864786797241417768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 936830092729516052) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 666609713886167052) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 13087653934) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197329564) (lf 1098971775352168490) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3219847) (lf 7231970434992514236436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 8117414162626811232298) (lf 9597689991)) (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 1477224663142137864) (lf 123159932829786) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315742795) (lf 990902981514461258) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3440993) (lf 891813888537444408) (lf 3154255887)) (node (lf 15771984011) (lf 116561118134296) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020455122562727954) (lf 105012755988492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 7453250292487068925960) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 107212852920344) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 11274879016) (lf 1499191) (lf 1499191)) (node (lf 1753300) (lf 97862910623780) (lf 1753300) (lf 1753300)) (node (lf 141304224719069) (lf 891789696731316236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 963877534855512118) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 9298113878533520130106) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695200) (lf 12818677808) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375377) (lf 8117513229723985657876) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 134148203610148) (lf 155659)) (node (lf 121508719730829) (lf 1597632) (lf 121508719730829) (lf 121508719730829)) (node (lf 1597507) (lf 963883582840553550) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 945860937456959544) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 3162443) (lf 1098981670956531760) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 7600896307069098344464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 12818571300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 134153237332076) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898505) (lf 3506545) (lf 945863681135755332) (lf 44531361898505)) (node (lf 131403384971431) (lf 1008926169741606936) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 945860934504169484) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798679) (lf 7674674271766769500168) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 878294296783290396) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 927847088032170030) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 860280998456541222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 882786895388770324) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 936857579513495588) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 14362894422) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125358554259650) (lf 13825065032) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852564549) (lf 103361341546556) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3162451) (lf 990906273405468720) (lf 2885902347)) (node (lf 22542605918217) (lf 116557896908816) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412361) (lf 860278797419986952) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084186161) (lf 6936642379230459625480) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 114909770817677) (lf 3416479) (lf 114909770817677) (lf 114909770817677)) (node (lf 63225878470707) (lf 1080969474155085852) (lf 63225878470707) (lf 63225878470707)) (node (lf 117112149942421) (lf 860285395295158292) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615731) (lf 9002893888271801679880) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428896601853558792) (lf 927848736896958504) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124557991190806554) (lf 105565330669622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839492374438441861148) (lf 1098983323579875366) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034801) (lf 909808493555744788) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 7305739406784581795878) (lf 13221601413)) (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 13825409102) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 909835982755938374) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206980094371930122) (lf 3391835) (lf 9002956961756329164850) (lf 1206980094371930122)) (node (lf 101166412513416) (lf 954855485616750616) (lf 101166412513416) (lf 101166412513416)) (node (lf 132506252353681) (lf 936823495659749384) (lf 132506252353681) (lf 132506252353681)) (node (lf 8255332403) (lf 909801896485879816) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 878301992559493136) (lf 10403094675) (lf 10403094675)) (node (lf 12685041813) (lf 100066832859176) (lf 12685041813) (lf 12685041813)) (node (lf 14430134471) (lf 990873288258060308) (lf 14430134471) (lf 14430134471)) (node (lf 68727732019261) (lf 8117234002149041668108) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627467) (lf 1080971124630487086) (lf 12550627467) (lf 12550627467)) (node (lf 173731159187514) (lf 9298167919530025418806) (lf 173731159187514) (lf 173731159187514)) (node (lf 1135030266232471708) (lf 107756703440944) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293443) (lf 7748479269057321205780) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 936846584397054000) (lf 11208351879)) (node (lf 1400995) (lf 702640708586242064) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 15033368672) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 1098989372571549770) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3539297) (lf 936849884811231288) (lf 5301723143)) (node (lf 12684976269) (lf 131954281152536) (lf 12684976269) (lf 12684976269)) (node (lf 118211795902611) (lf 765688908842614796) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681444) (lf 828737101985349640) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046450943836164) (lf 107214866432024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 92367030386728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 107764957872164) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975676) (lf 1098955282677366796) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280084) (lf 107214598504502) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2072765) (lf 116561118134344) (lf 2072765) (lf 2072765)) (node (lf 17248821469) (lf 860288695843356722) (lf 17248821469) (lf 17248821469)) (node (lf 3178773) (lf 91262686642212) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 936849882931986468) (lf 1204357)) (node (lf 8117414157133615939724) (lf 123158188548192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 1080980471687282772) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 101162318291000) (lf 1892547) (lf 1892547))) (node (node (lf 756683911430455428) (lf 3293515) (lf 945863679390810160) (lf 756683911430455428)) (node (lf 127005338443943) (lf 954868683783176208) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 107764958093380) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 630578717843881992) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398537) (lf 3277173) (lf 1098986069003436100) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 92369446043676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 990868890211549196) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 9002839845076273135624) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 105564056289308) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 1080969475363045422) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057755) (lf 860290894061338662) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 1098959680723779604) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 114356457701412) (lf 2483101701)) (node (lf 1564833) (lf 15033983072) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 15033172040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876165) (lf 909834889686761540) (lf 1876165) (lf 1876165))) (node (node (lf 11476770955) (lf 3293523) (lf 115455969345584) (lf 11476770955)) (node (lf 31339370061861) (lf 131951059927056) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412305) (lf 860285394489851912) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323012656) (lf 7674512142180183867400) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 936828446616682632) (lf 3359103) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12550856883) (lf 981870486714122268) (lf 12550856883) (lf 12550856883)) (node (lf 14832803989) (lf 846758100181942292) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 8117477194329896861704) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378251) (lf 1080971124227833896) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 1008911881861857334) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766869) (lf 882810541734133802) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050849) (lf 81371108605972) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 9002947947960004640806) (lf 1006706695)) (node (lf 10805813393) (lf 1008923977362178134) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 123159530176596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131956832239784) (lf 990900782491205702) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10537246859) (lf 3178845) (lf 7305757431078695960632) (lf 10537246859)) (node (lf 10994736881380318601250) (lf 105565330522136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1080987069898670224) (lf 990896930509520904) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443662547) (lf 1098953083654012936) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 13087408144) (lf 14161207443) (lf 14161207443)) (node (lf 16443220153) (lf 12886278184) (lf 16443220153) (lf 16443220153)) (node (lf 14430036119) (lf 1098959680724262932) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366077) (lf 828739301008506892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 105565331415094) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 1008911882130292794) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 108858027065392) (lf 778327) (lf 778327)) (node (lf 3457287) (lf 7748515297854340235284) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 891813885987192880) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 85771570872336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416439435) (lf 16912449656) (lf 120410416439435) (lf 120410416439435)) (node (lf 1126030764498567338) (lf 114356457824336) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3309923) (lf 8117450201319434911804) (lf 11745239183)) (node (lf 12617859212) (lf 116553870278680) (lf 12617859212) (lf 12617859212)) (node (lf 120410953375891) (lf 801717705861644300) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250566740) (lf 909801896485978120) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295408787) (lf 13087801368) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669491) (lf 123156577386536) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 111063492804644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 9002839847275296391180) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103914386186389) (lf 927848738104918074) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 131954281152584) (lf 516155) (lf 516155)) (node (lf 15101206689) (lf 936846585403932722) (lf 15101206689) (lf 15101206689)) (node (lf 3326229) (lf 990883183660941348) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1098979471933243428) (lf 1204359)) (node (lf 270351) (lf 138551351337084) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 117660630057046) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 882808887433527356) (lf 1990851) (lf 1990851))) (node (node (lf 92368641532036) (lf 3457359) (lf 936857579513495600) (lf 92368641532036)) (node (lf 127005875364007) (lf 1080969473349779472) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 860264503768612872) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 9003002014245277368400) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 864791194482688028) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308438262509879316) (lf 1098955282677751820) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1112522164304265398) (lf 7674692286165279014920) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301653) (lf 981891931620196380) (lf 31337759301653) (lf 31337759301653)) (node (lf 1531963) (lf 116559910174766) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 936853736994242598) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 765693303735009300) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 828753594659766310) (lf 4630618117)) (node (lf 1826971) (lf 16107724912) (lf 1826971) (lf 1826971)) (node (lf 56630687883271) (lf 116556286296136) (lf 56630687883271) (lf 56630687883271)) (node (lf 1958119) (lf 945863686705791044) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 3490133) (lf 134148204101680) (lf 11476885643)) (node (lf 10920724719606218145828) (lf 10469212184) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 62127843385361) (lf 860290892048072712) (lf 62127843385361) (lf 62127843385361)) (node (lf 140753663541456) (lf 747672307484622856) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 131951865233436) (lf 16308986035) (lf 16308986035)) (node (lf 121510330671253) (lf 891794096455729172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 9002956938666584981512) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127819) (lf 878304193596047406) (lf 6107127819) (lf 6107127819)) (node (lf 7010609527555859234970) (lf 981884780365283382) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 990896932791222314) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248821441) (lf 9002812830075578630164) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 1098971775351783466) (lf 4764852231)) (node (lf 15100813457) (lf 119859854639194) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 123159664394326) (lf 44535120437257) (lf 44535120437257)) (node (lf 16107995304) (lf 1098987173548294214) (lf 16107995304) (lf 16107995304))) (node (node (lf 702640716170477700) (lf 3342685) (lf 8117450199120411656248) (lf 702640716170477700)) (node (lf 11745452171) (lf 12482723864) (lf 11745452171) (lf 11745452171)) (node (lf 50033618231379) (lf 1098983321566609416) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 7674593206973476683784) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036562610) (lf 1008911880922333224) (lf 134153036562610) (lf 134153036562610)) (node (lf 15101255893) (lf 4228251684) (lf 15101255893) (lf 15101255893)) (node (lf 114852675792889672121417788) (lf 76973061996556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 12215148598) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 12482838586) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 115461539381296) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 9002902902068126203924) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338245) (lf 3227975) (lf 990893079265738800) (lf 40133315338245)) (node (lf 30239724216359) (lf 7822176171160722800656) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 8265123242996786741326) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639378441600868458) (lf 115461539594322) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11745222791) (lf 3244397) (lf 9002902924058358759484) (lf 11745222791)) (node (lf 26941189349415) (lf 13825064984) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 846753702135431180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 74774038839304) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408773) (lf 117658683621400) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 8265069178910537269288) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 115461539381284) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 945832894810177548) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 14228652116) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1098983324385181746) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 103358119936036) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 115454224236580) (lf 155653)) (node (lf 103914386137229) (lf 1572899) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 1572984) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 891817741928415288) (lf 1892581) (lf 1892581))) (node (node (lf 79790579942186610048679940) (lf 3424585) (lf 945859281344233520) (lf 79790579942186610048679940)) (node (lf 56628540137479) (lf 100065222246416) (lf 56628540137479) (lf 56628540137479)) (node (lf 61028197556295) (lf 105012488036360) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 120953527591004) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 3441009) (lf 8117477227315245695044) (lf 9346855575561)) (node (lf 61026049810471) (lf 983064) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 909832137485139980) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 6936804508817045258248) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 131954482479128) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 7822257252446690033710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 7248535588) (lf 138003407790235) (lf 138003407790235)) (node (lf 909375) (lf 81367081975828) (lf 909375) (lf 909375)))) (node (node (node (lf 1597579) (lf 3162407) (lf 990899676335603748) (lf 1597579)) (node (lf 188431) (lf 123158389325896) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 131954281218160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 990896933999181884) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033271307) (lf 3244369) (lf 936859778536783920) (lf 5033271307)) (node (lf 1384489) (lf 981863889644355600) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 74771018842120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946257) (lf 666607514862911496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059465) (lf 3187075) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369155862660497424) (lf 927847086824210460) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510330785989) (lf 860280997248581652) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693423836756623416) (lf 7748515291257270468616) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 84626873552489231146975240) (lf 878297596123529256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94902964506261946789871642) (lf 927837188803641390) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441861204) (lf 990883183862710310) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067577) (lf 846758097833033748) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 1098969576328527910) (lf 10000343173)) (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 119860592590926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 107759388057668) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 3473751) (lf 9002902918560800620594) (lf 15944059559947)) (node (lf 12416524455) (lf 105564390883352) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353743) (lf 891787499385962504) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 846751500763168776) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 878287698908119056) (lf 5570256915) (lf 5570256915)) (node (lf 12685090995) (lf 95668786282536) (lf 12685090995) (lf 12685090995)) (node (lf 12617996332616565440534) (lf 945860935041040404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298289549712696230074) (lf 6567707499954620760076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 105015306240048) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3227907) (lf 7305757411287486660628) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3326269) (lf 9002947950159027896362) (lf 10134560903)) (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 14630715482) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3473761) (lf 9002902921859335503928) (lf 5301739535)) (node (lf 102816082649227) (lf 117660629778456) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 76972189581324) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159701) (lf 8117333079141820743688) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182728842672787832836) (lf 107213658325016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 954855485617012776) (lf 31339772796967) (lf 31339772796967)) (node (lf 1835222) (lf 105015708942372) (lf 1835222) (lf 1835222)) (node (lf 141304224719037) (lf 936825693676109836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569869) (lf 981891933365026870) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980123837) (lf 8265123232001670463546) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 7248535600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440913) (lf 9002956945263654748180) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 1098976173398310948) (lf 77978150488493595035746308)) (node (lf 6936696433977169445004) (lf 113262785462350) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 1008919579114340430) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 990896933730746424) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 3195211) (lf 891820483057057840) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 105562780532752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 105014501302310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 134148204101727) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175837705) (lf 3539313) (lf 9002956971651933814852) (lf 26939175837705)) (node (lf 855780147877691534) (lf 1135026961187029016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 945832893937762316) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7748461248061741924360) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 954868685796442158) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 105014500917286) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 936830091722522644) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3424553) (lf 936859778536783908) (lf 1089541)) (node (lf 1319067) (lf 14631067738) (lf 1319067) (lf 1319067)) (node (lf 116561454579844) (lf 14227767368) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564517) (lf 1098983325056270396) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3195219) (lf 114356457701424) (lf 5033517067)) (node (lf 31339370061863) (lf 117657408552976) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434569) (lf 747672311309844488) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 7231790284410349322248) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114909770817673) (lf 3441021) (lf 114909770817673) (lf 114909770817673)) (node (lf 11289668611578869858322) (lf 105563586232348) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704470319253) (lf 860288693830090772) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 7453376393276635529224) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345598984) (lf 963877533915988008) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648939) (lf 12886392886) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 1098969576328912934) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034785) (lf 936830091722620948) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 7674674288259443916838) (lf 13221666949)) (node (lf 2214797329) (lf 1080977173353726030) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 138552290541646) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175128745) (lf 936857580520210502) (lf 16175128745) (lf 16175128745))) (node (node (lf 1206980094170578948) (lf 3440987) (lf 9003001997752602951730) (lf 1206980094170578948)) (node (lf 1400875) (lf 1008898681950502936) (lf 1400875) (lf 1400875)) (node (lf 131956429430990) (lf 945860934235734024) (lf 131956429430990) (lf 131956429430990)) (node (lf 7718199347) (lf 936823494652755976) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 105564056190992) (lf 12013707411) (lf 12013707411)) (node (lf 16443220147) (lf 8264961092519480180776) (lf 16443220147) (lf 16443220147)) (node (lf 16577650899) (lf 105013293449236) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558125) (lf 666609717912698892) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 107214061633582) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064114716) (lf 12886425658) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1826911) (lf 107764957872176) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8117414150532183326740) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 990889780730806320) (lf 13355835527)) (node (lf 1466531) (lf 105562780139536) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 138553498501216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 945870283775557712) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3162467) (lf 945857084065988664) (lf 5301985295)) (node (lf 12617859212) (lf 12885884952) (lf 12617859212) (lf 12617859212)) (node (lf 133605361361107) (lf 105012756086796) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681428) (lf 846751500763267080) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981046451145187332) (lf 12885188632) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407757334) (lf 1134999473396187176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 107758515421220) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 9002812825677532119052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280076) (lf 1135014320695902262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 117660629778504) (lf 16980091037) (lf 16980091037)) (node (lf 15101304993) (lf 882810542271004722) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 828753594659684388) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 945857082320945188) (lf 1335429)) (node (lf 8117414155484147122316) (lf 123158390112352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 116561118429268) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1098983324787834936) (lf 1892515) (lf 1892515))) (node (node (lf 79174032212100) (lf 3342667) (lf 990899676335603760) (lf 79174032212100)) (node (lf 100616656707719) (lf 963875883037933584) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 115461539487826) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194287) (lf 6936606350433440595976) (lf 16175194287) (lf 16175194287))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 9003002008747719229510) (lf 82208726765350394861289480)) (node (lf 8781505959233624260750) (lf 6862972507520915324956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 105012756578316) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 7231970428395444469768) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 13087506460) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 105564794191918) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555816989) (lf 882810541465698342) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 747678905225494548) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 1098992666072973348) (lf 4630585349)) (node (lf 1269911) (lf 16107044899) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 16107044936) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3342675) (lf 1098993765584617520) (lf 13624254603)) (node (lf 26940786647049) (lf 9664659472) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434513) (lf 801715506838388744) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132188794928) (lf 8117233999950018412552) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 936836693155233932) (lf 3383707) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12282388627) (lf 1008892084880998428) (lf 12282388627) (lf 12282388627)) (node (lf 16443416773) (lf 882810540257738772) (lf 16443416773) (lf 16443416773)) (node (lf 16980599027) (lf 909801898767892488) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 107213658980392) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 1080969475899916342) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733455517) (lf 882798991828877354) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050817) (lf 1098959680723877908) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 828755793683021866) (lf 2617319431)) (node (lf 12953329821) (lf 1080981571400237142) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 131955623329876) (lf 44535120453701) (lf 44535120453701)) (node (lf 131956832239784) (lf 990900776048754758) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 9731940485) (lf 3244381) (lf 7453367412465659838520) (lf 9731940485)) (node (lf 10994736874783047434250) (lf 100060390408216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069898670224) (lf 990866691188293640) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443662515) (lf 747672308155727880) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 963877532305375248) (lf 12013756563) (lf 12013756563)) (node (lf 16443187349) (lf 927847087629516840) (lf 16443187349) (lf 16443187349)) (node (lf 16577650839) (lf 105014500835364) (lf 16577650839) (lf 16577650839)) (node (lf 68727329235005) (lf 882782497342259212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944730714125) (lf 105565330628662) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548475) (lf 1080969476168351802) (lf 1548475) (lf 1548475)) (node (lf 778319) (lf 111063492804656) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 8117450179329202356244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 909828284765110320) (lf 7305658333200028598407)) (node (lf 10773348921001831055364) (lf 864783497095872528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173398212802) (lf 8043735292514105196622) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 1098992671106433104) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3342691) (lf 882808888305942588) (lf 13892722831)) (node (lf 12617859212) (lf 119852807815192) (lf 12617859212) (lf 12617859212)) (node (lf 133605092909203) (lf 860288693293219852) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 936823494652854280) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 1335320) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 131952670539816) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 111057050353700) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 882782500026875916) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 963877535123947578) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 12885885000) (lf 516151) (lf 516151)) (node (lf 9445746397716005126304) (lf 945860937054306354) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375385) (lf 93461709930532) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 990895278289027108) (lf 1335431)) (node (lf 778273) (lf 1335368) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1135024766727454806) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 891817742196850748) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3490127) (lf 945864778902454320) (lf 1138699)) (node (lf 8486322024707362447522) (lf 105562780925968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532684431) (lf 630578720997998600) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 630578721870413832) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 9003002015344788996178) (lf 82209907429036952849072136)) (node (lf 62125695639569) (lf 100066027552796) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832804051) (lf 105013292859412) (lf 14832804051) (lf 14832804051)) (node (lf 70926621122617) (lf 8117414143935113560072) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 18143619751945) (lf 1008913529384468508) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 123156980039726) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 936839988334166054) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 6936741465019331723284) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 882796790993518630) (lf 2483200005)) (node (lf 1237135) (lf 983075) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 1008926169741606984) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2023655) (lf 945863680263340100) (lf 2023655) (lf 2023655))) (node (node (lf 13624369291) (lf 3539285) (lf 828760195219259442) (lf 13624369291)) (node (lf 10920724715757726105608) (lf 981870486713761816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 62128917192721) (lf 846751503112175624) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 765686706262540296) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 10469965852) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 909832138022010900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315739) (lf 9003001974662858768392) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 105564793585699) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 100063611781174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 105014769844266) (lf 139103322218653) (lf 139103322218653)) (node (lf 1157563658807279808) (lf 6936804515414115024916) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 9002812842170206535722) (lf 4764917767)) (node (lf 15101075617) (lf 1135026965952036954) (lf 15101075617) (lf 15101075617)) (node (lf 1477224663142154308) (lf 131955757547606) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1925227) (lf 1098987168514957382) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3318163) (lf 882806689282687032) (lf 1171471)) (node (lf 15772016811) (lf 12885491736) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222141603906) (lf 1098953083654496264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 8117315064743311228936) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 1220629) (lf 1220629)) (node (lf 134152768077972) (lf 1080969474960392232) (lf 134152768077972) (lf 134152768077972)) (node (lf 15034138836) (lf 12818186276) (lf 15034138836) (lf 15034138836)) (node (lf 114852675792886373586534460) (lf 1098955282677268492) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129505521685) (lf 13087719478) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581245) (lf 123157785346106) (lf 1581245) (lf 1581245)) (node (lf 1827023) (lf 115455096930352) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 909808495837659156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 101162317971504) (lf 22541666230281)) (node (lf 56628540153895) (lf 8264898028930557345808) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 8043744303011894837332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441399517284) (lf 115455969452114) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13892706439) (lf 3260781) (lf 8117477222917199183932) (lf 13892706439)) (node (lf 26941189349391) (lf 14227767320) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929188018558074372242) (lf 882810539720867852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 1098953083654111240) (lf 16443547861) (lf 16443547861))) (node (node (lf 954848892909928580) (lf 117660831105048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 864791195690647598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 115455096930340) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007711) (lf 9002956940865608237068) (lf 1007711) (lf 1007711))) (node (node (lf 103914654638229) (lf 107214866939962) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 14362869846) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 1098976173398679602) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 107756703318052) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90119) (lf 3473693) (lf 120952453464100) (lf 90119)) (node (lf 121506572181645) (lf 1573027) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 16913006716) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925349) (lf 891813887665029176) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3457353) (lf 990895278289027120) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 864793392700669968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 43435743043599) (lf 105012756471820) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1098999268176199772) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175854093) (lf 3457393) (lf 9002920942854914785348) (lf 26939175854093)) (node (lf 91277957943849737030778894) (lf 16912449560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045651) (lf 909804096918732812) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 7231952413996934955016) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 13087211544) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 105564793798702) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 134153237332004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 828743699055018004) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3211559) (lf 107759387836452) (lf 1335443)) (node (lf 778263) (lf 13826023502) (lf 778263) (lf 778263)) (node (lf 97926681115941660810297348) (lf 1135039060378615920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 990895278490615868) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3293521) (lf 1098989367538040880) (lf 2885804043)) (node (lf 26940786663461) (lf 1134986279256653840) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092016033906830) (lf 105012487553032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 6567707497755597504520) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369155862660448272) (lf 954868684588482588) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 134705007206611) (lf 105013292957716) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756607032) (lf 8117450172732132589576) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10330320810210796666888) (lf 878301994170105896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550665754) (lf 864793395250806838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 105014501408806) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067569) (lf 882786895388868628) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 9002812839971183280166) (lf 13221568645)) (node (lf 2214830105) (lf 963883583041880142) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 123159127523406) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1098986074036666436) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559941) (lf 3539287) (lf 9002920932959310135346) (lf 15944059559941)) (node (lf 11342766217) (lf 92363808899096) (lf 11342766217) (lf 11342766217)) (node (lf 123709085573265) (lf 909801897895477256) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986896947) (lf 882780298319003656) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 5570453523) (lf 5570453523)) (node (lf 12416606357) (lf 864791195287994408) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248672278) (lf 945837291984273428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 12214796342) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 105015708942384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260675) (lf 7453331363877431509012) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 828760191729549360) (lf 11208302727)) (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 138553095848026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 111063493083210) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239499) (lf 3490145) (lf 909828287046959160) (lf 3154239499)) (node (lf 129205167055019) (lf 119859653066776) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 860278797688422412) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 765686710691774472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187346) (lf 107214061027352) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 30239992635415) (lf 981877083783888936) (lf 30239992635415) (lf 30239992635415)) (node (lf 1835220) (lf 105015977410596) (lf 1835220) (lf 1835220)) (node (lf 139104664395965) (lf 945832893065068556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85835946946058649289785356) (lf 1008913531129298998) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 1572936) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450596896) (lf 134153237332016) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3457297) (lf 9003001981259928535060) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 882806686598234148) (lf 1106053)) (node (lf 8117288054694580748428) (lf 117660831973462) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 113262583545934) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 990893079467360312) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454791) (lf 3244363) (lf 909834881834975280) (lf 92918464454791)) (node (lf 100617059377319) (lf 12886081552) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 12818571312) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 3178869) (lf 990899677409542212) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 1135030259721961496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 990868890009985036) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 8117396129536604045320) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 878301993364799516) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 963875885051199534) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 860285396503117862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 945837291111481364) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3457321) (lf 111057922768932) (lf 872488965)) (node (lf 1319063) (lf 14631329882) (lf 1319063) (lf 1319063)) (node (lf 125357547602052) (lf 14362001480) (lf 125357547602052) (lf 125357547602052)) (node (lf 6778560549) (lf 891820491177246788) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3227987) (lf 1098992666072973360) (lf 9597722763)) (node (lf 26940786663433) (lf 119856431841296) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523123217) (lf 105012487651336) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323242064) (lf 7305577260705321746440) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 720655664502898824) (lf 3506557) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 1135012669683630108) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832804037) (lf 846758098034458644) (lf 14832804037) (lf 14832804037)) (node (lf 8389615675) (lf 8117459179931387346952) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345582600) (lf 981891932425502760) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648923) (lf 954868686333313078) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 105014769352746) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 945837291111579668) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 882786900221427845) (lf 3326259) (lf 828753598149492774) (lf 882786900221427845)) (node (lf 6509830169) (lf 113262784872526) (lf 6509830169) (lf 6509830169)) (node (lf 963883583311200390) (lf 117661971955796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175112361) (lf 945864786217418822) (lf 16175112361) (lf 16175112361))) (node (node (lf 1206980094371930116) (lf 3490139) (lf 1098976173398786098) (lf 1206980094371930116)) (node (lf 32438747488267) (lf 105564793585688) (lf 32438747488267) (lf 32438747488267)) (node (lf 123159329751184) (lf 945830694914506760) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577896691) (lf 990866690986508296) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 107215269789712) (lf 14161191059) (lf 14161191059)) (node (lf 16443138197) (lf 864793394311282728) (lf 16443138197) (lf 16443138197)) (node (lf 14430134423) (lf 81371108990996) (lf 14430134423) (lf 14430134423)) (node (lf 70926889492541) (lf 9002677717688710758412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698373275) (lf 878304194132918326) (lf 14698373275) (lf 14698373275)) (node (lf 173731159187484) (lf 927847088837476410) (lf 173731159187484) (lf 173731159187484)) (node (lf 794719) (lf 107758515421232) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 846758101054357524) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1098976173398310960) (lf 11208417415)) (node (lf 1315073083908046852) (lf 9663873040) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 99740291233317385788735498) (lf 16107110512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 945870277333106768) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3228003) (lf 7305793462074738245692) (lf 9731956875)) (node (lf 1540266) (lf 138551351017496) (lf 1540266) (lf 1540266)) (node (lf 120410819158163) (lf 76972189679628) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 882780298319101960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312403) (lf 12886237208) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 113260972589096) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 108864469516324) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606779068) (lf 7231952416195958210572) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736230924) (lf 105565599850554) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 119859653066824) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 882803389875388466) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 882796790993436708) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 990893079265738788) (lf 1597573)) (node (lf 8117414157133615890572) (lf 12886237304) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 1135023667215827028) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1098979471933562936) (lf 1990891) (lf 1990891))) (node (node (lf 92368171745412) (lf 3359055) (lf 107759387836464) (lf 92368171745412)) (node (lf 127005875314855) (lf 981890281547448336) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 120959097626716) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 7231754255613330292744) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 8117513262709334491216) (lf 82209907356971112272592904)) (node (lf 26941189333009) (lf 864786796436111388) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 76973062479884) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 7305757404690416893960) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 927848736091652124) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526441) (lf 1135012670891589678) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 882796792805621798) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 6936723450620822208532) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 990907372917112868) (lf 1409392645)) (node (lf 1269903) (lf 16107462768) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 983112) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 936856487451033668) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3375445) (lf 120953527566384) (lf 11476787339)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192777) (lf 860288693024784392) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 666607518889443336) (lf 16175194321) (lf 16175194321))) (node (node (lf 936836693155233928) (lf 3408255) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16308953267) (lf 119857237147676) (lf 16308953267) (lf 16308953267)) (node (lf 14295802005) (lf 882786897200971796) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 8117504215927661133832) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 105565331062838) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 909832139498405930) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952545) (lf 6936777493816350752788) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 882798990016774186) (lf 4764803079)) (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 14228062292) (lf 40136939708425) (lf 40136939708425)) (node (lf 15436906664) (lf 108864469827654) (lf 15436906664) (lf 15436906664))) (node (node (lf 10537279629) (lf 3277149) (lf 7674728341350577111096) (lf 10537279629)) (node (lf 10994736881380117200906) (lf 12214255640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131956429430928) (lf 105012488142856) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 14161240211) (lf 14161240211)) (node (lf 16443220117) (lf 963875884648546344) (lf 16443220117) (lf 16443220117)) (node (lf 135804116164807) (lf 91265840758820) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 945832893064970252) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025429) (lf 107215270101046) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091067) (lf 105565599498298) (lf 16980091067) (lf 16980091067)) (node (lf 1843423) (lf 114362027737136) (lf 1843423) (lf 1843423)) (node (lf 3260681) (lf 882786898073387028) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3162439) (lf 936849882931986480) (lf 1122313)) (node (lf 1315106069256880132) (lf 92368640737296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981897982089117834) (lf 8043744299713359953998) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408036) (lf 990907379560972370) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222795) (lf 3178861) (lf 9002893916859104002108) (lf 11745222795)) (node (lf 1540236) (lf 8053653528) (lf 1540236) (lf 1540236)) (node (lf 133605361344659) (lf 828739303625916428) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662549) (lf 945830694041813000) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 1597464) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 11275272232) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 114362027737124) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 8117504218126684389388) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186381) (lf 981891933633462330) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 138551351017544) (lf 516143) (lf 516143)) (node (lf 843877) (lf 990896933328093234) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 97859890708516) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 103361341259812) (lf 1597575)) (node (lf 221207) (lf 1597512) (lf 221207) (lf 221207)) (node (lf 46734143692805) (lf 1135026965750710362) (lf 46734143692805) (lf 46734143692805)) (node (lf 1597603) (lf 891816086688284732) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3539279) (lf 990900775847247920) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 1135012668878323728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297862) (lf 666607515869544456) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 9002641686692668473352) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 1098993765584830546) (lf 82209907429036952849055752)) (node (lf 1369121227842846736) (lf 864793393505976348) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14295916741) (lf 81370236092436) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756623476) (lf 846751503984590856) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 31338296188949) (lf 1080971123422527516) (lf 31338296188949) (lf 31338296188949)) (node (lf 67624059232307) (lf 131953073193006) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555767837) (lf 945860936248999974) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 9002776801278559600660) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 891803990382477350) (lf 4630683653)) (node (lf 1564823) (lf 1335416) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 1135030259721961544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892551) (lf 990899682979577924) (lf 1892551) (lf 1892551))) (node (node (lf 13624500363) (lf 3359063) (lf 9002839868166017318962) (lf 13624500363)) (node (lf 10920724719606218145800) (lf 1008892084880637976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12396716473473078771784) (lf 882810539452432392) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986913395) (lf 74770012209160) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 138548935098396) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 909808494965243924) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1098953083654602760) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 105564793757742) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 116560447045686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 93465736896554) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 7231952420594004721684) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 7453313361573549899818) (lf 4765048839)) (node (lf 1008911880453062800) (lf 1080987068958376032) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12101424440460528091144) (lf 14362280022) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449976939) (lf 936859779543466058) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973579) (lf 3375457) (lf 9002893914660080746552) (lf 1140973579)) (node (lf 12550758539) (lf 1572888) (lf 12550758539) (lf 12550758539)) (node (lf 102157552558725185994768402) (lf 860268902083624972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 9002758780282980319240) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 107212048367632) (lf 15944596496403) (lf 15944596496403)) (node (lf 134153036513428) (lf 105564391538728) (lf 134153036513428) (lf 134153036513428)) (node (lf 15034138836) (lf 6375735332) (lf 15034138836) (lf 15034138836)) (node (lf 139105067245789) (lf 828739301008605196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 927848737836482614) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 131953878499386) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 120959097602096) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 9002920916466635718676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 1098979471933243440) (lf 40133852274697)) (node (lf 30239724199943) (lf 864786795630805008) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868452) (lf 1098993770618060882) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13892968591) (lf 3342701) (lf 8117504244514963456060) (lf 13892968591)) (node (lf 26941189316623) (lf 14630469656) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206032956583854226) (lf 882782499154460684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135041812513980628) (lf 6789203534629336137736) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 119859854393368) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 100067235512366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 120959097602084) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 9003001976861882023948) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 1135014320964337722) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 14631305306) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 860290895269298232) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 108856349163556) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p36329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1132227c417089d11e620c847888f7106423d44ff883613fa201c3f9080510161fc840488030fe4200458f8bb2163a2c5c5d90b1516262ec85888b1b17642c645f58bae17d230fc61f246d0f9e12a83e6a2ff0ff48bf52718096224a1bac26906e947b60a0832f23da05aa937c13700d60a7a936c1a924d7238c3fcc91f0ff149a68058751200d203e407822aa4cf00fc213482d923e20b2429c91f10a54996377842724c721cc48a52438282490a930c255080d497e3f88914a4bb01ac14f925b81f603dc0154427881a109a27ec41b09f949661ff80f322b9495e0da81eaa213143c8845255839a494e0778242a4a3092c47581eb101721a4405524f837a1ccc26d8570a49b1cec1de50259f1e408c7c585092049179e2e785e68863011c218524b8c82195a924c6910d1e1882923c8e3123b247c48e52458b9e092c2cf85e2968f4914562838d168d49161c7838b15a53a5606b82149d1f3a5492281e303ca3a3a922ceb503be3a6a78ec6410ca53a567558e9503c23c7288ecfe72222143488e5243881a00fc0b4920f084d13f636f84fca46b48d457652418f621daa91fd0991f6a143485a44fd82b213f291ec9b5130e01f44af523b967a167c6355239883219c431052378c26007c15043bf87f60efa41cc867107148d65af8389176d48ce0a784fea463005c00f8092a45f006c049522d80ce0a82915c6490c8a1e82197c267065d2e5618d8b94a453106c0a784fca06f1cec1df4f8fa06e3e3c2828f90a06f144c2869036a36f1ec48db5227883613f23ecc8dd0fb148960228096a447105c31f8450a44309a4320829c87830fec1e0521f84a6035c09a431387fe0c4a90ec3f904aa100234ec30f0d331a7434c862088471034211521b84ca028c16b44098f76102290cc03b2429485e13280ad05ad4856313842890e723744395213828600f4287917322d605a23f8c8dd0fe1484620681e122ee46c4907c8750fe7219c3f9520d9e723cf42858f26a26b192c89a44a38bae131c07a84a2a4170fe43dd825d0809482625e87af0d12481e4728909120e1aca902c7bb04ba101a901c0f302690f9e1f392018f6a101a8ffc5cf0f5e12f42f251fd84b2101a3b9c0d701a61dcc035802aa3f710343138424a3f3043c55851f78c4a00cc8c651f5814646628f9c6250ea619f28f8c6290cca0994051827705aa47be4198818a3db04e43f551eb84b6474a422c0ad05a904e64928844826704e41188132a3d30c6453f5027a04e18b43149112a04f409c31290289fdf0ad41578feea3cf3ff4155903ca3cb0564280436b87ea0daa8f1c7d510d9478601a8424a3bf0dbc89a433f805644dc19f8380a3bb02d423b483b926a20ea8edcf8505563e528ecc8e1100724ac40151d78e6e1cd431051d584b2474e0798136a3a3400c82082ab1de90a7e134829ea39f02d423c513584d244d28e6c3f90811472e31886528b6f1ce42db876ea39306dc2b951c78d120c6435951538bba03fc8a951c5816a11ea8e1c73d09da162a8e0c3ef0ee1239e47488e6a37f096409b51bd809246ee8aa802aa3731ccc0de83a6a36f1a3c3d051b58bb20fec3a187a0885f013421751b384ba102210bc259025d085610a822d042d464e30191930cf946c628b814102d5110e31c805f088546be15591ada25a46ae04391a990361f5649387d4a34f1a5435d51a58252036a13ac261103209d28d1c7b10ed1468633d919f91f620728cec8bf126a1fd28cdc7510cf94666017810f0191465e3e0886aa32b182c3028450a32723dc49288eca3231d4428a86f084ef098401c8276a31f198c33c518d84c209da8c5c6650cf1462621291878cfa461643788fb923223ea8c1c7530de146060e9817c8f931f2448986f0a2ff1c640ca83809117222c492886aa2fb1a8c268517b9116249440c4273807609943178272a2f304a404a51778c5600fc28b8428a2eb143c0a1816aa2e718b413b5171849608ac2f1880d126a237a8b7c4130d86050c271516d82d645ae40f87ef92021fba3eec88b124a1f728b4c1870e0e459e0d691658e4a458e3fe88e91241458634986baa2bf08c411783130f320e0a8aec6950625456e1fa81850e120db4392915790a224d448d409b8e72162a04cc09b001e026233fc41922ad0dd632082c506ea01bc150467b8cfe17e433d51598cc619f28abc671017e11e28aac14b0292090a8a9c69f094545461ff869f06250c461ff8310a24b177434f84a68ee707c40fd80d30486052489247718ee21e243b9512584d2036c01581f103f644928a7c5dd094521fe46e887ea29b1e1c3598933126a240a43bc92511151f063e088769067249441948b18f86223243cc7c91161212e3e4884a8f871f0c43c514b882a14dc2164827904e249c42351498f9a20da8a3c67d228b222c49288f6a287249c4134893882a18cc217430d87fe0c323e6c7cd1125450620a8430904b2494412513f882a10ba89ec849106b246441a513b91ca1f9e48487e6a273063c0c9802aa26f06440c6802a880f0fe4203513580e60a82899c08f012200aa898c7910f1a0b6c188478f8f1e1e3420b8419094d44be134801f0c260a8a896c26104e544ae61984bd154144a625b84ad188d449e035912580de090a219c04b0865448e8919125005e00cc7a05125a2463a8401c8e8ea24700c401b803d1d21) (ReplayFast.packedGroup 6 0x1e4c3b753078f661cec3b753058e221e8236cc6d90f414c0e12a93018f72101a97fc78d06254bae0e192ea8f9b11ac3e68812a5fb01a404a52fb8cde0ba297cc7390b5e1dba97bc7bf25eb20648c652f3910a1182978c24925de1c361e3870ca5df16843d485e4a5db0b643c4878d078208dc95e520986364822975c2d925d34af43ca83c0a5cf06d4972c72f07514b8e3db85f4a5c3221c47252df9186152296ec07f02391ad606e82210d694b6e128807f25b3179c93581aca5af012c21652d58ff21f92969c1b503da200c47085e0a5a3208c43a52cfa276179a966c09101aa04ca965d13707054b26076848ca58f1d0c2c752c584f20db28c8c1630351244e06a80d100551c3639781b507e616843d4824b0b9e237c47088591006244c1d483a703d607b43ad87592322028c33286c5028219e447b88330272205c16a832f0e1a1a2c47752c38272205c197870d0d0a23ba960c04901b54afe0788136a57b0b6418852bb900a1fe40d449318eb6202e4058930a57306f439983a8a56f06f42b952b585d20bc2959c2cd05e14ac6079921ea55f019c14f52ad8c820a7a955c2570b7a17d2954c1c50b194a9e343848aa54b192c2294131846e04c2951c1b70b361cb42b952a18c524a7e13b929da33e19f294dc1cf0e861632468c16303d51dde0d387ff11a11ad61d482cd06211ac635a87770d614a6647385e6a52f47640f6529581e64a22949c6310cad4a4639c858c8fef200c3fb528f886e1182946c4db0ae1484e909811ca51703cc16c92898d2a0c42943c69f06214a162ad8452a50718fc32b52819dde3bf428b8ea4a4ff18cc215527d823a484c359527b90f221c293cc91311c149de89d811c88130fe4204526591de237a92ec0e3023949563e888dea49f09548e6523580c601941215215845623ca909c7e91219484634984a4a3d318ac93251e781ca04728f0c7a92393168493951b78a163e9a8d9c695061d46c61d491af90c223aa8cdc2cd075146463ac86250eb51dce0248772867f0ff419f51718b9e45c28c4c40d23111a761ff869ca2e700cc8d7515f84d249727f7cfef23cd178e3d685e2a2b718948c84b478c5a460a49fc625233524f61c6915a9277176492a49398ba2493a39bc737236d24de5a39234926b0c748f4492b84c2484a494c40d2429249e20691e0924b00fc90848458cce211248fc7b90d7524662e891c8921308cc8af48e98f6e46ca46ec03d22e5233e316918c90d300fc8d8432d84ce0cb2137c26104dd0b4e13282d285af099416b42d584ca0b52237c41108dd17962e785e4887b103c21e436d87ea0db2146c26305190a2613182888517098c145428784c60a1a235c41108d50c1e1fb830684e3098413842d184ca0b42198c267066110962068424884310342104429881a10a2270c41309c110fe207843e8883103c2204445881e111226ec41309b9139620984e489bf104c26f456f8ba215ba2b9c5d10ae5122e2ea848a901b21a4406486190d2218242bc86910ad1ffe43487fe8fd321a43f4422b91d208aa45dc8e9117520264748808913b23a444e486791d2233a3fec8e90ff90036433800c90cb219c432482390ce208a3edc8670fb5213e433884e8f9723743e548d991ba2362453c8dd114d1f8646e87e09167237445947cf92121f3a483c909120d226e484889a910f2424443482f921220ba461c91f1185221648f8884922724ac49448cb9256232a45cc92b1171216e495885a91df24d447747d1926a1f42464c935119122fe49a88be912f24d444b4859926a2162428c93510a12406480891291af240446b48639202218a46ac91911a9229648c88a4911f24644474841923221023efc9190fbd228e49388a2907f249c41f4817924a205a3dfc9250f7d22ae49288aa8f0f24ec3c34933927e1e1a47ac9370f0d23ce49e878691e324e43c348ef92661e1a301c8f10c0523b64778602902f23b4301481591ea180a409c8f30c0508ae40a822a9023204c115480d902e08aa3e9c81104551f46406822a80c31f4403047cf8fa60182006c7cf00191f2e3e5800c8f8f1f1c00647c58f8a00323dfc7bf001949d6026853b22810eae1f983aa874b0fcc1d243a787e60e9a1d4c3f3075115c62e885708a8f174c2a345458ba615122a4c5d30a9112262ea8488891b17542464469882211a2236c41108d9119e208846689c7104c27152738b9e178a2f0c5cf0bc149361fd924c88631054218409b8bb2026a204c25d081148b6134922c88671054219523984d648e281bc3fb206d48ce20d9232a3bf192c8ef51ff84a247fa90bc667242d477620c91dca3cb1b7c8f251c5883247128bbc40d22ed09de3148276a32b01a48ca51b987e646e28e7c419239d110e2078442885f105421751c38bb2470a8aec3ff22b948de025913ea29701348a5430f87fe0c3a18ac3ff0629129e2ee84a68b0f17642c3442d882a10b2215c415085511f620c847c88ef106423b4475883211d2250c5dd0941127e2ee849e894b1774252437f87fa0dfa1c1c3fd07050e161fe838489f3106c27c43c387f60f0a1dec3fb07790eee1fd83ba854309a4150429d84d20a72151c2690545140620d850089f7106c27d4453882e114a2acc5db0ab10df61fe837c87030ff41c0513181ee44c21a1c26d06850ba613582e888a3105c228444d882e)) (q (ReplayFast.packedGroup 6 0xd0c35e8d55069e36ac31683471b22364c3cb879107f2369c3b5875317724a7c40f89010dd60e34577529f9aaa36ac31693ed04e146966cc929f1aa936663328d991b150e7e1cf83fd07f246941648398a7e723ec33b51a59b1a35546d386291b260e7c0228d91056609c440e88fb05ee0bbc0598d990cfa19e43ab86ad1b46366c10391a4a6b71f7c0644cab8006001416b913d06610e7e1cf8d8c8d5730941c68bb4873f355465580331b2632341fd824107e208cc1fe83ff07f20ad4137881d10821aac673812f021a2a1c5418a7f064e0e7c3448a6d153a1c249ca87ab26b51aae35582eea7e3132409b46ab9b2635546558033056a09bc40e88fb07f60ffc1fc80b31b4e0ba43148d990c1e181c35593f327e22d3a9f9c6770d46194a9f8c3f9078e1d5c58882071b451aae6aa8da70c5232ac01982b504de207447d8d930f2e1e441fe83f905960d546d5876b0ea62bbc6148bb90cee1aac49e53efa4e236529f6cd931b2236ac3cb879107fa0fe46d3876b0ea62ee41c48aeea7d7028c06653e98bd2172a6ccc3fb07fe197433182e9017e36629f3c66524351f7e3ef881ca2d700f40b4916b22594f962a59228a7c7152c9f0c63f08a54f7e366814709c110c631a853508614f762158d94a7b7463437793d99202207a9ebc047227d4f5636286eea7a744ec9c85211899248429e8c3f30e5e23ba9e7c61108a213d29e6c26b04d20c3a27ac4f50ab11b6636e86d8a79717a426753c9867a056c369835ca68300ac92d9340a78f18d491b53c58f6e096c26585f4a7870c4418982dd052618829e0c7070e3d4efe34484bb06361aca9dec707030e15229aec25101ca4d742f353bba35244b29dcc055006a02248f18422a76f073c3a1858aa4f31ea493c530d849e01fc25c930ca76b03bc078802aa76706d439783a6a69b09749a653a58e2e0e129d1c24911be23943e887e703aa045a9cdc3e3080d4e4612884b90bcd196e12c80f30cb64e8c18852e78b4207b22a3c1870e0e151a32dc259270e22f407982cd274a09e432d80d705d64c6c902840708021e8c1c88c6b27222ce45ee8bc316020f1c973939510a621729c8d39b161d3c7e80f8f1f056a42228eac85b11e9196e9c8824b03a647549c382cd018622f498d93830cb62c1a9d8c3290dc60d7a32dc65b15b54e468ea938701ae2aea9c0c25927214d8e3178426a3ab47549c09387059a030c06b931b26c62cf29d6c52302f94d8e9b1824f17c2196e0da83c70cb524c61e389308cb7196c97351d584b24e449ce93810f52093c12c80f3274a09e41668387072247549d6825901e64e9418592bca75f0f7442551d5849e06149ca885511ce1ff42f381ad095201dc8ea53ada75a2ea41e38b1ca757238c472891d120e4eac39253ad963a1ea42d0927311be21649738ba8a7571dfc357539d81ae4e1a9c0d38127394ea69ca885790ae23aa9c0c2590f464e029cec25901e64e9413c939d07224e429d3d13700560cd41c053a586264e8e3c69380a7430ce41df539da72e03cc12c83dd080e1e3418993a1226a4dd498088bd18e64e7462684b118e14e8645e84a9273a31ca9cfc5210ab14e7612785e711c6214c9ca8bc8900f241c40351bd816609ac8de539b927a2f2a9cbc259272d4e6612581b70b2a4a5e94b9272a72f0e5c9c85389871a4e228d8c72f23614e561c6818527271c241b6539187ba100295bc91b036a0f1c39792b6a71f06542ac4ac18b262b029c6c24f03594e2e3838720a71306149be538787ba0bda0a9c15702a6090a9c2c4e70ac94e0e58385a115754e061ee8406a6ff004400c8096a6fb1eb496cc24f25b122f61f09200916f146c45b88bd11921ffc2b8821f034d4dee1fd81c304854de62d885f4a6ef1e2435d531380fe4c4a18ac28f06294dd634f80ff09494ade42c83a890131ccc95b465b901207b232cc6590c0a196a9b9c0e5049212cc9779371a276046a14cc0fb05320c4a988d31102354b3e12892cf023949562e7818724aa179a9a9c69f26a54dbe186936d847a0e129b5c07f03594da626885f4a5771ff442a41efa57607ba9b3c80903d54d9663593638b422cf29b0c04501294d7e0c6837ca6bb122c44d88e4a4f349cc93c8758a6b7215c4994ba581ca038c5d253598a0214f29abd25b06254d5620d84190b114d4e07f8312a6a3089408e47f78fee079a96fd2df1131227e406889ea69f0724121534d8f7617d29a5c7890f1a16349a4c237229d4cee1ca91cd0f161e3499d48099012217a498c1b50e5e24c40f653478ff21f4a9a2c80b0eb14d0e18e807d24ed4d0616d8310a67f0fcc42c87d1074e05fc1948380a67b08dc2c6533b851e0c4c11e8382a6370f4c98d533985b24a1e07f9286a66f10a47fe53358f2e1dba999c25725c54cc6022923500554cbe93c9272a65b08dc09b532b808e10b2994c24702c606bc3fb81e8a617092c0b1930b2489084e0e285b104254c9e0e783bea64b03743e8532382c607a2990c8cb11c14c7e9688426a5571ecc955531d8f62469a98dd2ed05b2101c116823125d14c6645f88df0bcd212e3dc91fc838306fc0e091328f8f060c0c0832f10961f1a98bc15d03514b960da92e4a62b06fc0e0802aa5cb0f1c9725313830a06b2900c259240122263f48888a6231f9c408530f810249f2986c5e7261749ac0d753098f16) (q (ReplayFast.packedGroup 6 0x39fa432c0410c5e44b441087d90a262194286850328c2515c5e0820b06b15186666944d86b20d74a08c6310ece339a5e0d457010a040c06d48659ca6334c22b94388faf0ff41ff9221058e0b1415294031ade329c68e8d8708ae00d40d0863128721f5c3f7886502d2140c289850d1afe35ec9fa86d3282121960a081431ac24fd46bd455fa8420ff41ff864105460064028800f24420a9416282c72806157c432862b178235bc6538d1d08ae00d40d085172872478c2134bc18c561b8c020912d104221cc5e0944d034234e422b84270a1635149fa835c978318ac020912d10421f643f88bc102060214650851702d205040a18cb327ea33325e0c62b008244b441087d90fe22f04a26cca10a2e5182727c1d301b52f06044945708ae036c69c81d30a2e05b2432cd6b197e373469a862d0066068489688210fe21f640428103021a33f406d81d31256059471d814127ea37b22afc6e328420ff41ff86410546006c00c8051001e488415282c5058e500c11f879b10ca38bc6b58cbf1b9a18b4019912d10421f645e08e4f010e116471b85330bd2157ca2685589c9f040c0868cfd040e036a5e0c62d197e00cc896881f10c6240441087d900360064028800f1c7e393c5e080850206036c0e99464978338fc3168bc128c6519610294651c31518e0be850307fa0fe40be85231c761b0c377838d16352f0671f879704720ff40e9817d0a06148c71d858b0d861bbc378838d0b362f02727c62d197e00cc89688210fc2373467e810d0192028c0528db3283e38ca432c6e307fa0ffc32082a300360064028800f24420a9416282c7280618ac72788650a0614442858d7f19a6377c7298e770082115c9fa912d10421f640be808706b604341028d1090cb18aca30803528c6109ca2c88750206208c4329467225a35740868ce2a8cf036c0e98205225a359c6bf94658eaa0f3aa31c0350c56115ca2e8d6ea8c318ac653945f8082517689694559b1a2082727c3fd07fe1904151801b00a2003c91082a5058a0b1ca018e4f28aa516e103853302f9516601a9458a8ab18aca2a8d6f1aba329c671803508ae0434a2cc42723c6021aa2ac241046604bc31583f9008244b441087d910e6109ca2a945700fe14cc5495455881a326c90c8cd69c9f18ac37185030a1651540be820928b6010489688210fb2393ca2c8ccc9c9f0d6c9fa8d0b1bb6393c0868457010d515ea2b8088a8b735eca2cd3f506b5515e04284571ba2043468054558a06368aa10c3fd07fe48841628e0107fa0ffc91082c5058e32dc6b28041054a500c70284570c5e5082a29ccdf28663402a28ce8b0a223a0aa27c8530fa5226e44d88c4a89b4fd41ad820902f9134e2f484d2a897245c4118270a893051c3df544780825082a22c3fb07fa510e0a68342a88304a49b0538b830e4e2ca1fd163035150f618d8b8ca877240437752438a2e490aa1cc057011114b6369814f0a5a489aa15d42b08f150de4398928a86b4c7c896543380ae0684044543185d20bbaa17c0b305d150b610582eea85711fc220542981460322a13c129284b17a426b542387d61dbaa10d12d104221cc212541f87f60ffca0ec671017e0ba2a0cc6332831506e9ec915aa8330bf41fe83ff0c820a8c007913ea82f1fc40b554158cce11aaa07c31b17112f1ea078bc6a827183c23c541186b21d9c37f540f871a3012a06c1430d861382a05c65d239d46a68d48088a8131754076822aa2fb11fc081917ca80f22cc41054058f962082a01c3fd07fe5006325807305454ffe314918d233e45629fec09527f7006406d53f9808218bc9fbc42910ea4fbe411918ca7bb2064410881d10ee1f8447d846b019212d433c52758a66159a8bcc63324e934860528d209b57123c33f4da78092368e103817c9b3f15d48e24d998a96365603484529b2702b4333846c9b2318d42154d8f8bd2157a6c6c8730851362e03491789aab21543fe81a89a4320843f080cc991b207c48086ea873f0ff41ff83f916fa0e3456742fd9aaa0bf43148da685fb0e7c17e8d55007a463440e88fb1b4e366433e42fd9a4236ac6aa839f007a463441087f127f21d1c646816b05fa362c6c68d9303c614c46d14d8d869a363c36685211b3d362e1fd83fd07f22f445d783c70656364c1a68d8e991b0e7c6908c8d1b55339e36986fe991b140c31886ff0da6367c28693dc85fb34846d58d55073e00f48c6882110e61fc440c813927f20fe40b4816b1b2a0bf467381df1b260d4c1a68d911b1e0cbc1c6853118290bf62c885310186091c64683fb07e20ff41ff83f917a22e345d783c7036a06146c981ed05d620046c58d8d05fa1f426cac39f1aaa00f46d181e119ce10a49f74d219a4235541cf803d231a207c48088210fe236549fb86f09a431b146908d8ea7ef0e7c9fc83fd07f24fdc5d653f9828605046cf93f51b1d3656281851724fe36529fbcd55007a1bbc0b487a512794fd61fd83fd234b056436f83429b3718cc9eb4d2187f60ff435e86c3068605646cf439f9aaa34841cf83571b5618b41a891a519ce369c6aa8d911b1a0acc138881d11f636641ff83f90cf21ab46cd8b5317120b2c18d8129151d4696690839f1b4e36646aa83571b5618b413b91a5103a1d4447d8da30cf236343568d9b0a664fb62f48566a53f030c959439f873e363c1fd83fd029a) (ReplayFast.packedGroup 6 0x393a143c007050d24c60cf82fd126232446a08cde9c9f3544285945c9a8305941548041225a2074420838702ca09e41fe83f91a9a51a40b282a9020604a4693945b1a8132460b289310552040c0cf804127ea44b4410881d0fb221047278c9128de143466681291bb639b4a2d8e7aa8df0594020946e90cb04ec432546d8f3e1e445e04dff871a32dc1e38ba6996f1b8c9fa832907f60ff41fc838d174e2ebc0da853d0b2207b44008859074e4ecc36086f09923059402082a9225a208440f89010fe2206445593f5048208cc68581430a1a05ac6488d190d86138427186f10a7e166c2b28d110bd204d2648c34d05ed24c60cf82fd1262040c02093f51bfe51b46488cb7225a2084a35c87322ed381689688191156050c05486c30ba6138265bc34900824fd4a358e7e992301040b282791922382c65b850d01520154a2c8e1508ae18c4702863f28cd51b66ff804127ea5194705946b8a1a5172054c0a9225937fe6ff8d2ca8cb0b2471bc3fd07f20e626ffd3f51a8a0d246a886c30a1601046a6912d103e24045a383451a6124c60b282a71a4e059415389311bce0d246e3493182ca0a9c02093f5231a376c64780a8833f0bf49fa8165192633f471d8d35007a37fca32819f015244b438ec2a71b9902a6361850f0286104c0b2826307e22064410881f11561fc448084e109c645d40b486ef0de21c1c0c3872d0b3606dc12387a50e4a45a4490805510ce08ac3df80a90ae5067e361850f020600f40a18cfd02ca0fec1fe83f9055244b440c8821103e207445587f10fb2240442084e322ea05a472786ef0de2166c0cf8cbf071a1c740948ba71b9a38dca2d8930a8cb040c01e81651c8e0d2470082a9225a208440e87d91082393c65f81291b9a38dc721945b8d5a0c9a727c055034202126ffc03d27ea38ec0a1816507f60ff46e682a7225a208440f87f11202218c6ff8db305d602cca388e191c86181c30b83430026460c7238e4f0e8e036c0e9816b0a061bfa727ce4f079d460e28786c3230537fe0b28dcd054e00f49fa8e3b225a207c48088210fe2206445588330286098c3cf8241059a0bec4228e331bfe143c361892b22ea1bbc37884e109c6074c0db87470e0e061c2b4872d0b3615cc71f88cd0b8e230c8ee85e90a92382621a84a49bff391c1a682ee85fb511430b834b05fa33f4a3882ee85fb0d1c0b2804105fa245c411912d073f0a9c1548dc685fb0d2ca2286bd069e4fd417e8d0b1a3233e42858b471a290bf61a58347288a182430b86bd0c2205341a793f5065209b4024946b28da5194a3882fd0de20e7c6d8875528b636ea1cfc0410c1218440b2839f1bfe0aa4896881d1082194435194731b910e7e35e86f10092010430d86090c22059413188cf0eaa2064419947505f60e7c4228e0d1c12195c10380b52266036a1cfc16505f60e7aa3ac04928b6377a17ec04102ca0bf46e082a9225a207442086510d46379ca39c2fb064151c61fd83ff285d51969fa834f029a51b4020816528ca51be154945ca8db0124281946d0a060124a38546b80920d1c0a6834f27ea51ac281946f28e3142c2888da31ced51bea358503009251b673f85051b463a1aa35c04128d65172a32c347288a1af419482fd28ca1bbaa35c16505520aac65b5469859624daa33c2cb0cad51961a393f506520bf4a31c50b1c15362e0218d8aa8af123c26854539b66506617d8dcca80715ac2364e5784e2394e8cf867899570e746554e1d99d2507c6824deb80ce4d82458c8b108d5335e18d867899930c6c5674cc38da6489a65dc6310a6a45025e0c6bb0ca1157e0a191750de2166c27142fd9c2a0d3c6f5416585fa0ff41ff941924420b1ca10855f02ca514c5e08041006a329a5e0c3fd07fe4884163940307f22f046b78ca708ae2f9a5e0c62f07fa0ffc91082a5058e500c896882110e62f046e88caf08ae249a5e0c62f07fa0ffc91082a5225a2074420881f10c6208443987d907fa0ffc32082a3003201440079221054a500c6618cbb28ae2f04044820703a6081422b8e531c3a0f3c3ab8e569977207c431882110e60ff41ff9221058e32ea661c3fd07fe488416394631977336c1ab83fd07fe4884163940319861904151801b001e32ec2128455199214e40be856703a617a41e78cd70eae334aa31c3fd07fe1904151801b00a2003c91082a5058a500ca328e5b08ae021c213810d0a0634640be8207040a3a1c1ad850528c551961fe83ff0c824884152863128ca01fc32886a3064d51961fe83f917572eac1c68bf4a8a705942af83fd07fe1904151801b0032003c91082a5058e0fec6b58cbf1c8e00cc318834f1bda09bc40f88630a7205f40e983571c320f241e7839d0e8e36cc37f87d78c2e0ba20b2c55f28420ff41ff86410546006c00c8051001e488415282c5058e1f5c6b58cbf1b9a0594650c6291c851f563ea881b04dd05966b58d35034200cc89688210fe21f640428103021a33f406d81d307d205941ac88658286518a3ebc3fd07fe48841638233058a1904151801b0032014400782a5280608e43eb862f008221946508d391a4e115c89688210fb221cc04384270206044c08685031a82514c06d856707d217a41084865808218bc896882110e6219421454618a624fb2432c5030a261434a31886503425184669546387f60ff49fa83430daa)))) (q (q (ReplayFast.packedGroup 6 0xb4469a803d1bda324c1af86771c8618a48c68819103e20cc09c8303196e36ca181c863028205941f8839d0cca0f2c198832d05a60b5c3a7874b0d8e0d9c1828303015623cc5c2822b048e0f2233bcd350e8e1be4721803d0c52463440f881d10c623ec1e58db328e219743078677079b1a8c32843cb873a0f2a168c35f05a234ac43283cc9223199433e4865859a0bba1e6c0410c5e46344108873122210a2168c0410c5e463440e88fb103204e441993f9079a0b4469294711a9a1974303861716290b461ce886505a60b44300800b06612196432816487930e7443183c8879b0104317918d103a23ec40f8863103204e441981410a1a144c488839d242e0cc430086bd079a35bc3a3867c879b2f8c1e686fe97c7181c7418e671b3e39ea1e6c74719160f32488c513008218bc8c6881d11f62444a38865d0c0e185c58a8e8328e2181c30793ed28d92c566a0867c9223144c286862f1b7236ec36986310dfe1d1c6de867d0cba198c6cf8db690cb0bec693483980824fda301c0a91ad6338c72d88391ace35946b086031a3a0d546c3862b0d8a2c544328d5928e2360c32e891090cb35941aa8d87162a18ac0248d670f2e0fec3c8839d10ca04ec0a38d7b1aee4eb410381790eda2f8a6bbc3fb07f21d546bf852917a121961ce86c5066204e44878864962b01242818dfe90cb1bc43a98d828c07359c6b08233047205741af8b1503a6084429886030e8e36641ce88651adf18c437f4865807e050435e86d3066235ec426850d282d180e6c181410c06197433288648c07189c298803f0c0646242868d6f1af52c5601f8d67162a140c28685131af635fc3698d8d1ab251c46c1865d0c0e189c37f8747231235be2b385630bd2152c6bb84551add4ff60b283f105fe0c0490a4d8d87f60fe41ce8b1f073a322e0b18b8587f60fe456c4b158282359c0b283fb07fe36346ac839d19161b346bd8d5d05f62e1458a852703c635fa645cd67028236346ac839d007e0cc44278c8a9b1b51c46c1865d0c4e180a645c8751252360a41cc0a91ad6396c6b28d6127fa0d441a98d1d1b0e1b14315803f078a10346718c8b02ca0bac6c18d591aba199417d8d8d22b620e443a8428907305040b283f10fe620e4427805902d605a4169832f036a091c0c294449b1b00fc6c68914a88b1f4440081ec80b3098c053805900194ff61a883532797347428b8d869ceb053c0be4e5b9ac205941b28c909bff142c2888d7b1afe053c6d14d999ab232dea388c9b8c0e185c37f4c9187fa0fe45d64865a8e2356218fc63f1b31067e14485ff065d02a69fa80a9033e35ac6718d7b063e361c1a7834d1a3a359c432850d1922356464d8d5d02ca0fec1ff83f905f62e045c68b17078e1bec5cb4c9b9a3a359c6488d59046608e4108816507fe0fe46ae82fb0a622e32301c03f07f60fe43014c91807e0fec1fc94711b061974301c42910ea21bc3f988fb02d619f40f183c71afe14c45e8431f8152067c67193f51af635ac18f94451a3a180c6ac82eb1ace360c8c1946b1229180e0548d8301524fd46bd86c3033e338c6b5850b063e511468e83fb07fa0d0c09d801b0c061bbc01f91831ace0d146b289310fde05ac0b48247196d24c643891768c07142c361840d02ca098c4878901106622ac27084e30a7e15a430191c51ae624c4422460382ca098c32e860f0c06114c31c8d6e863f0c7c6c14ac38f7e1faa18fc61728e2356433293f51af6142c361831f1a3a0d2c6b389118ea61bc448888fb23e50c7e9fa8d7b0a161b0ca3589150de2185ca388d5902ca09e41ff87530ea2359c6bf8345041635946ae82ad05f6324418f8043194e0b2c0d08ac2992351c46ac8665013a0b54a358836863f0594a388d5905f60ab406d946b0206210c18f493185f635721cfc2fb1b910bf6412828a833f02a46b586271b0502a6054862f194102a69fa816507f60ff417e819f008224c41cf8d0b19be050c28680a91a321b541a4834319ea004c00d82a9225a20843f881690342025464d40a9833e0bf4498839f19be4fd4685850d0286321c02083fb07fa0fe43618c91225a02a4410881f0fe224040b4816b0dde1bc41238dfe992305941e7c2a719d90e7e1e7804127ea05941cf85030a1a145c73f86310daa0d2437f8e0b0e8e0aa48968e7b103a23ec33e865d0cca51c46dc439f99220e7c3718e5b1cdb0fa41b04e5b82ca09e41fd83fd1cb50e7e1cf804102ca09e41fd83fd10ca44b441087f102d6074c72dce370686184430494671c9f010c9fe4e378026008406d439f873e0592666c429230a19e2648c3fd07f232441cc8349054a0b2466d8865069201049fa879704720d148968e2d10421fc4439816b084e074c0f1845b08ae3a1c73a8e5b0bd24f2c26b848f2482163c2e34c91870e01049fa832902ca0fec1f883fd192217fc35e86c30d7e0d0c64a813b068a388c71b82a5059244b46ed8ccd1032208402a88250fe20a34145816902d606141b582ff033a075ca274e05855644b2648c3fd07f20e641c3804127ea0a948968e05103e240473d8b47068a388a1e7c04127ea35141e78d2d069235442858e37054a51721e7c38719220d840b282a9008244b440f886307f60ff436a834300260084698863101b608cc11c81d304220f3c2988d418e8e1bfa648d3f5069a05941548d450082) (ReplayFast.packedGroup 6 0x5161d08329005a013402385030ce21974361841304c218b4385918d0286051440c881f1946327c75b8ea31066205c4808b4723e2486c37886ef0d161cbc3d2870511ea216c1d343a1808e01341d0870b028e050c753470b8a0618b4007802d008e1b0c338918d103e240437786f10f4a207447d82610cba104c40c88171156183c27184e10ba214fc39684530f8a24fc385852f1dc91c2e3858261014647c43df83f70d160624074828308761f3c3c347c59dce3cc4051843b0f7d0e86007802d009a011c28186710cba1b0c6548ea1194a3b4475e8ec10286189413280a31ab20e8441b82d50f8a23ec408c93f0fdb14bc76747c582861b0c20988af0fda23b43e284e122ea062407482830876076c40848378c1e19742098837106a22cc3e588ed09c214fc21d8d449ab30cc489e93e69a8b114c7644d35808e00b40268eb902863b4c93f85031e7e34d46964d41814a050c0f0856b02d61fac43b88ab08da34e630084e28d931b2436683a69a6b07842978f3c9a63029433193dc90231f3c4084d2da2da09da695c50f0d86050c0f0856b22ea138c692c8ab0fd534662298eae9a2b0a04688c8b31099342e39c85869a0b077c8b6918c9a03183c14f4cf98ce211ea67ac10f02662a82678c5e9099933a608780ce99c7198c5c28ca122fa19e266fc2f105ee32de1ea82e89943029406445c18b8207142e54c8b838a163a5f1c10d01912e363a885a4970b0294331846a922b460c0ef89150fe245d258ac36f054121961a282f690c7098445a882990462372413c8b50e9f1fcc0b4474b8f261e2c38ec6f90ed51b1e38c938e8cef181c302848f08a20f3e00c847887970294331914708d50e8e01c80331d2d0e7e0a38331065646321b4c28b064621044144367a4f610a2182c2a722590a1e2ba923284ff24041988869078e1bc20cfc603033e0a1c13f42cf91de0a2648d8724850f18bc020850327ed067e13f85030c0602a40b28ded19fa34d40cf836506ce0da470082870512390c1cf803d015237b40a08cfd05d636cc8c688210fe205ac0b48247103a210440f8901103204e433283c51926059413183f107fe0fe436283310de2456c1d083a30e9a07b46e693fd137e200415392c306410a26316839e850f34d401e828719424632143ce191bda34d40a0803d0a0620843f8816b03c638fc298835e833f059438e8141007a0cb4723819f1c3209bc0a085031032208409c87f1065e05ac36681e31c76149c71f419f807a05040b28305033d09fe30180a902ca09fc1438ded19fa34d4175803d028236cc16782892832067a196c62d0d8a44b4197832b82722062144c71d02c9067e0cf8819225a17ec2fb832f104e0a220cfc8250272067a167c603059e33f40548ded02ca0d94700832b065a0e7e1a98e46865b05941758db304c6143c28a8e3b1c7e23747218dcd103219941538833104a211416a8e33000e367c2ba828b0c2e13e431c854b1c5d0cae0b28cfd060b0baca2942cf99fa0b3c1ff83f917190b3e1758db328320592143c27f0c0602a40b280410c5e0a1c6788cdf02820b3c674830519ea0d94154912d1032209409c832f0bfe1af4366828d1a16014402f8d0107f60ffc2a58453244e183c01082e8860b0c1428b83531a310c16317804102ca51541e7912c859f0b3c1958cf506a60c1468c432b82ca0ff41fc8365175d0b3e0a0862f0082143428985171a16344468c86d3059e0d4c67a42cf82ca0d94154912d1032209409c8877065e0cb430085ff05120a34167805100be34042a5844f09f211fc2b4857508de3412143d3f9050e34ac28685130a2e37d46fb832b1bf50a1e9fc862f008205941cf82870a2614442828d511a8a18c436986ff06a61d1c6968d4d055219941e4d29d22590a1e9fc839f050e143428b83c91d0e39dc31886d307d61bfa1e4c5170a1a05041cf862f008210340b282630f3e090410583c9225a206409c83cb1cfe0d74a328cdb00aa1efc0568e6b0aea367c8ee85c30c2e17a427c854b09490f2e3b383530a1a05040b28631289a382c37f83650d7a0cba1e4c165054e0aa46f383531b8d0a1e0b28d49050e35441e482a71a4d0f262858d450c5e01040b2912d079220642fe86370c7221dc69c854b089a114c23f801b09f615a42ba8d3d015a11ba143c62f008205941a9918d1a5a3534693881906ca0aa433282fb1066209414382d4879318bc020840d02ca098c362850b225a351440c88170cba199c6cf8d3c873f0bac692850d0a26145c6dc8dbb1b820cae1a9944c860b18bc020816504c6515446e4281828e0a02168c62f00824632140c6cd09c509fe301827f1c3233e4020862f050220844398e29125238a4020862f1a620a0440e88fb0a1a145c7118e2d0da60b446d894710cba181c58a42d19a62145c716850d1c461b4c71480410c5e0a0440e88fb103220cc0b282630cca19f43a386ff0c0e0b44710839f10890c0ea0488f285a314342898e231b3e3892140c165225a0a9c6e4427f8c0602a4119823905a233f46788cdf041a0104317918d1032207c40e882311f60d7c13f8d150272050419886bd1066321c1818e1d22b21d1c6b7427f828210341fe83ff07f20e746748281162e09fc58d4281873a38741e391591a2909fe195816504c60fec1ff828104fe20543df865d013a0ba2168c6030152)) (q (ReplayFast.packedGroup 6 0x5ac00580cca6bb094c097534f8282363258ac6090c0a0dbc58a801b06851dce1348772906f143c41b4e578c52395a1cfc6cd073d4d069e69340a6331a649e153138f2a4dda92ac24f24a90cfe30d833e99d300bc67452ef89664d72973c24b25cd4bae1269312a5b712e496d497d849625f26fbc2511bed36662ca8d98a59f00e489652c3807a44b2952c03b08514566313915887b30f6497545e38b9e178a682c62f1a09451e1639146a4bf1ee48e64e5b8322396a710c7191c410e8e02083a289eb1c4427a521b878e4eca90cc52327c9485e12b93788427095c109521184964bba8f8c40d24312116132884491d30fe447448dd84c223728f7c0f5242147961168237026946e600a8017249120e6317851310714626051917d8cca0b528b9c57508f545b60349224a28f18c4925513d8c7618f43d04f3384aa4e6a797c5b51e5d0dae384836a9e6302cc05783109e5f139c7804f2d8042004c095820301b53c060e2858a9dcb1e643ca86e124913b26309860b0ca13af600d818f279d3ac616480989d5f190c2284ea780da090a743ce87156212bc6234e87897212ac5544e7b9cf612e425b8ab29cf72ac425d8c689cb70a541c14e3b981a12bc5f84e2d84a603c41214e29868e0d141084e25a7760212711c16505560a9c65745dd8bba03d41214e218a424e3a4bec59524e525ee4bd897d0c41387646a88ae9c171a5c3104dff8bea08b4118858d0f2a453a6fbc31b01c612f49b891fe9b931b5437f4dbb8f1a1e543b445d98bb24d3a6dcc25b099604d26ccc1b71b3136c612581ea9b33092c0f64d8d8d8a0cba6bdc7ad049e4c642a34d77863a04726b3c03d22da44b26acc8bf123534e63d69398887315ac69c84389a8b098446e91ef108921fe43f88209a8300c4a1944338c6a10ca69ac50f0ddd34b69ec912c9a570104a1a4d1984ca0bec4224d0580821092668c663102d333602a9172994b030c1784c9f890211025edc2090b852d1e43b8b84913f074c3a385c48917227c2454b0fa68e069a586c4b301ca4b3a585c0450586019c04b4ac18ad60a02220c05f0c72110241bc6c3106e45d255fc24f0f5a49cc55ed2470e49121e0e98486927f1b14378492f830e093c3d4926d24e524b61c791688bb7175c2ed8564922b198c4578879111e21c42368003125123b63e48870919f14bc215474f8c2e14022a1c74f10e9150605f867108f9121e3a385c6890b150c2a08487090a48521f6c3ed0ed520de92f86f090530e041c18337102b0a5c31040e981d2205458585a1161920562ca859b161d1e1e3c3853c902348dc09747ed87de1dba3e7c7af097a481c8ff428b85f60a2a3e2c14f09f509fe3628141084e21ac43a887102721fcc13f4787883647923aec069089d1d6e3d4875c8e17247439246cb8e86073c1e0468b878e2b6221dc66303b7189c66641458d961cbc198413180e64a92075c3d7206d03a655e8ac1157d0186116813080b749fc69a806100b6011c0268ea102861b0c281802d002203a4765847b0ad2138c45a87f301d503a6023804d1d42140c01680e881d745d40f087ec80b7018469a927f028a03ac02d862d0d86140c023802d002209dc6968819104220740f0887711561f8447d84e30ad211ec2978f3319c634c479b405b805a051469a862d24fe140c0758d0504c21b0c023841311ba24ac40c8821103e22ac3f8890109c613848ba86f10dde17440c381db03aa07843d2872d0e0e1d6c496892f1186219c2a48573014a1f2c02d822b0a5e33421d0c05f051503ae0a28d350c5a0184361927f0a06011c026802d0022463440c88ab09c615a423d8eb10ad603aa141d3ef116906263208b14828b34d493f85030d8618b4016804d008e050c8c6881f12021bc42978eb50ea23ada030cd3524fe011c026802d0cba051403081431d423ac4467881910ee10e4075c52f1d69018693f8d35028a1b0c2818047009a00b400780611d423ac4130862d014a4bd4307865d082622ac40b87bf09c214fc21d8d1880c349fc69a81450a06011c01680eb1a6a18b493f806104ce1b0c281802d11ba24ac40c8821103e04e445587f112020cbc27091750de21bbc1c681db0f4a45a2030c04700c20a0c1d08829074218b402380610506051432e86c30a0600b420988b5102a13840c4843b11ba20643df80a51e690626007860f0a7e114c0a28503008e00b47968d4103110e8602381450cba1b0c76583a1115e223c3f68439814a500a1d0c503008e138c2b587ec850709847684061828a140c023802d00c2098407540618c4a197436184130506018440b4283805a0514281804710322374075cecb01d335043f6406180c200b43128915028a183c3618503008e003c20988ab09c6138429f845301d203ac3df843b1e5a34ac0c4c52f1e5d03ae0528f011e323b8c79683ad08722f6a074c5d110ee0fcc8dc8733037a217c43380e90f7e0294765857303c234b2074c18908763b247968d2d170a076c075822a80c300b431289150cba1b0c281841304ca03a4030881681d3099432e881911ba03a2030c0a304ca20cc90d806105a9051632e86c30a06011c026802d001e104c33883a1065205147508ed11d7a050c31282650146245441b921b05aa03a4030881681d3011c47b881080c3104c45587bf09c613840c480e9050610ec8dc885b00c1) (q (ReplayFast.packedGroup 6 0x156413584e705de0f145098993142e34e450855638eea1592a8ac22f2a291dd63cc85590eea106c9245431aaba193c35b86930d1e034434884171d5e113403994af003a04dc310825b0ace0b2ca7a833b068a50c2ab0cae9048e2ca2aafc01905d1557635b8132aab709ac17855598cd60bc2a85c79f0f2a1e743c6913d2a02181c3504a1f8956287a60dc6132a151c3e5fa8c1b181e1c3c5db554f8f3e1e543ce878d2a9d555e3348478aaab03d426655538b8e14f275ec7991d79554605880af048529e653e84ab14f152be03684508a931c1c21b94af0a91553e91582a2a65b08b4996554d866603acaa5c23507015276a4e8564aa930ceca7a539fa73e1592aa3cc012a8b2fe42558be6aa8700840be550584b61a4434987991b724794099823d01de4de475ec55908361a4c3cf879d0f32492489c8ebd2a095506298851d1dc954fe1c69534aa2308bca88552d8f2a1e64278952caa3f547c3fa553d87c24812a98d5310fe954ee1cb8402aa7316540db9170a99749bc1c252e78b42532c973543fa87e1c92a9bc59b17fd54d63d2824702c61b9ca8c553387221022a98c5d527a146461239190aa5f092c0da94b5235e0e923bac7750ab14f0e19d93c2aa5b0cec3705247871a491aa95c973071a275aa94d4d70e0e2af2a7dc5910a794dbe135826904da4dba22fc4af049a01fc22f4edb8f32396c8bf81951d5e4cec2ac48998f2a1e6419b86e10a460d722a2cedb056a3fc222fc437030e4b2444c87f9110a230c0d3845f0a1a1512a72c59f02c6093403f84b90bc253ec470821f29c9549e9249525803a11428abd1570e15548e13482caaa43094425985e6aa3f06dc3e8551d87be4812a8dc22f0be954660c2870929b14c9e19d9326aa2f0e041bf8191053d545611e8136aa270a9c7cc5511847a04d2923c24f29ae491ca87c7ad0e151d662d18758aa1b0a8c165550b8c321a82935d26b24e5542619983beaa0f09a4136837e9183491c39143ed8f2a1e341f648b98a8e146c45c88c09197232c47a5505a76a090aa81d21b078e06d49b355018c7619421cac3952811382e34d8e0aa9ff0cec1df54fd895e1c3aa7dc59f02c6178493581a68fdb16f43f654f99d7a44caa7bc1c301d553a6a7494bea9eb1e543cc84e90dee1b82a79c4ed0b0d53c6024817ca67709b420d86df0c4124261ca933b051e2422a77c39707c2100aa76c337070153ae0218096a4db093c0b1926d248953a63838289917e0a223bac4e90acd1c9e135826927651c8e39387750e45539e3838724a9cb200c6d8480b81da1c3e0c5870e8eb31d6440581ea96431e941fb8b2117de2fb45f482470ba21cb40db81870e0e0c0aa2ec85b101d2bee57884ab15f54b7e384945d0e151c3e21b870f25bd538e28e858ea9b71594a6d8566a9c31ea496c54df8286359aa6ec51f0ab1536e27386c6a4df4abc93754d9a87e1c82a6bc7ad0bcd53561c38402a9a749b42f054d1866645faa67c19507093ace0b18eb2a65f163c28e85caa0cb0f7c9815053a0ca0bec829475b848e1e942d0932f0eb5533603e9388a4a349442f254cba3b249caa64c34306b9531e3fc81a68d5f12dc35754c58ffa2484385459d8f52167493954c386660d7a96fd2df091950ce0e39433077d46768ce81aca9830e4c1b054bf830e52daa5ec33301d552ee0c2836aa97316342c381c9244d52de21b87070a9152d63d785e6a96706140d447f7848e1fdc0d454b18b5e1632a57c225091952b61cb9408a957010421454a9a2aa065aa53c709071a1c92357c7af0d5e179aa52d3470351528e0aa8242a93f03d4a4f54a18f5e12dc96c549f816202d42ee947309414e169c28566a93b148c2ac4f3f8c72111275bc1cf038e13fa6a2cf3f1a8a3adaa4dc1ad22c61c82a4cc1950705525e3d5893ca92b010489642fd85fa2062a49c01b0129524625c87ad22754fce9f9881ca27709442f3913b022d0e8631c83a0a8df18c41b05429825e51bc09947df80721f7ca1440038072000c3efc7df225945ee8bd846c8e3b1e543c6871c835f1c9c49087fd035706bc10c81aaa3ab4b9439791d4a91f06d4397946ca91b145c9fc548b88a203ec1865489a8f201cc34f8eaea90f14fc2b254858ace159428e8558a90705541ae5481838e44caa3fc3ad06b951f603782a09d770ae41568ebaa8f701942ac547980e60a7aa3bd1e301194596384916525d54f7602a93dca0573b348159020a8eb0e5c32c547380e2154c229546f84b61332a36c709030a4852a35c06700ca0e12a34c7ad049e179aa26d00f289a3b0aa33c18525b151769e8891aa8b7461449454558a5e4b5aa29c25f04854eb62ad844ca5e700449d6528fa5e62262815c4572055220e21b928f0a9222fc441544f869645faa26c457202117062f485c0a5c34b842f3544580623b1aa1ac7ad27f950ce0a88242a83310dc2a45417847a04baa04c259239907be12381eea807054c28053fd957a179a9fbc28f07054fbe2988566819f033c2f3470b8e121c92067c8e301971c243854003819e000c06553dd806a4f729f2c06924454f7604393d9a3c6249a9e7d2470bcd4f0e0e183bea7771c2416753b381e60c32357c8e5120e1aba561cac302d54eb600c8094a73708b411b812ea733094c106538f8922473a9bcc06908a14dde3628141066117162f485c4a6e3) (ReplayFast.packedGroup 6 0x28049248a0322762862500ca1722762802a19c34529ea2534714535b97e615942b3864f070e030c06782ef016650cc20b801726b6286450189730eeb44ec3ba54338d1e50bc135864f2a9249229adc68f285e02cc135864f2ac608d4ac1833b1c53253c9244cc9845a17242fa4bf3858a0b2431d950b1d9219443068bf301a6036434b879507d20bbca1781c3077e55f40158cc90aca158c12b85bb1c51332607e9139184b112403a4bf3872e55cc6128bf3019e2e541c383932aea2bac664831b184e4d6c5da513b8f5a01fc25c92db044a44ea612c397019e309457553c387d20bbc135942f278618829fdc01701b54d6e97587a529892fce9ad8bf29993033c5ca8b930f562e1c8b28b7c984b033c5ca8387072655d453f8a9b0f5629c45418a9f048e0614a4b870b05f6248448d87fd10a221640d494bb25ca057419493fb150d2e5654e8b9518492bae5758cc914d94fee1ea835ea6b70c6c5c34cb78166036a57dc0150046036a50fc00f27f5033e0678a1381ae563a106c3e902de08324ebca33143e289a067c78d295a033c4eb8afb196e193c0488a1301a2282c503935a9427132c509535b8d261e64a7c924895f7033c4eb8cb709964f1412d8afaa4a702949ad4afb8ac6193c047878d059250245059433140e550457d951105e20eb49294afb8242306c4894a13aab65412183c0ed060d275e06789d70d261a3c348864f0aca0e4c76d49d7819e284c1c38cb7011e1e34a04864f0d6e275c3498eaf160a54aca1983c507d60f5456c8ab9036a2ba434987ad2af62bec9c185e511c2200c0f680c32ab65652acbc6631cad50ce17b80d1024e0484a194a138f1a52b44eb8b01019e275c58286930f5a55ec57d85e711c62474509559387d60bda509c70b15ad1dd65098a150ee9275e3c694ad196e033cac989d72b2d56663d28c2293af1a4c03b95992a8e275c9c48a14ab33193c34980d1011e3abc04880770d2615943ba89d32a8e4e245095593996e033cac99597aab6023c3498eaf0d6e193cacad5112ac5564e04786931d5e0244068864f1486159450b8775a2721dd21b4c05f06d1528e37a833706b5306e3cf879d02a2528a067c78d295a306cac780ce8fdb1e543c687ecab1f0fa417b42df85be0302929c79f0f3a55dc9599252a903072ca40552f84b603d42638134819f033c12d8c1b05e20bdc1ea957701de55ac09a42c387020b0c1c252b3817655da94cd3ef0edd46c69598306819f300c60d82f1019e46c417b83d52aee03bca0e9299026a09141178387196e1e64163952f070656245745299819e32dc8d88c1b05e20bdc1ea9577017603bc3cf879d025a090c56f94a12b11033e60d82f105ee0f54abb80ef019e04d41178245236232dc3cc958f058e0e0c5d692992b2355fc5f3558f859232da067d1b118360bc417b83d52aee02ec0778cb700ee1e7c3ce84a9025a090c0bf80cf294306542b240cf8f5652845748ad32af6033aa50d37d180146c66128cb7184201dc60d82f1059a0bdc1e283eb07aa46c41c3957b165a55dc05d80ef283a528409a822f2a5f1ebc1c38cb700ee1e64163950b070612845d58435096e4b869708460a94332dc61087af15da01dc3cf879d095204b42f3824311c605fc3fc81a702ba55cc1ae83292a5e2f828d8cc212af62bb461287af17ea528425b8c2917ae087c8d885e6a90709b40aa9132a8670bbca19826b2265306e65b81291836048409380d101221e7c3ca879d0f1a44f4a8082c92a1655ccac786070c1a17d48999155290644e4a398563094216b48e24c1b882e306aac7ccb70242049c068879f0f3a54041648ec92ae6183489991552b1e520ea418242ab1f063c2b254338f3e1e543ce82ef286655daac6c59517fd4d969b28c72ab0f561c2c74c1b8832306cac5c0f5094156261c68bac85131c1c1448546ab0f163427785caab0b03c403a55838f2a0bac1df9576ab03015c8d6c03323591aae3558aeaa35700cc8d5826eaaff12dc600557d8f2a0bbc9d09576aaf7092c1278ab897572eac56e55799cb64e9a94cc7ab0e16248494c8c00aaef19ac174557587d61c74a8055738c625402ab8c011256955be12980d7025d55b6321844ca82f08bca0b4ebd803a00640078295226e01d265bcebd0f3e32dc12d956d2a2a4cb42ee950aaadb32dc75e956b898e542aa4ecc2716560f1c5ea539f8a7a158a65bc7990aca159c65b80d1273e1a5c07a949d2ad65454250855909ce11eaab5d49d273e32dc06880d501ae159c2b28ebd0f3e04acab5854f0a4213ac27385230bba07441ea82ef07660d7aab5c7990ab25404764860d227152769cf8697196e034406a80d70ace159475e8795082e125c24a84490a964cb42c7950124e218c4306802b293a0fac0b99552a93b1e543c682ef0ed60ba42e383bf029a14f29cfcebd2a1532de2b38ebd0f3204cc25482f105ee0b3433583c52a1603d424a812f048a08bc12c8253273e527465b82df2ada0e1c1ae83292ad63002ab6cc01180a55a41c9835d065255ae5e68c032a5e2c8aab4c7ad29ae238c48e95658e162eb2a18c3eb0dea490219fce5b067d3af63c694ad2aba1adc06180d70c9e50c4a8a956504b604dc0788237278a034406a8ebd0ac6282c503868f0d221884aa0833d12253af612d8a071d79559e3739052aacb1e642b285672ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x3aceac88c02996f092c9694c1b82c62bfa60bc56729ba159260ac163048e304e1c69518976b55ecab04b8fa40e52d250cd52b14312e2e7f1850b1fa92df60db85951b612c7e3179446962f4e545d94ae182820cb254ac2c506b52a468db8fae942b05340be4a0f896230aa500c247264520a61c99507105120561c99507032a5264a76881493ab0b6c06882f093a3159c2758564937f0b641ed82ee937b1cb40db859b0ae125c660d8342929f0b641ea82ee929b48448d792e48f3b0724ac343698c720da2348ca0f06c116de1f785b68cd73c4c0868f72866f19a4248847483df1e7c3ce866b05d24acc05b8242819f16cc3b4407b80f607bcac7407b83de564c03d878d16422b7a03dc78d16422c8c0f7955b141607bc500807b180a033c3278c070d221a3c31082f7137a280434983d5129e038c1fb86b70c9e1a044a68393066e25c24a6c5d50f4a091c4a649bd94021a4c5fc494f8f4a091c340879917022e2c1f981b50e5e1754072946d16fa0e4c19b917f07022e3c0bf8c16929b2f34a478bac819f30141238a010d261a4434781ef019e1a043cc864f137e1e944a68a7f1522253c1fb80ed0baa188417b83d5150e06d4397946d15060e4c4de49bf819e2ada4ded4ed02fe06541158a950e0e23ca4b8d17f176a158a03dc78d164201ea146c05f051925b60cc87d080f701ec600477587264cfa03dc1ef1402304c71d86930d4601ec5778ae115722b644b8896d09664bc203dd57b180a1eb40f78a01182638ec3518c1500f60e1c1c68775142a28023bacb1b137e306203dca010d4655ec4de869303de033c34089d107261e6472d86930d1e0a9434086b7244655c43ba809500f527461fb87ad0b9e274458f8b1b164a1cbc38492652a4127463d68c1911c6247438589bf93aa27443868ba6937b2c5c4de89bf196e2e0260ac5cf0d261a043cc8c1117b22cbc5cb80e5096654841f981b524aa237c60e883b0fa206145dc8393293209e48d84c13819e2a647598c0514021a4c067957b14da1eb435182a5156e30545388a7f064e2a445438c190b420fdc41e80ed036a1cbc46f9171027249e442c8c130302363490d4eb383de38ee1ea82f69c534cfc46f4cd180fe06aa664c179042928063c68b21140132de3868c1891a3168c4684c198f4a4722441c07f09761c1c0c38882982f1c1c90a4c1594e20f1c5434c1390a221649ca82fb25c90cee19d8a82981f010c06d4c0baa6e301a5fac5590ac52fcea1e8c1297e3091c5384bed87aa0f025f4c25129ad2f4660d802a95c71e54a188ae324912ede3d69528976b1e64a83878d07025504a8d4baf82b213fa5d2c5af0ed12af6789845721bd01ee03d8bf117d22fb43d68707157a548203dc07b181a38ec5d28c1880f71eb425c828921d63c2c87090130e061c14383807b081e09843148c0b225a4bbc6688818974b10dc870433b86762ed25c3ce87154107be3c681ef16430f74a9d4afb996e0bba507c3d52991283647787490e3d280e18d8b1692e70cccaa583be9133309c18d8b9683df07bc3cc8a010c9e1a4c5908afb2a0e1dd444c9249140628644b98a0f141a01fc3838187095e220a57dca010d1e193c0f7863b019e2bea590ca010c9e07bc31d80cf0f322c84a8387751c52226644c856296431a3c57dc79516424f0c57d4b21803e44bc4f082ca95f7287c727950c94032804572d40f18052b8e1f5871c95bb017c79f48998dee226250ac7750ac928060678a8e93c3010c04a47758c76193c34786931db50fb654e8a6d071a2a0a19dc31b16f907be1cb81ee8513094414441ef867607bc0698bf30d261a3c35b864f070e18ec06180cf0f2a1e741f4839327860bbc00f8a03285e04040e183bf06520d241f6877504ae4ccc9bd85bb02fe25cc4f08a188eeb186c4b98a0114291c3e2dd933286772fcc34781ef0c9e18ec067879512a64f0a144c7ad09724ff20f7cbf30d261adc16282c9070e030c06786810eea0a242ad833b078a0bac1c983d506a20fac1a9870f03de2b9456e8ae1159e2b8c57784af2acd2b9657d8b210dce1c8c49087fd15ca414c0898ee905f63b7a590cbf7165e304403f84af1d652bee5d78bd1182e302457d87090f4a54c20f7caed165a2edc6148c1502c606142d181ee8e1f0e1c1c983eb153a1c3c536433b8eea0a242ad8bf30d6e193c067833b05dd2786126807f035a1fd43fe8851124252ec39189ed0dce278257dcbeb25d62eba572cb8725d62df219dc0b3067646e406d433b8d1e50bc05987950f1a50c4993833b1992560a387ca83153e2a4ca9a8a7085131dd45f986930d6e193c164863b019e158c226935b05de4fec2b18693070e033c3408393068a0fac1a98afb0e1e0a2400b802501b50a2628186930d02492477284d90a3e13b41448add15c22b3c5728ad301da53f2144c6930d022e241448ba516422fda5d2c07f095e40ac9fc8f228513302c1448c108e1f2e943878c0f095e2fd29fdc94f129a0d141f583531dca13645368387153a2a5454f82898f4a0a229adc0b327f61adc327868f285e02cc135878d24920cecac19541130308b42fa477597e61a4c32783870c76030c06785670aca4d6c1a2943329ea1dd420b95268eeb1594a628775130626049244775984246e4a7c9249004a1dd450154f980461dd451154c5940225bc4b992489403) (ReplayFast.packedGroup 6 0xc41e685d50b9e229415282c51bd236b408980550982021c3ed88a8914b195466e83cd0baa173c68d887b114a0b5e16b84c09a3710f47248633079a174cad686571b5a18fc2218e5c8cab10f46cd8e48887b06e46a9803f079a17542e7843d0c46109443688a3097e45b4746443d8372354c1e6803f0baa173c32a8e890a26108c435886d0f82228c25f86a3087a397464cc63f0ca119560dc8d53079a346c7408c990baa173c6c4886d114612fc35195d4887b17542e9843d087e110c31b80571b5a19541638cdcabab17442e685cf186230cc2bb85eb2b41574e05284689b1306e46a983cd007e47ec7464d1b807e1434211927b2afd0f360dc8d53079a392401f845b08aa337472e863f1b2a152c740850d2afe21e443884290c5e36221e6c1b91aa6366c66e84591cba18cc31f913f001e012c2298d1b0a96043c74083cd2afe5746281927e879b18cc2ea85cf115a228c1e684c2ab9f07842d3557f8ba2174c0a184dea93f11a48a8c87711a506e60dc8e4922a255d2a23c14f005545b63568de8a2a306e429b8e48936f015c21f41b99b1226dc66e81b905ae370e2ea85cf22a126de6c485d50b9e37a44db8d1b0222370c8a8cd051bfb21bc2604dc39bd226dc68d81111b120114020862f0baa173c25484551cba45b403493e5054a0254a9780f5225a04d412c8821114e55fc26149b79bd2011464c85cd0952511c22a8e5d22da105c03493e50c7e51cc6ca82c70592025407a94891b5a454470b8127293e46f48aa82431b8644cca4182fb136e0d946fe54479b1218bc2ea85cf1a0a56e443688a309820c74a2355b98baa173cadc42d7822637a20dcc45b22963922055c83301560b5c0dc87be865f1b3419755cd8f6a100a182c62f0609572e0178086970f2e1c61984b3185524b6126807d125933e605f8cf8ab931324079915d2b8b01ccae255c78f6e1a4c2fa82310949449e89382a2ab8b192c22855c38c1e181c32b53db8c5a4f6a9b3c1b526ce4b92ae0c24d00fa45a2adfc2a122b956ee33f95bb08f11b5e36d86d70f4156f638887a10db61562addc0f7062156e6682886f097d56de911863f295e01cc8ae55b58c820a82ad9c247049229baad8caf1154201f45b1486f914a21baad7c6d10d9e1e82ad6c2c52495344636281471b1a344427055ab8f6e132c8d355a98d661dfc392536b886a4dd25f9c23d09491f7665087dd17092d76126936a89ef1ebc12884bd0bcd083e10780c3033d023627b858e81170234000808a96872d0c5ae4a9397e62a4aad3c6470f41568689e8650a1cb568432c4abd957a4392ad2c457213155b683d907d0ea241fa5a1cb43063629d29e4c13106261a7cab6490ba79a00ac92d806706251ace3d586b28a931a1c3d586b3120a242c4618548913b186c9e44549913a15229e4c61d279200aaad1d0912156144c7d655a18596567e3208650ab3b1844328559b8d1223baa92c6152a49566630894aeaa0b541484a90b90a2e3ec2acac513212556461b083590daa0d0aac3c45300da453aabed095216214347d8420d846208dc06b9399041a05d49da5575809a10b2ab8c5bf0ee12e3e3d584b7171d559e1f58770aac7193432791d68fab18bc286814322d505b608687d50109059e0b6800502cd558631f8654aa9709841558055280b50141375549858a1962a9bc2b5293143060a18141218154d61ee9204aa632c945e783c7182154ae5888b61078e2d3aa94c517263d460e3129182a7f7081c9fd51c98f664722a58c7ad2b312fc61268bf0a8631ce4a5847358e6a50c2a77c7b529dd53b638994eca9770e34a5d53278e864c9a964c68d2591526631492cea9131c64a4c54798c9651e29c7c669271d13d60c784f4890b1754242448b8baa122a987c4bb261d1f1e0c287c6a0a7414c1f58edb8f2a1e3431d8edb0ed551ee034947a9db71be432b4eaf9db652d2322c6452911125624a8eaeaa4f2d4c602838f15bd548612d85f4aa1b004c00d8096a25304a417b44abaa1a44a42558c48aa3701a47575519a0064c7c848550da25231a2a19c06728654f0e2d2923f91aa21ba548d3c3152248faa82d5051f6a14447d355058a2a144c84c48f9914623e433d54fd81e604baa7cc64505392fb616c8beca9eb03b4a5254dd86664932a6bc17b009d417e331866520bd534e1a48384a82b093ca6952d18a2210a2492c9251d9d283e5078c349e7702b4a0a4ed3a5a20b42760c5110a0a3cea492ced31d8e3a4475089251d814c7e168862f00824c7aa64c2b523553b5615b8ed4a98b0b449688d04a91f0d8450a835aa8ef0d841b7835ea87b18b485d54338c8a0a7aa07d0bb0a2e3eca9fec5231ce94fee02485291ce94f0e91f850f0a2e424a99fc90123731b0c378502b855646e2778cef121224cfc7774ef1a0564cfc22a8ef0a05740ac77a535b8a2e10ea99fc45908b64232991c6fb0acd4bbe1cc86c70ac94b4ea8a932d026e1774a5752658df24992959c7950f1a1dac38e92658dea49228f4ca31096e28da5b7cb75095a2dba8e4c5b90be946e602a8629235946de493803528ed2f461368bd0a36300fc28b91e8a07f015c02a903e975f1b7c5d7512f807a3ab2870c629225942863139026a0a755d43c694ad07d60bbc1358a0b15c540ae22b909a9e7f41c483984571dd53b7e84b90a108ae3bea76dc7af240d)) (q (ReplayFast.packedGroup 6 0x387647c8dc38a06159a47ccdc30b9e23e46194e178f72154c24c945291f3021c2ba85791b8637f42978e3d1b4e22ac48788ad114622d441185331a6e16cc2da88f91c891c4631e87110c4123e62e780871602324c00085d52306386c70b86a30986040c03f8cc11c9e23e467f4e178b9a56841ee87bc97e72fcca4249598d2617342e7913d0f421c442a8862123de25626fec5cf18a5370e2bc8bc10832000404385cd0ab617ac2158c932b4244f46df8a290d264c143104bc1810e2f042388dbf8baa173c623855b0b5e31046d6cc4d0dce312a6c4c55b18c52f062e885cf18c619a43078001095217ac5e04cdd8ba2173c6314b879d0e2e1a4dbc06913c12286705849f094a02d407e802a8ceb501c6d344c18076024c445842488df17542e880ad0cce11ba1e6d13f246e4f5c2158c9d00b60f32000c633000112fe3318655228a19d2210c65522a211a21e6c51f199d09d600d817c8373208c13b4001879a000404381b90baa173c722842104ea228421e84be84eb181c43b88ab0caa38d46cf82751c7910860008cff0002391404381b90baa173c21084c11152208c47cc2771ad910860008cdc879b000404381b91c8a39043a88dcf0baa173c35688f9097d09ce0248e3702f9024e2ea85d12ba5000604381b90c1200041e6886b10ea09cc43b88230126336465486550082022c6638ccf0aea2e3446e8ca2812721b4451886b10ee181c31185d50b9e00d46d180930caa13040878ed319ca35f46cf8d74879b188c4938cd9195201048fd427390e2235c1398cd919aa1444234427390d61f0430486230baa174c01a8da304e6144428b8e791a9648644db8e5484e721c446b8623012611a46c481131bc1024e6c28dc302263792000c0870372024c30486230baa174c000805100d20f34210886b10e21f0443b88ab11ae10fc32a8da708d239447258e55050e09ca5c6c52924650f36000806900a2024c2ea85d30a22145c2858b8d10d61f0421f8d71079a39425c6cd0523f6360468f8d7d00764fec672400180024d8413942878a520a1a139c0930baa173c1398d1f22ee21b445184bf0d5a357a234c5d10b9e2e32139c0932b721ab468288751046237469440938002188c6c280411b463414435887510ee208c3e08e7d1b5a024c46e8d4e8127183430585d50ba201140a7802b013a11a473480b5017e345c6df8273054a024a6d6c5d50ba60144034843f1cb1368e2858dac8003040c30485d50ba6173c70b85170a16368c6e184c11142228c3e0886d23f6000421f8d711a3e48646be4da38206188c2ea85cf1b4637f42124e178206188c6c44dad884e49ec6d3c5d10ba61b0c26e4da3808236126c4c5d50b9e130443784209a4b34948ba4d1b824e1772452c043238a126405a857b0486049c06d42758d8617442e984e509ba04ec0a185031b4e34da0dcc1b91c8a188c13a8e3108b233044528821103a229c47d8d8919fe346c25d918b0cf636d43a982eb1c35346e2ea85cf1a3536262ea85cf19ba346e21e84c299bb04446e748a59c8a35b4452827719fd22967228d6d1926183430586090c46173402188dd1a6e229472082d71c7a148c0a78e75244e07ec0f8854f2aa24cc216bc5d10ba61b0c28382d71c3a1372452c0430a66081c0be950d054a09c216bc5d10b9e1d4428385a484eb06e46b682d71c7a09d469b850f10c655fa13ac1b905ae38f47228d6d0c46229466080331a3633fc66e80731b2e0aac13a801b00921b0c2e885d31156137428185071b46390268dc0330d8617442e9810f04ee206441088ab0fc2139400580c899bb00cc36186230092362497a48a58d8639146b68c930c1a182c2e885cd0ba64f9403480451a3633fc66e802b02761394457888f0caa38d424c88a522a933760348c930c0a1734a398cdc9b13183430585d10ba621dc455865509ca38d409d8d53816a00aa68dc0450d8617442e9803904ee206441088ab0fc213742728503001604ec8c080cc85af06e472282d71ad93376aa888a5824e27823edc0b3005510f63568dce85af182431186050ba2173c90c854b1a6e36542298131007a330400d8d97244e0aac281851d225a3904410875111b216920dcc45b08aa06e430486050ba2173c16b8ca9198a01040458ccf2432152c65184530a2e45dc00d8871244e235c28e8b8d19a9022e2e885d301150b5e2e885d305ae35c402083cd1ca2022e28586c3011624a21e6c0410c12181c31183cd1a060b449fc8d310a06144428b8e4b1caa0a1c69d43cd8ba2173c1e6892910d621c443b88d70caa392c6cf8b8d1ca90f3628885171caa4fec69d42d78c1a182c30285cd27ca3654a3980690a960b5c64a8d7d079a140c28885171cf2351c02280950ace03d42f6952f2aa246ea1e6c0410c0a36542a58069125221d4436882311460f34686949911ba0a949128d46879b010c04a85d50b9e040c26186ad1bb90b5e034860d0c16188c2e885cd0ba6142c36184dd10f22454438842922ee47c401680411a3e33943018d75016a126404a802b024e45520dcc6230c0a17442e98e591b0a33646ca80410a9639f428586c30852022e93d84dc810f10f472480871b363372043c3cd0baa173c16b80871c2e06e46a981a1079a22a43ed8de902260ae404540af815e02d48a746558baa17443318466810f06e46a9865519ba) (q (ReplayFast.packedGroup 6 0x12a42fa82410a0600042e6849d0aa256bc3d0875f1add155e64282410462140c00085cd0952325cad785570bea16bc6b74557992e12a46428dbf0aae127c23884190e2a09042e680012b5e00042e78a310c6218822abc7930aae31326dfc241047a173425487a11b7e105c22380010b9e28c4318873c9b7f15642bf849e9b5b0e1c20248d18b464d144684da3ab5e35ba5ddc38717762fbc12e834d08091a6e34d8447094932162548c97094a111c6424c9780021a4cab94c85895232140004c8783ea05f2642c63122c2194263dc397249d2eee1c3838d22fe2eea63ac1c90055313611b84990b1d021e1c691648003173c0008087189717446314c43893e12843cc8a2d847a15621e6c2370b1d000600083cc9303127c2508795267924c62c385890f2a4d222bccd3104ed10f60e792c6879b17542e78087188d00062548001079a021c21e85cf0af2127c20b8a3118f515e600085cd0f1a1e543cf8c74887b174c2e78c5b010f10f404385d30af222842d785ad126122862e885d318b115e621e85d10ba631641e684a90af24d2c6ff4579988610f61e68001010e12a421e87b30af222842d78981286122862ea85d10b9a28bc6228a2d093e453c2a884470482475c3d045798baa1744a8086931b7636fc622443d800210f41e680870baa12a42bc878d0f6e194431f849f1b5915e62bc843d079a000404385d50ba2087425488a1242e31346258b05147e290c59e8c7302c6168c63d87990f2a382ca9684f10dc22f84194950298f7127c8a7854b088e08dc39e858e989b17542e686e7148a2c1c6268b3f1452058c5bc8c7b071a2f241fe81950e3220a43a086970f41228663286e718cd15e621e8087186e1b9c61c443d8ab630b42bc843d0bd617b42ad8c5715fa28a45b88397295a497c55584bb18a91cf639e87410c4115e62ad8bfa887b156c21e44738d26453a1e6c5791b460f342ad80010856021c21e8c8708e6174457f8b050dce2c1c3d9873907d61db2239c4a9269a000460284190baa174463d838d2a4e2fe45ff8bad08e2321221ec4a9269a2fea1e6c0010b9e12a421e8d9b24e20f346198b0100fe04cc558443d800210646d185cf1462175462385d118c611c438884730af2021c254843d1142325c70e8c530a7a2c046358c3302ba31ec514838d16e620545e14c978baa173c62385d118c611cc5188da30af2106400080870b9a12a42a584f30b02139c2788c531c16321c28884a51a96325c689823101ea47e49988cd4914317542e78c470ba2318c5188e170a9613cc27384f118a6228464385110092352a70bc5cf1c2e314c70ec50b0a2239e270bc5cf146214f45808c6b186605740248c7b145244e41c68b7310522f0a21ec0870af2173c2e88c631c8239143a88c6d0e721da43d8843d18d137f631685070eaa46e26d1c5cf0ba6316c2548579192b4d34649c5d317f932262818562988717542e98c42990f145c28a8e40990b1c6440a4c7b8f0208741138779287d28a60418a2898bf03d42524bc18a9634ea514c38f145125663158da28af315e42e885d31446256462c4a238ba6173c62d49598af2021c2d685af0ba624c66278c610dce317a437c63f089915e600085d10b9a173c2548bc10af221bc511847508f6004405c913f192631ec2528959126131ee2e6878d0f2a31d634995a0944715e45e08bf290df15e45e08a2310de2fce05e847a94531e0410e82270ef2459a24bc799092e1562511c5790ba2173c4acc5ed18c521be2bc8bc108ea21bc2a584a912b209043cf84a492b321bc2a78bc10b9a090c05c917290df15e45e080870ba221bc299847512b2142c62849598ba2173464a89311ca2115461849318aa61264121486f810e15e45e0886e91f317542e885cf18f6156c63a486f8ba2173c8e2847b017221bc6a3851718c6156c628486f8c56142c6d3887910e24a9431585cd19c2321c01f82431b46154c22a8d028af32f042ba857911f23a24239886f0ab617ac2d884190002021c2e689311d0e1c444ac802d008a288cad086930f41288e3158c95190a116c6d149599d0e1c4489c817d0ab2053431f8e1c9263106400080870b9a24c428b9177185a28a443584550e2222ac6d38c951ca2125c3d049318b9a351c644850b2b4228a434987110f4121be744808700022f042bd8579083217542e685cf0952256428185330b6a21bc6d388ad1146288c3518931191228c426187111bf924c647c808712b2140c4378da710f224c2511c0010b9e12a472e86512a021c445f9486f92b216d429985031d12021c47c862b0af615e42ba8bc1083200042548d47007e288c43786512a022fce31f8bf290df10645118c950b9a12a44378dfd820637f2511c5cf0aa21c447288455144537f63498bf31c2e1e82437c6a30baa173c214886f098525667448473010e00045e088f90af215d420c85cf1bfa145c2858d47192a28c474682070092172c06d81031c921ec44ac4e8d8832173c5188711192a17342548d0d1d1a1a4c6ee87a102221ec455885cb1da703d490f4e8d8b9e28c47248c33008a116c6674e899b7e021a70ec6e10c4123e62bc85751782106400080870b9a23e428188cf192638f42878d371c3a17ac2d895a11d0211e434987a10e223a1e00a802702f93a0600895429cbb47a45114e4988321c4489c8c990ab1) (ReplayFast.packedGroup 6 0x4c7448f809729d62d9c92587a3005a011415e8d00864b0e3c57742bd8c462ed42c8853f0d4615a42ba85cb0a0620f41c3882b057a463440e8841064920ae418882b11ce21649398b2918464b945e9483d8c4618c441e9527202a3d4c80c900f20363e1c0a186c323e249ec271483d8566463440c93f911563efc86c940d21bd011e40b8659237e011c35d881bab920262023c8170cb24ad494b86a305f201a404c8097020601140238323107a210c41f88ab10e6206c01687b7249618c413786231b8614fc2a584291f1640a4a069022a56b205c32c925901314a5e09893530eb915fe3d0857f24494a3e1a982f68afb15f40e8528397120c5c5474d73887635ca912c6d709fd481e1998384a3f3152c29e46478c8e1c646ca42df83960b7a8f4d28f2591205e03495c3102d38ee33783b105d1205e04b94eb1c76205a8dfc6932a3546ee0c2838d271946768a28406a30708bc11e92ff080d46061f48214a2db4d4caab916ca2a32a3c8a88b52a2db19fc18751678da613fa8b2c25b02693b569a9867e9c3b00ec21247db84d601a420b80430fb51e763ce85c69727185c70e4935926a3b545c95151863a300a8a2c23106253b5618b8a9a9d1b37241ac4e89807e1092743c3df2439397607a80ef08f1392634a807a9c8f0bdc05982ee827f075c09f816a9a5718bc6954e43830e46749de4e3f81e60c4a719c0f50d2613248a74461896e52d44718885096e1182717c719299d389e2ba8bae9c3b0b7434e4d0188f638646804e1b891e571270cccf9250e11da70bc0b9092611da703c677091e44fc007801128261142700c48f08a137fe31988ce9bdb15d427f4dd3851e0c4a0f6c1b5078e07b26c6c6930892129240bc01100864ad2142c5112549098e09c82630d8a050440b87bf050a36326e6c6110c12195a6dfc0c307ba0bca6d9c6d9068513be06182f6875f0724277858884370ebc1a1411f808a511a08cc1190436047a6d1c3f5030a20326b5c165194e0abc6ae4d53846a0efa2b9c5e5264215ca699c7b9080534b625992109a071cfca7f4cfd87ca5732662c7b9281132fe1c88400992f0aa41558eea8e633b5481d456f8ae215bc398846a89ef0c6c34487af09ee12f490345798c5215e264acbaf0d8d25de5058a07005525d64bb89750055324e8bf8562990b1c642b1432f828e0cba195c14706560cba63dd4a9048531d65a98b890632300a632c6150c1a19422bcc0390af1194e309860b0ca5316630786070ca1312e1ff87b70d2a1e825f5c33506f92d9e3199282968337340b28b41197e0abc6258beb033e0bbc1a88b66968331645b382c916812d9e7218d6b0c522fac1778c4b033e02a46f68db30cca37345b381651c020d94138881906ae20cc09c8e4705aa002c6c64b4197d60bbc625819f015237b46e68b6702ca0ff41ff8b4106ca0d447004c4b97d632925f7c48f27c92fae6b58dcd17d633f45f7810d197e316462583ff07f650747198e4302ca526440c882510ee0e845c28e2f08fe4f925f7cbef18b337340b282a71ad5312e0b283fd07f2312c13d8bac98970ffc1fd941d1c66390c5f58cfd0cc637345f7831b1ad630ee3148e5329312fbe5f58cfd07fe0feca0e8e331c8635aca4c803924a52fae72183ff07f65074719866301860bac70c8d6b033e37340b282a71c8618a4138881d11f60fec1fc867d0eae38fc1038bbb96460f1c5e64b6782ca0bec6d9480b8d1a202a051c26501461efa599c62d1a5a46e257ec1430a1e1b0c2714af5aa6a133a17ec2fd22592a96a3c80ff2b8928b62d0824b24f116c60e282570b620842514c0e3262124c6a8f81a887db092c94b4001800254d41f64001800217545fc469b8b5e026a0e6c1cd18e9139e0218d52888f389c70d85131a650fb62ea85cf188e00062e78931095200041f6878b0f121e34273869b0ba6316c2b38a311466148424d849708e2111c37e862092630fb43dd89310ab6324a498c3ed0f66139c6b780008e2b0964200469b99ba17442e98c5907da1ecc27380010ab635ba273c69b09ce159a34dc3ed0f6e173630885578c121942273c6f70001126e24f8c4d229d125e51684a487db173c2ab83ed0002125c2988c52892f173c24b85571895125e38a84a9092e24c42a58980892f1c542ab8497046e126c6df87930a9a162a24bc4710e2a155c1f680010b9e12a434d84970da228c420c80010b9e188437e8c52892f155c1f685cf18a61c542e684a909ce162c11a8239092e1e842a884a48e2b288c2abca29154a12ec00087150a620fb42e885cd18a22fec62a85af07f2155a552c0010e2a14c41f68c2c94531c54000853107da00043718781043a089c3bc84a914522a8c5798c3b01ea2a941c78beb295a2d92552d49b00ee46fc5f54a2987da2aac57e8c5717f652b45148b708e2b12a438a855b269a0fb45fd4715895232522abc6931b4514660e78743077d0fb61f68c88893b18fc6ca43ed8ba2155c632855719ba140c0008d91093a12a464282310bea16442ab80fd01ea090411e80010dc61e043bc871f124222ec38a8aa50a321154662914713c23ac4a448d031c0e374c8e6811107d9146631886e30b9a146426c85590f264584ad04aa588b61164718471580021b8c3c085d1043a089c3bc8af5154a2eeca4d94d900fa058c5b38b3318f62fba24ecc850462)))) (q (q (ReplayFast.packedGroup 6 0x8d411b87930e521e542ac84a7133212144cb496b8dc6177c20a896b05e627ea4fec41513f73f549fc8f9092d71ea420b8419083610f49aa8587045a08d43c987890ab225ac1e38963134227ec4cc496b8f5227f44b589f513f71c1c0c3824f29b236b412a49ed9ff22c7c83849c981ea129a4e1c3f7021227224d9c437259126ae17b82f107a60ba24d3ca4b1f7e2722269c0e501c6134a4d1d53504a90f7e25483de932b00a400f8025002e25d211dc23b0f412626020862f06ce2b024bdc62f2929211e1b2832f108e450c146495791162e1247ed33f11f925561ee8d329283174c2e884e4924f098401c80a525ed2186317945e89ab1a8c23f84d48f5f00cc3148e532259194e3d492e68c3f0ccc1bf837d0f26354a2f2c627124d15b6315945889a7270c7df8a2689634f64044428d8c720a32205c7930ed5100e1fa83f713710f9e37d877087bf105c20c8c2285e740a452e89a284ab00a400f8025002e25da084c1090cb6282a084ca0b0ca60424179836312a63efc12a83df2a6a41944cb89a3133a12cc3d490df1316258c03e838928cd0f7e1b1825512a63efc1f383df132e268c4cf87a7080612c44c544039f7e265c25a83970812267492389a087bf254c2c883df030a09341fa83631f7e007c30984170832106c902921d24c229841c383970f161e243c682a11916460c189855901ba4b1c2e792b50bca237c47288970fa21f9c20189b3299a2992201c403135626b44d789b5254e15b46bd4403849a01f46bb43e792a616447df896307be25e44c28687240a48744c1839712ca0c743e7425588060f9c12a896288070f843da801f0c26101ca7782312b7d09564a985911f7e0f843da840729de0952179c1091416194c4a985910806102c3da83e105e624247df839110360954202440b9f7e105c20d84d30d8e24241c8881b0816267c4d98a5507be493c03e818714ca482c3d1838f14be4ad496c440b9f7e102c30f8a47135624b4527461f881612c4743898a8963093403e84b088171e8c3d3924f13450956126825504ba265c4c5899d133e039403e92b50f5e102c2f244d3849a3efc4c789df13da09541ef89eb0f4a48741cb89a700fa12c498089e88963039425a8687063a49f2201c9690212258c4ab8a0a86ef0ddc15042f387ce263a084ca0b0ca6254c2c884b10806042498d8fbf082e106ca9a82f314a227fc4f68a6301ca0fcc0da86c7103612cc52b8a670f5e4952179c3dd1f7e134c1e382f313be242440d92311356293403e831d1dd90bce26981b507e654d41ee82490baa039417989e712aa242440d87d11362297c3f1807d096a35da179c249096648444a688e1059a200c179860b818607b2269d535263609247df89f3139e27e40728909103612cc4d489fb26864842205c31d24ed0426201931b12a609247df801f0c26106420d836307ea06141ee95350c1604244f989f90baa0394259921111be1f440d881b713ee163c3c487951642101c1509144821306141fa82490b223efc20581b5078e187c4a08a4b0f5245c493992e70e1a041c08486a309a6420a30fc1b5030a0fd412485d501ca1f44115880110be07b4972861b81860b34176460b849229444ff8a630baa03940da84b31b4623aca348a688807254c7df840301ca25e2201cfbf0c364c6c4a982490b22182c4c4896912d61cbc1e381b507ba54d440d83910806260c4c2878b1c5247fa305cfbf0c364c6c30581b512d5186e2ea89788c173efc30588eb12f22624a9a8d2d1305182e1fa83632636092430d801f0c161864309841708362184406817f0316187c150898912d625ec9728559059a1e64187461f8c36182c30c8613082e106c4bd85590f162c82258ca0b0f6a0f9467e8407046212c48ae82c50722187a258ca0b0962194a4aac417083606140c389e70d8e294a258d31b2a7a254c2c88fbf049200a400f8025002e105c20d8a3b144e28cc4f889750f5e12c42ea80e523fe0fcc0da925511d628ac6d186c713b923ce47987090e0e252c363895492c308b4202495784aa0f7c65f46539416194c4ab841708361b1ca9a856492af252c4b0895f1d920f9c892894512ae0f84a9a895b0f5a4c04118894322ba09e49d4897c92c3252c4af8ec92a6a256c4b083dd26064c044a282450462250c60c915d11c609e442993948ca7282c329899494c34bd453087af14c94bd63d587ad14bd4b1e4d88a611306570452946538ca64af61cb8e868ca7419432949959416009400b80db1329297652e8a62a56b12cc25e8a4ca52f263c363899894bb165452e521f8f5624b2892c4190836342a4cad0d907ba4c6c7df920505e62914513899513e228cc16684b31299437e3dc8b20a1b30f9417b5029a052166c2d08a58a05326742c9899a9eff3dfc79e810d2171408e0bc853ca0370ccc1ad501585b20bb27dfc69f082e106407f84a69f0f08d4117821098471a4c24f4bd3838a4d5242bc0ff224920fe0df816f042120f612a83df042120ae1278c1910ae52ea40dc3dd072234ca40bd13526a50af6a3f8360812f1eb460240478cb2205c40d8047102e196495a8aa5237e57148a78099237e4a5c35d878925120b749bf806929d6479423d854b0b15011e02388170cb24ad45529289059a4a5c8df937f2b8a4af413c82f900d201dc04c81032b9256ac719921f0d76) (ReplayFast.packedGroup 6 0x51a4471891d028900962b2801f803e0bca00bc01f002e294c2df8983082e106c36389e7071a06142508a5912b6093401287f525d62892012c95b04f617444e188510fa218641b581bd065253dc4fc401f932a121400b84a1082a106c0c386fb003e266c12380250fea237c084853d02ba04140d44109894216442dc85e314b1009600b84a1090a007c4cd8247030e174c42888bf004a04245248fbf138e0fdc3e881b1036a27dca5e80eb13ca0ca41c6836a8213061c25094b7144104161c784d3135d00a648791b8804b005c00f853f01ba159437d84a1082e10642dc8a21297e29246dd84a6803f005c242819b0806184c241818704aa0f8400f87f5035a0e1cae6401f84aa0f843da83f90212120c37d81870ba614fc2508029003e009420a841b10a2041430cc99d1386256c0db827b0fa1100e0cd8485002e1cac3fa86130906214437d81870ba614fc2508029003e009420a841b021209541fc87b507c21864082c5d70b720974905853d0eda0e4439d840303a2041463d81bd26491cae0cd80170df6061c24284150836184c241825507c218642dc920b0a7a0e1c98b46198f6a256c03e8b211361184e00b85bf917a0952269d4ef04a912862d99124890b005c2df841508361bec811425384a6035ca7e4483848e09344a243df863a4c3a181c7b9249d0bce2ad8a2a802f005c4d18a3284f7039407189a6822b1edc26586ba820b04244dd8391072e273c4d4827b2729005e4ca8a45002e16843d4824b24e623844018115004a186420c841b020a042412a8a2f087a27c41748dbf03d9046e1e39256820b074c2ef8415083615a4082815d2aa504160db85a10f52092c93988e1100623ac2e78b7d021209541e28105139a046c4af80e32412368c532881b13d504162d087a9049649cc470880316fa0f1412a81090e5a238c3fc82f3020a0c0c0c2838d03510c0e1259273137248244f48d33070e4c344ec41058f5216840db824b24e62384401810916fa1cb412a83c505e607a447187f9082e106c1b186c710360c0c0c381a7021a04148b883f70f0a1f3c4e5430394aa48241ef42f38f5249cc47187f905e6046c4ae8d3310360e1ca59894a85e71ea493988e70b9e105c20d811b12920fdc34488f2823709643d4927311c61fe420b841b23fa1e2c2008387072206a4497817f030a15644f140178052007c012801712ea046c521419b8bbe521a08dc24f148a1ea408a85df0b9e105420b84190836046c3fa87f9117e238ca3492730952164429e817909a640a421e93550b0e26044c882350f26265c9e8855909064ef44cc411b948a045420b841b03361b1c08d419b83360e1c1c68a191d0e263a0cdc24f0f52105420d82f30a7a164493988e3123a066a179c15d02f206a40c2898e83371ea40a2d4a713b9046e2ef8564822b29140848145090a14c42ef8419083604542c382f304aa106c20c85870a061ea437185cf09420f1408d878b0f72066c4c3897f12c6259c4c2872d12fa0f1c1fb868911be23bc38387090c2625a20cdc7b9078a106c20c85870f52173c127927311be0c0c1e381d71486093c93988e3123a066c3914613882e106c363839112e627d21efc417083626e436389c483371e2c1c3838d03360f7c4dd897313710f7e3c583f722e20374076878f13e625cc4ef4303934226344cd899f09a60fdc396959a82371b8c250841b0832161c3d4811b049e49cc471891d060626842698b210e420e3c4c54303883610642c386e30942046c1e287a903ae47f4590923106060f7c4a389a501c60fdc8b843dfa4620c0c127927311c61fe41ef89cd12920e3c03e81ac87bf0fdc127927311c624743719231060645c4071895f071e1c8a181c15d004a005c0cc80db1d1d046e1e287a912fe258c4b3897d0496077c59091fd11ca25944a187e7023504563d486e30bbe1ca43c4830326aa0bcc4fd83c5022a25fc4b1896712fa092c0ef88e504aa1f9c59091fd12ca250c08dc31726e637dc071811b12f20f7c4c241158dc61ca44fd83c50f121e4c3d4824f24e6238c472891d0fce184c0ef82550e56273459091fd136a48f44af831701c60452395c7a90dc6093c93988e3123a1caca6a87208e571b8c3838723082e106c1c3838f080a08bc2ac8b211359184e4d0871f09a7105c20d87070e124a5a181c7950e521e4c3d485cf082e106420d81b1046a08dc2ac84a709a616844b189a1131a26644cb824f07ee061c383830289a708b43c487290dc627ec12a83c50c2610141cb930123950c0e34683028943105420c841b13f61ca4397872d0e56161c4fb8a5b133625fc1e8875b02be43cc87e9101122a138a242c1450a622f4c2428029003e009400b897502ba177c20b841909a612a441e8237094120f625483e90bbe105c20c82110462128625089d689a705741f484d3107a0952269c7a9049e49cc47287e711be057410a80c31d2a173c0d881c313e2254c1f984d312da045a0a2c5030a6205140bc8bd313fa12162c98a2e828b1b8c2ef8503083614e424283c5069a0d4c4b582f31fc63ee40a389fb0e5a34540a249fb945a49e4127896292d71ea420b841908364d542c382350f261ca42ac8381145a26644c789631342061c383838d049e5362242c7a90bbe105c20c841b12d63f1c7e28d2f1f963f342d0902912c64d542c3824f0362)) (q (ReplayFast.packedGroup 6 0x299e29487c494cb1b0c4ed4a638c56499a434c51710d2483c20b4a6183e2090a52fca5f14c23f942888fd294c314142838fd894bf2e2c7f34a5d8f5a529c8b191ba94b702ec12149b1872626c223bc47908ee19b42c54a59861655da52bc6ff0bb61b3c36886b70d721e822edd59d0dfd09c6314827080e3176c03846438bb6190a39bc5db0e6d15fe2ed857e94ab176c9124a538bb636ca452c5db114929462ed95bc949f176cad04a4d8bb6554236bc5db0dad292e2ed95ae9493176c8934a478bb638b2522c5db22791b662ed86d89487176c9bd499d8bb626720a9c5db02a5266e2ed899a947f176c91a4a3b8bb648aa3b9c5db0ee528de2ed91548f43176c3d042438bb6090a519c5db0dae500a517c5db00e21142515c00b000a0322235c60108d5289e03382c7255928968cf918e944321dc3f088fb19c528663668330941718ac92149ff9a0618820c4c2c5031110e643b88ab087127f601982b7166527ee8bb886b02720504362934f0c5645dc2a18871071a50ea4fcc365065d232e15a87ae8e9f0e74465447d8e9e11f249fc62d127d27de362897693eb09c440f881d120223ec378860123e5150e8bb803f0a8527ceac68b2293e3020c5f34593956e164c55749eb97fe164c60349e993ce31b4631859b1671279e4f38b3f0b262cda4f3c5950b42319a4f2c64f132e1aea4f1c7b10d75277e2d795208d171a2c55c47218d32005a202c3910e4225cc1c08789080926ee3d889bb0d7527761c38cc5126d276e0a1850d09c125de31585110ea223b449440238a3e49fa00ec9db004e0074011801512ed276e1ee876c841f08e4119820e80e301c475349d9839e1d0c1ea9508935f11ec336876e907703f4015474b87ae0b843a5862089c70364069898e89a7043401992532a6d0c1e02082b7235225ea0f3c14309c502c630a86410c7e01d40154097812e030c0ae80b1029607c44d7932d0d6e1ae411684d30c9a193c162804903e2052c0588237046a0d443b682ef005601d422681e70aa208ea0f3c73d0772074204bc04901860574058814b03e226bc99684cb095208b426981b1198a548c01582cb04f20a5414881e7078a0bbc1668bb5012e2ba46068c2117222ecc0c2838d0baa0fdca7a4097812e237c41d8b89060e2fe24e9c7390ed5079e5da89d303ce2014401885311c2025c5748b171841025e04b85e693a72c6c55c8b29248e2cb2183c68d060d26be11a81b10592263416389af198a0df43b683c512de264c4e98a17030a0e343fb47378c421cdc328426184c250124ebc24d00fe484c359421587de0852321c6432b4d005e00b9356939f005c5c9411f802e047a273c01709cd1cf600b873c8e23005c38841cd802e0732485c0171215273600b9314841b005c10649cb802e558a4e3c0172595271600b8bd09387005c93249c1802e4aca414c0171051205600b88149377005c57149b9802e52020e0c017038126d600b8ebc9363005cabc49af802e520a4d6c0171c1526a600b9540934f005c77249a5802e4d024d1c0172769268600b9318933f005c9d3499d802e46f234cc0170d31266e00b93309227005c4894999802e457a4cbc01724911a7600b869c8ee7005c3b94995802e475a4c8c017226d263e00b9138931b005c899402b802e00aa310c0170c4103068f280c093171d4433d4989a31e19ec88387512209261e36293da886f10dc8f4423b847208ea306c60d0c2a195a329c24b0ca52616282898882131c240844983854e325a067c739019d0c1602083048c3b02ccac1433f8c3a0cfa4c0ce231ad525fe07e8d8c92fb1a546e9421b82aa086a142c62b050925e63dc91a692eb14d46c845d78bae312a4b6c18d17d5072626295c6811b0724046496b87ae53724b4c0011a85259e0008dd892cb000471c49638002332a4b0c0011ce1257e0008d9c92bb00046f9495b800235e24a9c0011a1125460008e729297000472f4949800239ba4a3c0011c99251600b82f90f1e496a065c3890195250e12592508f8f099c3e3433f8e260cfa49cc247183124d61c692ea85630dac7f58ff905623afa498c0f5229d24bea348915871a1864471490f8f664be2479c9ef036a264a477ce2f0ac923ae019954a91cf1c240c283f70ba206f4115946d10aa0c041b648d180764faa465c6cd19560e7a202c22f080920f69e9811c8f9f38bc2b1478f93821c9e39393cd04d209ac8d9879926de009c00e8023002a254451b89db147e25d40828a1c8f0b01f40d5476d84d60bba3adc26d04d60f5c92642c3802e03d41fe81950e320b0c2ee9483016204d2398c3ef1d291cae1258c188e431e4c3c583d112c20efa246c437112e22fc246877f2831186638481850ff2214c48e81a929761c840ae93b08c271904163922c8b7f152c09844d381ea4fc2258d4e71ab24ef2250c207090b02d49604483987e2cd42cd8c3c883724d45a14419832a1c64a4244178c56109a20ad09d08ae424a201c1b511a10dae64b87308513174414442f3806a12c200bc9a3002d0a260b1893084f71cec1ed924084ab43cc28591008337414c35d41458e0e232c49c41058f56021a012c185071a4d1c9754017802e159a00fd0531c7d005e521801f002e105c20d80250d8e04142548995248e2772084c38b0511041620b80250832106c62186c7003e005c3d689d7132a) (q (ReplayFast.packedGroup 6 0x1b5c6454221a75e491c92982c901aa034406b80c3078a177c1c385670aca0d441a983d5068a193432782c524e2067c22482210d72048c09586b707da281c4c78e732b0a11960e6802b0b8e36721f6d2230a9628bc2a8801b0a7a15f411d42218bbe159429f85670a0655eca8a932d1b620884ac28bd300564e144f389ef12de285c4c98059142108862ef84352a4a152c4d3853d0d7616446a987a308ca49ccaa388e311be247444b865307da32dc1108489179d194e596870b163511261ea83c523de1324224854b28e64cb47dc802b1436264c4798652a4a7491c164813309920bc433f84a92736193c32683872ab6177c1cb958f2af6354c58789e70bc2238c48e8c050f5a5592928c091131a263c0a98558a49f093c56f524d8252066a924c0bb05d148c658a835ea23b16444f392310b0e17641a1852106bd442688e8e2d2212297a405cbad17122ff45f3880b17f1491e9d78398a4874cbc2e35241931e152c03a4b4f85ee0bc41ea82cd16c22d3c9728b10a47b054c52a420daade0fa410652358d1e337a918c59129e6279a916c9cb0f4148ae14792589fdb1ec47f65225ab8a18fca44844ca4270ca490d520988aa2c7a8ffd22327ca4afa8fcca27291212721b4c2fb06d147a62ca8058a26704b409282429fdb4a6492043d78f620f5c39d92410ede0d2437d80eb039e170a76bc36b1ff23b0c1578fec93071ec43b7436b86d6260c15a82b31dad41266e382a71ac92ca680782a720912c5e5948b1722653fc6a6d8744831b1474299818c9dbb3fc476e82a71d9d475e7fd93f9210146f684893f9200535e66bc8753157946ee838845520e546a63ca876ea30705bc0ba802aa2f743749fc9018a2e30114a86817ca2bf09e414e8a3b82ca28ea8aace2f28f21b1a8a7c713240d45160e68588983308e460c4743a70a16221dbc3b702aa0d0a2c6c7430b19450e1fe89910056090c0aa838497e707345f9513d86860d6289cca4b0dfd16362c6858f0a3a489a89bc6952865419e838907520f6419c83c89851ff144ce8019041055241da893cfef1ddd38960198e249b5b144c6d6441988321592458c6050c221bfa333c98f1322441a056c667015a12044588c9ea24b19bc3d04ce380e2338c121512193a6172a886c1950e32481a883c63d0e35441675f845b1ff94406ae28ef0a1f3340c91c50f19d7e3ffc22b8ffc887310e47c2448393ce120a0cdc7b1033543be5828c6b29c231ca875c9a326b9434e56f8c05277a2ff2868c03f1f09413663d8380a09718a4a1e503995be2f1eac48bc69aab06146aa9394a05308f41ba8312a0474db48ae4ff38e260e122a1c5170a8537de5258df6949329241654ff1856a0abc7f94fe5a4964e927f1c7ab0e493f56315862f214240e27e9c6310ec2293a7dfd271033d29263208a488fab06843ea4fb9868a0d440ad4f91823e067c0a94f1b8e3226c26bdcd7b1e213c5e0b9802a9dcb4374788845721c53b268d2853c9d7b26e44c782429d4f1b5c9134e95846609040974e8f9ce629340e84e738256048c1214e7180d60a82101c019040539be1c183450709397e2e585c70a3a10f2726d35315e91cae39580cb11c536b66d691209c73144c52f4e2d94be145c88e4203801e080a259c4b317f138a62b3853d0a9a1592711c24f14d9382e3db85669bef1b5c29e4df3836a0fb26ecc153244d374e32184509b7f142488647138e2e1c4c3104dbb839a16326d9c66d0f4136c64e8815a9b5b145c28a910e9b3b054c29e45558aaa15926ccc5550f4134266848d991e2e115478a4d9988b2116c8774d91a2fe15926c6c9cb0edd35ee86e845b21d535e678290d108ae434a6bbc233048204da080c0b7020135aea4485649ab315948fc85668c930d8c9a743778c920dda6a9c5c70b961cf4a714d4384f2059412189911491080e00d890a83f3080c0fc82429a5f292c36c835e9a5b01141b04d15a4f6276a0cbc19704850d061a086209a1343e478d845721e11ed63da919c99c7154c227413584b204d266bcd330ca1332e0a6802a8eaf1d443ab908a997f0fec19c8a4d005532ae63d838288734004803900508723d42625c1e118962082650c0bd0485325e0e6858a99171cf42c34c3f803a26441c18c3f18f71e2c3cc86ba989700dc3f887e126e1310e3318cd6987f30fc0328094987f0e0c31e86509843195c1cc863d29a530663cb858c981b19649e2856497d7404482582a720e52f4e2ac878b0f261e643cd86bb149d2f4631692c2976718a40014b938c5218b47f44b8b8ea22cca5bed3b728392dee3569596968700e46504b358cc645ea594d01320ee0a9c8264b17855a0acc7f845838b0608ea587c73d0b1923f6312875111fa262a1dcc3b905d11fae32b95c3148a0fec17444398286078401b84390fd605aa53cca79095e12e45bd491988b6213e15a8b1e8f8f49c46cd81328e834b4c77846c9899245820c6c18d02b515c63809434880b1b2c5d743d18f5a094404092e0879b11c43a083cd094d0e9e1fa8185161d0b9619983d108090166399824b0bc6237c4648919082206dc2b888e110062164471885307e61eb46cc8db107520e9c36480a502c2057c3e393df22e222d402c884f272a0cba0e5c2e503964ba2571c62f29552b06037806b048529a628b803d0c5a44b43ea8b3310321e9445584b114c9) (ReplayFast.packedGroup 6 0x2d3a385c2f1075a0ba22aac3b305dd106620c80cf23de025c2648c7b1c6615543859479250e0b6c039826d138e106406791ef012e1a4c2648c7b1c66247c2aa8b670266011c6e195271371271e06a899e937341c49fc8ff88e1718fc1c194890322114a2aac36f06e24d4c7379207283a0bba20cc26d012e0ff42aa80d701aa03444c8870b066a0ccc20c812b1d1e4894a6d441984da155404b83351226035406889910e16055466280d7019e31ec4dd838300e610624b7cb231be62f3220cd2712a4e1064a6d896f13ce300244ecf0b056a404a0aac0d104da03544c883fd02520554655470b8aaa033c04b836f24b20ccc1a282ef2b8650ba2aac0cf012e0ff443285550d6e489435c95c31b9a0ccc6b5837b0f42564c7f843ad85e20eb417b46e1a9b60742329c67f05e115564328cc5019e025ca88813318f60e0c9f28a272562549ca4294db1371055613681270242019c0aa8242819f025c1c980ce867f43bca5889ff180107062b289d10d8d033e04b80cf01aa03440e08129058e31ec0e6d507138d070606780972a460354068833f0c9e265c326862113220ff44d882cb0f161e4c1bd8c7b052a1b2409581231ce6244c51b81cd06b24774175867282ab055448940cf819e025c9158565144e5222074c58f0a4a2c3a067d4170266025c1fe85650e32557432786b905e244944144097819e03a42aa81c101a2035411095230e6a26ec1f5864d0c9e04ac09182cb05de18844d082e10546350c00d809722791556074924d0383564c074c221198a40e406781c101a203541108555198a03a4264864d0c9e548c35b82cb2b8a49c4a108565131e1ae452886210cba159c28182a50d4645ec241ce57289a2f9a074c0cf0442155416582790aca070406880d52a46263c2b3927101ae193c3268c7b2626194cae28559290a4e1429084e912de47744f289970c424d9424189e701d21e8c3398d7b127a0bac6bc8bca8ca7155499680cf04420b2c2b281c101a20354a91898f0ace193c07a8e3323de25fca0089a11c32470c299889c8aab08846628a07019e070409081270252023c2b385650a06035c1108cc524e20354068864f0d46263c4c689d117a646fc9f286bb1c661e4412185d917e6197481c85c7054a30048bd8e5713ce405a16fd111222a115c79e41c1819e15940e081330d72132425494171d2a4e6caae82212a46193c3268cc505960bc4ae282cd0cfe294431089ef0cde0b8415187a1148e1c0481c8c0113e630143298abe8383033c327864d0442331403b80912ab60bc42b286e126f2284450b84a90d721adc09681250cfe0b7c2aa85590e021e6c12181c1176a40e46009435180915562b282f12ab605fc11f8555131e063c3d082e314a6188436882f1059a563c1ae815d207230044f9870b2829285ea888bd2942315942b389d109d2263417186208dc315942b382f105ee556c16392590c9e193471991ef099248e4a0e80bf0aa615442a5931323ca0eb44c686e10a7236c24ffd2d915bd274e92885648e174e0ca708c0686d3413c83090e306d241f2067c221198a24dc067425387d60bba067ca112b86183412989ff13a6488406a80d101ae030c3d88221198a159c385812301624a4c13d80cf1dae50bc17783c516b62c445af8d3916b1274e06b87b107fe4a5498e928b24b20bac09595b50c8251f4925801b0c62274c7474a1184a649344ffd59304a51c2e0cd825384a61c2c92c95b50036190494a82eb251608846e68657068618c41ad496fa1b6405c83d90e912323c3a385c221198a24dc38543418eda0d041e040b18c7a18fc2b38565131e156427580b08e1725bc38549938e122afa4b7d22104a603541108cc51dae264c09381290242366c30695c317ce25bc9f2863f1b2a154c0348e3317e6090a309c1550485094e1108cc50c2604cc49b8dcd099212a4a0b89ff252a4a2c92c95b704a60b3413c924b2b6a2ed44f98631001e006c1a1835d02fa30142b285232962156449e8571178527fe91086130442331476b8b5293e72c0456d8b07129a2aea4f7c2dd252926e6600954713e643a2309c61324b2570c9bf8cde932741240b2496f962e25bc22a8bea92df2ca4838470b844233145a942218442096c26592470f8e1c2c3268d7725a604547248ef12a6a2f9a046c08d0b91212e06880d50aca263c2b380d7122636c4116823708c91d0e0e389128dfb490c72f92fa8443491c1cb8221180117864dc92488afb1dc44e985c28443491c11085df07d61db44e58fec8913030c7df434185c20d041df42218912491c92982c901aa0344110876d054a177c17785670aca263c3a1857d05c20ecc04b835f0dee1bf432686208afb491c15292530592122411082ef0eda034406a85df0aca263c3a18239099219fc2b3812b024612a442580d72af60e1c16292710d721adc04b92590afa19bc11d911d0aa21784ac288e308ca2474371872318091d0e264867f01ae177c3518e730ca61e5ca3892430cba3a0c66987af1afd122692392530592035c110884b0eda0a942ef86a3265a193c32682c524b20bbc2448e330e86194c4b782e113fd25bea1795450cba446481887af1e6d23ce764835e8e8719346a9470b8592491a16fc09107f60b7c75e46538bbe16443a189e68afb193c326876d285e188468180971a5d122687c941c8893)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ba47ec50711f934be1bd835c9a234fcc896468b8d162bba643c01b190d340e33787448c3f04c430f44cf80b2133a662c70d0c452afe55f82429957129407e92ac86d7400c77a82b720ed0ac61588ed706d63aea5deca450c412bde389838283a3322c0e84ad595aa2b1a1c4c389071e2ef256acb49071a2daa38dcd2b1d7d0e2e56a838b15ed190e3d086430e35321e00c81d115812fd6a8b922097d71d8c3d04bd782a20d0a379ca3729e11bb637985fb0dd92f3e0bd8f16979714cc643449f935a127a596cb2d17ae0f1c6144b9f8a6654825afc3d529852d6654784b517f12d5e3e0844093bb27748c64b5580b21962100c761148907de10081f704852d3e1fe815126bd19a674380da8c272c6418c8b3a82a3054430944758cd211d2594cfa70a0a3eba58bd1730c2e37b255fc5832479297e334847a94b30acc58f4a478c8238fa1e9c3d3283919a63348db2935354142ba8a9089f715d427d44ab895626a20d5c1ab049e49aa51dd091200642bca948fac943b29bc58184bd1601286e9a98cde942f45b466f49dd80822772508c48f28264de2507d16d139d27fe43f8442902f205c9ba49f7807627da4fdd109204a297c41c85151b7d27be28b89fa87670ecc3ebc7d706850a6e16e829a93cf2d5ca5f8b5493bf0d4417b49dd807200f47a349d1894e273e67c85192839271e8458fa50a2e42024e0d009298a425a4d4ca0f186526863de91b4933f41fc7d1851720e125c67ca903d0a1a410a34cc699062525be18b831d173d249e14c89a49217156c5fe486d90da1962473d07720e240ec8399055015a41d214dc29b0c4122a683894c51ff1228e009922e90db016404c4869908a45246c9481587ba0e62346c0331c09117e346845e818303bc060416d856a05b2056c45501590f4625c83d08f8f00fc434479f8c5224423a0c7ab2781005e9e680168dc3181c4e74549895a152236ec71910291b2639389a08d3b1c9c34e4623849647821e6c6970799072e07b81ca8c1b1ecc4ef46098f5a49122aac04126c50ede36e83b6899715d4292860708f6008430484fe899309e451d44838e66239a144c24705111046208892688331eac9d540ab84ca02aa0b6c03302d90fb602c942886d30f1c9b34341aa0e267a19ec76d13810cce2908ce684433e8c8388ff92a5241fa10dc1411fed071e6028c070dce2fea0cdd28316a505561c78a9c822b071c1a040cf82f24b0204bd1a505c24cea046d1bb20ed016602c84cb03360164ad593c50996096c3db811526261e7c31d868f012e557409b87c71cba035c07880cf02aa193c03d8741143a244c4f289a90119055602c84cb012e033c08a955d2b56096c09b80f101aa035ca8a863b0f6e1b248ff8c7b24de4a4c3068385122608841ae81731cea2fd2067c05904b6132c04b813701e20454aae87b704da244c067833d13c9033e02c8115012e557412d84cb026e1a3c72e80f104da244ca8a87b70d9247fc06a87c70c7656ac08186a324de0cd411089dd08123b5c1368cbf03de0da482f8482812f016408a84cb04b61edc36491ff18f656ac6cd8097019e03540688155054a0b2403d88e907da40e40e0d07320e23fe4904907682ab0164265825b2b56289c08a863b012e033c09080d101aa31ec949860d02aa016411080cf01ae4f141ae853322e10556a359142819f016408a8db901de56ac91a409780b204543cf825b012e03540688121138a023c51f8dcd019e25c410d8554819f016408a825b012e034409080d5138a0194ad5815506660d140f782ee812f016408a868f2b5636e4077870a80b3025c0e080590992106406743bf8d6e1ae411d40cf8aca159c71795c50d8e3884291947680b3025c02c80d501a207043b689910dc21064067932d262631ec1df95c30c460e14318835f05de50bc52c8299134a05cc2b343c3980e168459141c1878609641e9809700b20bac94a80d101aa035c20c80cf0c1a2644311860503821064067809718f6532a425d4b10f5230a20e0c12b07fa15940ca8e2f28f2070443643ed8702541c4c843c380b2034406a8419019e025c30689910c46181431883c309921adc35c8d9107d60f541a8812b01aa03444c8927101ae0ff442585650ace006c1f6886da9b63a3a1e1c097019e106402c80d501a218344c882eb252a0f1437080d701864cb49898c7b07860e14a3c89bb1802536c43687a9180d21b64f3896e8dc301640948419019e025c63d946b29d5188e7f2865680b30164099809705e2106406786232aba1ae417b856507fa1c6471787a1255a006471d4623819e01640999259249618ccae480972aba0a640e0856729ae269202cc419012e016451388ee80b3563c0678059012e4dfca86928b09924f94370809707fa52848994059819e543420c9511012e31ec06783850c8244dc17b83c5255e4a5416682db25624a2c6cd890b005a195c311886d27ca228c4f1891f012e159c2b294db0a0614fc60289f31802279c5e68bff00b22c8a451c0970832033ca888c7b070a44dc48f954690db1064a88809718f60e040678385226e247c17b835106a61aec3d189e3070e09e403b836302061a8c23f91ef0262011c29f8dc310da152c45184c320d642bc68890a891472ed406785670a9653ec4e3486d9152228c411886d231a4cda4e3d27311c6237c4168859057e) (ReplayFast.packedGroup 6 0xd141f482df058a01646329515265a0e5c1c9838700b215946d88913184a12ac275cbb5180a55a460042df85d60fa477392cd2a2a4cb402c927118ca0e5c1c982c504b604dc2ee89a323fe3ee4275856309e62f9c2e481c718160b7a275c4eb17ce016479a8c0322e312b45fc4f35a766202a773c39707260b141f480d501a20bac77384658ace0164266927118ca159409184649dcf048c1868ee724e23cd48b78bfa9e6b158c2f8812b024649c403d8abf1e962fea773c4c702460c34254855b10153b4661b8c390dce3c926ccc5f11b3135167688f351a8a3b9a4d0d41d19f20f6c4d0516f8bd25412232c98f184a11928a1c913210f016484384cc9bb3153c6ec47578eaa1d5c85d5121a16e1d4c85c4d038db2340c3d045c38bd244842e14baf8f1a1e543b54545975e15124d5c0ef19bd04d609a80ef1355409e314929d29313b3e39d87b30ed51b2e36583b99e4e4fe476740bd894e02f48a1823a817702ec11d866f0771325664a917e9fab3f548134827904e45ba8b6c26900e600aa8a4d4631c29450e2c2847aa27b1ce4a5c512782a20d6266dc791266932ce312867d230a45da653cf0b0ea2427a042c0350852478c04249879966336c4c38ca691db18ac476447d82ae11f22c0c059224e04ca23ec0bd0b0211f23a7c6650e9d449eaaa812e8767090c0a883b295d32ba41268a9885c30b841774ae99c462ba2535d5b314d62ce2860d0c11acd3fbe8938fef1d8e0a9c76c513783b640224ffc9ff12f5447614793529c3338647b04e2384a2388a23bc4770b11350e2888505216931e6777810f1ec107160e2853c95c342647d3906915c23ff2572cae5151d2a4e54988990dce2e52201c247080522762e785d30baa31e21b5c36b1a8622727b4c5a1156d0456010811505d1045e12681168b1b22c4673858c8b27164c558417182e21dca79bcf37223a3da2895d0b10a1642e2080c30902013a3674683609c731f64004808893af1d4c4eb44e7943e139a5e5c14b17950ece05d83b28d331c9c34c4e2d9c5a164471c46e18e4e1b82665c26d199502c630a80b0941b1e945064f91804e3e4230cc38d0c31120e1c684829fa7003c9204c218c623082074c73d01d132fe3b28fd294af09b465f49f58c62295a4ebc62513e926be25d89d68eb702d44d7474b8eb61d2a716c41d1c5938e620e8e388f0b0e3c3c2417782ee05c4015512583c6420a0e2c211037e0714280511d8226044474d4a6b849e29aa88ac28f29111dce13c81650ee51b2e365920ca2133c4c783850b1e1920a638988288ad715ac5574b5996b2300a605cc0b1645306655b8a730b362aba224c611183211227b4cef9021e3da2185c291061526964d282a2a2070b2443650fb83fa07cc51f47bd8be21ef20f7c1ef094d3c8e28a8f22a1f3004ca4950f3a8f6158a68ecd7f03c2347255fc54f0a9a2afa80ed0f310c2407287bd0e91f5a42a42869090a1df0614a4d50eba00e218484a50e9a122438e43090029a3703444c78d1a89cf007471b84e6a1b744cc851c5530ac9427e85195a51df9422e3d99520a113244c843cc250ac941ce0198084a0c31a74a00505f8a22218282acf8527f23e9a790d0f721f6115c790489991322a7a34ed2870d39413e9e480fb01fe113a34ec69d2b8a1814a455045a01641141558efca093156c9ac4ecd8226044474b4baf855e0a9c766456d8ada2eba810cb1f20053b5676a941c8adb5324810856d20690c2e18589a49d6b3ad47d8503b91e64a6c3c34f779fd64c7c81e4f37a1563ddc0868f36a04b043c8db4f4b8bd227ea38dc71b1ddd3ad675a810d1e95405e12d94fc9fe3424c84c850721293fb69a98e3f09a13f969438cf910ad3efeabe85092b293a8601a803f1d413ade9cd8eb727313ebe0fa82748ce709e40b2867288cb04ac2328e729ebb04347ae4f25a0162c7c84c469da50e571434e959906193c8e2888fc29d83400c58f90909d6f05c40bb90ea991b401c58f9094975f3b3498f8f22907703e441d4b659cf644ac61a47878f0e0d7a0fac1ff03ea090a579c62d191a4632551c7cf07312a3636b922884ab095488146db8d1654ac041807d15191b2e7608f250a0e3caa1decaf316ca01f455143bb8d962ebc1de83bb0db63ada7cac1c50b1109d6007827494530fdc5144405880a4692336c66d239d36ce6d986788b1f198c6c8458d8e7a163a0e7c6cb264e19fc0e785190672163279ec7ad279e1eb438f420184024a4a78bce4725813c2e84a8ef908ae427a76bd03d051a4232764c03f006a3aaa75ec9950ed53aee3d88d8c94b7516c33d40b7816e296a747c67b233e09c21e7c44d089e183c1e74e6f80b22a3a72fc3fd126d05560aa8a749b1b00746c64e5d9396468a2bfc54d0afd37ce16582b116a610246f94d03876a340a72bd08b21121d448434c2583263092729c059033538ce03f8ac49c4319946c84df3859625546f98d6b126d386658f8f50925f093c4974a0f817e283a702c207258137ce4aa8ed705962d4a612c0fd184936fe33281da9b7302e423d4db3a30a1092535c251049629aa6cec5330a620d826cac5b907cd364e52680da9b2318a4729918c9af7292c6b7415582aa29b26bccb2d071e1a2a6bbc695124d0b8e17180da9aa70d6ca2183608ce705bc3b942e3816a0b8c3394d4385660ae47664d39ab0e)) (q (ReplayFast.packedGroup 6 0x49c25482c900ee10d48fc81cd083e0ec41f78219067d04d683e90711ff23d7c83a80410fb9049e43682c700b2008407a84cd26a604a46328c59059201dc17885e1026a063c21a91f9024e07361fc90da824f563c093418f93921e34a04823e826b02fc66f412187a6268207acd9b004221b416482a500b2048407a84ab21ae094c80940f58242366c02c8c6518b2008443682c7011e024416482a500ee4d4c07a8ed3031e073421a849d04d601ec4988bf3083e0fe468d8134883f2ed41d8c059180230145f38461160629745e2426ba0e23fe4129cdc310c1073615284a500f607020c7c86d058e0b246b5412190da0b1c04882c9024203d40c7958b094a1e643c69409207207341c180b52a21063e0908ed301ea21b4163935300b2319462c8021011e0b2403b8435093a47e409383f9026a09648e689130f1a063c49885d92389049e02c8bb51756300423086aa824301646328c59004221b4163808f01220b249f2825304d618c49c083b1083e0484093891305d651c4479441faa222bdc81c43b190da023c1788121024e0ec2135c86d011e09ac1788121024e034420f83f9239a1e2c4e9441f85e20ec64898b4f207109ae1358135047d09ae436808f0242049c48982eb28e205441ad425393aa38fc3cc878d039a502481c423f9ad640e2010c05918ca094c26393e51b360494254886d0592102412d82c700ee00843188cf107622f9c1358253098e366c43682c9058e01640108631081233c46028be70ac62feca449039047e2d0470a8e111c1a107c3728976847f21b41638253098e366c9f2805918b2319401086310ac604a4178825b024a33c41d885e10c0a1a8433f9129011e0244899823f1b310ec6047809107fe275471f802b0f3228dc0a99251273d0086129886d02520bc489480590b9a04941648409058e023c04880772a021a6401084c705e219fc254825b00b233c45f3823f04d7156c5c48bf9086e2ff211fc2f107621e5c3c4805918ca173462c8563157e4514ac9874480430164328863d0b9a094c092886d058e1a64a8084c70cfe319462c93e505921024047809104d613ac1fd823f05d21564678855b004236ec27f44eb80b213aa135c059098e12a4204826b09d71e843d987bc84d710241fe880a84a7094c13582f084a70344436805904a631944c6425384b621b416482c702422d3c01380c304d64ecc204808f01220a9402c8d9b1f22094c27585f50f121e343c88c97146e054462c85cd06ba47146b789310a06156c9f2903911ce2f9c40587b5201e115480847b590c243545bd90dc89d7094c436812104b6030c6cd80d705920b1c5a784090f6a1e440cf8b9f09d51ed6129812104b621b41648059146e05441ae85310bb718c42ed425384a609ae3fb826b00b23164a38426b90da1fdc090825b04d61ed417582c911e728dc89347f780b2316412d9203135645923dac0911346263405991648f3b4264430900a8ed71e348d446fd87ca1ed2365c63f1c011a2e2828ae28bbb144c430459d8dce23042ce4589a1e602522b6c5e9099e33c223bcc35154212d46154465926a4aeca5d445d9e72016c74d437780fe29da19ccb69158e2dac5a482df8f5a24ba0d4cac106ed05fea07909681e3016463a40eb80ea277c0bf82c500ea0d1c16f80eb0ace4cb4177805918b206a493880d701a21db402480f1179d06a65d790371c7e50ba078c2ef141e4cb4152850300b24ff429985650b1230944f484ab0d96446487f911b2062445c0198753166503ae1a382ef01a21db402c825b026e03c45e78c5923d6035c99685dd285e146407585c882ff05fc03a82df058a048c0958a370eda450a0bfc075024604ac51b839707260b7c3b68049070e035c489817d058a49c41f680d700920344281815d0bd24ff42ad886f2b0a05fc11a847717ce0fb4437877101ae12a406182a50672202c02c894f293a2cb434587ab175a529c49087fd0352091c59143398ee23c8480e83390ea2407c43090f48673319c59f8b07036e1fda16fc35100eb01d416f82f680eb0e5c16f805905de23cc2328c590eda0b141c9835f14ae01d49a9942f0672422203ad515265a0d7c17780d7176a0354068805918b21734938876d054a12ac8e7879d285e0ce41da8913134601d421a86fd0e8e1dac3d1845d212242948578fad1ab242b222ec0510206159c281856d1802179c471888508ba4fe48198f8d206a40b46acc66319651e764a78e3f06861e54829879c94af0d7c02c876d024604ac2668151211123ce23282df05de03541f6825b00b231643b6839306be23cca8a813723a603c452b942e91e70354068825b00b2173409185ef02a20d0c4a783b50766542c33387a088cb0b7c02c927105de316416284652a2a177406a876d07260d7c47983391226268c6ac807491e723cc2b345dda65a03543b6825b23d6548409b942f0f124e844d1446585be0b142ee80d70ee2035406884648bbb016462c83ed239e04ac09182df24e20bbc2e6876d07260d7c0a889130686253c1d981932076158a241c2ff09050b7e1f582de89d71774275877f8f4e301a2eecbfb038e2b7c5918bad182a3012275c05918050fb612d80f5098e04da16fc39707260e1c16f805918b20fa427583ec89e71dfca1a44eb8266131c25484ea87db04cc02c84cd07da405c4d542df9dce) (q (ReplayFast.packedGroup 6 0x53042d9817b0816391c4d845b3a9820e4c1ad814d29e2564a20ccc0318021eb45028b23179a28242548bbb180e0f145a987310dc62b7ca9394690832238c46f8625123a23243b88fe30b221c1438191930cc620245ff85b317f627c49854731980212a456f95270d31033613b88210fc2206443b80390cc6029423692a1019a15a444f46ef9ea63dbc7b9905f1ee119f632082b08c8b145c531455790da0a9458f44e5856e1f52258c6310ca10c9e36181430fde24048dc81690dde1e940d084b0822719649258df280e718b401982b72259002e03990470016044c781400b8e620c9c0108073208e40340058d0510ea208c182906e8017011400590c908aa4bf48624327864e3c0c0108eb106b90c9e039904702274034155800b2192044c3ee90c2822757448378073208e4034153811310c2430a089cd9b00e6411c781800b2192044c319900d054e48dc7b690cf0d5a0c9ca4c42a985524b0a005c00b20dd0bf631f85572431002e0399047201a0a9c86786290016206418292c32186452c7dd400b8cfa431c322900d219e18a40399047054e20cc41288ab074243147038dab091e430c82e80410cca462416a8f6d000e002c8ee82fd0ad20f3c2ff853f09ca152c865467d90163db48068073208e19f418287bc8cfb202c7b686450f1e01cc823900d054e20644108833104a21cc42283a120ba4314059863f24e2430c6c5867d244615b422690cd0d16432ca578fd28cfb202c7b690cf201a207447d9271218601cc82382a71bf6191440c8825074243146c588610c52463c35186630cfa21dc23f935308ce2d142cb82cb01d65094866480ba19e40343148073208e0a9c01c949910322084510881c8c8b4034867862900e6411c15386451eda5264410881d0fc223ec40590c718862d0a405c073208e0bec82e8a0f0fef0f5476a47b585d6283a3afc629144a0c12322c073208e0bec82e900d219e18a493890c3060a207447d86451e0604a41758a0f218e463c351831b0ebd191693890c30f6a431422b86448f6b4034039904724e2430c182881d11f62084439804105f6417486786291b56431c8c789290d460c6c3af812b0246140c6fd80d705d61bcc1af475f89ae2a3c175920484df01149fe40738fda3c0c0398f6d20de403401c82b50ebe2084137475f8fee430c319906f00e63db43f68f03021a403415a87d90f6a431402b907322963eec0d0875e8f6b1f8483780731eda1fb4781810d201a0ad43da90c9219e54dc3568327903a210419347b58fee430c83780731eda1fb4781810d201a381c3da47f7a0de01cc7b687ed1e06043480682b50c5e25ec41087d90fc221cc3fb880b2192226c70d90c49137015c22b95ca9017116c70e47f79eda40343dacb43218d01ce3fb906f00e6191680682b524e22c7c86140738f6a202c8628073058a51e4552864505d60c42039c80b218a01cc32084530f6a45fc17590609017115c3de47b58f6a0d7a3fbcf030fdb0b1c43647b58f6a433a3eec97b104221cc22d8d048f6b1ed43ded27121851ed6806862920de01043da8a271e060ad4896881d11f60d6c1629549255a1a8c02c801b231e1dcc24290c68f6b2a543da8f0316160d6a3dac2f9201a0104314906f056a44b440e865910821a8c190476f8fc246623afd5ad217d1d6e098917f20c11cde2ba8cf88e63366c86147218c6214c42258d6e841b1db410646059a5a02521f7c76d1d6d08461f786052ae20842355c0212add1a6646094688ccf00ac14a83428c0b02ec99145bd82f2159a205c78b0815112e3b1875f14962ef210ac3fd06aa457c6f942118176159a0dfcaab0972314a0bac3551be5026602c924b013237ca05dd2ab037e05d42f987b30b7a0fbc3f68211261202ec17741bf8896007495581750be61ecc2de83ef042a036410887711b1a18c49498dcd0c8206fc39045f58c5234422ecc6332495112e0ba85bd089608522dbca8f17123014601826b15bd112e95585f5003a05d42f987b30b7a17642db83ef0fda0364108876f0eb608dc4e684a708961be44ca45f5a55613442de81750e61178691f84288bb316f48e045459fe2350c895417587de0bdc1f792ab0be616f441f817902ea15143b680d703e2034c339802b19b6266c6f98563184a13422a2c5bd06aa47020a4c1491ce513ae91286c6899f00e469092ce899b05d44d88d52892318c43d089cb22711236262916088c315148e84437836e4a3220fc4cf0999101e1b6827926a50f4e3d8864d0c9e1cdc75e870107631b8c79e433f849e2eda135c0e30d120c6c4d74253a96e12b410cc89b1365085e03b83ec839b03948f3848d0fc5023e047886c832721b409b418f831e0d44902418f8ace148c2b2886d026a09641a881730eda268c0c78217080e1e2c2ac81931225063e09a856702e60d443b689a3031e21b412c812f0cb651e4851876d0ace09641fc8a4d210e2f3a0c7c86d026a09642b3835102e61db44d18136826b01249c3412d87f2397a093d24f1801049628b886082430d9419640f5968221843014091a0e221847fc4021824e21b41638059004203d42669353025a04940948d9b18ca17340478091059244a4178818f026a124405f8cf9283e00ac2ec8667024104d623f8103139201ec09a418f90da0b1c02c802101ea13349a98c5918ca04a417885e12252) (ReplayFast.packedGroup 6 0xe6c1d683310015154e7c9855324e23f622a9c0471d723ed415a8b93006644b440e88fb1fd201643518d511232463c7f08fdf0986115c7ed863f0d9636aca39806d143e07dc17744c39f6a011c4278eb8893336ac7ef42bd82223e4c48c8fb482233ae4023cf931f6a12640888d9b1fb20af47f080471fb64dd422a8a272a262c7a24ccfb5057a3f846cd8fd927ca3f6c22a8021163e0acc33341119b363f6415e8fe1054a0b1c7da8f99060a20643e0882502224f947ed845500be18e464f828b1fbe19fc7cf41119fd20b1c23f8d9b1fb23ed47cc8305103a23ec41088a710e60a943178041057a3f846a88b1f0d5a24a422a875f0cf619e47ed8fdf0cba198418f849d1c5a154c24c8f4f05ee04441e28003145a130a24cc49903f2229215ec2bd1b363f6215ec02110da0a9416382c91f263ed47cc8fc1060a206441290f925e61a147ed805f0c720e84146828b05f20d8c1b28f9f00160af43eb468590da3e4c7da82c71f320c1440c8877004201a45f793e513c23f7c23f8f4f170a3fa2333ceb11f8118264f08e4f00c601940fc45e384f2059450f806b00de07e22d9cd270a1a376a0bbc1770acd167e6848be68b1308f41c08e708afb2f54543826b1701158680c90dd21ce43b44c290bc89df099ca24437d9cae1d5c890419183220df2139c5331d010856299827281eb2cac5018a708153030c8a5860307f60ffc07a8c59285e0bbc10280c3229602a45a0821500920bec4bd881902722184090c1650a0639d40be8351229204ec090800b13f239fa090c04102ca142c0908df489b7008472742fb854a21b44c040f581ea059413c83fd07f221b41cc8df281eb0a9402c8215018649c45a086031faa25ec40c881d106623ec26d82fb0b2203d217dc0590d46059417d918f1d06378c70280b31a3236f217dc1651cce398c6ea8e05013a02cc6db82fb22f9136e242941f040a0bba07ac0c30c062d044bd881d11f608547ea86a309b6514407a44dba31e262c8c58e6b283e370210ac4db0f2e1e441ff886d042a196226dc16504f20d54275853906aa18c40b282790f36012416584db0b12159c05d8ce689d7008416544db809205f401090f889134a6c97d92a888a314dc995443787d60fa41ee8b2e883300fc0b5920f08510f9e87c89e10ace53c4032806304ae29821e9c51d27d90de6ab986310da6265a0c9c0f303250a6e827937482a305445eb866706f2293214bc26902a20de4650802a846b1b0c69a41e9943e0bda0d7c4b90911053656f8145828a05341c981af086e300a0a6c1af0cb105160a68b23180a1b8c5dd8c070df62fec1e98c15175a0a6c64881630dea1be412383c50eda2f340d781b5180608d414b828f052a26543108b890d1205141f38c010b3e07a21f3c7190f66243c3d08c950d2e11420f4d24511c2200c27781e8828b2f345918bfb180a0f4c5dd8c07078a2ff40a283e6846b06bc6018bcd029a2c8c60286e31776301c37d8bfb07a630545d6829b19221bd437c83c5291225b466182350b22106211ac76b261208d220ccc0517fa2c8c5fd81631776301c1e288b909b60f9e5ff890f0ac108d6a448bfd070608d411e86c917121a240a28bff0e722fac04d414587e616640a243d38f5606bc601429baa4e2c8c5dd8c070df62fec0b186f90dc6301412381af18061eac9c58bfd1e3a52220a6cbbb180e0f142058baf053605345aa4289923a529a0a6c76d06c20a241ad82f7029a0bbc72387d712260a4471f429b878a2eec60383611e2e564a144c76d06c2396c1ad82f7029a244a0a2c7330ba205120d7cc0516462f340da83f31776301c1e2876d00b21ec439a8a8f05362fec0b181af121e2ffc2cc83e70ee2170c4f2931d07a62d4ca938b8903361ba403e87852652038c3fa87fb0512232441781830302202420882c087cf2c8c14d8bfb1776301c1e281af121e2ffc2cc8bcd0e66058c2d98bad00b22a3c12386e307a613145f3807f083222dc5fe84d90d8e13acae283491c5d0f4e602829b17f62c8c0b18059151e2eec60387350f620f143b689e516a6549c39191630f0906be602829b17f62c8c0b18059151e2eec60387b1078a30042be87ad07a61b8c5a9952700fa06ba14dc059151e2eec6038b23048e30141e283e71b2a1644600829b0bc60f4c98e8be711ca2d4c5c4819b0972020c3f3925c8b6701645478bbb180e30145918bcd07e60f140c2838d0b662fec6ca8c010f5a4b6c5f345b3871a061402c8a8f048e058c8c88d550ff209e447186091802243c5ff828901c603945c4935317f110de5d68185180a1c2481c8b23179a0fcc5028a091776301c1e287ab086e243c5ff8d9517f6305437486e523220a243fc85990e6617440da83f3100a23344788a0110121a1c3418685013e1f3221bcbad180a1eac0c290391646091c5dd8c07078a30049368bfb07ce164448a85e28833061c1238599086e058c3bb429b85361062244c7ad010220f214dc0591776301c1e282f71c8e4b04177876d18020f4c5a98a8f0e6a2f9c20f95c3021250bc5d69353053618c4a3b43d39776301c59187350f62016412583c50eda27946c695931c8e30142548e0509120f4a20cc41916462f3460084a9078a2b7c5dd8c0728d2238440181b50b661bec17b8bfb0186167c50045b398021eb45dd8c07078a1db456f892f175a)))) (q (q (ReplayFast.packedGroup 6 0x2f446578819103e2094455890100aa37149fa8ddb0d86050c2878b33046a13848b587a5064e124c14640559aba04b469382fb17a2207c48088210fe220644558139104a05940908dc728ca32bc02a862d007a323c0a086c5269e028c6ed850f166613bc0f393df22ea08d48b587a503760c9c123877f01ce0e82051c1650242371ca328caf00aa35740968d2705f62f4440c80a90c6618b401e83fb07fe147c96b914119da003c20893e31baa3744a0e840f014636ba096d14b01510486054838702ca09e40968d9b059502a605482f701860922054c0a90242067c061833107fe0fe457283ff033e030c19883f903361a8c1ff83fb033e030c178941d003a2d0401d8239054a193c1f5820f099e140c236858d07d21722267c8611ae6360a236c16527961d343af8d3d0a2e39aa107c19f168205941fc820f16463474182862f10c2207428188fb099e339c236874d0b46463c73144cf96820fe460385a31a92143473b446d82ca0c148d0874c824302a46938b411aba52349fc88391bce140c2d994111bbd02a60908de3168204846ae862f05f602a4676803b225a207447d882110e6206443b815d07f60ffc8f88503023636bca0e8dd5099e03248ac80a51a62198c23681d31bbe1d1c6eb85690b89046e317803b225a208443991f1163e207447d87e1103220cc3ef811b11a104865a0879706ae0d2c09086031b0e35844fb8d828f2f0d4405483310696059413c83fd07fe0fe40908d611afe35941048365067637cc20dc0450a661e5a090c35106ae0bec05483311682059413c83ff07f20c14430881902721e6c20d812105951e6e5a0835706a20bec0b282791be60594182881902722184090c3e9069601140904797a1f205f2124c0a9033d046e124918b23124f9c46889110b461e9c08d8807277d1d5e36992188e9b3a2ca468d4c87a719045fa436d8a96330a13fc2a504fd0a267e68fcb0a0a218213fd5b10102020c53742678bd20f4c97742638a2e18ac13f41d587ea4eea029c6c500621dac32291b10e9a1d24029886a814f145c01f840d0d8a05043ab91f10a8610643a6874910d621c412381d5027224049a7937727aa0614972870910ba217c42d8853045623d41b6809f0cbe098a029c7c71416091c09c9377036a4d3c0a08267007e103414483a90efe014c05387be85130a2442e47918286209a3c7c6c523d91e160ef8f648eff368c49194a68eef066c8ae91508ed723b420b47578c4a1bc493191f08e9f00bc5f1473386320c745d18c070cb62ada10cc219297d1cc62b38563081245fc5d54705818601dc2548cf48e070fa41f585ca8997132c29291410022004c58b42838c520a0a23cc6290e9d02e605c883b08f11bee22285ff22b5182609486088deb00f45e8916b1c722082374c14929e11b9615b916a829745ac0048e248293052c0a48e368d2f05e4727468790c62bf20c9c19324dd13be20984ee819318a406446858c4e463a0d4c79b035119de054899c8b031ecc2c0448d8f6e1232333ce2315d1040603581008c9707ec0548a608c17008461f457f8afe3a9a100c7650401165e3138db28b0b18fc69c449989320bba2c0c73917490b862d09211129a238416688030c160bc213dc64f07f60f6c13d8d8d05c2112a2a9c049040a364a261c059170d128e123824914d9126625184c70c1a33e2249d157297510ae5e785668663008474a42bd8a5e4d3212cc77f180507e69a9864b26e904466cf85750c2e385c27f8f2d02a5002e0058fe100ea0af47ec4047891e15b2005cf93008e3ae403a8fd90016044458f84571fb618fc0fc8fdf0cee19420fccfe9008e3ae403a8fd904b20cc47a78111163e115c7ed863f28e625ec40e88fb10c2140c09180351aa245643a3842b0bd207e42e5442b9fd201d47ec842b1fcd0cc612c8103008e3ae408880751fb23fa43138b1f0fbe115c7cf8fdb0662126212cc25900ea130c7ec425984b23f7c03a8fd9008e3ae401a8fe90016115c7ed863f284a3f9c2158441854a1962215c6630c4e44b44308819103a21dc47d915913f6165c2a5846708fe1132198cfe9008e0cc212cc0471d7201d47ec800b04b2115ca2b8fda84b301d47ec8d0510d61f0400584d108fe123c7ed84411f3255247e08a591f6904467c98fb5056a04420cbc033225a333440c84b516ad01d624981970856011c938800b1aa23ed403a8fe1026639ea03ac4d7083e16049a9825918ea01d416544938c66002cacf442b808e3ae47c984930c66002c215805719323f6a249c0471d7218cc00582a505563c747cc442b808e3ae49388f4f085646ac7c9442b8016040c08784d71fc1065e319913f0022003c7c992711e9e10ac0238eb90016065c7f48b9309260a94a4c88190f8214bc2ad8fe727c2194462c80c91fb618dc7ef80572855124e005865886633ae42698fb4832f3fa4319913f001e10ac0cb8fdb0c7e4a120cbcf930c5218cc89f80130022003c9388f4f0856011c75c800b1aa211647f088cf0ab617c42f98fe7149e19643288c59054a1904a4c80c91f3220647ef882508f6161423c828d09260d8c0cb4323854a21b2064c0a529322cd433184cf0b36409a005c0471d723ed42a98f4f021a00bc7f486a31f260ad45c995371032208440e81390fc2210419182f911961f7c51580c90c0219747cf809d05d2) (ReplayFast.packedGroup 6 0x175407681b1294903be56f8b89030e094c5fc83eb093103060068ae5024e30040578c0715be281c602823907d60bdc06a80d11d660b7c5d689b10e020ec420540af801a2b946028239015e30040938b8918060fdc344818117ce2c8c31188e3123a237c56f8a070b9e1e943a386af051228341ea94a70e020bdc7238bad01aa26c2057c00d15ca02bc5098b22815f003457280af17ce2b7c2548b89180a131c5fc821917fa156c56f8247180a08e45fd85a32a7e058c5d6839322fe53441949503179902be02a800d15ca096c602823900f64b345f38a071712300c56f8181164602bc5fd953f175a158c38c819507263c6ca44917f1cb6034407780b7052e0302057cadf048e281c3d2855b17fa061c10b8253178e2fe41f6952f18be02bc32389b0842f2b7ca749169042e2fe20c0c00d14262b92006c059180a0b3c6008adf151e2e2407182ad04722f9c03f84b929224e240618bad001a2c8c1c983e91b3a3322006c059180a0b3c60087ad151e2f9c9c888e30ff212e456f807f0b9e09345c480e307ee00345fe81872746069a006cbe705f600345ff81d300b230141678c010f5a2a3c9c888df10b22b7c25c807f27122eb400e823900f61c641458c0707862764124400d80b22a3c1678c011712038c6028adf00fe524406380c50f5a4e4446f88c909724e245d683f7141228141568503003a08e403d81b72a72165492a818103062ff40068719112a22d4145856f180e138423592a285f7016460282cf18021eb45478be72722237c464889715be12e403f9389175a2e2411c807b08fe0864964841f17fa10d44f186c729b6301c26c89bd17fd0b3e5c48adf055a301411c807b0f6e1aec25484c517ce2fe410c890a804b093401242ad855a2b7a13dc0590f620a2c39a83eb2b261e4c4c18e4704f6084471b8e05181e0d64165837b06850ab673782ad1712038c5f38c05180e1e940e38bfb00fe0b3c5fe845f17f20bec1e283d507d22f34591872f08050bee24682f71802030ca4842cf9cde09345f382ad180a071c60387a500fe0bec167823907262fec00e8195060245fa17dc239055a0bec0e38bfb180a00743848707175a2ff40ca839307020c06a76830105ee391c78d80491ade0d82180c3e9069a0d2c591816300150bee7378be700fe1c041568c07049a30140e387a5190a0b3e602903921de2eb2156ce6f049a007411c807b0f62278c14584a904f608445f38b23029a01fc6028b8917f62f3407194e502c606d460084c517f2175410c83a717fa1c645d6428b80aa1ec49164289980e2c8c12384b7078652d48d78249964605145e68cb704774a7c97242399ca631d2119c055271e123c0f7841f0cda338c2a885f1047507be24783ce833750740f7411580aa07eca0e8ed5061228dc3b940978d264dd4655405f80be083c7e1405f84723aac02f80670336440c8a3860480bf08e475591031f4a3e5c11c8eab1f7a0ab47c483051032209412481151f8a017ca37809680bf01547d28f89060a20647e2805f0c723ef415692091f9220941458f9d051a0d947db819b0c1e0bdca1783b5148a1ae42f884d6812f0bdc7d28fbd055a017c7c483051032209431c828b1f3a0a341b28fb706c608cc04b828884673e947de82ad24123f241828819104a0a341b28fb700be18e41458f9d059e34cc11942cf80aa08e47558fcf17ce11547e494270ada1a8c34986b90ebe1b6491c8fc6822b08e47558f971f4a3ef41568f89060a2064412824928de18fc66b8fa51f1208e4755819b1f9e0bbc17b8e470fb604543388fc70ebe1a8c57241158eda1884174873f022909267cb82f926a60e849f28fc4847308e47c44241968e206211ccfa505de246415a8fc912f6208443982391f8a115c682423980aa25ec40e88fb03363f3c6d588611f8e140c34291590d461d1ca1289f51f9a08d6288800a846750940cdcfa50336015417b82ef041e3f0c7c480411f9e189c0818919056a3f244bd8821103a21cc47d82331f8a18fc6d58fc712524564281874713ea51cc0058e731e4617047e6423388ae5602107c633246e0bda0ddc0210265066e0108eaa82cb008426b412d80aa1822090c2d906220c341488795202a1d0c1e040f18d26161461140e987b63b3a073cb6f16c502a603f8a7a814718b437a405581520fec1ff927105e25074073816504f203c41658387015249c4319801d014608e417895932b1e0b34096864d01d20fe409080a902ca09e407380f124e2563c0cf82cb2b260bc416682f706a2448c1a9886500aa066c0dd83c502ca0fec1f883fd07fe0fe45dc8bd9086e307c5cb8185036a174495c82ff28b906ee1fc8aee833f128c5f88ab88337059413c80e705960e1c02a83fb07e20ff41ff83f90336067c3d28acf15a62b6457383010e121cbc2e882ce833f0fe4576419b8152028c297812107f201545f385030336261c03f8a9c83371e940cd83fd07f22ec45418b1b0b3601fc669419b82ca0fec1ff83f9010e2a1c54b848314fd04b609083f907fe01545f383fb07fa0cec5758b9511321c243d2872501ea4adc2be4121804202a412082330c662042078cd9b0151039e02a83f901ce059413c82410eed039e1ff83f901e20152051d27f015101560908dc700aa379c0548353278e0bda02acd5d025a349c316803d0242371c0b282fb28ca)) (q (ReplayFast.packedGroup 6 0x3bc9a99135250e0b6449b8be70d2a3734ada86412496006c949863314a62af4a268ee5056a3c1c77f80410d8a4fe44bb8d530a061c0c78740ef8d2a03ba057c05d0196026c34a80af01df107c35d40af80aa0d8c02c805d16a62f9c0658c0101361a540579287059a0b645e686672a4e040498e80ef095215c43d0410180b2301c2ce872f0f5a2a3c56f84b927224b6c89d930d0d32253446f821f006e21643c783aa81df026c02c8be718021ce47f2843507a22a3a02ecb532a4e032c057809b00ba2f341ea92ec80bb1ec46038a09140a300435180ef00ba331459140ef80b2300454782510f62301c2ce8bfa81db198c2cb405d83a61ec4603872f00b22a3c1288a09140a1e243d1809b0a062b7c03e80ed17fa3cbc5ff89eb17ce06f40d583d109724b6c89d857300ba04f40528037158503b6128833f1c8612a49b584b281971234436809b019603b434a80ef2b8656ecadb9535126e2f9c35181011dca513415a8f071e1201042c7410181da54d41cc40efaa6a18cc9eb913f001e56d41cc82b081db032c04d87272b8603b407786331b36195c925871305ee19f41a2902281df21b402a80ed01360164a9a80ef05b61a543db95c32b7656dc8d3829901962f9c39381530c620bdc0c08127179e0d2c5fd827f2a4e45fc88481011d4d049e04d86952a6a03b40a9863101de570cadd80cb2a4e049a0c0c38706a2049a0a9d5c30e4e492c389811310ca408a093c05500b209fc04d87b70d2a56dc8d3953517ce054c432804f1aee049c5fd85f30ada156c49283af0a7a0a9c9fc8a3306123b62093c7b7234e140c7a585f3024d054e55e8f071d865234754412780aa21940278d7702a60c243e7410180aa228c1588113289a040431882b5157a3c1c2f9948d146e3aa2076c0cb0136016407782db0d2a0a6443682eb024e49c4ae195bb2b6e3734076839b0e4e06040c791832581063e04d8695053254d435187270352053412b818e83533c5478f8f191d92163a0c7c21101b216c46bb8991139a1d1419a815b107e175c1af85270e3213e20c0c7b7013621b48d395351d8a053412b80d92a4e35dc7618267107d049e02c827e81df026c34a95c32b76032c187924b0c6218cc43680ef0ad2015402c809b251208c411e82ef05e2154c07b86a305f20fa413f80db1a8a00b40938ee91dc63b849ad8ea2824f21a47108eca81df015402c809b251208c411e8695061e492c17782f10aa618c411b8dcd2b8603b41cd83eb0e8a175c0d48d2e81db026ca9a894f1799032ea9a8b5281830f0c60040af8136030410880af00b21a5460286fd103656d450f90d881832ddc5aa809b156a0c746378c052a6a1ee498d906518d6030425491a681832cf45f08c73148228f497840af98de2ddc18e8c05117a2ad204dc0af0182003406583e501360cf407640cb815e032c04d8059156e2e8c18b8b7881db02bc077809b001a54f467e89e301da0e1c254946911c62474a87881b024e2d2a077c0ef159103b604d805901d9032e006809b0196437c04d8059001a54d4076cab116e60c5c5ce40cb801a026c02c85df0f5202bc832881b14d60f7406080ed01de049c06588e3127229cc18b8b18824f026c02c8a85062e2dfa077c09b00b22b4418b8a6e81db1ea45898ac91696245449c40c18136016455a8b77062e2e82057c0af001a026c3dc953a8137003404d80c1147228d4559896f16ea03b463883dd164254d41cb92bd18de1e8c3c5878914d62c0c6348b3b1272238c386861917be25cc5e240ed8182026c559896f16ea53bc00640c1813600340608a81063a2d1407694ef174503b6060809b15020c745a2800d07ba2c84a9a8397257a2e843c58ad1173a100458c8939097a08bc46f82df10b22dfc172838124262e0a060c00d07ba026c18d831914ee0304539800d240a2ac45378ab5164253bc1cb878b156e10040938939045e2a1446f838105ca2164194921b1511030695e800c813700349cb80ed0136003443680ef01820f8c1f740ed831e00340c088bd01da07ac1ee938123fa0e1c1c887a3042e1ccc6384217842e0c645ce8ba116fe16844c9421798de2f143958c6883d7063c0068181117a03b45bc8b7516e64e045bb8391024e2d2a0c7d535001906069cb800c824f188c471891d0f56529a04dc09b015e0bda04dc00d01364e5c077c0d70183184c589409b801a074c04d80af0e2a47f490287a30b9603041cb818f01de22c48e540ef801a1c541cb80ed10da0e441c3920506be0ca491080ef16f22ddc5a5882b16e503be0e98edd2476168c2498bc881db2c0c5688319159103060068b9b18aa0c641cb8b70815f0f74006409b917a003203dc0d11361003602a80af001a2b94602823900f62e246018adf180e030405d87b31646091c5f380ef17fa156c5fd816301da026c10f8227030a2eb438c87a10e521ce439d8bff179a05142cc81eb0eea200204dc239001a30145728b89180603045f3807b015e301c0778bfd01da02ec5918adf0ab62fec0b182470f560fdc04d8bff0ba206dc2cc880f0efe52944018bad070e07aca68814c81db096c56f82ff01da525c5fc8bad098e0b0c1f6409b80aa08e403d800d180a2b9460180af180e03045f380ef17fa2b7c05d8b23048e1ecc5c483f70b5e1ce4306855b0f42131c5fd87190a9a2fe40b190390136) (q (ReplayFast.packedGroup 6 0xb7602a844a859f015439042c380aa1242075c05501d50ab602a86f2854f01546ec429980aa292214bc05507650a2e02a8d9285130154546426780aa3eba0fac05503e9096602a857e84030154100425380aa35ea125c0550c85092602a8ea684870154643423b80aa297a0fbc05503ed08e602a8474846b015489c421f80aa32fa10cc0551ba5085e02a8ac0840701544fa41ed80aa28ba038c05500e107ae02a8a5483d3015452941d780aa29420e5c055149d06f602a8a4c8363015436b41ab80aa292a0d4c0551489069602a86d8831f01544cd418380aa24ea0c0c055147d058602a8a3682bf01543d0415380aa090a0a2c5210bb5049e02a87b10e722912090c05503e2460c0fd8070822f37346b74107aafa43aa080c5a1049648448ec81ec81f7144c11a40f790c23e12079c055016e0ba2070c24d25b9031e56f807d16a502be26184aa81370154374405d849e091c59c4025971e12dc279401f80ba026c39380e1003e08446038025015e1b84079823d180a031c3d2814515be193c5f38af7010d031e07080c7003e08446038c050f4a026c0128be7010e2b7a079c0e1013602bc9a98bf90baa017400f821107b22f348ae8313028a096434080f307262eb2079cc05070e4b7c60340af803e017416282c70201009607986aa803f03dc0708bad01c2009402c801f020e03ec12c805d013644741478e3f0d0202bc42d8c0507e6301c5fc8bfd0e5e175438388f4815f009404d805d051e38fc3cc93b3059a03ec07080af164606d41d2832907260dfa07dc02501c2017404d80fb051e4ecc16c8bcc81f703dc012805d013603ec5d4410781ee038402e809b020e2eb207bc0e101ee2b7a07dc3d5024103de1fa802500b2038400f825901362c8c60380f7180a09e43849353276638fc5fc82cd05b21a042ea91d5179902be01280e100ba026c1e281210299007e01280e1013602bc00f827915be03de1b1805902a502be070809b00ba009400f828f1759009601283eb015d0096070802515be03dc12c8be7010f30145478087175902be070802500ba02bc04d894f029a0b149a982c91c8e0bdc06d8a1f0096049a07bc025015e031e1c9805c804b017404d87270d2a06040c780250b22031c147816112fa1b848d98ed5046e08f402a864d0c9e1ae458787131a063fca063c0250b22026c02e8727018e1edc07b89cb284503de02a805d018e193c0c784c50f6e026c01285910d2a1c9c08b80f70c9a56dc16290290dc246cc8ae862105b603ec5288563179e37da07bc055022e0174063864f031e13143db809b01c240e4012859103021a5435182a50e4e193407b815f05e21bbc16e867f0c421b5c36c84490ac20d7460c810d0306080c9b041838cd623f4786415f80aa026c7988e372582057a07bc055031e031c262809b00ba56dc32681170c9e1edc07090390d2a1a8c3938a4b0c421b2432e82dd0dc203dc17882c701b62f9c016944d1b223b9208bc05d018e193c3db809b03021a5408b897500aa44fc217801302bf294c1ae41178136017407080250b220604393864d0c9e49c416282f122ba3b5411b8b0f1815031e07080250b22063c04d805d0182015434a87270f62272c3b4864f1496045c20f402580ba026c012828f0dc2031a083c3932229031e04d805d12fa08f4393864f105100960708adf020e063c06384c5030203845918bcd151e2f9c5fc8bad07e606d42ea80e50049041e0708c04818f038460280e10d4606040c784a9029a067c02e82a501360be456f8b23140a28245e68a8f18020c841f981b5196e173c3d692731086250c062810d020e031c0af87cb03064e8a0c7c0e10302026c34a86bb13c61e8c3db80c11802067c9398b23180e2f34470880311be216411d81ec8303253c04d4161851e1b8439386950516193c38940e18136196c04d805d072e0382090c0f30e4e04820a9cc03175a525c6024145942602be057805d0136038695e890916424c6c1ee9131270e4b0471b9590815f026c02e80af02020fa44a7958f1c8e27841f4872704061e64ab985cd099a39b2057ca8f18062b7c02e809b015e447488a8bf917fa2f9c4418c04815f2b7c5e38adf175a054c56f818507ea2824591824d00ba0a940578ec31972051442a87fd01c206940da81d7179a0f54782414580ba0b2c13c8adf272a301208bc0ff0d91038612687fd0456069406f80e102c2057c13040af95be06141fa8a091646093402e82a5013602bc0d2816102be05145e681b5022e0b3416d8c0f031e06a442e885f10a6060411541a9a5ca564c603418f820e037c07082611ea5060604d85d50f02101c5fc4117836a093404d928716b22fe42ea80e50fa21f8c6528116828b0f5416c81cb181e0bb2057cadf030a0fd4591824d01361fd43fc885110b2063c05782d903020c3a057c18507ea026c0a28bcd036a02bc3e980dd0d6a0c4c3bd92c4815f026c2ea877d015e2fe20c7c7950d3e2fe42ea80e50fa606c40da8bed17990606163805c82a701fc5f3410180ba026c080815307d239b41ac86d50c621b2418482ee82a70b2c02e4127a4462f9c2688d088203017416580ef8ce6563a065c4bb095a2aa2057d19b250d017632c805d12aa01743dc809b00b2469c726805d0f720164799881b102a07a4ada405d815e0e6402a886d015e026c065805d16a6) (ReplayFast.packedGroup 6 0x351c1908bc0867f00e42f4831b0ba2353c2b3851d1cfa2bf445a882311ba3612096c12d00710cf601c85e90b9e30ca19bc0390bd20c6c69d8e511cb2145c0d880931c950cd601a803f19450b5e00f8cb080cf00dc67f806719c200dc68b803f0636145c0498d07007217442f481b11a1a08263438ce4836317442e7851d0aea3202049c655111624a2033c0371a2e00e467281b11a1a17a40498d070cc6195444a8877104623dc03340938a5215d45ed80928363010401b8d170636142c1e04093806e33ec29480390ba2173c2ba87371c4e0a1c19b8ceb077633cc0d8839d0bde2f92033c0371a2e0c6c8f98cfb06a2082467b826f00e6327201cc0370636254c01c809305ae252403389650a2e4fec4b442d78a1651544b24093807200dc4a9831b0126259416b89491b4e22d441192d70a7625a446e895a85af00e401b8953012625940dcc04b0a4a10b2049c0390636254431285d112b601040498949085221ac43b8655129615d428e8c50812701041e04039863625444b0803900ce259423488d710e22b8c4ad4067863600dc4a9804b229625a421685d112b61a1c19f40398636141c2888515129225941d98968806f00dc18d8951007225844ad806712d2145419a40678ea20dfc8a58964807300dc18d895100722524061851d12b60b5c4b2809312d2053c0dc894b09f6152c4a38277298a206422b87c112c601440dd936100ce257a16bc0391292132c0dc894a812700e44a4851d0c4a030c2e885d3083a45dc28b838110d621c42ba8e270f8204e44808c7d12ba152c9a793d5128e0f0c58440398072259416b8dff12c100e601d808a806f0c6c01b833d0076022c19d8039067a0c6c01b86250126173c1d383c9076234fc29483a4879300ec312842910e2235c23488751046024c732827707910e9e18d803700720cf401d8625085221d441188dd10e2235c23483a707930ec46c043a780761894214887111ae11a404985cf074e399219ec3ab00460cf21d9c52b2ae90cf61d5833d007200dc18d83b31cc2369c45a88af104623542348e6522f234fc46e8d7487670eac19e8039006e0c6c2e985cf1c0e0ecc1e4927f0796316c20f83cd24fe0f446d388b5115e208c46a84690a5e14dc6c088dd1a950f4672880511b4209a431986410e221cf4328852f079f0efc2c543cb8ab6160401c803701860c6c32985d3098a131c6178aad0f06087411487790ba631846278c5d0ea216b41ef8e791b0219d4a4c43c9914233742ad927e8767220443e882310f2235c6d38469076639e446e91791a8d0f0e3bc805112790f061418da6867b00e418d8037067a0eaa1d3c51d074b17a4629433d8baa2e1444888d708d2173c19e81b91b010cf62f4852f18a506e62ea8b850372225219dc01f1bb901462ea85d315b900e601c8051074d0a1600e826f25e60b7c08f41ff88ae5312028c5e91b8500e6281831b0a22141c28a80391c7a452c6a34039806e0c6c3a886250baa00e40ff914b1a76381c02841ff8ba6173c7188d370a961f1462d858118c100e693f8d371ada1d4401c8dcf050a3304a9b887f03fd0a162e885cf04de074c2d5833b04ed07fe2ea85d300ae0ad422285fd022101461e58d3e806f014472295d1006d029605285d50ba20a1201bc0511c8a452c3198d4f119e00dc74281e103fd0a16a4f83a483ff452c6a7831b004639f46928da680a30c6c31580511cb207fc73e854b00e239a404985030a22363c74240718a96123c227889d08fa17cc03841ff80a2396418d862b0a16024c6d38e6910f2011c43882851d09014618d805108ae33648818e1303fe39f42858da7116a208c6f2833d1b0907fe028845719b2008418d862b07823a142f4851d0786145c6a7826f26c201145e581ff03010f0e2e885cf012632042ba8e6887830c6c2e885cf050a144443888d70b4e074c0f0826f1a9d014601d831b0c5617542e885d30b9e13044ac8e691cfa0f0474282850a2221ac43887c111ae0c8421f85a719b201440f0802126c2353a1e0c5d10b9e17a42ba8c3c876735d46c084cb1af90ec62e885cf0aea17a463143af9b6a11bc71a42898a6606c41448b8d0a9a15dc0af43ab803e373a1d3c01f1bc10e962e885cf2b9d0e064a9894b12ca18ac28b809286ff17442e782850a224f0a1acc51f1a190cfe28f89488127024c44592a4867b18b415992ce83df152c0f7433b9046236a19acc4b11b90cc628885171a950c9e00f8966862f2d6c18b8b90864317542e9805708ae10fa18dc01f1bd10b76ae18dcd0eda35bc3188edb05b9071e56f85d517f2173c60085d317fa2f9c2e88bff00021e0c3c0821d044e08a43bc801f0636300c0e38c0701762c8c2ad8bfb02c60c7454784c70c190c7603f80e125aa069a18dc5d517f2173c60085d317fa2f9c2e88bff000208741138229003e01643db84c5151e156c90b807f01c22fec59187e502c6531a0e3c7470b9e30042e98bfd0002007c60286b3120a156c48e81c70e3d08361f4820c852f01bc14a8296822721b4089431981e60bc20cdc85703350c3ea1682f0861b01fc12688e311ca1fe43f381ad044a0382184ce490d750c06038922285ff016401080eb0cb10bee5fd865b1735044631483c880ab0154088414980aa0522176c0550aa5054602a815085cb01541f342df80aa43ea05bc055016d))))) (q (q (q (ReplayFast.packedGroup 6 0x57401486e30efa088c10e877918da0ab407c801f038e173c2ea8c47055207fc0ae8001043a089c11492a90f2a2c0407e89c915620c7461940fd80521d5c19a40f9838e173c51885d5188e09bc14485cb066203f407c9182866300a419a86d304de48a40e385cf0512172c0ae81f5032a0cc45e14289866a071c2e78a310baa311c01486d30ec61d9c144871d13590cd60ae81ff038e0aa42e7826f18a60cd419bc037064d0cd621e85cf17ba00a4371877d044608743bc8d0b1f2a31b4156c2ad16710aa62e885cf18c6071e014835506ae482c0e34213803e00042ea85d1043a089c1148c4515fe131c18e8aae83ff057419380010ba208741138229066a0cdc263801f03fe2abc57f831d186107fe19a802903fe0d5c10941ff84de0cd41938337091e131c15481b1005209d49b0835506ae482c28c814d1c3e35a40ff8cbc866f0cd40148357067a084c19b433d99f20bd219bc33500520d541ab920b04de175460482a900520d5c28c8335121e0d54905815d0dc61df42ea8223043a1de45928c112a621d6219ac2a9066a288c0ae80290dc61e0410e82270ef2173c5e1917f070e31aca6c8b00866b0574198c0290dc608743bc85cf18d6304c580431b8baa17442e985cf1906131463b42b98bd20c9a156c3c70eb10aa61a7802884df14e401442338bd64fba052cd4f1d0a0294734420999ce25220d8c02912ea0eaa08fc5092afd040e31886b90352195a033c6cd028e250201cc975005100dea308029805249fc01b806700520d6401b80670072338418d85d10411021600f8cee80e7074c2d54067a4e200a201cd14b005300e401b831b00ce00a40428073020633fc7228e410a2a141c69b8e3d1ada047c40c91f6823f1f0443b811f0caa38d208fc14f090a07bc3b98e3100a2365a081c073010a019c01c831b0a22142c7428e791b0247dc40c87c110ee0c8432a838080e70214033831b020618ac01a811f036208cc214826f10ea208c039423380ce040c042803503620c6c74291f710324c7c4558457046509be18d862b085221c446b85d10b9e0ae42d28e130eaa0d44715411f80ce040c04280350636047c13783a7115608ce1198da706360aa415c801f1bc90aa601c8e851cf2024c0f78e6484df019c0818085006a0c6c40c88dd036108ce18d8e55057239620d8c31b1b020ae46c2411f8636352c15c8d4e820700a40338037063617442e78cff1c8a39043a884211c6a040c40c88d30b52074c24283351a6d040e01b8cff063639140338e41084238d43a880290ba2173c08f85a903a6121469b8103066e245a08fc31b1c8a021446d88230559040e18d88ab1b4e38f43e080391c8a019c72084211c6a021469b810303de38c2081c5d50ba6015c37d4085805200740338037063617442e7808519fe39147208cc10ea2040c2108e3509ce074c08f85a91a6e0cdc46d411f8ba2173c0e981f103f616a40c088d310ee22ac0598da7023e38f2081c0851982019c720803719fe00a418d85150a0e34dc0d88e3c810b00a4033831b010a040c288850b0662335473c81b1a6c209bc03280630c95040e0428029003a019c0818e8519aa06c46a58d810082024c73280b5090a07c40fd816f031d06c60338e8500720c6c01f80931cca02d45088e550fda36940288881104623746c04103810a0c6c081803f0572336418d803f05721fb46d480430c56440c70981b11cb201444408823055236120d8c02925f9040e014808502060c6c6c28d1f195211a49b08deb11a601a46ab87c100a235c2081c0390636010415c8d4f19b251043f680691b523964168887f00a1021618d8067006e344c288833f00823392014c029010a00dc0108c9c810b0dfc01c4029810a019c01c803700ee040c67f8e451c8234dc0918049046600a40d88e3c855b47dc6b6402986361d443128da7115600a2119c067010a040c01c803719fe34dc091812b00ee140cab782ac820701dc01c80370636040c11985110a160cc46898e790092048c0d84233806a00e418d833f012604ac09182b91cca08cc72a84570642465c20b42b98c560cf2081cd4f007200dc68b8049024601dc0818e7d036355bc9fe410386363a1428880350c560d9c6d340858206019c18d85d102ba06c401883a503420ebc3158331074e1e441ce8de50572150c0048084875f06c41d281a102060c6c722862500ce390428a8dcf0572052c6b643a58362019c1d282ff1c050e9e22b8321232e19121d2c03106360574198862b00ee1744214886b0f8222ac1908afd073a396473e8e130a9603ac606439d863618ac214887111ae00e404984691cf20e0673280711ca906c60ae806700720c6c0d88331007e0cfc1bfc12905ad0cfe18d862b006e345c689833d8bc211a20d8c039006e33fc0948cc0816702d405983ae81171f0c0284067811600e4033812d1a6e0c6c2e881b10a3a38f457e88b5066f208c19ac8dd1ad906c69f680388117019c01c808b025b081c299809a8117019c01c833d025a022c02381b11946115c69d41b180720cd42f4831b0ba2145c0d8833708ae333c3438ca8866f00e4023831b0ba20cdc3438d708117019c096833d007217a418d85d1067e022c6638d3f08ae145c725837f1cc21a1c6ba437f8ba6173c28e854b18fd022e19a85d30b9e1954049808b18b6223428b87c31946) (ReplayFast.packedGroup 6 0x18c46e48203054a016474681c1043e084c398421f85ca4bcc66f4213a20237ca0e0cff920ee41c458f81c108b646fc7754209803a270c3d8820904263aea104c767041108761528860842718c41f58234841314c416e801d04f507feab98c590b9a0b3a0f7c62b25a1079615a82af1f05077e1b9837b059507562f9825e838f154412541bf89920a7a000c00103a9014e0008052814f000405341b1800228a20d5c0012429055e000914c825300049e8411f80024c4207ec0010fa503e6000822a814b00044064093800224ca045c7650ec2057a042cfb30a2642da039c07321a23ff2039c041007a3e9a038c06526c1019e7df8b292af901460df8c2c809711547ff40378b120c441e94029803e423a002c63103561882000c029000200149e383aa800b001401b804a800b014400280290c6218fc328929312ce2584119830880a30144002863f00524a4c15286310ca216440258967061221843d885030a0a0822025c005005218c431f865100b20074000804b0d721adc0d5862100ce322c39e86cb1e02003c1714067800a00a4318863f0ca24a4c35b86b9003a17442e7831b0aa236241614051803e357a002c0051ae200144a3802900a2518472a4051800a00044a392711c62010472c802900ce394436980510a4235bc725874727fd019e002800124e238c4014868b10d622ac0f280671a760d3c6f840558342050c284916a809700dc01486d30a42152c1b6807109f2006c0ab92911162114a01cc54b0ac500b60a78773258100160148327005a0014290805504061d1c0d88457009600e466386270caa01cc446808b1959012e0008029008604a4979804b01b501ce0148631228e190466386510d4612fa02ac005064e014600080290a42080c0288059043e3164991890f23890146014852104061b4c000938f00960fac71b84ff04b2243c35c84d6807300e4722802d08ae3362016c02d000b001419d402d807200b41d5404b8422080a016c327000a012c43e887b0f82235c447886b00a2341401485210ba2173c10187471b0a189c32a802d00e60152016cd05084a00b46ba80010baa173c05a8c331856131c06d4055985a00a437187810ef2146c45d89210e3e30da028c0290a4217542e8803f1d12108c2fc86270a26119c0008e6900aa3a12025c32100a20b5c2ab8029228e355a002c001000a012c65d8028800b001401480851a6e14e40494085810a00140a1957f115a1f0c0288d97005218c48a395ad1982391470181a11ada18a43724085800a140c04980850a12029472040b38c524632052c03712c9024e00289650002024c03388ad115e1f0c44780510166365c07c80a5198103e60288d9704d200044b2812d009200a42ea85d300ae111431b92930c62080c32885670ac63aec02c85f3131e0bb2049c029069e37ba042c001005210cc69b4005800a14142868503010a019c45a88ad10461f0c0494085800200a407c80fd025a021207ec029069e37e207cc96927da352a042c34f12b90016002886b10ea1f0445588232afe024a002c0290baa17442e980852afe019c26f84dd000a00242fd85ff084e111422b8881104603e4651834f196903e607c89291a9d03e6014886d069e0a944bd8d62810b22d445688230f860214049c051000200a404991470042348c29c82e4814b04a46f5409380a20c8465680290c62492c66c8ca9054a01048704085915a1f0c0288321116a208c0148085195a18c49258cd9054a189c9618ca8810b00fc45687c300a21fb44948da880030c9c07e85e9014a02140d885d10b9e03e40e3800103c2169c46988d7115621c408f91f101260c9c72c80711cf9000607e83270be2024c00080291a76123ca9286310c7e21bc32886570ab6154435b82c2838f02140d880010052071c6a791f103be21aa0e3c085036200ec2ea85d10ba6173c0f085a711a6236c46b87c10fe621c495285f7088a00240b540f9814a06c404280f9038e39540ff87c110d647c474241c7864e03f42f880930052123c03484950eba465410c81ab0ab623e439c86fe81f333546c080011a9606c431781c701f2383c15b92c2838f00046a580a501260c9c0d888190f8222ac190957f1caa07bc73c40f9805206c431895ad1bc20c146d240a583620294289850d1cf2071c72a808501f207fc440882304ee36020ffc0290642014466a91471b49029600081b10052352c2828d47038e34ec05288d303bf1f0419080511946451c69141c7812601c419340a5805200040d88d4b0a060c9c20e85d10b9e080c3a385ab038e0fac223409383fe000404281b10ba2173c0498e651a7e078428985a711ae21c48f88e68812707fc0008085036200ec0ef80930149077e0ff80010362140c1118d4b0a0a351c0ff80fd064e00a410e821303bd088e28181ff01fa0c9c0d880290ba2144c2868e790406087405d8c1b166d087636985f10c62080ca188739227a072c2a683be83ff0ae407e41e58a1a55fa0efc0010362021469f8d4f0c4e130207ec33701fa173c59c8001010a007c6f081e11a51071e000808503be07946a540fd80020cdc8c040f9800206c46a785131d09000601483350552071c0ff85d50b9e311c51880f900024a4407e86d30df226b207ec2370baa173c62380290da648642534001838e173c15481ff01f24a6c5ee826f18a6)) (q (ReplayFast.packedGroup 6 0x2ab47d887a5034253a208dc0231bfe25d4449927f0a0649c4038845d22960a9408d8f7f1d6a075c5e88819115607dc0a186c3290e13820fbd0b1021a3de20ebcf59021a401a08dd271270e030420f86b70d72016493f80710c9e1934449801324e20074178811b034a07a40ef86210cde057a08dd27105e20bdc2818893002225d46ff80232296563c1ea835d0aca0b1429f93531daa046c71d85868183452c93880231bfe25d4449801101824c4c63d801d0c9e07543db85d70d761a3c38589a683ab01640c8cb870405030600e8e5d00e212348b087b90322460406041d18b263c045398f69156106468b087b91e6e39ba08dc35f078a0f545368a7115322a7454b91e9150d01c60388c7b02320b1c164864f00b24bcc87c811b0086182c0c885670aca088c29184e90d21064602c811b0c9e4bcc16482c700e2010c30584090f6e0c246cd81912072089a0c8c0590321046e02c807118f60464327801d05ee046c9b08285069651ec4d381770ac9063e03181f680e3016487c86b70d72046416382c900e226dc4f08065031e52240eb869103231a5c172418f80b2278403280430aca158c2f9828b0d2e39b2038c2c912aa1adc35c8d9b02320b1c327864d054a016417b958f03aa01c42b185030432046c81c936106960642038c2f707aa563c17890f925e60074a4481e906ba01c420d8285031e07445f781d7247107a61d681e884530694310411b9b360a94351801f0452046c1158f61212e3ff461d81190cc61994a828a91211e1cdc82b422b803e145c1158119201508ae00f82330a2e366c03982a50d4618bc961881d11f63884115811920b508ce08c940e8457140c00f82a50d463a3c3428747011a429c4d48cf8823708a400f8d9b054a1a8c7d38fb31f0a3d0c61d81190236198ca828a911f361cdc7d542299b36007c0398229054a08ac07bc0f71f4d08ae00f8d9b058e0a9402c86a304563d8484b8ffd18761974331908f25e6285a115c01f1b360b1c15286a310c2402408c843b1b7e1e748008ff513de3b541d68ff68453366c164801f044f3e8c7fc9071291a046483f4203803e0a9411590e9054a007c1158227059241dc1018c7b00b2140c9b0827504520b7c90e4203a122400c7d688610a06145c10190ae8457007c85690030c9e1934152801d0d4649c4217927f1eca3eb42818c3b2932180432e86630cca206431090a520b222ac67c856909da079c8544227803e3bd485690030c9e0a943518ec121d21ebc77885030cc6199485290590cfe12342ae854b215243dc113801f054a10bc76090e904563bc42818039215108ae84890e90a160d548574229a6c2396c81c4227a0ee42446f98ef5016e13947d6421f82b21a4210ac28327bd02de8a5864f2b5a0a9405b8215044e159a10ac0b70452452c32795ad058e1234ae2801f1e7d02de114914b058e0a9435180b7091a571410a82f7003e43c476f8ef106ae3a3c2f48ca6842b0854069821e842b012424695c500b24ff471b821529e2140c29c801f21e23b7c785909f27f21d4484989fd1ddd02de32795ad0c9a016400e85670aca148c29c8955016e01240b8825f045605cc11989a7143e2692119c17300920d2c72382ef179e0c2c035c06b052d08ae0248295032a45fc0de8cca816f159c291856524ea007417b82f1016e097ca27817b02e60f5418582a3283a322c12142298c9e56b402c82290456012411985670aca05c44aa801d1756097c0ca81bd1e3508ae32795ad045208ac119c40917cd08ae17b8565270e513c5d54229a296193cad682a5003e27b2113c5030431087e02c86732581082600f906682ef1edc35d40b783e607f40bb8217016e0b6ca5082a282ef07cc0fe821702ed04661049103043e34cc10185310c9a14e42908503086201dc02c801d0c620bdc1778e470186303c7c390f90fb6089c25486b90d6e001432e80590d46007c0398be7151e04643f2888508c64fe489b4227a6662f4c2b2421f80b2087c97983e9181d088ea3d89e0843f082415282030a06440c218801f0122082410185310a0610c415291470a42193400f90eb22060074318821f1916088c246823f060633f44f442238a7214842988503228e10c49f2834d04464fe421c421f8412080c178864d0c621bdc91c4219803e0242104c63122060262101d1030c6202642b387b70406012c1294203a20608220e0c32b04e102366b786cf003a012c70582c280bf49fc848404b9ade1b4435e863119ce372410182a50f1a39243498695011a012c164835306aa158c29f897500e6017c0e08ef104320064109822912f6089c40c90a9043e3eb2114d09720d2424c3148479073e415c1cd9576844f25ec22d88191dee3a9410fc8ab13b5084e8829002838301cc0e09009200a3e147fe8d1523f507061098b1f03823bba109cb1f212507062098b1f212e41a481e8629028e11e41cf88eb20ae0e6c04e957680bf3fec840805f1dda4214841850d08b634aa025c08d0596366c025408d8c6256b434a8c9b011a012caa7800f1975023636e856280971a4c724863119ce372410182a503820d5c10f8213058e46fc046804b044741a4849903d108e4232025c2230096400a111c86112f625c440c882504461154146836520d5088e84e850d1f51087e72482a513da18c46e4873083831a543498e491936) (q (ReplayFast.packedGroup 6 0x1402d803900520a9435188611d1e140c3a3804b00cd00160468071005202dc750803900b60d2416280c50d46001463d80791f1e10ec00f8dbf20021ed47fa4005811a01c401480b71d4200e4062864f0c9a016400e86a30d721adc00280750cba3e3c0ed408d803e402202dc01f00e2016c05b803900520314327864d0d4601cc06480b7007200a406282a50d4621842818085011a1d1c74740c9a00e3afc8048f851ff2189c28981a1085210ec6df887520023fd43f9923902d21b5410d40b7807201c405b817480f300e400e83790a4201e201cc6a300e200a401c80c9003e3afc804900b006a262c8c281ee819300e4062801f200d00e601482a510c200e402d80c5003e541202ac0fb10c100e602a82a5005225ec40e88fb104221cc02d80710d460324430898b163e1a2c00f8503213e00e485a40c9818a032400f90b8819301c402d80c5016e37cc35182a5005225ec40e88fb00aa1a147ea864f0c9a0074430918b0cf619e428187530cba159c2b183510c421234831825521fa13c42a04055818a015400f90b680ab0a94014897b104221cc02081ef00aa00a4062864f0c9a0a9400e90bb0016392443085030a0a159c88f87b7036d01561528029018a016c6d688608053031402d80710c9e1934152801d0d46036402a81ab003e42547fe8eef1ec203f431487af03c2032432e8665000600a43109057021e1b3c36886d319f20f3c84841ab80b6007c84b4055803e0152033c0c500ce0d4c75d4075803a0ccc29082111c6e01d20c8c81f0c021f22033ce0b04a5015606c80c500b601c432782a50d4642547fe90971dde18a407e81910666019c849805520e1064602d80d902ba01cc84b8ffd018a0a9435187471d7617d4175866520ad019e84a806703c60d4c84040fd9ffa18a40ae8073225a207c48080fd2131019e7fe815d06660d2403390c081b3036402d801f1ff90366062805b00e2193c326801d01b21edc2468191016e37cc1aa8fd50356425c8878f2922264144724868d103e24041a890f51bfa442c29181b7829e01d20d5cfd51be60a9435181ab074644b440e88fb05e219fc4c441ab854a1a8c1a8801f1dde0df401993ff0bea502c847419180b6064206cc01f018a016c03882a5212a3e9c84b8eef016e18a40198df30aca159c89683550a7e140c2918819103e426484988ab12024f7c6fe906906964202062c05b018a14cc0db80d90323007c7d340d9832200f406c85e9054a016c06285030a3a14c40db8fd5225a007c41087f1103222ac01e90990356424a0dbc191018a140c10e41ab8d86079c59991750ad2121a0c8c0d90bd2016c06285310a3a14cc281801f00e63ff48048f8520164014494886b1156521c532411b806644ba06cc01f00b631ec06285310a3a14cc03880d91de2046c0c88693091a125c2b2419198f601640c88b87147506463db85ad0471046e778931318f6140c1528059184643a408d81910f6e1c3c2d6855b0bae1aec5788c31185e2a8461b8b99166230e434082470e361c1c0c3810b07ee06dc3d2872d0355064661182a50a0602bc874411b8b722e1a06cc0c50c9a016408d80d90f6245840c840d98c9a016c062807103a245843dc8693023651cc98985310a3a14cc28182a500b207540eb81d31faa00741878cf908e6036441d813b20aa359c20c8ffc81b3036402741d780b21474989947302361a4c8b087b90b8e07562da849b189a097c2bd815283a3193406281d5023712349d640c58ace17a402d87b70d76031402583090bda1234038864d054a0164101811b244611342a581ed001e2f2c5488aab036731042578c2c82373bc47688c2c818b159c2f480c1803a26ea03cc64f003a0b0c3d88ce680eb096412481eb161e15342c1405ba29601c4327864d054a016400e889324e249fc0118dff12ea448c2818e5d00f2016c0d980c100ea007c55b90b50ea242ca03ac059003a0bc40e88c8b00ea15ac0fb902f018a3f7203ac07503c2046c00f90ba83a3016400e867f19f2123439e81d08237007c5d9900a81830a94038914b112649c4011897524fe140c03c805b0366030435b86b9003a37fc72e91230c9e1934351811b03ae08647c041d783ae088c7ad411b9e923d5c08d8f7c8433007472e92710432088e02c81f78ea22ada0ebc0c503ad016e891805b1d3a3a6474f8b8b1d21016e02d801f1ded06ce03c80c10d6e1ae493f850324e2452c038912312ea193c32682a5036601d40fb8f85021a3d020fbc6a30c5a44b440e88fb03ae04344c58fb283af18b4896881f120200743518f4d0ea217d449f865d04523d120d9c07912ea49fc2819271229601c48918023054a1a8c0d981d703ee086600f8f6a83ef04340f0904b29be42d20ebcf5d201506ce15281b303ae07dc00f8f5083ef04340f090090ea2189441b41d7a00a04347ab41b397a2207447d80c5023604344c590b282372f4440f89011ef603f63a8915b0c0217d2062cbd110421fc440c88ab16662bf42cd917480f349fc2819271229601c489189751bfe008c44982a508ba046c7bf8eb503ae07dc3168bd10826050c361892b1666359c9ed8819049a068403c81990f4a22ac13084e10366031406f94e71a1e247407e411ba4fe046c2ad848d004637fc4ba889324e201c422e8059003a39748a5801f156a2a8455b8aa914de) (ReplayFast.packedGroup 6 0x17c0458ef5006202143f78169028241ac36f826d0276059c078812515961b7c136846106d619041b783450c420d0c91082e708090496801805f0116147c28e90911de242ac69581e3024903c631f854b2ac21884280886f08e203c204ac08b1dea00c404287ef200602540b4814120d642bc02f81430a9613f428f851d2122085485591df08c217720a1d003011618cc8488ef12a5104961b583452105025680180850fde022c77a803102d2059c0a0906b06920dac0a2834d2122420c9e38784810b21c402f9003010a42bc29086d3012a18d465d86590dfe004c081812722cd02560459091012a1552042d00310e2207c0458ef50062017c5e884610bb2424420b85bf1de1017e02f8085215e14e429a8fad023a07f2042c05f0116021480181250a6e3eb45e882a50bb21182092d0a90d861b8c02f8143024a3eb20a1c5332156022c77a9003212200cc4bb90ac810b2084439805f0a06022c77a9003006618b4042842921210216316808b1dea00cc40f890110421fc440c88ab21521b0c02f85030a6e14bc7d6855f2155017e854808b1dea017c85786c3200600cc31680851f5a050c28781ef1032208440f88ab0fe224040f3816b237215a40e9859b0e8e172485541ef810a3eb4801805f215e022c5e882a508c21764092408580be42a4857914b2122142c8de405f80be41dc854808b20060dac0428fad229642441a7906b12f6206409c832f06ca07bc82040858116400c02f815d24fe021202fc21f21520d547d6850d00bd087e045821f03de118210fc05f02fb400c0a2c41d011634ac04ac11d1de1022e6cd809501163eb204ac021008a0254228886d043e400c022801b02fa084404690ab054a424443085050a2200148548145215d087e2818537212221b415290e2811b14cc0464215a1d20c7c1b541fd81163bc40928631212207f48544125a12242a4286808b024a42b410a821b9de2546210ac3872122022c21a821b054a085210dd0af20061b0c848850d007e29a49ed4215a006143401f846123be04c4835853f042907f6801850d1a560a949258460824b057404290028117022c43690912152143415290e8811700740ae81250c62040c08c85210c7618f419981ff0cb20844a77808b2156568c8928b26824b0c8c8019091220641dc18f909b02ba25ec09288190c221904412904103fa0a348358363043d04968489003020604948574219a2ee42ba101c203208241ac0a082a51dea068480180050c820864848862f22d6145c25890ae84330e1c107c0050c664392101c38704f20b2c835836502820a94801803d065a42bc21881fd86ca42444bd8819104a04e4146832f21360c7c85441f7a7c641e20f9cff920e23cfca6241ef8c82040a0f6c1f303fa054a0f5c0411d4107a601f803d2889076ead8827f06ee2b220daca470369072e9388633085e44fc00880130396076c4ba86b70d72001417b82f103d606a43c9924b062608f41c181e906b906a60d481b483d738ec3f541e18b6e2f9a0abc70702ad076e0ed81cb8c6644fc0089271036a56b431d81e11fda25d417f84d7041e0bc471d85f1039507861078633036a1ae40d4800500b218f4ad6913f002249c41a282f11c764d4c8118af50731076e31993d721c90726a0d8bd0836f49fc030c06100b206dc05782bd17ce2a3c2578bf8836f0184297851f036e1a4c0e484a503b608dc2c58793047a06dc60b41db836e018434984a5184636e40e6c60f0c0e06d2030c061039a2d92030c1cd24e2147c29781b7015e562c62f87990f1a1e546cd889300c200442c5823a839b14bc0db82bd03b654843c68c5f039a45c45f341db857a07345f381d789762a3a0e8c01b244d073615e8c02836f18cc31f81b58cae001432841ab82620b2a0c7d225136905d680593f9213103e60da80f910be0ea20a4c3f507e62e9a08ec63f020712c4002929281fb007c7d140fb800a040a05ec237017900ee01d803500823a4206cc04902c245b2064c10f0c524b3c8d68821000e1dba04cc005070e0fa406480d910da37cca3b8631013103be1928b6081b30014436838701de37ca064c3871d0e24da062c187049a01fc06c405d964603ec58e8b31167a032453980591676031455d805d0f760e5432c40c9967a03241c380c501fa23a459c40fd967a0324062838701f62c74598801f0f5a094425c939124be2aec472823100fe0e3c3f3811d1626038c4be8b1881932cc459e801f01922ce43d684b927220c3455d40c9819203ee55d8b31167a0e340c280fb167254d459140fb967a177c3d692db00ba29cc02c8b3a81b312bc0e640c9aa662c7202ec01f1672017401240c596762cc41c38409003e2ce455d805d071e0e345c78b13163a1a244848b18816f0c5c54c408d80c601941334085a0ee3bd47d6909109ca42a203cc4571f51019e5aa878d295a284c03884a90d02007c5da805900ce300203ac0eb059501c603c82ff00b2196403c80590042319403880d101aa048c26380d704b618ec1658085052201d44e2814906b9021602c956a80e3096c263863b00420164038407980b255ca03ac059122601c6a7e95590d41019e7578c0280b7287c032818e8097467c46e4039902a0bba014ca0f05dd001602d8005251e00e2002c0b7007200a406282a500b6001402588610a06021472480668097)))) (q (q (ReplayFast.packedGroup 6 0x37ca0d9d19f231906be5488068835706ac002886d1be606bc1f582110f621dc40d48d950b8506be0d5800510da37cc10081a91b2a0d249028aa28357564c3208103000a084435b8059143e0a849568f3125820faca3b419b87b64c1a0c0c29326a504ee8a7839880d330b4028cbfb027601440788aaa80a300940288b9b00d231541358c5680a301a462a805112122efc62b8165820a009209dc06918aa007c62984b7002a314c012824f00d2315400f82fb0d122e3c62b4069800a014632c805116e2315c616806918a654d45fd406980b22aac040801f0f5a09440d785e701ba038c4718b9b105a457413c82bf071e0092028c65900b22aac0d98659091a01640284065800a016a031c49d0355016e436802103a20b1c9a9802125e604ec0b2802100861fb497980db04ae27840c0806500d2018c02d81c305de3b540cd81d1803e1344065801282cb00845b2801f02ca004a0c1c719032a32540c18340811b02349b0418d831a158a0b7c54b03a24f8a05bc1e702de02dc34a9029000a016414d9353250e4dd48a981f912fe02fc5b38d0102064c4c4bc83510ace16fc0ea853c82df00140f781cd03ce1a4c04785651c8e0bbc48f82e9221a0e6205bc345000a0f7405b808f11de0e62047c00528f2023a05bc05907ba0fa412f83d5000a02bc1cc80b7143e4ab447740b7800a016400980b717ce199c00e89bb0732073442585e711c6230c0b78375063105be4368e2f08c205bc5bb40d386a2034c17b401183de1ae40f28695000a0bbc16c8011233a56b458a81f106bd004600281f300220e642b381731aed07ce0f782ef05b20794002841f26a648c4ad641f185ee391c02c8029258107be0f2800503ce0a6c9a99287102e25fc16d9477003a10aa0f3c0af00bd0796318869520520014ad6915d04624c0461041a9800a03040e687b10422016420f959307ae391c17781a9258250bc318835f162a4d4a0ebc43b200106a617b82ef039a06a4ad6873b26a650ba0e9c2eb06c105e69a8937c82df279c562415390ae1874253412196fa33e2069c0290092036c1a88e46805b469c956402b98f60e12014c1790ac6035c0fd81f1040a1db4271815301a6081c024802b0a46053c0168347128a159ca8e8aa3000a17341778029091248ca015c5bd01ae07ec0f882050eda138c0a980d3040e0124a8e802b073204840b780050ab220ec3c5936880570d1c3398e2e802f00ac1488016823701fc070888908c5025e75f8eef1df220e4752408f800a025a02dc08f00b50106020811a836f091c56f4141847a05020cbc07315c105ae22c819682a309b40a8414583ca476a0a1cecd18f1050611782a6821335e4a95410186c20044a47402595be050458081091606050c58387a7004a040402e814524222394483865b272e2b448e38ac8828b05045808109028a2c0a080d39d004b05045808109160629bc012931b02d500961ee8141021228745808143160e2b6c012805d13e6186c080402582822c04537825102122c0c00f8b051d0e0e1c012417da23a40e20bdc3eb294655344b587170e9505ae27b8ad0828b12dc578414382862b7a012c02515e1050e1f08109003e48049028a1d0029042656f83dd160a05045808adf00b229bc0a1839707222b2456b810915e1050e6998ade828354d456f4135895206da030c01f004f072c93f8dff00c2009a026c4a9015e317c5b2404583ae300a008c04913be004200ac4d700250046022801505961904152813500220a3c081804d003e011400790390285004602480110275005602482f7069605ec02280150562003c64995b4802b012417b801f008a013400a8011001e2f3c9c3834b06ae05040a1d07103e641fc048850b03ed050664989368277073466f412fa9a20f5430f403b82ea415401d8127a0124fe484b403b80764fe446e908f04823d8201dcf5120023ff44ab91f0805f00ec1d18ec7005e3d52092c01f1dd5032e23b80cb189212bc559411789522d946118b8681e3025420440ed82c219dc4c6812e812b0164a3a408b8952018202fc01f0025008e3a885690b49004e011914b2122017c0458ef100260a94810405f80be008c013806d8a3a4864308947327c601b4133402381163bd402f80270a3a3eb4009802320ee080c27e854b2136015c0d09003012a42447788306812b022c009820f0047008c7d6900300260a94848897b104221cc10c8013000a009c1a9876d03fd021600280358c624392013c035215e009c00982a5010a4244ad1817c810b00d4857805f0a4249fa01ac0350047008c02f4035804e3eb485585152379009e009808b000a009c857863106aa4392013d0032296424402f85232156004c152808b0a2202541628563208214fc2a581248027017c011805f010a140c0098027215e02a40458ef521223bc401a85112156373432c8ded0d46429407690ac804f040c08b9167024e1962009c05f01e2021428180a90026009c0a784f51f5a073421690912b46145c8578379059d049684d90911de227fa078cc89010902a62a593e300363734913409580be022c04a82151de10256848808b20060dac6954085811602147d6914b2122017c80180951de24c7a04acdcd2431021602f80850c7e152c2268565091a1962042c08b1dea021402f821b0a3e4b5c2ec813308c202a41de4085812a) (ReplayFast.packedGroup 6 0x171c281851d0ad2058c20a828115fa0d147d0400b82ee020c018803520960d44039912d104221cc3ec8819027221b4175811d012e00e40bf81750016022477795291df9022681f808880170f741f5800a807300d48258073225a20844398819104a155401c8363032e062476b417785d604749f180390d3a4f841a29154812f3a947d985e51f4d014e8498a91281900c6093886d06a23e14938803520163ff428b8ebf0062402404b80530426046402386a303ad014e01a900b0a2e40241e28052812f3ff428b90091d7e0f1487880528107020c04b8353201502a628b805380a605e204bc0830dc621b41a88f8505d63fd4093811d012e05dc93880a882ef3afc0dc81770a3a01a2054cffd081a1b8c75f81771fd64024312866504ca3e1480286c301522134409827d269e05e61a28ff681533ff475f8031286d025e80486650b220e1c13c92ad031256d415d82f91fee0d8c418934f10ce213442488b3106a211416a82d32002202404e8d0115fa15d48024083a4e204741a8886d024e0d4c1758083250205fc548850300e6412c05480971032208409c887302ee4ab40ba92870ada3bc20bbc1451fde145c8224175868a56d41b191fb1f4e4264a94934f20d1020e08e886d2096058c1558097103204e40418f77263e3e9c84c81892b6a19248344083823a21b40b1808302ee17a42b68119250e03042e5851d255a0aac0a28175208905de0098ef108b61964911869d011e3fba0bac92b2085058e9fc8eee824f21b408e83c524e20d141a9835107ba559c00f950500d205d482a853d024e4f8c0b18751180d058e1dc90951e16014c83640178ea2296a00ac017002903ee00b80fa82c3005c57d408d802e0232022c0170089034e00b80d282b7005c5494155802e0782067c017019d021e00b80868173005c0cf401d803a02e2065c0170195054e00b85e281eb005c07a4151802e22620a3c0170db504ee00b81da826f005c0aa4133802e19a2097c01714f104ae00e84e28247005c2504121802e4b0208ec017143d040e00b8e7a81b7005c06d40e9802e097a073c0171515034600b8aa6812b005c54d4091802e29f2045c01709a101ee00b8a8e80cf005c54f4059802e2ada010c1b30f3d002e5bb8b610dce002c0b18b10802f005c010805902061962027d0711ffa0adc7774017802e019c9c08be700b2007c2b3808b0a06034432c82a50121005e12d80e7002e00840748095259a04dc13489a3265a013c3c581df0e320634a90404f84b6039c00b802101d2013c04a8269259a01ea073c09504b6008400b81930cfa039a04ac09509d6039e01083ed00b2039c0334119802e509208bc0051869044e40d8be681e351a447287e702f103b684b8753213100565b2801481d7005c26b40d180b2319432c801f0042005c96681331de2034478d806281b32b541c4838a80130024179406f8c4e225447f806e81af06842a140af815e107c02f40d58bae004205ecd332602097405b40758a2e014a032c06510d901c62f4801280df005c5c284d5231d01ae3c5854d0491019e00b805e809f06ec00bcb55002e008401a806f00e9005e0388b5505ee034406a82ef0256048c3b6804f083e02f403382c50c82035c0b080ed01b2005c03589d080e30f741ea8bcd07ba301c509804f07ba2ed403884a905c2017204ac021056101c604a8c01009f01c4010939b04b6131c18081cb022603ac078801f1e7e013c17b411381e22f9a075c07100422d5494780ea80e32d540108071020700d407540d782060d82038c02124e2548c06a80d101ae048c12d80f1098e01642f485f1059601c401a81130ab617340e691cf022e4ff45e7818f042e441c0af83b72072082208bc36106ba0f540a84113813604041ae83d5034a0542027c25b070e008481c952717ce4894089855b22fe1c641a58e5b0306072c0274113803e01646028c0317fa15245fc4107828e286207dca751c662d42074d32d23a60a6204ac095270102f6010803500e9024681c8090816314b427e835a812f01048c6404d83d23e2a01bcc7b006d00d6318811d0206073430886150c8218ec167809700b2008401a8355069202c40dd9515265a561402f804d21160ccc0ad89128163025c02c8659006a0d5405e82a5020618ec31881b5004218540e68611059e25d417b80d5041a0bbc7238123285e02c40cd83331162140c00f805d20aa041c0f191d6812f025c05ec353006b03a401a409782061904318809706aa044c074805b0595025e081863b023a02f404b81770c82016c32c82ef0596074430a86110c62060424f8349139d00d602d8034812f02f4081863b012e19047f6920503c1025e0e68119000a040c31d86150c220b3c4ba81db003e025a05ec1030c7618540e68611059e190431e811d0c62045c26b86b9083e03ec00280e9017a4d4c0d4834906660bdc1778e4702424bec0a98231047a4c0409d4117822e2d9402f4117820618ec30a81cd0c220b3c08e863101d207940d4833305de048408b805e81d3040c32081c280df03040d582c503aa01bc0d583eb058a500417b82ef039a04bca17406f83560b140f3806f07d60bdc17781cd02f650ba037c1e70c820a8c03783eb08161dc417b82ef039a50bc074948483cf03040d582c503ab0a3c4df85cd07d6354a0d5c659018306ac06041c38232)) (q (ReplayFast.packedGroup 6 0x42041a882eb0696415c79d84ad096a1204815908d0eb640f2008c02d002204b400993f9298a142c778845b00da3bda008c005005a00ac01393f90a1600bca6280370062116c008801280633bdc0188ef2806f03342bc8070805f3d9ca628e9308ae01b47b1402d805601a400286e30a221514a6282fd1e1500ae28185370a66148c01593f9004e18947779095212600cc3a886c30de2245c41180b28057148c29985370a06009c312886d054a218484a90930ea21b0ca2586f0804f001400b805b1df5005e01380171381009e0139097002f452c00b4027800a01dc00b841d1dbe00d417e90bb2166142c9fc9008802f00140139097006a05fc804821d0cb100462f48014800b01149c3800510da01ec069807b006a000400b835f05de07340089271000a159c9f684c50be648141cc811316be0dc407995b7003e00da008c0170d721adc93884a900f600d406080050a0637340e68011003e01f4177942f00960d7c0158b5f06520ed40af8051220e156c2a68e2907324c0c98085c7048a15a4040802f005a0ce2017cfef208a00140a28075005e4c7c03f4075a1e21a1c20a404b81a601ea01bc6a31e1600dc84f8edf21e2012c4c5401180f6000400b807b006a49c40028dcd0a06004426285e90be648142ad80290f0e071400f807523ad005e03d81cd262601f463d80d505de50bc00b803516be001405e839880ff40247fd8753201501f6000807b80fa001403d8be71036036203dc01f24e201f403d850300fe02060b18ebe80ff00144aa8137010203ea03ec01f24e201ec28189b880f749c403e807b01824fa403d807d0136007c03f800512aa549a03fd07101fa41ec289806880fb02640928005027501ee6f98005262631ec2b387b70bae06fc007801901b6054c9994029805201241a8816080eb073c0a6405d816a036a020c7510a2a0102026c01f1ddd01160128c0500f601345fe804516a6487c4968c030f4a03046034045809a2ff403e807b003e301403a8747017601740db8025030e00146018083118a231c45f8887120e1ffc48d8be700fe0114359874108c6069c35886831965020e03a807d009a2ff40128c050a8e1364041869b21a610d40028c0300f6007c5f38155018a04145fc8bad01fe1a7c42b8cf90629020e0128c05000a300c03e807500f6007c116808300d247245f381550952022c0be8078810701346444075800a301c601801f180a01345fe8be70a922fe402287a50e0e01d4359890302522f3499c815480eb007c602804d17fa15245fc8689171244740438024809b01d4002807517ce0114026407597ce009403a8c03008a3014a93808280eb01f403d8be716a6301403a848d17f101d601295270102007c07284af01c201d408d87e512461fe4416872319a25234160404d98063014012804d00f6007c5f3815500f20e1c88a408380f6007c03c8be6809b01340028c03175a01ec5f38165180901365d68937073200940c2807b049a01340d687f510a22f9c4368c05020a4e4c60182791be501f603d8c0117ce301425c8be911ca1f9c47188c30f5a094400f802500fa01fc07880e1161a0e1c5e380dd01c62fe45c4897d222a1a7c0758e0921a501f6012807b1802094400f804d17ce12e4602952701e101e63d58075121a248cad440758fd21ffc070822516b900fe03a803f04c501ae3cc806a80ab1894053405387e603e2028c1c702bd0136063807a808318a413b8191254100de75280791f4d00b61c38b77005a00dc2549161025d00de02f94350d6e1c040af402d81222b342328b4c805751dc9104017802e277c00b8005005201240158567142a1edca9a802d154500ae00b853300564d3405b402b802e013401b800507320d1c7178041045e00aa026c00500921a544bc839902e6249a01bc0170c820014014811d053d00be57c8b6d00fa0342016c00504ea00b200bc00510da452c6f980350d4601342818533006e04ec00b952712f2102404780ae802f00bc7888f131e0e005c7874037800a21b46f9804d02e219044aa80370aca03a40678019037a06541504037800a21b48a58df30c8201240268173133225540b880c10a6600d43db855b25c6469c098822f053a00dc80d859f028e0424092404d800a21b46f980350ac6159c02680510092523c103933280a31edc32081cd000a01348d382f5053a0a7ca68955e809b19041a5917f2b6a51f473881ed04e901062b185650a664b8a01cc54500d100de320800506960bac826928929f200da018c575050e299c30b854f22e636e40fa8272801707ac020804c80030fa49388351003e01cc26d800b054a04741c38035000a0b147ea8015006200e48968819103e20944808051213e3bc476f916f0bd203dc785805522b61d4481e908d1dae180436085f50dda0e843d5868900010146002801527c24f8c2ad8a9100a100e67c28ffd21e2402c28b93e10ab60142018c01f001600d47ea82c506a201cc26d82a505d604741e280c3022e00c48048f851ffa402c0548ebe806300d4896881911562c7c7d3909900624f849f1853f00a500c689688210fb2206441287c1212e415c7d3908d207a3bbc76b8665081e015ca1c8443074233340b5818b015606740d8400b803e49c401880352096020c093886d06a201cc8968819115605dc005909f1de219642f480c10b96) (q (ReplayFast.packedGroup 6 0xe401880330036004c0138021001e003428b8429000a00949dc93dd10ea1aa43528345049a066408587f30032008a000c01500520a9400f806106c23f540e98031006601cc00e801b0026000400b8517085221ac43b80030042003c06b81a10011000e03080330fda00dc00680031e7602b423f93e5000d00560308015003e00ea00ac02900c20a940328fd5003e00c40198015003a0084009800f03424092014c03500c20194005802f003e0006019801b004e54140148001005500ee1c380310066006c01d8026805725dc300802a804b009c019801b0062009401f8020807700e41788865002a0b3402a80248003000493440398002356a019c0011ff900c60008f8480530004803402580023fda011c0011ff500860008ebe803b00047fc401b8002402a00bc0011fe900560008f50801b00047f5400780023ffa001d001000300b4008800100ca001c042835c800300740088003000e00d4000835e80070bdc1a98003054a018443085030ace007c00b400386a60194030839700063bbc01c802f0035000e1a980610006007c84c4003854a0194030800b21c2005400683c510421f843148393072e0104162802109520734ac7959305e20f5405c82cd0292008c08684d30e9e0094001804900ce0274050809f03321a9c3a48a1b0916014c0734023805e4252010c2a500ca017c01e80c8801b0184006401b80ca017c76686ad009100560308fa71e8e0b1426982f10fee3f42006c01f1ec1001e030802d0036001c1629353008e00a2003c02d00360e5c006800700360d241a38397002a0a940118bfb00422a44a828e27004e01940058567002e03b401940238a06007c0184021803e271a00ac01b072e0d1c1a480650042140c2b3800d0029008600d8349000e0a941cb800d0061006e01a801b000f00441a680070002008401d94c5004500ee0168021163e0194165800b1faa44b441087d900ca007c1108fa721323bbc6a081a1014642342df8a908043019400580210046007c013800f05a200bc4109505286d0086010803b005e007c032800b1faa44b44108873004e54144944021805a0fac1ee83e907aa00ec01780210a0654144fd81590dbe050403591a527ee014402d85a300d24442010c007007600bc25481d31faa030c00f8065001644b441087f1103220cc0138fa720ae41c47778dcb212a06840b48167029607740ec813d0042047a01dc0650079001e1a280068047019402782b50566049200bc06527f2531400ad16f001d001e7ea806513ba20844398007003e013c9fc806d056e267a003c00700ca4fe4a62801f002a003a003cfd513ba00ec41087e1000e005c00f88a91c323c940648fa70026068437a8015a2de005200bcfd513ba20843f0803b000e019400f801521323e9c00785e90046010a003c01721ba3f5c7ba81a10e9e001c0b6403b80ca013201cc0651d2e3ca47568f2b00823c9a018c861004e42644eb91d6803b007c013401b86c2004600f801100360052008c0110029006e2f4808d0039004601a801106fa006c022401180ca009c01a914b00760d4401c8011187255b40189269056e3c943a88c8c80730d4401a914b00b2018c01c404581a6019401d803506fa30e400880630201004601a914b213e00448784043a00e523484a403d803e003a01dc3eb240a0112014c01f0052004a01bc04304160172011c751007a0724300811080370844a8e8c290036547400f8211006e019c5fb826b020a12ec5cb8bb900f20e1c0779115223a30440628c1c80370844a8e8aee803304fc3a9876b014a1b0435f8092801f004c0258027006a004c00e802d00ae0a9409a8ef12142084c005912d10422364007816f035d003e0e680570a06156c9f0886f001e006400d847f10c2140c01185bb0b5a036c23d803a8047426428185df004e4254011904880c7156c031802c80db3bf475291771ddd00160028c3480d300140ad405b800a03d202cc00505f9015e00285cc80a300140a8404b800a040a024c0050129011e002808a806f0014613403382222c7c331908e80633bf43a88ef8805b001432c402b8c4e461c494402181c6037c8be4015800a005200ec021003e004c8a5801d1ea23afc10987048043034c01083dd008900867238020805300140654021809204cc022401d803a00140138021006a3bf48a590990052004c22d8441163d00a60028441000a452c84c94990f3a2c7c411909f05fa15142f4804700de429a010c0351ed500768a58011804e00447778033005a42543a8801d27fe423a00ec029004e004401690950ea23bbc019802b0c4a1b8c0109057003a3d8413b92a1103220742fe86010cc2197c3e088fb15e6262c3d584a91b9619fc6d5847f211a015c0ab8444803b01a400e85448053009c008802d212a1d4477780330056189437180130042415c01882eb210247dc40f89011bfa424c00ec14f05d6012433880bf0052048400e80b103f604ac52181148063050cab38058805b00b4017c005023100b601380111dde00b47b08277103e240441087e10fb2206409c85910c4a0574009810f23ea33a48cc8007005e3bc403690930d860bdc1a8834b009e41c483490730382041c0d1838d06d21baa017c0051ec23bbc0098441019100b601980270c4a04b40918013211e198c8c68d911032207443b88fb23e6) (ReplayFast.packedGroup 0 0xb4008803500520184152800105920b1400f800b1faa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36329 : (runProg 6 (evenMask 217) (s36329,get4 s36329 0) p36329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h100 h102 h108 h116 h118 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R (R Z7207 u82 82) u88 88),(R u1 Z3 1)⟩,⟨Z711,(R (R Z4514 u32 32) u100 100),Z711,Z711⟩,⟨(R Z1653 u88 88),(R (R (R Z5721 u32 32) u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2518 49),Z6454,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z160,Z3651,(R Z7512 u88 88),Z160⟩,⟨Z935,(R (R Z4804 u38 38) u102 102),Z935,Z935⟩,⟨Z1978,Z5843,Z1978,Z1978⟩,⟨Z2806,Z6671,Z2806,Z2806⟩⟩,⟨⟨Z349,Z3823,Z7719,Z349⟩,⟨Z1136,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1136,Z1136⟩,⟨Z2135,Z6066,Z2135,Z2135⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),(R Z4106 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1390,(R Z5443 u32 32),Z1390,Z1390⟩,⟨Z2339,(R Z6219 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3242 63),(R Z7036 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7250 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),(R Z4572 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1733 u38 38),(R (R Z5748 u32 32) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2540 113),Z6502,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3689,(R (R Z7537 u88 88) u118 118),(R u1 Z199 1)⟩,⟨Z967,(R (R (R Z4859 u38 38) u100 100) u102 102),Z967,Z967⟩,⟨Z2025,Z5958,Z2025,Z2025⟩,⟨Z2855,(R Z6731 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z380,Z3863,(R Z7851 u118 118),Z380⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5138 u32 32) u100 100),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u108 Z2165 108),Z6106,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3094 u44 44),Z6838,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z579,(R Z4184 u124 124),Z579,Z579⟩,⟨Z1464,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1464,Z1464⟩,⟨Z2364,Z6271,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7082 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R Z7313 u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4615 u38 38) u102 102) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,(R (R Z5789 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6555,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z244,Z3718,Z7591,Z244⟩,⟨(R Z996 u52 52),(R Z4920 u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R Z2052 u38 38),Z5991,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u49 Z2917 49),(R Z6751 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3942,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5209,Z1280,Z1280⟩,⟨Z2203,Z6142,Z2203,Z2203⟩,⟨(R u127 Z3164 127),(R Z6884 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4334 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,(R (R Z5620 u38 38) u102 102),Z1497,Z1497⟩,⟨(R Z2395 u102 102),Z6346,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,Z7117,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z113,Z3596,(R Z7432 u118 118),Z113⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4716 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5806 u38 38) u102 102),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u49 Z2705 49),Z6607,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3759,Z7653,(R u15 Z305 15)⟩,⟨(R u86 Z1058 86),(R (R Z5004 u32 32) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2107,Z6031,Z2107,Z2107⟩,⟨Z2961,Z6783,Z2961,Z2961⟩⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5267 u32 32),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z6182 u82 82),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3210,(R Z6949 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z689,Z4444,Z689,Z689⟩,⟨(R u90 Z1539 90),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2476 u44 44),(R Z6387 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3378,Z7157,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u1 Z9 1)⟩,⟨Z716,(R (R (R Z4519 u32 32) u38 38) u102 102),Z716,Z716⟩,⟨(R Z1657 u88 88),(R Z5725 u32 32),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2527 113),Z6462,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z165,Z3660,(R (R Z7520 u88 88) u118 118),Z165⟩,⟨Z939,(R (R Z4840 u38 38) u102 102),Z939,Z939⟩,⟨Z1999,Z5883,Z1999,Z1999⟩,⟨(R u63 Z2815 63),Z6699,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z357,Z3830,Z7755,Z357⟩,⟨Z1167,(R Z5037 u76 76),Z1167,Z1167⟩,⟨Z2143,Z6075,Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6821,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4120 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1402,(R (R (R Z5455 u32 32) u38 38) u102 102),Z1402,Z1402⟩,⟨Z2343,(R Z6231 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z7042 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7256 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z739 15),(R (R Z4594 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),(R (R Z5752 u32 32) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2548 49),(R Z6526 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3696,(R Z7546 u88 88),(R u1 Z207 1)⟩,⟨Z972,(R (R Z4868 u38 38) u102 102),Z972,Z972⟩,⟨Z2030,(R Z5963 u82 82),Z2030,Z2030⟩,⟨Z2873,Z6736,Z2873,Z2873⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨Z1235,(R Z5144 u32 32),Z1235,Z1235⟩,⟨Z2169,(R Z6115 u88 88),Z2169,Z2169⟩,⟨Z3124,(R Z6846 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),Z4208,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,(R (R Z5589 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2371,(R Z6287 u118 118),Z2371,Z2371⟩,⟨(R u63 Z3267 63),(R Z7086 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3557,Z7333,(R u65 Z66 65)⟩,⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R (R Z5793 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6567,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3733,Z7617,(R (R Z270 u22 22) u38 38)⟩,⟨(R u116 Z1016 116),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2066,Z6002,Z2066,Z2066⟩,⟨(R u49 Z2929 49),(R Z6755 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),(R Z5237 u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2214 u44 44),Z6154,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,Z6895,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),Z4356,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R Z5624 u38 38) u102 102),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R Z2399 u102 102),(R Z6358 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3324,Z7121,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7491 u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5811 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6623 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3763,Z7669,(R u15 Z317 15)⟩,⟨Z1075,(R (R Z5008 u32 32) u76 76),Z1075,Z1075⟩,⟨Z2112,Z6042,Z2112,Z2112⟩,⟨Z2979,Z6792,Z2979,Z2979⟩⟩,⟨⟨(R Z483 u26 26),(R Z4072 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1356,(R Z5273 u100 100),Z1356,Z1356⟩,⟨Z2295,(R Z6191 u82 82),Z2295,Z2295⟩,⟨(R Z3224 u118 118),(R Z6955 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z693,Z4460,Z693,Z693⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5709 u32 32) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u108 Z2491 108),(R Z6399 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3399,(R Z7172 u118 118),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z7229 u82 82),(R u65 Z20 65)⟩,⟨Z720,(R Z4534 u32 32),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5731 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6486 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z179,Z3666,(R Z7524 u88 88),Z179⟩,⟨Z949,(R Z4851 u32 32),Z949,Z949⟩,⟨Z2006,Z5907,Z2006,Z2006⟩,⟨(R u127 Z2837 127),(R Z6714 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z369,Z3845,Z7765,Z369⟩,⟨(R Z1179 u88 88),(R Z5062 u32 32),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2153,Z6086,Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z6827 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4144,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1421 90),(R Z5460 u32 32),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2348,Z6246,Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z7049 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3514,(R Z7274 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),(R (R Z4606 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6535,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R Z7553 u88 88),(R u65 Z225 65)⟩,⟨Z978,(R (R Z4872 u38 38) u102 102),Z978,Z978⟩,⟨Z2038,(R Z5975 u88 88),Z2038,Z2038⟩,⟨(R Z2882 u52 52),Z6740,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z401,Z3879,Z401,Z401⟩,⟨(R Z1260 u26 26),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2174 108),Z6126,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3138 63),(R Z6854 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z618,Z4240,Z618,Z618⟩,⟨Z1482,(R Z5603 u32 32),Z1482,Z1482⟩,⟨Z2378,Z6306,Z2378,Z2378⟩,⟨(R u127 Z3292 127),(R Z7091 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7360 u118 118),Z88⟩,⟨(R u15 Z767 15),Z4648,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),(R (R Z5797 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6579,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u86 Z276 86),Z3741,Z7633,(R u86 Z276 86)⟩,⟨(R Z1044 u22 22),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6013,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4014 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1326 90),(R (R Z5258 u32 32) u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2223 108),Z6166,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3194,(R (R Z6903 u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z669,(R Z4425 u32 32),Z669,Z669⟩,⟨(R u90 Z1527 90),(R Z5656 u32 32),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6366 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3342,Z7129,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7502 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4757 u32 32),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1911,(R (R Z5815 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6639,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3771,Z7690,(R u79 Z331 79)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2121,Z6050,Z2121,Z2121⟩,⟨(R Z2990 u26 26),(R Z6797 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z492,(R (R Z4079 u32 32) u76 76),Z492,Z492⟩,⟨Z1370,(R (R Z5278 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2318,(R Z6199 u82 82),Z2318,Z2318⟩,⟨(R Z3228 u118 118),Z6978,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z702,(R (R Z4480 u38 38) u102 102),Z702,Z702⟩,⟨Z1553,(R (R Z5713 u32 32) u100 100),Z1553,Z1553⟩,⟨(R u108 Z2497 108),Z6415,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3418,(R Z7181 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R Z7236 u82 82) u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R (R Z4548 u32 32) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5739 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6494,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3683,(R Z7530 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z960,(R Z4855 u32 32),Z960,Z960⟩,⟨Z2016,Z5951,Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6725,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z376,Z3854,(R Z7828 u118 118),Z376⟩,⟨Z1189,(R (R Z5093 u38 38) u102 102),Z1189,Z1189⟩,⟨(R Z2157 u44 44),Z6098,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3063 127),Z6831,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,Z4168,Z567,Z567⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R Z5464 u38 38) u100 100) u102 102),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2355,Z6262,Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7067,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R (R Z7292 u82 82) u118 118),(R u1 Z41 1)⟩,⟨(R u79 Z749 79),(R (R Z4611 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1773,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1773,Z1773⟩,⟨(R u49 Z2610 49),Z6543,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R Z7563 u88 88),(R u65 Z233 65)⟩,⟨Z987,(R (R Z4910 u32 32) u76 76),Z987,Z987⟩,⟨Z2048,Z5983,Z2048,Z2048⟩,⟨(R u116 Z2902 116),Z6747,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z405 u88 88),Z3883,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1267 90),(R (R Z5161 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2178 108),Z6134,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3153 127),Z6870,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4320,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1493,(R Z5607 u32 32),Z1493,Z1493⟩,⟨Z2386,Z6326,Z2386,Z2386⟩,⟨(R u127 Z3299 127),Z7103,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R Z7404 u88 88),(R u1 Z100 1)⟩,⟨(R u79 Z792 79),Z4696,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1825,(R (R Z5802 u38 38) u102 102),Z1825,Z1825⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z6595 u118 118),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u86 Z290 86),Z3747,Z7646,(R u86 Z290 86)⟩,⟨(R u86 Z1051 86),(R (R Z4991 u32 32) u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,(R Z6023 u118 118),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6769,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5263 u32 32),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2241,(R Z6174 u82 82),Z2241,Z2241⟩,⟨Z3200,(R Z6913 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z678,(R Z4432 u100 100),Z678,Z678⟩,⟨(R u86 Z1534 86),(R Z5662 u32 32),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6375 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z146,Z3644,(R Z7506 u88 88),Z146⟩,⟨Z917,Z4776,Z917,Z917⟩,⟨(R Z1920 u102 102),Z5824,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6659,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3811,Z7698,(R u79 Z341 79)⟩,⟨Z1129,(R (R Z5020 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2130,Z6058,Z2130,Z2130⟩,⟨(R u90 Z3009 90),(R Z6802 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4092 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1381,(R (R Z5284 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2329,(R Z6207 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3235 63),Z7023,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,Z4500,Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5717 u32 32) u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),Z6435,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R (R Z7203 u82 82) u88 88),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R (R Z7208 u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z712,(R (R Z4516 u32 32) u100 100),Z712,Z712⟩,⟨(R Z1654 u88 88),(R (R (R Z5722 u32 32) u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6455,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z161,Z3652,(R Z7515 u88 88),Z161⟩,⟨Z936,(R Z4827 u32 32),Z936,Z936⟩,⟨Z1983,Z5853,Z1983,Z1983⟩,⟨(R u63 Z2808 63),(R Z6694 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z353,Z3826,Z7729,Z353⟩,⟨Z1141,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1141,Z1141⟩,⟨Z2136,Z6067,Z2136,Z2136⟩,⟨(R u63 Z3019 63),Z6817,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4108 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1392,(R (R Z5445 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2340,(R (R Z6226 u82 82) u118 118),Z2340,Z2340⟩,⟨(R u63 Z3244 63),(R Z7037 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7251 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z734 15),(R Z4574 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1734 u38 38),(R Z5749 u32 32),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2541,Z6510,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z200 1),Z3690,(R Z7538 u88 88),(R u1 Z200 1)⟩,⟨Z969,(R Z4861 u100 100),Z969,Z969⟩,⟨Z2027,Z5959,Z2027,Z2027⟩,⟨Z2859,Z6733,Z2859,Z2859⟩⟩,⟨⟨Z383,Z3864,Z383,Z383⟩,⟨(R Z1205 u22 22),(R (R (R Z5139 u32 32) u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2166 108),Z6107,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3095 u44 44) u52 52),Z6841,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z582,Z4188,Z582,Z582⟩,⟨Z1465,(R (R Z5480 u38 38) u102 102),Z1465,Z1465⟩,⟨Z2367,Z6278,Z2367,Z2367⟩,⟨Z3264,(R Z7083 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z7314 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R (R Z5790 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2632 113),(R Z6562 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3719,Z7596,Z247⟩,⟨Z1004,(R Z4922 u76 76),Z1004,Z1004⟩,⟨(R Z2054 u38 38),Z5994,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6752 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3976 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,(R Z5211 u32 32),Z1287,Z1287⟩,⟨Z2204,Z6143,Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R Z6887 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4336 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5621 u38 38) u102 102),Z1499,Z1499⟩,⟨(R Z2396 u102 102),Z6347,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,Z7440,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5807 u38 38) u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u49 Z2706 49),Z6614,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3760,(R Z7658 u118 118),(R u15 Z308 15)⟩,⟨(R u86 Z1059 86),(R (R Z5005 u32 32) u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2108,(R Z6034 u82 82),Z2108,Z2108⟩,⟨Z2965,Z6785,Z2965,Z2965⟩⟩,⟨⟨Z472,(R Z4052 u76 76),Z472,Z472⟩,⟨Z1341,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1341,Z1341⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z6183 u82 82),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3215,(R Z6950 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z690,Z4448,Z690,Z690⟩,⟨(R u86 Z1540 86),Z5692,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2477 u44 44),(R (R Z6394 u88 88) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3392,Z7159,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R (R Z7214 u82 82) u88 88),(R u1 Z12 1)⟩,⟨Z717,(R (R (R Z4520 u32 32) u38 38) u102 102),Z717,Z717⟩,⟨Z1659,(R Z5726 u32 32),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6470,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z166,Z3661,(R Z7521 u88 88),Z166⟩,⟨Z940,Z4841,Z940,Z940⟩,⟨Z2001,(R Z5887 u82 82),Z2001,Z2001⟩,⟨(R u63 Z2824 63),(R Z6710 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z360,Z3831,(R Z7757 u118 118),Z360⟩,⟨Z1168,(R Z5047 u76 76),Z1168,Z1168⟩,⟨Z2144,Z6078,Z2144,Z2144⟩,⟨(R u63 Z3035 63),Z6822,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4124,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R Z5456 u32 32),Z1403,Z1403⟩,⟨Z2344,Z6234,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z7043 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,(R Z7258 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),(R (R Z4600 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5753 u38 38) u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2549 49),(R Z6527 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3697,(R Z7548 u88 88),(R u1 Z211 1)⟩,⟨Z973,(R (R Z4869 u38 38) u102 102),Z973,Z973⟩,⟨Z2035,Z5966,Z2035,Z2035⟩,⟨Z2874,Z6737,Z2874,Z2874⟩⟩,⟨⟨Z394,Z3875,Z394,Z394⟩,⟨Z1248,(R Z5145 u32 32),Z1248,Z1248⟩,⟨Z2171,Z6118,Z2171,Z2171⟩,⟨(R u63 Z3125 63),Z6847,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4224,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1473,(R (R Z5598 u32 32) u100 100),Z1473,Z1473⟩,⟨(R Z2372 u38 38),Z6290,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3269 63),(R Z7087 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,Z7334,(R u65 Z68 65)⟩,⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1810,Z1810⟩,⟨(R u113 Z2636 113),Z6571,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3735,Z7622,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2076,Z6003,Z2076,Z2076⟩,⟨(R u49 Z2930 49),(R Z6756 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),(R (R Z5238 u38 38) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2217 108),Z6155,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3186,Z6897,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z658 79),Z4360,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z5649,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R Z2400 u102 102),(R Z6361 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3325,Z7122,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7494 u88 88),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),(R (R (R Z5812 u38 38) u102 102) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z6626,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3764,(R Z7671 u118 118),(R u15 Z318 15)⟩,⟨(R u86 Z1110 86),(R (R Z5009 u32 32) u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2113,Z6043,Z2113,Z2113⟩,⟨(R Z2987 u26 26),(R Z6794 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4076 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1364,(R (R Z5275 u100 100) u124 124),Z1364,Z1364⟩,⟨Z2300,(R Z6194 u82 82),Z2300,Z2300⟩,⟨(R Z3225 u118 118),(R Z6958 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z694,(R Z4464 u124 124),Z694,Z694⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5710 u32 32) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u108 Z2492 108),Z6402,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3412,(R (R Z7174 u82 82) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7231 u82 82),(R u65 Z21 65)⟩,⟨Z721,(R Z4538 u32 32),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5735 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6487 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3668,(R Z7525 u88 88),(R Z188 u76 76)⟩,⟨Z950,(R Z4852 u32 32),Z950,Z950⟩,⟨Z2007,Z5915,Z2007,Z2007⟩,⟨(R u127 Z2840 127),(R Z6717 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z372,Z3847,(R Z7768 u118 118),Z372⟩,⟨(R Z1180 u88 88),(R (R Z5064 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,Z6087,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6828,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4146 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1422 90),(R Z5461 u32 32),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2351,Z6250,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R Z7052 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R (R Z7276 u82 82) u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z745 79),(R (R Z4608 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1763 u102 102),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6538,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R (R Z7555 u88 88) u118 118),(R u65 Z226 65)⟩,⟨Z981,(R (R Z4873 u38 38) u102 102),Z981,Z981⟩,⟨Z2039,Z5978,Z2039,Z2039⟩,⟨(R Z2884 u52 52),Z6741,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z402 u88 88),Z3880,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1262 90),(R Z5152 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2175 108),Z6127,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3140 63),Z6859,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4244,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,(R Z5604 u32 32),Z1490,Z1490⟩,⟨Z2380,Z6310,Z2380,Z2380⟩,⟨(R u127 Z3293 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7382,(R u1 Z89 1)⟩,⟨(R u79 Z786 79),Z4680,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R (R Z5798 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6586,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u86 Z281 86),Z3742,Z7634,(R u86 Z281 86)⟩,⟨(R Z1045 u22 22),(R (R Z4980 u32 32) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2080 u102 102),Z6014,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6763 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4016 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1327 90),(R (R (R Z5259 u32 32) u38 38) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2224 108),Z6167,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3195,(R Z6905 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4426 u32 32),Z671,Z671⟩,⟨(R u86 Z1528 86),(R Z5659 u32 32),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3345,Z7131,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7503 u88 88),(R u65 Z130 65)⟩,⟨(R Z887 u22 22),(R (R Z4759 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1912,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1912,Z1912⟩,⟨(R Z2750 u118 118),(R Z6647 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3773,Z7693,(R u79 Z334 79)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5014 u76 76) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2122,Z6051,Z2122,Z2122⟩,⟨(R Z2991 u26 26),(R Z6798 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4080 u32 32) u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1371,(R (R Z5281 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2319,(R Z6202 u82 82),Z2319,Z2319⟩,⟨(R Z3229 u118 118),Z6981,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z703,Z4484,Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5714 u32 32) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u108 Z2498 108),Z6423,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3420,(R Z7184 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7237 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R Z4550 u32 32),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5741 u32 32) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6495,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3684,(R Z7532 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z961,(R Z4856 u32 32),Z961,Z961⟩,⟨Z2019,Z5954,Z2019,Z2019⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z377,Z3858,Z7829,Z377⟩,⟨Z1192,(R Z5116 u32 32),Z1192,Z1192⟩,⟨(R Z2159 u44 44),Z6099,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3068 u124 124),Z6832,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z568,Z4172,Z568,Z568⟩,⟨Z1447,(R (R Z5474 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2358,Z6266,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z7068 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7308 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z750 79),(R (R Z4612 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1785,(R (R Z5772 u100 100) u124 124),Z1785,Z1785⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6546,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R (R Z7566 u88 88) u118 118),(R u65 Z237 65)⟩,⟨(R Z992 u52 52),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2049,Z5986,Z2049,Z2049⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6748 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨(R u90 Z1268 90),(R (R Z5162 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2180,Z6135,Z2180,Z2180⟩,⟨(R u127 Z3154 127),Z6873,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4324,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1494,(R Z5612 u100 100),Z1494,Z1494⟩,⟨Z2387,Z6334,Z2387,Z2387⟩,⟨(R u127 Z3300 127),Z7106,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R Z7410 u88 88),(R u1 Z101 1)⟩,⟨(R u79 Z793 79),(R Z4704 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1831,(R (R Z5803 u38 38) u102 102),Z1831,Z1831⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6598,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z295 u102 102),Z3749,Z7648,(R Z295 u102 102)⟩,⟨(R u86 Z1052 86),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2084,Z6026,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6772,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5264 u32 32),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u108 Z2269 108),(R (R Z6177 u82 82) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3201,(R (R Z6915 u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z682,(R (R Z4434 u38 38) u102 102),Z682,Z682⟩,⟨(R u86 Z1535 86),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6378 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,Z7144,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z154,Z3645,(R Z7508 u88 88),Z154⟩,⟨Z922,Z4777,Z922,Z922⟩,⟨(R Z1922 u102 102),Z5828,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6666 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,Z7704,(R u79 Z343 79)⟩,⟨Z1130,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1130,Z1130⟩,⟨Z2131,Z6059,Z2131,Z2131⟩,⟨(R u90 Z3010 90),(R (R Z6804 u88 88) u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4098 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1382,Z5288,Z1382,Z1382⟩,⟨Z2330,(R Z6210 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R Z7025 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,Z4504,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5718 u32 32) u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6446,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3436,(R (R Z7204 u82 82) u88 88),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R (R Z7209 u82 82) u88 88),(R u1 Z5 1)⟩,⟨Z714,(R (R (R Z4517 u32 32) u38 38) u102 102),Z714,Z714⟩,⟨Z1655,(R (R (R (R Z5723 u32 32) u38 38) u102 102) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2525 113),Z6458,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z162,Z3654,(R Z7516 u88 88),Z162⟩,⟨Z937,(R (R Z4829 u38 38) u102 102),Z937,Z937⟩,⟨Z1989,Z5875,Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R Z6695 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,Z3828,Z7744,Z354⟩,⟨Z1142,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1142,Z1142⟩,⟨Z2141,Z6070,Z2141,Z2141⟩,⟨(R u63 Z3023 63),Z6818,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4112 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨Z2341,(R (R Z6227 u82 82) u118 118),Z2341,Z2341⟩,⟨(R u63 Z3245 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7253 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z735 15),(R Z4576 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u38 38),(R (R Z5750 u32 32) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2546 49),Z6518,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3691,(R Z7539 u88 88),(R u1 Z201 1)⟩,⟨Z970,(R Z4863 u100 100),Z970,Z970⟩,⟨Z2028,(R Z5961 u82 82),Z2028,Z2028⟩,⟨Z2862,(R Z6734 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5140 u32 32),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2167,Z6110,Z2167,Z2167⟩,⟨(R (R Z3096 u44 44) u52 52),Z6842,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z586,Z4196,Z586,Z586⟩,⟨Z1468,(R Z5486 u124 124),Z1468,Z1468⟩,⟨(R Z2369 u38 38),Z6279,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3265 63),(R Z7084 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R Z7319 u88 88),(R u65 Z63 65)⟩,⟨Z758,(R (R Z4620 u38 38) u102 102),Z758,Z758⟩,⟨Z1791,(R (R Z5791 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R Z6563 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z249,Z3721,Z7604,Z249⟩,⟨(R u116 Z1005 116),(R (R Z4926 u32 32) u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2064,Z5995,Z2064,Z2064⟩,⟨(R u49 Z2921 49),(R Z6753 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3980,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1315 90),(R (R Z5213 u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2211 u44 44),Z6146,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3175,Z6888,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R (R Z5622 u38 38) u102 102),Z1500,Z1500⟩,⟨Z2397,(R Z6350 u88 88),Z2397,Z2397⟩,⟨Z3321,Z7119,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3604,Z7473,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,Z7659,(R u15 Z309 15)⟩,⟨Z1063,(R (R Z5006 u32 32) u76 76),Z1063,Z1063⟩,⟨Z2109,(R Z6035 u82 82),Z2109,Z2109⟩,⟨Z2968,Z6789,Z2968,Z2968⟩⟩,⟨⟨(R Z480 u26 26),(R Z4056 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1343,(R Z5270 u100 100),Z1343,Z1343⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6186 u82 82),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3216,(R Z6952 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z691,Z4452,Z691,Z691⟩,⟨(R u86 Z1541 86),Z5698,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2478,(R (R Z6395 u88 88) u118 118),Z2478,Z2478⟩,⟨Z3394,Z7162,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7226 u82 82),(R u1 Z18 1)⟩,⟨Z718,(R Z4524 u32 32),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5728 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6478,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z167,Z3663,(R Z7522 u88 88),Z167⟩,⟨Z941,(R (R Z4849 u32 32) u100 100),Z941,Z941⟩,⟨Z2002,Z5891,Z2002,Z2002⟩,⟨(R u63 Z2826 63),(R Z6711 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z365,Z3832,Z7758,Z365⟩,⟨(R Z1176 u88 88),(R Z5050 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z6079,Z2145,Z2145⟩,⟨(R u63 Z3036 63),Z6823,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4132,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5457 u32 32),Z1404,Z1404⟩,⟨Z2345,(R Z6238 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z7046 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3510,(R Z7265 u82 82),Z35⟩,⟨(R u79 Z742 79),(R (R Z4602 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5754 u38 38) u100 100) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2550 49),Z6530,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R (R Z7550 u88 88) u118 118),(R u1 Z213 1)⟩,⟨Z975,(R (R Z4870 u38 38) u102 102),Z975,Z975⟩,⟨Z2036,Z5967,Z2036,Z2036⟩,⟨Z2875,Z6738,Z2875,Z2875⟩⟩,⟨⟨Z397,Z3876,Z397,Z397⟩,⟨(R Z1256 u26 26),(R (R Z5146 u32 32) u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2172,Z6122,Z2172,Z2172⟩,⟨(R u63 Z3127 63),Z6848,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4232,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1478,(R (R (R Z5599 u32 32) u38 38) u102 102),Z1478,Z1478⟩,⟨Z2375,Z6291,Z2375,Z2375⟩,⟨(R u63 Z3270 63),(R Z7088 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,Z7336,(R u65 Z70 65)⟩,⟨(R u15 Z763 15),Z4640,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),(R (R Z5795 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2680 116),Z6575,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3737,Z7629,(R (R Z272 u22 22) u38 38)⟩,⟨Z1023,(R Z4933 u76 76),Z1023,Z1023⟩,⟨(R (R Z2077 u100 100) u102 102),Z6006,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R Z6757 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4006 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),Z5243,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2218 108),(R Z6162 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3188,(R Z6899 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),(R Z4364 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5654 u32 32) u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2401,(R Z6362 u88 88),Z2401,Z2401⟩,⟨Z3326,Z7124,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7497 u88 88),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4740 u32 32) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5813 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),Z6630,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3765,(R Z7676 u118 118),(R u15 Z320 15)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z5010 u32 32) u76 76) u124 124),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2115,(R Z6046 u88 88),Z2115,Z2115⟩,⟨(R Z2988 u26 26),(R Z6795 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4077 u32 32) u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1366,(R Z5276 u100 100),Z1366,Z1366⟩,⟨Z2313,(R Z6195 u82 82),Z2313,Z2313⟩,⟨Z3226,Z6970,Z3226,Z3226⟩⟩,⟨⟨Z695,Z4468,Z695,Z695⟩,⟨(R u90 Z1545 90),(R (R Z5711 u32 32) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u108 Z2493 108),Z6410,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3415,(R Z7176 u82 82),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7232 u82 82),(R u65 Z22 65)⟩,⟨Z722,(R Z4540 u32 32),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5736 u32 32) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6490,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3670,(R Z7527 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z951,(R Z4853 u32 32),Z951,Z951⟩,⟨Z2009,Z5931,Z2009,Z2009⟩,⟨(R u127 Z2841 127),Z6720,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z374,Z3848,Z7793,Z374⟩,⟨Z1181,Z5090,Z1181,Z1181⟩,⟨Z2155,(R Z6094 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6829,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4156 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,(R (R Z5462 u32 32) u124 124),Z1425,Z1425⟩,⟨Z2352,Z6254,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z7054 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R Z7277 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),(R (R Z4609 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R Z7556 u88 88),(R u65 Z227 65)⟩,⟨Z982,(R (R (R Z4874 u38 38) u102 102) u124 124),Z982,Z982⟩,⟨Z2040,Z5979,Z2040,Z2040⟩,⟨(R Z2885 u52 52),Z6744,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R Z403 u88 88),Z3881,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1264 90),(R Z5153 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2176 108),Z6130,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3151 127),(R Z6861 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4248 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R Z5605 u32 32),Z1491,Z1491⟩,⟨Z2381,Z6311,Z2381,Z2381⟩,⟨(R u127 Z3294 127),(R Z7094 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R Z7399 u88 88),(R u1 Z91 1)⟩,⟨(R u79 Z787 79),Z4684,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1819,(R (R Z5799 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6587,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u86 Z285 86),Z3745,Z7644,(R u86 Z285 86)⟩,⟨(R Z1046 u22 22),(R (R Z4981 u76 76) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2081 u100 100),Z6015,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2947 113),(R Z6765 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1330 90),(R Z5260 u32 32),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2225 108),(R Z6170 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3196,(R Z6907 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z676,(R Z4427 u32 32),Z676,Z676⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5660 u32 32),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6370 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7504 u88 88),Z139⟩,⟨(R Z888 u26 26),(R Z4773 u32 32),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1918 u102 102),Z5818,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2774 u38 38),Z6650,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R Z7695 u118 118),(R u79 Z335 79)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5016 u76 76) u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2125,Z6054,Z2125,Z2125⟩,⟨(R u90 Z2998 90),(R Z6799 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1375,(R (R Z5282 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2326,(R Z6203 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R Z6999 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,Z4492,Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5715 u32 32) u100 100) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2504,Z6426,Z2504,Z2504⟩,⟨Z3432,(R (R Z7188 u82 82) u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z7244 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z5742 u32 32),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6498,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z194,Z3686,(R Z7533 u88 88),Z194⟩,⟨Z965,(R (R Z4857 u32 32) u124 124),Z965,Z965⟩,⟨Z2022,Z5955,Z2022,Z2022⟩,⟨(R u127 Z2850 127),(R Z6729 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z378,Z3860,Z7839,Z378⟩,⟨Z1201,(R (R Z5118 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u108 Z2163 108),(R Z6102 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3084,Z6835,Z3084,Z3084⟩⟩,⟨⟨Z576,Z4176,Z576,Z576⟩,⟨Z1452,(R (R Z5477 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2360,Z6267,Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z7071,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R Z7310 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4613 u38 38) u102 102) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,(R Z5779 u100 100),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6547,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3715,(R Z7576 u118 118),(R u65 Z238 65)⟩,⟨(R Z994 u52 52),(R Z4916 u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2050,Z5987,Z2050,Z2050⟩,⟨Z2912,(R Z6749 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1271 90),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨(R u127 Z3162 127),Z6880,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4325 u32 32),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R (R Z5615 u100 100) u124 124),Z1495,Z1495⟩,⟨Z2390,(R Z6342 u118 118),Z2390,Z2390⟩,⟨(R Z3316 u124 124),Z7107,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,Z7422,(R u1 Z103 1)⟩,⟨(R u79 Z794 79),Z4708,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5804 u38 38) u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2700,Z6599,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3756,(R Z7650 u118 118),Z300⟩,⟨(R u86 Z1053 86),(R (R (R Z5002 u32 32) u76 76) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2104,Z6027,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6775,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5265 u32 32),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R Z6178 u82 82) u88 88),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3203,(R Z6916 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z684,(R (R Z4436 u38 38) u102 102),Z684,Z684⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5676 u38 38) u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R Z7150 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3647,(R (R Z7510 u88 88) u118 118),Z158⟩,⟨Z926,Z4780,Z926,Z926⟩,⟨Z1923,Z5838,Z1923,Z1923⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6667 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3814,Z7708,(R u79 Z344 79)⟩,⟨Z1132,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1132,Z1132⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨(R u90 Z3011 90),(R Z6805 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4100 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,(R Z5432 u32 32),Z1388,Z1388⟩,⟨Z2331,(R Z6211 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3239 63),Z7026,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z709,(R Z4508 u124 124),Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5719 u32 32) u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6447,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R Z7205 u82 82) u88 88),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R (R Z7211 u82 82) u88 88),(R u1 Z8 1)⟩,⟨Z715,(R (R (R Z4518 u32 32) u38 38) u102 102),Z715,Z715⟩,⟨(R Z1656 u88 88),(R (R (R Z5724 u32 32) u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2526 113),Z6459,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z164,Z3656,(R Z7518 u88 88),Z164⟩,⟨Z938,(R Z4838 u32 32),Z938,Z938⟩,⟨Z1990,Z5879,Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6698,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z356,Z3829,Z7747,Z356⟩,⟨Z1155,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1155,Z1155⟩,⟨Z2142,Z6071,Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6819,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4116 u76 76) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5454 u32 32) u100 100),Z1394,Z1394⟩,⟨Z2342,(R Z6230 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z7041 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R (R Z7255 u82 82) u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z737 15),(R (R Z4592 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1736,(R Z5751 u32 32),Z1736,Z1736⟩,⟨(R u49 Z2547 49),Z6519,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3694,(R Z7545 u88 88),(R u1 Z206 1)⟩,⟨Z971,(R Z4867 u100 100),Z971,Z971⟩,⟨Z2029,(R Z5962 u82 82),Z2029,Z2029⟩,⟨Z2863,Z6735,Z2863,Z2863⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5141 u32 32),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2168,(R Z6114 u88 88),Z2168,Z2168⟩,⟨(R (R Z3097 u44 44) u52 52),Z6844,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z587 u44 44),Z4204,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1470,(R Z5587 u32 32),Z1470,Z1470⟩,⟨(R Z2370 u38 38),(R Z6286 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3266 63),(R Z7085 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,Z7331,(R u65 Z65 65)⟩,⟨(R u15 Z759 15),Z4628,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R (R Z5792 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6566,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z258,Z3724,Z7611,Z258⟩,⟨(R u116 Z1006 116),(R (R Z4927 u76 76) u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2065,Z5999,Z2065,Z2065⟩,⟨(R u49 Z2927 49),(R Z6754 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3984,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),(R Z5236 u32 32),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2212 u44 44),Z6147,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,Z6891,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4352,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1510,Z1510⟩,⟨(R Z2398 u102 102),(R Z6354 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3323,Z7120,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R Z7489 u88 88),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4728,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5810 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6622 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3762,(R Z7665 u118 118),(R u15 Z314 15)⟩,⟨Z1064,(R (R Z5007 u32 32) u76 76),Z1064,Z1064⟩,⟨Z2110,Z6038,Z2110,Z2110⟩,⟨Z2977,(R Z6791 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R Z482 u26 26),(R Z4064 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1355,(R Z5272 u100 100),Z1355,Z1355⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z6190 u82 82),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3222,(R Z6953 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z692,Z4456,Z692,Z692⟩,⟨Z1542,(R (R (R (R Z5708 u32 32) u38 38) u100 100) u102 102),Z1542,Z1542⟩,⟨(R Z2479 u44 44),(R Z6398 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3395,Z7169,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7228 u82 82),(R u65 Z19 65)⟩,⟨Z719,(R Z4532 u32 32),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5730 u32 32) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6479,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z173,Z3665,(R Z7523 u88 88),Z173⟩,⟨Z948,(R (R (R Z4850 u32 32) u38 38) u102 102),Z948,Z948⟩,⟨Z2004,(R Z5899 u88 88),Z2004,Z2004⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3842,(R Z7764 u118 118),Z366⟩,⟨(R Z1177 u88 88),(R Z5053 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z6085,Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6825,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4140,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z5458 u32 32),Z1414,Z1414⟩,⟨Z2347,Z6242,Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7047 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R (R Z7270 u82 82) u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),(R (R Z4604 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5755 u38 38) u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2551 49),Z6534,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,(R Z7551 u88 88),(R u65 Z221 65)⟩,⟨Z976,(R (R Z4871 u38 38) u102 102),Z976,Z976⟩,⟨Z2037,(R Z5974 u88 88),Z2037,Z2037⟩,⟨(R Z2880 u52 52),Z6739,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z400 u88 88),Z3878,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R Z5147 u32 32),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2173 108),Z6125,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3128 63),Z6852,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4236,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1479,(R Z5601 u32 32),Z1479,Z1479⟩,⟨Z2377,(R Z6294 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3272 63),(R Z7089 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3561,(R Z7341 u118 118),(R Z87 u82 82)⟩,⟨(R u15 Z765 15),(R Z4644 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1813 u100 100),(R (R Z5796 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2686 116),Z6578,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3739,(R Z7632 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨Z1037,(R (R Z4955 u32 32) u76 76),Z1037,Z1037⟩,⟨(R (R Z2078 u100 100) u102 102),Z6007,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),(R Z6760 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4008 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),(R Z5247 u32 32),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2219 108),(R Z6163 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3192,Z6900,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z660 79),Z4424,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z5655 u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R Z7126 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7500 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z4742 u38 38) u76 76) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1897,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6631,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3769,Z7688,(R u79 Z328 79)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5011 u32 32) u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2116,(R Z6047 u88 88),Z2116,Z2116⟩,⟨(R Z2989 u26 26),(R Z6796 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4078 u32 32) u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1369,(R (R Z5277 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2317,(R Z6198 u82 82),Z2317,Z2317⟩,⟨(R Z3227 u118 118),Z6972,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z697,(R Z4470 u32 32),Z697,Z697⟩,⟨(R u86 Z1546 86),(R (R Z5712 u32 32) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2494,Z6411,Z2494,Z2494⟩,⟨Z3417,(R Z7178 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7234 u82 82),(R u65 Z23 65)⟩,⟨Z723,(R (R Z4546 u32 32) u124 124),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5737 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6491,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3680,(R (R Z7529 u88 88) u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z952,(R Z4854 u32 32),Z952,Z952⟩,⟨Z2015,Z5939,Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6721,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z375,Z3849,Z7819,Z375⟩,⟨Z1188,(R Z5091 u32 32),Z1188,Z1188⟩,⟨Z2156,(R Z6095 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6830,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4160,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1431 90),(R Z5463 u32 32),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2354,Z6255,Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z7057,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R Z7279 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z748 79),(R (R Z4610 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),Z1770,Z1770⟩,⟨Z2594,Z6542,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R (R Z7562 u88 88) u118 118),(R u65 Z232 65)⟩,⟨Z984,(R (R Z4875 u38 38) u102 102),Z984,Z984⟩,⟨Z2047,Z5982,Z2047,Z2047⟩,⟨(R u116 Z2891 116),(R Z6746 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z404 u88 88),Z3882,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1265 90),(R (R Z5160 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2177 108),Z6131,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3152 127),Z6865,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4318,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R (R Z5606 u32 32) u124 124),Z1492,Z1492⟩,⟨Z2384,Z6318,Z2384,Z2384⟩,⟨(R u127 Z3298 127),Z7096,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R Z7401 u88 88),(R u1 Z92 1)⟩,⟨(R u79 Z788 79),Z4692,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,(R (R (R Z5800 u38 38) u102 102) u124 124),Z1822,Z1822⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z6594 u118 118),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u86 Z287 86),Z3746,Z7645,(R u86 Z287 86)⟩,⟨(R Z1048 u22 22),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6022 u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),Z6767,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1333 90),(R Z5262 u32 32),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2229,(R Z6171 u82 82),Z2229,Z2229⟩,⟨Z3197,(R Z6911 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z677,(R Z4428 u32 32),Z677,Z677⟩,⟨(R u90 Z1533 90),(R (R Z5661 u32 32) u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6374 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3355,(R Z7135 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R Z7505 u88 88),Z141⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4775 u38 38) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1919 u102 102),Z5823,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2775 u22 22),Z6658,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,Z7696,(R u79 Z340 79)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R Z5019 u76 76) u100 100) u124 124),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2128,Z6055,Z2128,Z2128⟩,⟨(R u90 Z3001 90),(R Z6800 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z503,(R (R (R Z4088 u38 38) u76 76) u102 102),Z503,Z503⟩,⟨Z1376,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1376,Z1376⟩,⟨Z2327,(R Z6206 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3234 63),Z7018,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z705,Z4496,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5716 u32 32) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6434,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,(R (R Z7202 u82 82) u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R (R Z7246 u82 82) u118 118),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1727,(R Z5746 u32 32),Z1727,Z1727⟩,⟨(R u113 Z2539 113),Z6499,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,(R Z7535 u88 88),(R u1 Z195 1)⟩,⟨Z966,(R Z4858 u32 32),Z966,Z966⟩,⟨Z2024,Z5957,Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6730,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z379,Z3861,(R Z7842 u118 118),Z379⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5127 u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 Z2164 108),(R Z6103 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6837 u118 118),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z577,Z4180,Z577,Z577⟩,⟨Z1454,(R (R Z5478 u38 38) u102 102),Z1454,Z1454⟩,⟨Z2361,Z6270,Z2361,Z2361⟩,⟨(R u127 Z3261 127),Z7081,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R Z7311 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,(R Z5785 u100 100),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6554,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7577,(R u65 Z239 65)⟩,⟨(R Z995 u52 52),(R Z4917 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z2051 u38 38),Z5990,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2914 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,(R (R Z5164 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2189,Z6139,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z6883 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4327 u32 32),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,(R (R Z5618 u38 38) u102 102),Z1496,Z1496⟩,⟨Z2393,(R Z6343 u118 118),Z2393,Z2393⟩,⟨Z3317,Z7108,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,Z7426,(R u1 Z104 1)⟩,⟨(R Z810 u76 76),Z4712,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1840 u44 44),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2701 49),Z6603,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3758,Z7651,(R u15 Z302 15)⟩,⟨(R u86 Z1057 86),(R (R (R (R Z5003 u32 32) u38 38) u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2105,Z6030,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6778,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,(R Z4044 u124 124),Z460,Z460⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5266 u32 32) u124 124),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6179 u82 82) u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3209,(R Z6947 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z688,Z4440,Z688,Z688⟩,⟨(R u90 Z1538 90),(R (R Z5677 u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2454,(R Z6386 u88 88),Z2454,Z2454⟩,⟨Z3375,Z7151,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3649,(R Z7511 u88 88),Z159⟩,⟨Z934,(R Z4802 u32 32),Z934,Z934⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨(R (R Z2779 u22 22) u38 38),Z6670,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3817,Z7714,(R u79 Z346 79)⟩,⟨Z1135,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1135,Z1135⟩,⟨Z2134,Z6063,Z2134,Z2134⟩,⟨(R Z3012 u124 124),Z6806,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z512,(R Z4104 u76 76),Z512,Z512⟩,⟨Z1389,(R (R Z5434 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2338,(R Z6218 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z7033,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,Z4512,Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5720 u32 32) u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6450,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3439,(R (R Z7206 u82 82) u88 88),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36329 ok36329)
