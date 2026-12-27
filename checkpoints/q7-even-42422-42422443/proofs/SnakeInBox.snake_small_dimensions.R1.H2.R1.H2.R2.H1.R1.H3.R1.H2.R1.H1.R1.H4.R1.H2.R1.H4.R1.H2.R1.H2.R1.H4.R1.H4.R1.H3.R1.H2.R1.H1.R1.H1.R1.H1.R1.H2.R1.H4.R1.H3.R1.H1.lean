import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s31238 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 7305676355290286866468) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 7600761199080276983824) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657510449) (lf 7600842279266732589100) (lf 8657510449) (lf 8657510449)) (node (lf 16040911015) (lf 12819333180) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3309941) (lf 846770192460939306) (lf 900812293645844612)) (node (lf 8633913991695816810658) (lf 9298059812248247402512) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5436432397) (lf 7822257252446690033710) (lf 5436432397) (lf 5436432397)) (node (lf 2007157) (lf 8707601867903835865096) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 136352529055768) (lf 107764085456946) (lf 14161191059)) (node (lf 32439284441139) (lf 900819985864507416) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 8265069196502723313736) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 765702099425329164) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 109962102112308) (lf 1098987168514834502) (lf 85837127663781805736280084)) (node (lf 8120639541) (lf 8265069172313467502620) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 81370235961356) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105597) (lf 1062960569982205964) (lf 2105597) (lf 2105597)))) (node (node (node (lf 872488965) (lf 3547567) (lf 97867541135396) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 9150341744470226436112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 7379517379178834346028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 13557555274) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946296333) (lf 3441021) (lf 1062942977796210730) (lf 1946296333)) (node (lf 26941055082509) (lf 8265123208911926280208) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315628045) (lf 8043735274921919152174) (lf 7315628045) (lf 7315628045)) (node (lf 136355885498580) (lf 828737101985349640) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 117108525670533) (lf 783718705078321192) (lf 8117450199120411656248) (lf 117108525670533)) (node (lf 31339638579221) (lf 981902372551442456) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 8043735292514105196622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245757) (lf 11140382732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 927843788759089210) (lf 134154512400466) (lf 270363)) (node (lf 11584825526706189451290) (lf 8043555127638289121320) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1135030266232471708) (lf 129749620613132) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3375377) (lf 738671708118220820) (lf 3375377) (lf 3375377)))) (node (node (node (lf 882795696851320965) (lf 3277139) (lf 909817290051633188) (lf 882795696851320965)) (node (lf 31339370061863) (lf 7379481334988652527632) (lf 31339370061863) (lf 31339370061863)) (node (lf 127008023109831) (lf 9298059827641410191404) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484269) (lf 1062970465587028060) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222791) (lf 783715955024183312) (lf 12616958000) (lf 11745222791)) (node (lf 130304812884133) (lf 927833887449874456) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 1008916274136809524) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 7231970428395444469768) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 878304193461829676) (lf 134152767569976) (lf 14429642887)) (node (lf 64325524299797) (lf 7379472334386467536924) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 9298122900026426048596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 108856349163532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 4094124085) (lf 7379517376979811090472) (lf 4094124085) (lf 4094124085)) (node (lf 141302345474209) (lf 990896932388569124) (lf 141302345474209) (lf 141302345474209)) (node (lf 3473693) (lf 801722102901522452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1062940778772693030) (lf 1122313)) (node (lf 828755251310133384) (lf 1134986279256490000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514207752328) (lf 9298167914032467279916) (lf 110514207752328) (lf 110514207752328)) (node (lf 17181819116) (lf 7305577260705321746440) (lf 17181819116) (lf 17181819116))) (node (node (lf 87970662170760) (lf 1116999919636250640) (lf 120952453726256) (lf 87970662170760)) (node (lf 1071961176664260774) (lf 1135001672419213336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410819158163) (lf 7896134305132256542774) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315284664) (lf 1062924286098538504) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 107214061076526) (lf 9002902928456405270596) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 837755296490618908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 1564767) (lf 6510321755) (lf 6510321755)) (node (lf 2105535) (lf 882808885621522444) (lf 2105535) (lf 2105535))) (node (node (lf 6509830161) (lf 819734300642705424) (lf 6509830161) (lf 6509830161)) (node (lf 68723570810909) (lf 8265096200508301541416) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 107758515421232) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 9932767252) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 801730896981262372) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 9297861653864642740240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441222253529661472) (lf 9150368781461153497132) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 2040039) (lf 909834883244310596) (lf 2040039) (lf 2040039))) (node (node (lf 5033271307) (lf 3375481) (lf 1062942977795948586) (lf 5033271307)) (node (lf 1417261) (lf 8265069165716397735952) (lf 1417261) (lf 1417261)) (node (lf 7315628107) (lf 7822320302841473335342) (lf 7315628107) (lf 7315628107)) (node (lf 66528305913909) (lf 6789149491433807593480) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 783715955829489692) (lf 120958225186866) (lf 14161436819)) (node (lf 92487031319405306755432466) (lf 963880277192015896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206611) (lf 8043735289215570313288) (lf 134705007206611) (lf 134705007206611)) (node (lf 70926889558125) (lf 882795691481792524) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386186389) (lf 117658683621428) (lf 1098989367538090058) (lf 103914386186389)) (node (lf 8120639529) (lf 9150539909450900865052) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 105015306240012) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105569) (lf 129749620490252) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 101166076067876) (lf 1409392645)) (node (lf 127005875314855) (lf 6715389541134645952528) (lf 127005875314855) (lf 127005875314855)) (node (lf 109964384813188) (lf 9150404810258172526636) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726091) (lf 778320) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 846774590507466800) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 9298167898639304491024) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717255) (lf 8265105211006091182126) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 945830694041813000) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 900812295390167080) (lf 909828285167910968) (lf 116558232961156)) (node (lf 64325524299827) (lf 1117015860944044056) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 8265105228598277226574) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719085) (lf 846770192460890124) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 1116994973108994106) (lf 221207) (lf 221207)) (node (lf 103916399648939) (lf 783718697629237288) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 882810540257738772) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 6936741465019331723284) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 120957285662756) (lf 4764852231)) (node (lf 26940786647049) (lf 8043564121643404345360) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 9298086849239174463532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 846751500762972168) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398543) (lf 819744752043212816) (lf 909834881834975280) (lf 44533509398543)) (node (lf 129754989961386) (lf 1116985074618007576) (lf 129754989961386) (lf 129754989961386)) (node (lf 5436416017) (lf 1008919572671742004) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 8707709954294892953608) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 954870334929666092) (lf 882808886426894396) (lf 31337759285257)) (node (lf 1499191) (lf 9150359765465805717532) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 9150566962934502342742) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 120952453464076) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 1008922875703066708) (lf 1564815) (lf 1564815)) (node (lf 33539064504349) (lf 9150404808059149271080) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 1062940778773078054) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473695) (lf 7453313349478921994260) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 7231952430489609371686) (lf 40134926016521)) (node (lf 58827831894059) (lf 9150404794865009737744) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 900815587817979950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 8707529810309797806088) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 94568939094040) (lf 1098993765584617520) (lf 87970662170760)) (node (lf 26941189365801) (lf 927837185984806936) (lf 26941189365801) (lf 26941189365801)) (node (lf 133605092909203) (lf 8043735279319965663286) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 129751499767816) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 927837191689322542) (lf 8707773037675025088580) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 1134992876326256668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 860277697908342792) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 12616957964) (lf 2023663) (lf 2023663))) (node (node (lf 15100813457) (lf 963849490866044944) (lf 15100813457) (lf 15100813457)) (node (lf 139100906021021) (lf 8265105207707556298792) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 120952655151152) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 129752305074196) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 11006246948) (lf 1335431)) (node (lf 92370051022980) (lf 6715371526736136437776) (lf 92370051022980) (lf 92370051022980)) (node (lf 614467) (lf 900814488306352172) (lf 614467) (lf 614467)) (node (lf 15503794345) (lf 13154115652) (lf 15503794345) (lf 15503794345))) (node (node (lf 11476787339) (lf 3473785) (lf 101166478721066) (lf 11476787339)) (node (lf 59926672416811) (lf 8043735258429244735504) (lf 59926672416811) (lf 59926672416811)) (node (lf 7315529797) (lf 9150485876150976970798) (lf 7315529797) (lf 7315529797)) (node (lf 112434676543674628493180980) (lf 6567806576947399835656) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 846777890384609336) (lf 29139004497941)) (node (lf 133603213598867) (lf 963883575726948376) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 8265105225299742343240) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658419804) (lf 11006148620) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 136350381572148) (lf 9003002010946742485066) (lf 121506840682645)) (node (lf 12416630952) (lf 6420241649148895789096) (lf 12416630952) (lf 12416630952)) (node (lf 139103322218709) (lf 107758515421196) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293443) (lf 16375513100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 8707709969688055742500) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 7822194185559232315408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 7822257251347178405932) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 1098993770618060882) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239495) (lf 123156241842243) (lf 882806686598234160) (lf 3154239495)) (node (lf 59927477723149) (lf 783712100156669976) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998051014) (lf 9298276001523035996206) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 1098953083654111240) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 1134999476013858856) (lf 9002920936257845018680) (lf 1677910023)) (node (lf 33538930286629) (lf 8043537106642709839900) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 9150566958536455831630) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 11408850956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778263) (lf 981894680869027912) (lf 778263) (lf 778263)) (node (lf 102816351084699) (lf 8264925063722461151272) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 9932890132) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 828743699055116308) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 765703199339659302) (lf 10134560903)) (node (lf 101716168335525) (lf 819734300642934800) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 9298113870836938735660) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958063) (lf 990866690986311688) (lf 1958063) (lf 1958063))) (node (node (lf 44533509398537) (lf 927848735286345744) (lf 1062957271447273520) (lf 44533509398537)) (node (lf 26941189349415) (lf 819749693805658136) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 1008923970718318644) (lf 50033618231379) (lf 50033618231379)) (node (lf 1693423836756623416) (lf 7453376393276635529224) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10330428900450345598984) (lf 981891932693938220) (lf 8707755018878469062716) (lf 10330428900450345598984)) (node (lf 11437233557518980268054) (lf 6862972507520915324956) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 120410684874907) (lf 9298276023513268551766) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 846777889042399244) (lf 1007735) (lf 1007735))) (node (node (lf 2214830105) (lf 1008926176385433690) (lf 2214830105) (lf 2214830105)) (node (lf 68723570860061) (lf 9297996775047603634216) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 9002839851673342902292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 7453331373773036159014) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 8264979093723850162192) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768011) (lf 1116988373152989230) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 738665108900970504) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 10939170840) (lf 1062970465587003440) (lf 3422724115)) (node (lf 26941189333009) (lf 1135002771930857496) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056095482002) (lf 9298059835337991585850) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 828743699054886924) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1008901984982138926) (lf 1062957271447371844) (lf 14698373275)) (node (lf 66524279136309) (lf 7600959364060951412764) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 882810539452432392) (lf 6510321749) (lf 6510321749)) (node (lf 9445859000902036996286) (lf 13153894412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 1134986279256260624) (lf 352291) (lf 352291)) (node (lf 138551150198940) (lf 9298140890235679752232) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 12819251250) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 6936723459416915230756) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 6789203550022498926628) (lf 1335443)) (node (lf 56628003282983) (lf 7822176171160722800656) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663171) (lf 981879282806980652) (lf 1663171) (lf 1663171)) (node (lf 16711753897) (lf 1098986074036666436) (lf 16711753897) (lf 16711753897))) (node (node (lf 13624500363) (lf 3219847) (lf 8707709972986590625834) (lf 13624500363)) (node (lf 33538124898317) (lf 8043744265628499492880) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315529741) (lf 8265069182209072152622) (lf 7315529741) (lf 7315529741)) (node (lf 139104664576213) (lf 93467615510536) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 1008895937198424092) (lf 7453367412465659838520) (lf 46732801187861)) (node (lf 1089973376418857106) (lf 1135020364117164056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 9298140907827865796680) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852565098911132447113276) (lf 91262686642188) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615939732) (lf 981884785264377910) (lf 16375513168) (lf 8117414157133615939732)) (node (lf 1531963) (lf 7379472340983537303592) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 1564684) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3211529) (lf 738671705970737172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 107763145932836) (lf 13221568645)) (node (lf 1384489) (lf 9150359758868735950864) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 7600959372857044434988) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389500973) (lf 15838576735) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745239183) (lf 878287698908119056) (lf 1062950674377408560) (lf 11745239183)) (node (lf 90673421238059478307602444) (lf 783718697226534936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092016033906830) (lf 954865381221548084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 828737103596027912) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 107213926858796) (lf 115461069619256) (lf 5838921751)) (node (lf 64325255864357) (lf 6420241642551826022428) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 9298276019115222040654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 97859890708492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319055) (lf 1135017068199903304) (lf 1319055) (lf 1319055)) (node (lf 9224227824150620029082) (lf 900812289283096616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600452128) (lf 860290893927120932) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244315) (lf 81369229557780) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 846767993437683750) (lf 13355835527)) (node (lf 11342766217) (lf 954842291477315600) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 9298122878036193493036) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 666607514862911496) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429028706310520840) (lf 981874338628845584) (lf 13556596784) (lf 82209907429028706310520840)) (node (lf 11142328842871013457934) (lf 963864884028997656) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 120410953392339) (lf 1117015860944044084) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130745) (lf 111059801817096) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 1116999921515298860) (lf 990895278289190972) (lf 3959660571)) (node (lf 135802102669491) (lf 8043564128240474112028) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 105013293342740) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889000144529899614) (lf 12348489740) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 2214797329) (lf 756683904919994384) (lf 2214797329) (lf 2214797329)) (node (lf 4094009373) (lf 9298059825442386935848) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 105015306240048) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 9002893894868871446548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 107763280150566) (lf 110512261177481)) (node (lf 129205167038635) (lf 7896107262643771342864) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173196812426) (lf 7822239238048180518958) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 7305649318299359805448) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 113260637044760) (lf 101167015591986) (lf 5570453523)) (node (lf 3288702993) (lf 116553870114840) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 9150593969139103825978) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315739) (lf 81369229328396) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 1135002774548742190) (lf 129755526299716) (lf 33537050976269)) (node (lf 31339772715033) (lf 9298059818845317169180) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 105012487913480) (lf 6510321693) (lf 6510321693)) (node (lf 8658034785) (lf 13288128524) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 702640710196887568) (lf 1400995) (lf 1400995)) (node (lf 1564859) (lf 783720896652492844) (lf 1564859) (lf 1564859)) (node (lf 2023655) (lf 12819300408) (lf 2023655) (lf 2023655)) (node (lf 3506479) (lf 6567806592340562624548) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 1106053) (lf 3326259) (lf 765702101975515172) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 7822122127965194256400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441184869865881632) (lf 7822203208151649861676) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16577781959) (lf 990895278490615868) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812294115631238) (lf 3342709) (lf 93463857463338) (lf 900812294115631238)) (node (lf 8633859947400709554314) (lf 7822347307946563190800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241738821) (lf 8264979110216524578862) (lf 6241738821) (lf 6241738821)) (node (lf 68727597867109) (lf 9002749773083725561864) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013723795) (lf 756694358065217564) (lf 9002902918560800620594) (lf 12013723795)) (node (lf 63225878470707) (lf 954863182198259736) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 9150512912042392404040) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 90163174998028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 113260637044788) (lf 129755660517446) (lf 85837127663781805736280076)) (node (lf 31339638497305) (lf 9150512887853136592924) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369885) (lf 105014366601228) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 1098989367538040844) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 9002812838871671652388) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 9297915697060171284496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 7600878308063751618604) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181262891) (lf 13556768842) (lf 7181262891) (lf 7181262891))) (node (node (lf 3020038157) (lf 3506557) (lf 1098971775352045610) (lf 3020038157)) (node (lf 59926672416805) (lf 9150566924451595370512) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285399777292) (lf 8265096203806836424750) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 138554908754132) (lf 846751500763267080) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85771907383428) (lf 92369915904040) (lf 8707746009480191049784) (lf 85771907383428)) (node (lf 64325255864371) (lf 1008923970718318616) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 8265096221399022469198) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067180253) (lf 1062940778772611084) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 963872585778118714) (lf 129757136912476) (lf 270359)) (node (lf 11585104750433446281258) (lf 8264916056523206393896) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1826911) (lf 134153237331980) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 90169885884436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3293523) (lf 11006509092) (lf 1105927)) (node (lf 26940786663433) (lf 7600842263873569800208) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489772093634) (lf 7822347323339725979692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554371817644) (lf 738665108095467528) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13892706439) (lf 878297594512916496) (lf 990895278289027120) (lf 13892706439)) (node (lf 103365704237220) (lf 954855485616750616) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535523123217) (lf 1117002666804314164) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577781943) (lf 7305757404690416893960) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 927836092177694764) (lf 9003074058645175894072) (lf 14429905047)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 8265123246295321624660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 111055640854540) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564827) (lf 1008919579315667022) (lf 1564827) (lf 1564827)) (node (lf 4094124077) (lf 7600878305864728363048) (lf 4094124077) (lf 4094124077)) (node (lf 140752589668572) (lf 882796792805621798) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 97866467393556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 1098969576328527910) (lf 13745036271623)) (node (lf 1400875) (lf 7379517363785671557136) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9298276000423524368428) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 7453151213295266594824) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170760) (lf 1134996725959720976) (lf 129749620490288) (lf 87970662170760)) (node (lf 1071961176664260750) (lf 95661001654296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133604958691475) (lf 8043708257722201391158) (lf 133604958691475) (lf 133604958691475)) (node (lf 2056315) (lf 1098953083654373384) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 837765199141748782) (lf 909834882237677636) (lf 10537361547)) (node (lf 9076653869361651925158) (lf 900805692213329948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 105012487356424) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 891816085010481164) (lf 2056439) (lf 2056439))) (node (node (lf 794657) (lf 900799095143333904) (lf 794657) (lf 794657)) (node (lf 68723570745373) (lf 9150539916047970631720) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 108864469516336) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 1098959680724140052) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 828752495148138532) (lf 1597573)) (node (lf 95119098552453) (lf 6346436645261274316816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441222253261226016) (lf 9297942734051098345516) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1892553) (lf 107764957970500) (lf 1892553) (lf 1892553))) (node (node (lf 5033287691) (lf 3408249) (lf 6789203553321033809962) (lf 5033287691)) (node (lf 26941055131685) (lf 9150512881256066826256) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241738765) (lf 7896107279136445759534) (lf 6241738765) (lf 6241738765)) (node (lf 68727329169461) (lf 7231871349203642138632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 129754318340146) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 981894675969933336) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785941) (lf 8265096218100487585864) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366109) (lf 891802890870751244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 119857706909748) (lf 120959835799626) (lf 121506572230805)) (node (lf 8120639513) (lf 8043744272225569259548) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 105015708942348) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 134148203872268) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 8707691955289546227748) (lf 2483134469)) (node (lf 100617059360903) (lf 6862963493724590800912) (lf 100617059360903) (lf 100617059360903)) (node (lf 954873085387358340) (lf 9297978762848117375020) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726059) (lf 1826896) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3408255) (lf 97861903990832) (lf 1171471)) (node (lf 33538124849165) (lf 9298275985030361579536) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 8265123225404600696878) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 9127198728) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 981877088682983464) (lf 111063023042616) (lf 954848892909928580)) (node (lf 29140480991253) (lf 6346436651858344083484) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 9150548944137946316878) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719069) (lf 882798990016725004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 1135009371618508858) (lf 221199) (lf 221199)) (node (lf 138001394393267) (lf 7379481348182792060968) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 7453250299084138692628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 129753378816036) (lf 4765048839)) (node (lf 31338833158153) (lf 8264925050528321617936) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 8043735273822407524396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 882780298318807048) (lf 1958123) (lf 1958123))) (node (node (lf 26939175837705) (lf 837759150552727568) (lf 107757508788272) (lf 26939175837705)) (node (lf 1062952877763674276) (lf 1134999473395925016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223377) (lf 1117005965339246644) (lf 6510223377) (lf 6510223377)) (node (lf 13872528070710259515448) (lf 882780299124572168) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84626873552489231146975240) (lf 963864889196724268) (lf 8707746011679214305340) (lf 84626873552489231146975240)) (node (lf 31339772796967) (lf 9297933718055750565916) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 9298140915524447191126) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 129749620228108) (lf 1056887) (lf 1056887))) (node (node (lf 1826959) (lf 1008923975214694486) (lf 1826959) (lf 1826959)) (node (lf 68723570860085) (lf 7379535391378320605224) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668512) (lf 105014769352746) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490079) (lf 828743700665794580) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 828753596270444582) (lf 40134926082057)) (node (lf 90067113590792198824411146) (lf 9297978747454954586128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 927837185984856110) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347))) (node (node (lf 10738606216) (lf 107213926793240) (lf 14764703792) (lf 10738606216)) (node (lf 3288719405) (lf 954858784151683096) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 8265105215404137693238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 134149546344456) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 927848737299611694) (lf 9002920942854914785348) (lf 14698111123)) (node (lf 1515577) (lf 7822239228152575868956) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 105012487651336) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 1062952873400696844) (lf 2023615) (lf 2023615))) (node (node (lf 1335331) (lf 981863889643962384) (lf 1335331) (lf 1335331)) (node (lf 139100905906333) (lf 9150548923247225389096) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 129755190755376) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 134150351650836) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 990882084149395492) (lf 1204363)) (node (lf 94569074278532) (lf 6862945479326081286160) (lf 94569074278532) (lf 94569074278532)) (node (lf 680003) (lf 927836086473228332) (lf 680003) (lf 680003)) (node (lf 2040009) (lf 990899676537126980) (lf 2040009) (lf 2040009))) (node (node (lf 13624270987) (lf 3506553) (lf 9002839863767970807850) (lf 13624270987)) (node (lf 33538124898341) (lf 8265096187314162008080) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436383245) (lf 9298059828740921819182) (lf 5436383245) (lf 5436383245)) (node (lf 112434676557187076642734132) (lf 6789167505832317108232) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46731190542357) (lf 900809546141335580) (lf 103366441533496) (lf 46731190542357)) (node (lf 837769598262853778) (lf 981897974504865816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 9298122893429356281928) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658419772) (lf 990882084149297164) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730837) (lf 136347495456820) (lf 14093533264) (lf 121508719730837)) (node (lf 16644513974) (lf 774711498374479912) (lf 16644513974) (lf 16644513974)) (node (lf 123709890928797) (lf 108864469516300) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326211) (lf 1062970465587003404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 9002857874867945439268) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 7895981161854204739600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687883271) (lf 8043618180232095678508) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 14765514844) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 89619861536784) (lf 909828284765110320) (lf 5301985295)) (node (lf 90671650296583557193433100) (lf 900805692213133336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 999912930287337614) (lf 954863182198259764) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113038991888536552793096246) (lf 97865662087176) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691192343) (lf 783720904101576748) (lf 12348686392) (lf 3691192343)) (node (lf 33538930286613) (lf 8264898035527627112476) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 9298140911126400680014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224522429) (lf 990885382684229644) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10551960966120767406094) (lf 1008916278633300040) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 138001260109995) (lf 9150368779262130241576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 1062930883168428052) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 846758097833033748) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 6936741474914936373286) (lf 11208302727)) (node (lf 11342766245) (lf 837748699420852240) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 8043744281021662281772) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 6051198663690790535176) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509529617) (lf 954852740864573456) (lf 1098986069003108400) (lf 44533509529617)) (node (lf 26941189349391) (lf 900814488306286616) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 1117010363385823284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1693423836756607032) (lf 108860778528776) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10330428900450345582600) (lf 1008900885470511148) (lf 7748542341442337062972) (lf 10330428900450345582600)) (node (lf 11437512781245968695318) (lf 7379481341585722294300) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956933029675210) (lf 9150593986731289870426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 882806686598234124) (lf 1007711) (lf 1007711))) (node (node (lf 2214830097) (lf 1117015863829921888) (lf 2214830097) (lf 2214830097)) (node (lf 4094074925) (lf 7600959370658021179432) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 12819185706) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 103364025614356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454791) (lf 3178861) (lf 8707709970787567370278) (lf 92918464454791)) (node (lf 96218878664843) (lf 9297996761853464100880) (lf 96218878664843) (lf 96218878664843)) (node (lf 1053962173398212802) (lf 1135002771930906670) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 6567779555349635563528) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 13086654488) (lf 1099008059235991600) (lf 5570207763)) (node (lf 3288719377) (lf 100059182432280) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 8265069188806141919290) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 846758097832804364) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 1098986069003206724) (lf 1286173)) (node (lf 3825655849) (lf 7822320292945868685340) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 882780300131205128) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 990899676335603724) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 6198808649475800924176) (lf 417827) (lf 417827)) (node (lf 1135011022429847708) (lf 9150593959243499175976) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7986798663) (lf 860290895269298232) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 747687703466000420) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 6936777502612443775012) (lf 1597587)) (node (lf 56627600613383) (lf 7895963147455695224848) (lf 56627600613383) (lf 56627600613383)) (node (lf 1728707) (lf 1008900880973856812) (lf 1728707) (lf 1728707)) (node (lf 136354878521512) (lf 13289119814) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 24740957888523) (lf 3375485) (lf 9002857878166480322602) (lf 24740957888523)) (node (lf 59927477723179) (lf 8265105194513416765456) (lf 59927477723179) (lf 59927477723179)) (node (lf 7315628101) (lf 9150512897748741242926) (lf 7315628101) (lf 7315628101)) (node (lf 139104933028053) (lf 8117333079141820743688) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 83418980840614172431630340) (lf 1134996726765027356) (lf 882806687403638840) (lf 83418980840614172431630340)) (node (lf 8929061901273685835922) (lf 963886874261880856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 9150593976835685220424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792886373586534460) (lf 828753594659684364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224602) (lf 1008906383028650038) (lf 1062970465587003472) (lf 990895282853224602)) (node (lf 33539064487979) (lf 7600833269868454576168) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197329564) (lf 778252) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293449) (lf 6789140490831622602772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 9002893903664964468772) (lf 11074183301)) (node (lf 26940786663461) (lf 9297933711458680799248) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 7822320301741961707564) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788191944845590572) (lf 15839518828) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892722831) (lf 756694357259911184) (lf 1098979471933243440) (lf 13892722831)) (node (lf 103915460059301) (lf 92362466721816) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 1116994970222805044) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 101164197019656) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 9002956965054864048184) (lf 12282159251)) (node (lf 64325255864341) (lf 774704901304713244) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 8043744303011894837332) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 101158828245004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564833) (lf 954876381639639118) (lf 1564833) (lf 1564833)) (node (lf 9224227824150619963546) (lf 1008898681950601256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 882810541331480612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 9932505108) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 882796790993518630) (lf 11208417415)) (node (lf 12416524453) (lf 963849490866274320) (lf 12416524453) (lf 12416524453)) (node (lf 110514274869385) (lf 8265123224305089069100) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 6567707497755597504520) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 1008895936393117712) (lf 990902974870536240) (lf 82209907429036952849072140)) (node (lf 11142328842871013425166) (lf 981879282806915096) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 133605092925651) (lf 1135043453861691444) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249018101) (lf 8707773004689676255240) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 1135001675037114412) (lf 1062952873400860732) (lf 6107144219)) (node (lf 101717107859607) (lf 8264925057125391384604) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 105015709261880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 990893079265738764) (lf 2105595) (lf 2105595))) (node (node (lf 270361) (lf 774698303697911824) (lf 270361) (lf 270361)) (node (lf 8389107757) (lf 7822347321140702724136) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 105015708942384) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 9002902902068126203924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 11140726822) (lf 756683911430455428)) (node (lf 102816082649227) (lf 8043681215233716191248) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436432453) (lf 8264961095818015064110) (lf 5436432453) (lf 5436432453)) (node (lf 16846315699) (lf 7453223270889304653832) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 117658683621400) (lf 9002839868166017318962) (lf 10134659219)) (node (lf 3288670225) (lf 117653515960344) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 7822347338732888768584) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315707) (lf 9932275724) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 1135014320159031342) (lf 134153572876356) (lf 51129237020685)) (node (lf 66524279136281) (lf 7822347314543632957468) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 12818907144) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056889) (lf 111056043720716) (lf 1056889) (lf 1056889))) (node (node (lf 1466531) (lf 6715317483540607893520) (lf 1466531) (lf 1466531)) (node (lf 1564855) (lf 6715398563727063498796) (lf 1564855) (lf 1564855)) (node (lf 1892551) (lf 12348809272) (lf 1892551) (lf 1892551)) (node (lf 3211569) (lf 6789167521225479897124) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 1138821) (lf 3424565) (lf 93469494558756) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 8264843985735028801552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441222253529727024) (lf 7895990184446622285868) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16577781927) (lf 891820491177246788) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294115631236) (lf 3252619) (lf 11408900138) (lf 900812294115631236)) (node (lf 8633913990596238000266) (lf 7896134284241535614992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7315480645) (lf 9150422825756193669166) (lf 7315480645) (lf 7315480645)) (node (lf 68727597867093) (lf 6272640657369000624136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 11946033202) (lf 14161207443)) (node (lf 92487031319406406334308386) (lf 1116992771199516696) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12544200348022960848916) (lf 9298086864632337252424) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2072701) (lf 828752495148040204) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 116559171977268) (lf 13556645962) (lf 85837127663780156267462668)) (node (lf 66524279119897) (lf 9298086840443081441308) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890978005) (lf 105014769303564) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105593) (lf 655372) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 6936804524210208047140) (lf 2483101701)) (node (lf 100617059377319) (lf 6420241635954756255760) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561655931074) (lf 8043600165833586163756) (lf 116561655931074) (lf 116561655931074)) (node (lf 16040960235) (lf 14966931530) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946263557) (lf 3539325) (lf 129753781469226) (lf 1946263557)) (node (lf 33538393350157) (lf 9298140877041540218896) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 9150539919346505515054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138555110105300) (lf 882780298319101960) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 954848892909928580) (lf 819747502097350696) (lf 9002893914660080746552) (lf 954848892909928580)) (node (lf 33538661834789) (lf 1117010363385823256) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 9298113889528636407886) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 93461709930508) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270351) (lf 981886984287633466) (lf 134155183489116) (lf 270351)) (node (lf 11585104750433446281242) (lf 9150359772062875484200) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 794719) (lf 860277698713649172) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 9002749779680795328532) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 1062939679261327396) (lf 2617319431)) (node (lf 31338833174537) (lf 7822203192758487072784) (lf 31338833174537) (lf 31338833174537)) (node (lf 7896134315035445444742) (lf 8265069181109560524844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 765686706262343688) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 89619861766160) (lf 1062952873400696880) (lf 13892968591)) (node (lf 1062952877763674276) (lf 963862685005709336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412305) (lf 1135017065582231604) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577650871) (lf 846751502105542664) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 927848737165393964) (lf 7305793462074738245692) (lf 963870385950048390)) (node (lf 93091568025198314593337364) (lf 7895981168451274506268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 9150566961834990714964) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9335178535360133824700) (lf 5369102348) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237135) (lf 1117005968225271886) (lf 1237135) (lf 1237135)) (node (lf 4094124061) (lf 7822239234749645635624) (lf 4094124061) (lf 4094124061)) (node (lf 123709958095008) (lf 12819152934) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522845) (lf 6936804515414115024916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 6789203551122010554406) (lf 22541666230281)) (node (lf 32438747504683) (lf 8043600150440423374864) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107553867) (lf 819750793317351470) (lf 6107553867) (lf 6107553867)) (node (lf 7986913395) (lf 666607517010395144) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731948680) (lf 1135014318145765392) (lf 134148203872304) (lf 9731948680)) (node (lf 1071961176664227982) (lf 837765192095219736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 8265069186607118663734) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 115457848393736) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 878304193596047406) (lf 111063828348996) (lf 12550643867)) (node (lf 9076653869361651925142) (lf 954848888547082268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 666607518017028104) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 909830483788398604) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 927820693310210064) (lf 10805813393) (lf 10805813393)) (node (lf 103916399599773) (lf 9298113868637915480104) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990819) (lf 1564720) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 115458653700116) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 846766893926055972) (lf 1138823)) (node (lf 94569275629730) (lf 6420223621556246741008) (lf 94569275629730) (lf 94569275629730)) (node (lf 565315) (lf 819749693805723692) (lf 565315) (lf 565315)) (node (lf 1892521) (lf 945863680263340100) (lf 1892521) (lf 1892521))) (node (node (lf 5033385995) (lf 3424633) (lf 6936777505910978658346) (lf 5033385995)) (node (lf 33538393350187) (lf 9298086833846011674640) (lf 33538393350187) (lf 33538393350187)) (node (lf 7315480589) (lf 8043681231726390607918) (lf 7315480589) (lf 7315480589)) (node (lf 112434676557187077582258228) (lf 91268592222216) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220629) (lf 89620667072540) (lf 134152364916786) (lf 1220629)) (node (lf 133603213631667) (lf 1008916274136809496) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319301) (lf 9298113886230101524552) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329366077) (lf 909817289648668684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730843) (lf 123156241842228) (lf 129755928952906) (lf 121508719730843)) (node (lf 66524279021593) (lf 8265105201110486532124) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 103360468844556) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227907) (lf 14764703756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 9002839860469435924516) (lf 4630618117)) (node (lf 127005875364007) (lf 7379472327789397770256) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561454579844) (lf 7379535393577343860780) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943819) (lf 14094426194) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3473791) (lf 1098976173398310960) (lf 3154255887)) (node (lf 59927477723173) (lf 756690501989793816) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532717199) (lf 9150593962542034059310) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 990866690986606600) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747780) (lf 1008898686447255592) (lf 8117477220718175928376) (lf 116558702747780)) (node (lf 64324987412517) (lf 756690502795198492) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 9298122896727891165262) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 891806189405683724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778267) (lf 927851487487967304) (lf 778267) (lf 778267)) (node (lf 103916399583387) (lf 7822203205952626606120) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 945837291984273428) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 93468420816916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 134151425392676) (lf 79187223900077411688054791)) (node (lf 31339370061833) (lf 9150368766067990708240) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 74772159496200) (lf 1958119) (lf 1958119))) (node (node (lf 44531361882121) (lf 900809545336029200) (lf 13153894448) (lf 44531361882121)) (node (lf 129754989961380) (lf 783720896249823256) (lf 129754989961380) (lf 129754989961380)) (node (lf 53331750363153) (lf 1008922871206674484) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872528070710259515448) (lf 107761266884616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 963877534184423468) (lf 891816085681651772) (lf 10330428900450345598996)) (node (lf 31339772796951) (lf 783712100559470620) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733373595) (lf 9150593984532266614870) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 134148203610124) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 33539064438813) (lf 8264979106917989695528) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 846770194809847850) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 7748461254658811691028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 101166210285606) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 7379535378184181071888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 954858784151732270) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 6125057697579801018376) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 95668450738200) (lf 15838576688) (lf 1204243)) (node (lf 26941189365777) (lf 1008901980485435416) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929188018558074372242) (lf 8265123229802647207990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332411) (lf 8707854069482969071624) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 954858789453594670) (lf 13153992772) (lf 12550627467)) (node (lf 3825655861) (lf 7379535384781250838556) (lf 3825655861) (lf 3825655861)) (node (lf 6241869853) (lf 860285394489851912) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 909834881834975244) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 1008885487810838544) (lf 303139) (lf 303139)) (node (lf 103916332482716) (lf 8265123222106065813544) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564549) (lf 882810542271004722) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 747687701318516772) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1062939679261065252) (lf 1335435)) (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 954857684640104492) (lf 1614019) (lf 1614019)) (node (lf 2039977) (lf 1062957277017636932) (lf 2039977) (lf 2039977))) (node (node (lf 11476885643) (lf 3539321) (lf 7453331375972059414570) (lf 11476885643)) (node (lf 24741897609229) (lf 9150539902853831098384) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315628113) (lf 7822347324439237607470) (lf 7315628113) (lf 7315628113)) (node (lf 139104933028083) (lf 6936741458422261956616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29138736029701) (lf 927831143905607708) (lf 8707709980683172020280) (lf 29138736029701)) (node (lf 1089973376620322978) (lf 1008919572671741976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 8265123239698251857992) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658288700) (lf 1062939679260966924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701413228692) (lf 136352529055796) (lf 14764703824) (lf 846764701413228692)) (node (lf 136351858475176) (lf 6715389554328785485864) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 111057050353676) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408135) (lf 1099008059235991564) (lf 3408135) (lf 3408135)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 7453367401470543560740) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 8043555114444149587984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 8264979109117012951084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772246187) (lf 14764728412) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 107212047581200) (lf 101160438923312) (lf 9731956875)) (node (lf 90673421238059478307651620) (lf 1116978477548142616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978770998050958) (lf 1116992771199516724) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130803) (lf 9002812823478508863496) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 878297596391964716) (lf 990893079265935416) (lf 5838675991)) (node (lf 64325524332597) (lf 9150341751067296202780) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 9150593980134220103758) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527069) (lf 1062942977795899404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319067) (lf 1008916280780783688) (lf 1319067) (lf 1319067)) (node (lf 7010609527555859234970) (lf 9297942731852075089960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 105014366699556) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 882786895388868628) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 801731996492890150) (lf 13355786375)) (node (lf 101716168335497) (lf 900799095143563280) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 6124985639985762959368) (lf 16040943791) (lf 16040943791))) (node (node (lf 82208726765350394861289480) (lf 954870333050617872) (lf 13288128560) (lf 82208726765350394861289480)) (node (lf 25841409253391) (lf 927836086473162776) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 1008926169741606964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130805) (lf 8707754990291166740488) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269787) (lf 1008913530458210348) (lf 8707773033276978577468) (lf 1269787)) (node (lf 11437512781245968597014) (lf 7600842270470639566876) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8191345281055680184474) (lf 9298167939321234718810) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 909828284765110284) (lf 974959) (lf 974959))) (node (node (lf 270365) (lf 1135030262339436640) (lf 270365) (lf 270365)) (node (lf 4094074909) (lf 8265042157312772997160) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 11409285162) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 9002857866071852417044) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92918464454789) (lf 3244397) (lf 9002857875967457067046) (lf 92918464454789)) (node (lf 129204361732267) (lf 7600959357463881646096) (lf 129204361732267) (lf 129204361732267)) (node (lf 981897982089117834) (lf 6863008546213539004462) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 100066497314840) (lf 6936804531906789441586) (lf 3422740499)) (node (lf 3288703017) (lf 109955995041816) (lf 3288703017) (lf 3288703017)) (node (lf 51132995625029) (lf 9150512904345811009594) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 882786895388639244) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 1116988376039227438) (lf 115461874925636) (lf 15944730714125)) (node (lf 3825655833) (lf 7896107269240841109532) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 891817738707189768) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 1062957271447273484) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351843) (lf 6346382602065745772560) (lf 1351843) (lf 1351843)) (node (lf 1135011022429847708) (lf 9298167911833444024360) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6912794663) (lf 882810542673657912) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 91270471270436) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7305712384087305895972) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 8043537100045640073232) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1116987273641361452) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 13288333382) (lf 1925227) (lf 1925227))) (node (node (lf 1946263563) (lf 3391869) (lf 107763548586026) (lf 1946263563)) (node (lf 59926403964941) (lf 9150548910053085855760) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241689613) (lf 9298086850338686091310) (lf 6241689613) (lf 6241689613)) (node (lf 1135043461982863572) (lf 8707628889501600137224) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980840616371454885892) (lf 774711505823563816) (lf 7748515317645549535288) (lf 83418980840616371454885892)) (node (lf 33538930286643) (lf 981901273039798296) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653364884) (lf 9298167929425630068808) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067245805) (lf 846767993437601804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990895282651873428) (lf 1116992774085738550) (lf 1099008059235991632) (lf 990895282651873428)) (node (lf 32439015923739) (lf 7822194198753371848744) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 1826828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3244301) (lf 6936714443421567451156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 108862657576996) (lf 13221666949)) (node (lf 31338833174565) (lf 783705503489703952) (lf 31338833174565) (lf 31338833174565)) (node (lf 113812943986823) (lf 8265042159511796252716) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484331) (lf 16376127604) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222795) (lf 756683906732064784) (lf 909830483788398640) (lf 11745222795)) (node (lf 130303739125925) (lf 819747494782369816) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223439) (lf 1135009369000722484) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 8117396129536604045320) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 878301994438541356) (lf 120958627840056) (lf 14429642899)) (node (lf 33538661720085) (lf 6715389547731715719196) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 8265105231896812109908) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 103358119936012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826977) (lf 963883580894396494) (lf 1826977) (lf 1826977)) (node (lf 9224227823600260169882) (lf 1116985074618105896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 891817740586237988) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391773) (lf 1098959680723877908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 91264834207782) (lf 13355901063)) (node (lf 11342749833) (lf 1008885487811067920) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 9150566939844758159404) (lf 13490512009) (lf 13490512009)) (node (lf 1958125) (lf 6789068426640514777096) (lf 1958125) (lf 1958125))) (node (node (lf 82209907429036952849072136) (lf 1008913528579162128) (lf 1062960569982206000) (lf 82209907429036952849072136)) (node (lf 96218744414351) (lf 1008900880973791256) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 7896107283534492270646) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114361) (lf 9127460872) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107389979) (lf 1135014320024813612) (lf 134153036005436) (lf 6107389979)) (node (lf 135802102669479) (lf 9150368772665060474908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 105015977697340) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 1062950674377408524) (lf 2105591) (lf 2105591))) (node (node (lf 6509830169) (lf 783705503086870544) (lf 6509830169) (lf 6509830169)) (node (lf 8389107741) (lf 8265069178910537269288) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 103360468844592) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8117477200926966628372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900799099506311300) (lf 3178869) (lf 990883183661285414) (lf 900799099506311300)) (node (lf 129205167055019) (lf 8265042144118633463824) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241787979) (lf 9150404811357684154414) (lf 6241787979) (lf 6241787979)) (node (lf 16309182643) (lf 738665111048454152) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 123156241842200) (lf 103366038880306) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 123151745187864) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135158293) (lf 7896134315027861192776) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250203) (lf 990873288056143884) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 100066497314868) (lf 8707854102468317904964) (lf 85835946946058649289785356)) (node (lf 3825639465) (lf 7896134290838605381660) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 9127583752) (lf 8389369941) (lf 8389369941)) (node (lf 1056865) (lf 13556596748) (lf 1056865) (lf 1056865))) (node (node (lf 1351717) (lf 6862891436130552741904) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 6862972516317008347180) (lf 1564847) (lf 1564847)) (node (lf 1892519) (lf 14966784056) (lf 1892519) (lf 1892519)) (node (lf 3244337) (lf 6936741473815424745508) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 1204357) (lf 3359031) (lf 9002776810074652622884) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 9150287701274697891856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441222253529727008) (lf 8264925065921484406828) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15503777959) (lf 909834889686761540) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3277175) (lf 990885382684278826) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 8043708236831480463376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5033730061) (lf 9297996778346138517550) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867061) (lf 747672308155727880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 878296495806578716) (lf 1098976173398556722) (lf 14161240211)) (node (lf 92487031301390908245950482) (lf 927851479636181016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785989) (lf 7896161336625625464904) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731888189) (lf 846766893925957644) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 85837127663781805736230924) (lf 116553870237748) (lf 1062960569982255178) (lf 85837127663781805736230924)) (node (lf 3825541145) (lf 7896161312436369653788) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 12818186252) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018081) (lf 120952453726220) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 828752496758816804) (lf 4630585349)) (node (lf 100616656707719) (lf 774698304234946576) (lf 100616656707719) (lf 100616656707719)) (node (lf 954873085387358340) (lf 8264961094718503436332) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846266603) (lf 1564752) (lf 16846266603) (lf 16846266603))) (node (node (lf 3020136461) (lf 3359103) (lf 828760191729549360) (lf 3020136461)) (node (lf 59927477755949) (lf 9150593946049359642640) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929432590) (lf 9298113871936450363438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 74772159791112) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747794) (lf 837761900606865448) (lf 108863999754296) (lf 116558702747794)) (node (lf 33538661834773) (lf 1008926169741606936) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 8043744299713359953998) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067049149) (lf 828755793682972684) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778273) (lf 1008908582051905594) (lf 134156257230956) (lf 778273)) (node (lf 11585104750433446215706) (lf 9297933724652820332584) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778331) (lf 828743701672427540) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 6936723450620822208532) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1098968476817162276) (lf 4764803079)) (node (lf 31339370061861) (lf 7895990169053459496976) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 9150512896649229615148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 828737101985054728) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 107212047810576) (lf 1098981670956531760) (lf 1187857)) (node (lf 129753983303844) (lf 1008898681950502936) (lf 129753983303844) (lf 129753983303844)) (node (lf 6510223433) (lf 981897974504865844) (lf 6510223433) (lf 6510223433)) (node (lf 9150697582724241866934) (lf 103363220307976) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759301653) (lf 954857689941966892) (lf 7453367414664683094076) (lf 31337759301653)) (node (lf 93091568025198314593222676) (lf 8264916049926136627228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733439179) (lf 8265123247394833252438) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 393228) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564823) (lf 1135020366734786638) (lf 1564823) (lf 1564823)) (node (lf 8389107771) (lf 8264961092519480180776) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 990883183862710310) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 6936777503711955402790) (lf 40133852274697)) (node (lf 58827026571307) (lf 8264961079325340647440) (lf 58827026571307) (lf 58827026571307)) (node (lf 7181295691) (lf 837765192095268910) (lf 7181295691) (lf 7181295691)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251))) (node (node (lf 10738606222) (lf 92369915805720) (lf 14093533232) (lf 10738606222)) (node (lf 8781505959233624260750) (lf 900815587817930776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 9150512902146787754038) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615723) (lf 120955406614536) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 900815593925050414) (lf 8117477227315245695044) (lf 14698127515)) (node (lf 9076653869361651826838) (lf 1116978477548339228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 1004384089891045384) (lf 6241869909) (lf 6241869909)) (node (lf 2056383) (lf 103359462211596) (lf 2056383) (lf 2056383))) (node (node (lf 15100813469) (lf 954842291477086224) (lf 15100813469) (lf 15100813469)) (node (lf 139100906021037) (lf 8043744278822639026216) (lf 139100906021037) (lf 139100906021037)) (node (lf 1089999768120737954) (lf 778288) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3195179) (lf 120956211920916) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 90165322580004) (lf 1204359)) (node (lf 774711505958748292) (lf 756683905725431824) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 581699) (lf 837764092583641132) (lf 581699) (lf 581699)) (node (lf 16711999689) (lf 13154902084) (lf 16711999689) (lf 16711999689))) (node (node (lf 5033517067) (lf 3449251) (lf 828755795293700138) (lf 5033517067)) (node (lf 26941055131661) (lf 7896161305839299887120) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241787973) (lf 8265042160611307880494) (lf 6241787973) (lf 6241787973)) (node (lf 112434528969722038816768052) (lf 765686706665242632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15944596496403) (lf 819744752848519196) (lf 7231970454783723536440) (lf 15944596496403)) (node (lf 133602945163411) (lf 1117002666804314136) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 8043744296414825070664) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329235005) (lf 90165322481676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638229) (lf 136347495333923) (lf 8707854105766852788298) (lf 103914654638229)) (node (lf 136901614297257) (lf 9150548916650155622428) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 107764957872140) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 15838576652) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 103365099356196) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 7600833256674315042832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7600896322462261133356) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 14093639762) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 10939293748) (lf 846777889042399280) (lf 5301739535)) (node (lf 59926403915789) (lf 774704900767711256) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 9298167915131978907694) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798679) (lf 1062924286098276360) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1116985077504344104) (lf 8707773031077955321912) (lf 1237015)) (node (lf 64324987412501) (lf 7822176177757792567324) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 8265123242996786741326) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653533) (lf 93463857414156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 963880282359513160) (lf 188431) (lf 188431)) (node (lf 138001394393259) (lf 7895990182247599030312) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 12819005460) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 801722100888240148) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9003074047650059616292) (lf 9597689991)) (node (lf 10920724719606218129416) (lf 9297942718657935556624) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535120453701) (lf 9150539918246993887276) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958095) (lf 9126903816) (lf 1958095) (lf 1958095))) (node (node (lf 44533509398541) (lf 927831143100301328) (lf 990899676335603760) (lf 44533509398541)) (node (lf 1433647) (lf 94561490010136) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117009263874179124) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583224) (lf 9002893888271801679880) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10330428896601853558792) (lf 981879287706239020) (lf 108864268189756) (lf 10330428896601853558792)) (node (lf 65424633159703) (lf 6715398554930970476572) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 9298167937122211463254) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 846774590507466764) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 1008926174237950042) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 9150422822457658785832) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 882810541734133802) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 101165002326036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3260771) (lf 9002839861568947552294) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 7896044212248988041232) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 1008901980485484590) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 6272631650169745866760) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 107214061027352) (lf 16375513136) (lf 1812111379)) (node (lf 3288719401) (lf 1116988373152940056) (lf 3288719401) (lf 3288719401)) (node (lf 8929206032956583854226) (lf 9150485882748046737466) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255135803) (lf 81367081844748) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 981880387217866798) (lf 990899676335702084) (lf 14698111115)) (node (lf 31339772813337) (lf 9297996768450533867548) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 860288693024784392) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 107757508788236) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 1116971880478343184) (lf 319523) (lf 319523)) (node (lf 138551150198956) (lf 9150566937645734903848) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564517) (lf 891817741525762098) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 6789149506826970382372) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1098968476816900132) (lf 1597579)) (node (lf 30239724216359) (lf 7600815242275805528080) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 963864884029063212) (lf 1630403) (lf 1630403)) (node (lf 1646761) (lf 1062957271447494724) (lf 1646761) (lf 1646761))) (node (node (lf 13624369291) (lf 3187075) (lf 103365502009386) (lf 13624369291)) (node (lf 59926403964965) (lf 9298113855443775946768) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241787917) (lf 8043708253324154880046) (lf 6241787917) (lf 6241787917)) (node (lf 136905641320661) (lf 7453250292487068925960) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46732801155093) (lf 981874339434151964) (lf 9002857885863061717048) (lf 46732801155093)) (node (lf 1089971177395601554) (lf 1117005965339246616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 9150566955237920948296) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672121417788) (lf 1098968476816801804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 138549404860468) (lf 15838576720) (lf 990879889489084564)) (node (lf 16644513960) (lf 6862963506918730334248) (lf 16644513960) (lf 16644513960)) (node (lf 139103053717661) (lf 115461539381260) (lf 139103053717661) (lf 139103053717661)) (node (lf 3457287) (lf 6272631656766815633428) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 882795692287361060) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 8264916043329066860560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9297996777246626889772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 15839256684) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 12348489776) (lf 9731956871)) (node (lf 90673421238059478307651596) (lf 774711497837576216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978770998018190) (lf 900822184887795764) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130791) (lf 7231952413996934955016) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659591) (lf 94568939159596) (lf 1098979471933440056) (lf 5838659591)) (node (lf 31339638464533) (lf 9297915703657241051164) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 9298167932724164952142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664527037) (lf 1098971775351734284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319063) (lf 1117002669690388552) (lf 1319063) (lf 1319063)) (node (lf 9224227824150620029098) (lf 819747494782468136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695248) (lf 860288694903832612) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522841) (lf 909808493555744788) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 828753594659766310) (lf 11208351879)) (node (lf 12416524455) (lf 927820693310439440) (lf 12416524455) (lf 12416524455)) (node (lf 1477224663142154308) (lf 9150548925446248644652) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040911055) (lf 6272559592575707807752) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 963859940119330832) (lf 111056043720752) (lf 82209907356971112272592904)) (node (lf 61026049810471) (lf 954857684640038936) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 1117012562409111604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554745) (lf 9002902895471056437256) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378251) (lf 1116987276527599660) (lf 12617121852) (lf 1946378251)) (node (lf 101717107957927) (lf 7822203199355556839452) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 12818571276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 101160438923276) (lf 974943) (lf 974943))) (node (node (lf 6509830173) (lf 702640708586242064) (lf 6509830173) (lf 6509830173)) (node (lf 8389107765) (lf 9150485872852442087464) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 990885382885965866) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 107762072190996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 882796791798988838) (lf 110510650499205)) (node (lf 102815948431499) (lf 7822320286348798918672) (lf 102815948431499) (lf 102815948431499)) (node (lf 1053955576127045770) (lf 7379517380278345973806) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 6936714436824497684488) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 109962102112280) (lf 828760193340211250) (lf 5570256915)) (node (lf 26941055115281) (lf 113254932578328) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327672045651) (lf 8265105217603160948794) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 909808493555515404) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 1116999921649516590) (lf 120959433146436) (lf 18143888187405)) (node (lf 8120639543) (lf 8043681221830785957916) (lf 8120639543) (lf 8120639543)) (node (lf 8389402717) (lf 909801897895477256) (lf 8389402717) (lf 8389402717)) (node (lf 1056893) (lf 1098986069003108364) (lf 1056893) (lf 1056893))) (node (node (lf 1368227) (lf 6420169578360718196752) (lf 1368227) (lf 1368227)) (node (lf 138551150084252) (lf 9298275998224501112872) (lf 138551150084252) (lf 138551150084252)) (node (lf 1958119) (lf 105015709139000) (lf 1958119) (lf 1958119)) (node (lf 3408175) (lf 765702099828031524) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 801730898994544676) (lf 1089541)) (node (lf 56628003266567) (lf 8264898028930557345808) (lf 56628003266567) (lf 56628003266567)) (node (lf 5704851525) (lf 1135001672419278892) (lf 5704851525) (lf 5704851525)) (node (lf 7315742795) (lf 1098987173548294214) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957921293) (lf 3416479) (lf 11409162282) (lf 24740957921293)) (node (lf 33538393350181) (lf 9298122862643030704144) (lf 33538393350181) (lf 33538393350181)) (node (lf 7315431437) (lf 7896161322331974303790) (lf 7315431437) (lf 7315431437)) (node (lf 138555110105330) (lf 801715503818473480) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 117108525670547) (lf 878296496611885096) (lf 107764488110136) (lf 117108525670547)) (node (lf 31339638579237) (lf 1117009263874179096) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 7896161339924160348238) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067245789) (lf 91264834125836) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282853224596) (lf 1135007172595253302) (lf 120960372670546) (lf 990895282853224596)) (node (lf 67623924949035) (lf 7895981175048344272936) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 120952655151116) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293453) (lf 7305649324896429572116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 9002902910864219226148) (lf 13221798021)) (node (lf 22542605918217) (lf 6715398548333900709904) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 9150485875051465343020) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726061) (lf 16375513183) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892706443) (lf 774708755769425936) (lf 103359462211632) (lf 13892706443)) (node (lf 130304812884139) (lf 900812289282998296) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465169) (lf 927851479636181044) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 8707691939896383438856) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 837764099630121004) (lf 129754720993336) (lf 12282159239)) (node (lf 64325524299813) (lf 6862963500321660567580) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398212635) (lf 9150548947436481200212) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131196) (lf 107756703318028) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269911) (lf 981897979403911246) (lf 1269911) (lf 1269911)) (node (lf 1548349) (lf 1134999473396023336) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 12819136548) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440925) (lf 7305712375291212873748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 11140464678) (lf 13356032135)) (node (lf 12416524425) (lf 1116971880478572560) (lf 12416524425) (lf 12416524425)) (node (lf 13490495625) (lf 9150593961442522431532) (lf 13490495625) (lf 13490495625)) (node (lf 2105581) (lf 6936642379230459625480) (lf 2105581) (lf 2105581))) (node (node (lf 82209907429036952849055752) (lf 1116982327450206224) (lf 655408) (lf 82209907429036952849055752)) (node (lf 855780147877691534) (lf 1116987273641295896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361361107) (lf 9150485880549023481910) (lf 133605361361107) (lf 133605361361107)) (node (lf 17249018041) (lf 990866690986868744) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590957988797898440714) (lf 95668450787374) (lf 108864805060676) (lf 85232590957988797898440714)) (node (lf 135801968418983) (lf 9297942725255005323292) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 107764958093380) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 1098979471933243404) (lf 2105583) (lf 2105583))) (node (node (lf 270353) (lf 79168327057424) (lf 270353) (lf 270353)) (node (lf 33538661785629) (lf 9150512894450206359592) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990891) (lf 107764957872176) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 9002920916466635718676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379454313395251101828) (lf 3277173) (lf 1062940778772955174) (lf 7379454313395251101828)) (node (lf 6862972516324592599178) (lf 9150485859658302554128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315529803) (lf 9297978763947629002798) (lf 7315529803) (lf 7315529803)) (node (lf 9224480056519836713138) (lf 90169080578056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 136350381572120) (lf 9002857882564526833714) (lf 12013707411)) (node (lf 1466419) (lf 136347495333912) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 8043708267617806041160) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 1062930883167813644) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 102265520603188) (lf 13288210502) (lf 85837127537679366701088780)) (node (lf 3825639449) (lf 8043708243428550230044) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 105013292728332) (lf 6241820701) (lf 6241820701)) (node (lf 17249050873) (lf 990902974870536204) (lf 17249050873) (lf 17249050873))) (node (node (lf 29140078370853) (lf 7379400270195359711248) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094107697) (lf 7379481350381815316524) (lf 4094107697) (lf 4094107697)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 7231889378995314442276) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p31238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8428f7c5b123dd47e61fd91f886b707dc1ad51d3807a474a957c113199d4ab60a692ab90c21ece44787b2a55317f411a52a785de4a969058c708fc7223c3f14809911e2022951c27107694a860328ea0a53f1a3c206882511014a763d68880a53718f42f3416f82de049a225c05f0c0e112a210c0c1017a0072206c40d08414a662d2877d0b75498e3be857502264a0c91692929fcb3f9427e84f91fad3f967f2850322e92f069318abf06ea2f02931c38724c54a5e37a858f0e814a561fe80b923b54a4e0ea83c502b20602948c1d7251f21a40c087c590421f1293cc1e324f14a360ae86ef09a21502945c6f7076d16fe2d285be885700e421552898bfa186a943c64d0c96179a942c861111b223c44652838b4a075c2ba85baa5030e241c5837715792f2601a807a960b2f24582527f8f02190439f527d8b621b0421f8536a1d3434c7de84fb21d149ee3c0926724da179a93cc5a50efa16ec9108408a4ef106431a85e687730fe41dc47ed90261fb25e4c38706ea2f2293ac03f08592c165828373159149ce08084eea4e349b4937c053046949b630286010ee10c1e0f98306a4d70a9c1588f0289db106c08084eca4d31bdc1dc52678f024862932c41b09d9498e1b98b008f37216c3cd526183ee17f4118525f815a0b6a1ddc3f9077549761fc86f70775496e0b2819aa4b318d404c8284a35f1dcc34387149e6b079407342e587fa0b9214dc29b1e6a3ca41488f6a9e6b46bc1468f3485373c9479e829b1e954266152909884d707c4043826a8cb30b8432ac6590caa179a92bc1f1010e09ba2e5c7890b953e4e7ac81491df53dfe7bf92571ee612147c952579efe495c2418f74a4af12247bfcf811efe126c7b6525599220bcc53f5253a4a63a840668f3aa4a7033c0688e46a37f46fc9298375071632d2929d1bf15fe0ddc579525187f219bc33983bca49f122c243917ca49b0fe43378673076d492e0f8808f04dd209642d8824842300fc108524981e600bc1a184fd23e247a68f4811a8f5b216c3d648418bde07b4420883f10f2225c3ea887d040e0e3434752478e6e1a7a3d7c8130f5d491601f820ea2e3181c8b8524382320602920c5fd238d12d62d680bb096948fe05c80e6a47b1ddc203523b8bd618840f8808723fe09b491cc7e50f9d1ffe8e3877f0ee11b7e36c86df0ee103ae44b87fe81cb03ac0dc80e4904707d401d82108f331e644115237882e0164062844aa46b00748e6830f06c948ce8b6849f1f0948c60b3816308e948be40a87f591521fd2916c85f0f7b227c3de51c78de61bc42f35187a01e417411f8ea6841f07d4107423383ee08ca8b8c1f7238d3dee871848521ad3b867bd91711dc2458a7bdcf7b090e12147c44f7ba30e127c7bd522b8c6211dc23980150df2179a914c1ab01b5489e37a858f0e853dbe0ad85429dc312342428f6e8e8f16cc06287469d971be426f85569c9b3b2c770849f1c99489631885e6a337466c8b8849d1f11466e24d84a11edd45be7c3919b093e45ba911c5a503c6487c2de9221903a21964338864a43f078c205521d8dde05741d2521b87f21bfc90cc64b0ee1171e2d685930b8d485e2d783f90e021dc290ac03d0851484e34d8740833f19b42f386b70d4106760ce81b5033d10de2fa804b086d484611f920f840a01bc906c7d10f3322643cc520b8ca21982904c4912265481e0b9853b0e0a167a902c7810e79480e42488a90f61480638585010d2147fe0f6802b055e082243ac88510e947f684882d1216d47ee19f870d8e1a1a428fcc6c502860d928fbc00d000a01f28fac65f0cba1dc28f9c4fd01e604728f8c5ef068608228f7c6c5028614d28f6c1d7036616ec3e388a910b947ae08e91e98faa1eae43c87aaa3cf1b5436d8770a3cb04d435591e382a2478636891df8f6a219c44951dd8c9e19828edc65105c904b609986ad06aa1b4440388a91111049e37a8556810b04b40038126810702140018082837b06f40db85350ee2136c31985e6a3b316b42e540fd883203f21adc5fd04ae0d6c02d823481fb18d404c847681f703f407d81cc8e8f196c25a42e387fa0b8a3a2c7450eb61d1a8ebc5b3096920b642d882c9063225c41851d583ea08428e9c41523a51f9644b87e48f1f1e3c42047dd91321f728e9c51708590b7e1fe82de8fcf1f7444c87e68fb7225c3ed47e9910a1fa2109c1f50425474643187a590f61e928e7c13d028200728e6c13f027600728e5c6f502ce155a8e4c0ad05e603728e3c05f0469471640688a91135470e07f8316a38301cc03a801ca37f0e041b6837f160946f68dd8f25055e42228ddc2a305420a2c79a51b99e06405414e8ff6a25f412c80882a91e21413e827901705523c5a891c2af05463d3284cc2a9051e426287fc1b7037e066a87ac16302ce11e2811d023225e127c88c5023891a121c891420583da081280dc1f70bb60c3411b5019a03243d480d9033063e43fa80cd019066a0c741989022a36b46d419a8331202d46de3b0875b02ca0ee280dc3230672406a87dd00d065a42a287ad0f5203343ec194833f203143ee816832521f546d6805833f217543d681290f5065a445a8d9c4c7099212ec544490186fe0e0448051b180ae016c0e64029804600a40178e42a35f0ac4153829b1e4946b614d82a7055a3fda8d5cf8f093a468a8d4c1e3080d) (ReplayFast.packedGroup 6 0x2d9c0ea83bf258a297c17d80a115fe4b1c9678065103a1e9c3e1922aa5fb1e2497e92ff83ce476297ecbbd077e0fdc1f892b919b61ddc5b381d5081220743e187a70b062ef457f92fb14be0284032922ba456035297dc1e90b954be632780bb253e12da97bc1670ab14bd6303844881c7070407152f39026228a978caff072e0e1c85a52ef82e21c042ac52ed82260602975c439096e4ba63b48536a5cf4b6c972c81d10ca16fa971c3bf25c3075c2bc92d2a02702ec07342b58f4e2072159c1e30efa102440b87f105660ad4250849925a501de1df824f20262ef41f58c1d05ea4b7466c92671986078c3be8409102e1fc440e87a700ee297c05184cb01b60ae405686372549499e0f1877d0812207443284c70b7d01de5de8c1d05ea039403b8aff072e083c93352df81720b8a96ec59525814b6e3be8408a5b316f443287f8a5af02e495452d38efa1024964d2210b794afe0ac8182a54f1df495f5013a59233645b3857925a64a9c80990e104224b5686784931e914a9e1278bbd254e190417a8c1ca5a72bfc1278bbd0e764a9c1cb8387201642e485a821109324b462488f3ea59f15742e152cd83d21722965c03723a94b2657f92c514be2ef41cb838705f642da963c38705f6100a962c1e923b14b0e3da881ca583079c2e452bf870e46a295ec4d10a814aee41080dd18e202ac057827105c6196c66552b985f60bbc52f8c71256f02e413892a98ca20b8a951c65b05c50b6e32482daa53f17ec30d50e99fca43a2946c7a50f8140de2439036a5032134293527ba56649c638b926b90de217a933c3872015093e57f824f0fc6336466d8577077e1ddc0ed8bbd070e101c927c81d2483219495847e383ce172a127ccdb0eee2d9c927824f19b2490457f424f83aa2ef41df81e914be2bfc17d8065070e102440c87e3049d1fb63f687c6a49f2d9c66d8aff248249262e58cd8a4830efc3bb81d5177a0e1c203881d10ca15ec958523b809e01440e652358c9e12da915c1ab0305484e006807aa42317b494f5201887214da438c6e910e147ee01b820ea3e315ec95951ed8ca20b828e4c1090cfa0c628cdc8a10f6605428b7c7150bd21c5a0dec1f903793dbe0fb927a960b0fec91a48ad8b4a47b2455c1f7255119661fe8658915307dc938484186722102453c025242116ee3bc85ba913f17a4900489d8bde47ea096c37b025922668cd916e912f0fe4951488f8b4e4a32443c48d249d1bce3799266855b0ab49354885a5022c1243fc1f7248121ee0f6924890f30abc91d48718b4e3dba433c02f23e1216e20c922a90af1dfc909420383da080a137c1f104dd09b60f8826c88d31044234482183be47222dec5a50b79088e0f78222844307bc110420783da081a104c1ed04110c260f98308860b07cc18244d58826135221ac40f0869134e20984d28a87169c2a144a58b5612923cbc8210f2d207e410881e9017208440547b790421eda0d9c86703651f0e43387c2906b219c41a483d90ce20f2409c86710ad1e9e43387a68f6b219c3da4001902600023ecc8130fb1200e40988028f23216c3c8479f90b61e7a421c85b10851e4e43d8792907721ec41d482f90f620ba3f9c87b0fe5211e4478846900b223c402484d911e2132437c89f1139214e44f8852901f227c40747f1913e1fc23e6c8a90f991e56454879490a322a442848499152212241bc8a9106d2036454880c900f22a440346b390f21aca436c87910fd057e442815e9067221441947fd910a1ff23cec8850f391fee44c87fa8f93225c3e4478b912e1e2a41fc897107d1d66456875890d722ac3ac47cd914e1d62359c8870d65175e43785d68f9721b42eb47c990d6175a3e3c8710bad06ce3e581b28f731f240d947978f9a06ca3cac7c70365057e3dc815e809b1e5402647938f2e0132000c79300011e463c880008f1b1e34000478b8f16000295ac03d0a2610b22a2c5a70a8915062d385408a4f16a429345298b5214a2253c5ab094d135e20984d6a56716942dd45b78b4a16da2dcc5a50b7105be2d7816ea563078c94c528b87f24a2a215c4150855049e2d781268b9716b42e5526f83ee49ba93ac41524e949de0fc9276a4d30fe49345273883649ca90fc77d243d492e311924aa463106491851ff8bd647fa2e3c1e70b8d10de2078436a42b105490a4ecb8b5e3b2a8edc3fd23b5472e2c791ca85c30ff417042e787fa0b9a106c1f5041912e62d984b884ff07e413f428383f20a0a140c1f9050110a620a84288aa716bc2a94427882a109a216c4150859109620a842488eb106423a4473883211ca8e1c1fb238512ce2d984b2896316cc25844b78b6612da1b1c3fb06c50d9e1fd836686d30fec1b443bd87f20ef21dbc3f9076d0ed61fc83b4846b07dc11a423183ee08c211bc1f7046d0a160fc8284862707ec189431783f60c5a278c41b09e113ae20d84ea845f07dc1174449882e112229cc5b10a7114de2d885368a6b16c429a436187f60d821b2c3fb06c90c6e0fd831a862b07ec18a431983f60c62143c1f9050d111e20b84468887105c2214445882e111223bc41908ed11e620c847889df106c27745318b6214c2299c5b10a65156e2d7855a8aaf16bc2ab45558b5e15522acc5af0ab143d620c90f48b8b16b42e245c38b5a170a2e4c5ad0b91112e20b844aa4b307e492c421183ea)) (q (ReplayFast.packedGroup 6 0xb642ae92d8a577077c3be8077217e336c1e38cbb0aee16f443187a525764bc430b9324a697297c5b3934b05e64d3c6385353837247629a7d351269e336a9a8c7810c82482a9a7c07707ba4d360508f66a697297c5b3934981423d12185c30b00394b763c192dc82c74d245de416182c2058c00e5349870e2bfa9a3c13302a14d162bd83dd21851ee63d287b89073214c41c525d82ca4972955c5bf2556054a44bc0c523b502ae05581b9112d4d0e37b8742a6833d2479f84831e854cfe41b84a4912f059444b82710156065407f82c30076108299ec0770aee158466d8cd70f021904913533b8d7a1dc299cc465266f192425253358df60ee433bc6770ee14b8e32482d8a4cf00ec10940ab82ca02aa86dd0db093a122c86450dba19e121c86d523f8dfe0eea8b7c78b0f9e082265ac65107fa1e242d686410c1a471c3a1927f0ee216444c9c66d0d410d361ee81590dd6263c3dd87bd101a1e5440b83a5074e48f41a68263196a0894170498f82b20f140c146b387ba1ddc2044467815a0bcc06d410f8af61dd42de40ab84e24c743b283ba814b056437583a680ef01dc052926703ca4c44052926703ca043c055824f8b8a3362055c0a524ce079403b83bf015630742338cdb07d21e0465d85f318e20bac13282b32106093c332c62b050117ce05c92e301d1119e0558c1d021e029493381e50aee4384175923f18e102ae052926703ca01dc1df8993131e0fac1f28f3519b632ec91f80e5015602ec2bb86eb18e201e46658cc315fe1924233410f814a499c0f28077077e264c4c7855d247e03940738c7100f201d405580b50176330c57f8ccb03b619240878cd925a60bac60e83eb07ca336c65d86eb08cd043e6658cc30b12164c66b8475199e109c08744678eee16ac0ed85bf10ba217c43488370f9a21bc40f84a7094a17cc38a916f235210c4233866506ea1aca999c2a11e5d1ace35985d6a4cf01dc52f931924cd4cbe3bb9328a4cf02943f19266a6531024991c717262f21bc40b52a583be0be40518310a4cf029452f8cd924ce0be460e83eb19b60bcc63886510efa078403b83bf132a26442bb85bd10d2207c8d4836b237e089495282e10d861afc13a85e6a5c709648ed52a5844a0d9c0e291daa4cf0efc03b9267262d458e13283a699a7078403381698b7e4aac0a840a582d2458c0528cd90f064b12052c07719a62d9c0eb9163014a307403b83bf0efa15e497185bd05d621a4638881f0172476c99191a8a2c701dc52f9319014a307452f82f916ce029460e8a5f013e3d12456c1830f7a217c2dc48018fb2209a376c06701be47442df43a18fea1e82052c1690f024a9452f80a505a74b1466c410f883e11948b140a582d219043c0807726262d9c03b816907ce4a9452f85790efa32ec0ac81d5077e26544c88993131e4b8c2de885d10be21a440687bd103e060c94991a9014a027457f9329021e051c1ba8c71115a0b4c05883a707421e443768801060d4a960b486410f0201dc98981690c821e0499782f325494cc637784650a854cbe0b487810c824cbc5b383e7197605640ea83bf01420c4406d874f0f421e8c3d287950f7a206c0be8403028e2bfa997c0ad25494cb603a80e4a65302e41b591bf2652089403a820b04c14cae20392c302a14ca61b591bf044a0b7c17282730ed247341b353278166129a992ccc300ce2bfa0b4c16907ed11be380855a82d305a466c807708de334e263931688df336c0b48cd916ce075c2bd932507e24adc638877500ee0efc4ca89910b7a21a440f923d06d6185c6618cd31996193c05d84b701ce06dc8df846f0eba1afc3018661203718fc2f3446f8176193c8eb92b706ce0d94113822920360c2c07291c108de179a669cb6719b633642bd81d70eea16f442e88370c9202cc25284a708c611942188cd719a61c040b8855b0ab213642d0532596ce336c0b48cd90af61dd40eb8077077e297c1f884cb014216f4990886918e2207c3288271247a0b84991c225237d05a60b483f6a62b3c3c797828b1e8905a65b38cdb262a01dc1df899513220fc43bb81d502d2297c050932118e2194413882e1044a095c8df8f56a6430bcc056831188120ad406d41698f1207a4188863f057e0394073807300ea02d400e81690c1a179a0b4c6fb02d10c46330864b0c9e185c98f416982d20c441de531f81ca039c03a80b5085211dc770531d84e20b8a98dc7c511494c5603b931514be4c6626493178c2e330a98ac07703d24c4607280e700f202ec98853138cc2193c30b9311999612ec6615307855e3cba981c15d0dde0e9a946c497056d48ae94680da849f438c9058661052e192c140908280ef4c0c127922b19b22ef41df807716ce0fac60e877d03c60bd49734077a606093c3c08077245633645de83bf03ae15e43be92d30b7a091c434881f23514c0e9158cd9098e132c25e8cc314be332c32780bb096e1174072424fa60648ac66c81e319b61dd45de83bf0aee16f49698869103e48f4123824ea6074c0c915930719b14c3e1858360a61b0a1c163530b85de0bec6388a5f261302e479a5307899612f452f8ccb260b02ec79a5303a456336466d8b6707ee0fc42bd83bf245633645de92b924f149c693885bca45348a40c1530183420e9a978d2f117794bf62fe8232a59f04d40a8522b8f124bf496e8789177a) (ReplayFast.packedGroup 6 0x44be8979367055e0a8c7a35367a1da0a847c75365828614e28c7c1dd02a1459e35586cc820f3dfc4439167093e463a082c107020a07329b1c4d90a6105a60ee8168a6ab076c9aa536183ce164c2e2535587ae1ddc1bf8406a68f4d1c55384bd15154d1e26584bf1a694d163bb86e90ad64ca29a1c5890b914cf6061864f26a94cd60b283baa6271bec37f85e6a607019c9a352db8cb6031425b528d852a36d2917d00d1e7a0a548404aff82722bfa843c3c304ca4c0a67cc18f01f51fce40788168fdf18ac14145f38fde079480987ef03ca17cc98992dd0fe618dc31e8cef24ba4b6c67c8c5f195a34d41e182eb04ca02cc84092e30e761fdc84387f1251933e625e84c71a0601e40724cf5a45e0b62677c2830122039a3f9c7ef03ca1e042f9931325ba198430b860d0eca192c3f98cef07d20594934925d0e7e07ec3398283002e179a677ccf919ea1304677525d87d2497296dccf9097a33d23f9d2dd0fde07943c085f30c2e4cd498992db05d619843258399050209943f95335995a32442608c9aa5b7317c61f84c1188d46e60f192da8fe746f4072825d23711fbe96e9334856f09941e182b70fde1fcc3fa881b05b21d342045335a66a132c263861714fd4cd655384c90c2e346a989d2dd07d61e0432086610c2e193c9899319154e132468d5319897a132c2638a74a6274b64072531182ca49a2985c6730d410bde17b809f1e054ae60ad8569248548a60e987a70f8648a2957c0c104560b923dcc7b901b54a9e26c8534a5470114111526b80ce0542924c181029706a40a5523b822207440c04cdb8dd21c5a0e5c1cb030133661968eb0999700d403e4cc39076218a65dc0ff062532d60a1853698e34acc60ed26b0e292ef621082e496cf1d8c2ab4aff8d620d4a52fc74724b202aa4cacb050bcd26463e18180869b1564185c1c123ad093e98d818283971f0c408419fa6361c520b1c27305c5034e0e08558819313648f740ab818a4a8a03bc0ab19b21e2403b92c514bd02ae03b8a5f019202ac0f28b6707ba058c66d40ab819201dc52f819f0156034c66d816316ce4c2c9888bbc82c71e04064819f01560f641e28c1d1976190495c93131779034e03b8a5f07ba072c5b340c980ee297c0cf816316ce079498580d3177a17cc638933d0191058e055857915fe131c66192b110d2207c95386171779034e03b8a5f03c61df405584bd098e332c66192b1017621a4074881f02c6101a064c2eb183901de0698b6701920f7403b40d3833e02ac985931917790326064807799b6067c03b899513220bec17c82f306162ef460e8c71196a3362064c19f0156032406981b905f60bcc5de8c7123b6089412b8259237e494a069c30b049d03265b3855d033e02ac06480cf01a601dc91d8ccb0c9e0bec17c82f3177a307463880c5263a32ec6c6834ca47712fc05551b783ce17120e5c07703ca02ac4ca8991078e32ec79a83f902ca03940ca81cb016a02ec8618ccb01fe12f48db91d919b1067e91d8a5f033e3cd405d923b14be067c0f280ab199612f4924523b8156132c66c87e3033d45661fc9334a18700d491d801c85a749ac959419f80ee2d9c0cf82d3218633640f485c90f06336c1ee92aea1870b4c5b3807722b2336c2bc90c30f0201dc1ec83c5183a32ec3209342a2b30b4c5b3807726890b4e0cf91590f020b4c8ac878116ce02ac25e8ccb0c9e4d842ae9278a6c30f642d68c1ca49b1ecc40c840a82c701e40b151598aba336c5b383dd033e49e48ac4cd783d2404a0cfc0ab14be335c0cf84cb19b2333e3c085c28b5b1904330419f94be02ac66b84bf1996193c2658cd90b2216b43c48b6700ee26544c88ccf07b20f1460e8cbb0c820fe437b924d0ee21cfc13c819e999f335c0558a5f099633642c88ccf16ce028403b8aff010a044c7794cd794be2d9c03b8cdb07ba335c957c5832185335e1858cd916ce0754359881d0f860f742ae80a10306061c0ad8cd715fe1614957430b899602ae86f830b26162ef405581e500ee26544c880e501ce01e403a8073038202d4661801d032a047c667842d083e45b2969c1e325a54d5e07f8128861702ac03b8b6721be0c2c60e83d905d60bd46388bbd0172476c112825726ad4d6e0b883b8861702ac18590df01ca01dc9a8864118e24b641778bbc9ef73dec865515b8bbe1a82185cb67015601dc66d935b061630741f1863922b60bac638935f81721944171935d8c56190a185cb6719b60f74055830b22b34bec66c430b96ce336c3bb80770b0645649ad81d50b6a16f42ce885f10d221bc40f84070eee02ac03b8995132203949ae87170dc61bac65d92b9177a4cb403991bf02e20eec1dc827706154d767b38637093e0b3496c821122914d6e03b83dd217d4d6601b8212a6af46fc8885355887a12da0bfc11302fd4d3e429885ea697204c2a1532588124bc60c192bb8f862072938c0af01b5493637b873f249a1a82055ca5f0156307417c80a31e8902ae52f934b25760bcc638935119b61ddc9858bbd03be01dc4ca8991015632ec1e386eb1ece032c76292d90c6e49c466c81e70f1217242c98617199e330c212841f229149c699e9270a5b3097416652bba5761f8c66c52bb80ee42fc4ca8991257631c40558cbb078e4d4466d52bb8efa077c03b80ad25761e043208661059219143b282630e86))) (q (q (ReplayFast.packedGroup 6 0x3b6e19e817923d60822718c62908ed227e01c801f000a37bc44f8e1f807200fc73f489f8bde0d0c27e866701e6227c70f8eed1c62392e3e787d70faa20fc3d6886d09ae47cc90386909c6307b443382a11d5d387e1a181ed09fa199c079817b23e61ea43d5883f0faa135c433853b0a7a0a5476d8e9d1c1f18d423c489f8bde0d0c27e889e9bdf00e47754de382ce156a6ecc3a90631227e33380f323fe1f3c3eb87d5107e1eb443684d723e61a4444f853b02e61c142cf8ee68e1b0d04386817911021eb48f94dc58c420a7492b4dc186ae08d26ded1e923fd36e636293649b4b00ac0128e4a9b4703e41928309197208223efc22105fa1ff43ef4d9784720e426c9c23b04091f763ee87d09b13358c3664d858bde19a41038307197303ac3e743038f2a205210ec1d5264907be02181ef07f20fec1fe8cb3197231b4181821c9b070fe46bfcc0f078a2cea6bcc6290c8535b61688de49ac7207c44a4d578612200e40187c68f3318dc162408b8116360c9e98da307f20fec18983150bbe0ff400982870cc603b418d87990086355c6bf8d8f1b0a361c168850300620cec1fd83fd276631926abcd8b04b64e4a3edc7db0441209e16093af07dd1e663cc85ed1b1d022e17f808b0be217bc70f408b8f32383c18d8d7f2772365c27d80f31aae00cc1a18667104e081c04587d70faa1eb4436811b07161a3a413c0430476361a412c23f040d1e669e98da281170d0c103866709fa03cc209804303de1f3c3eb87d5107e1eb443684d509ae47cc08d868f0d221aac09a86e90ade056c0e887730da247944498045102606cc3c5808b0a851c3627e86670e190c6e1fc83fb1975087610e82690f9101c61578204805b00b401380211b1d00b66b8802d1ac5010e6e283fb07fa4f2c930825304b24fc43cc80711c1e010c01980271ad1010e1fd83fd0bfa08dc007800324c2094c0218db506360ffc6dc431b8246064c6c1849d1b81010e1fd83fd0bfa08dc0219261047209649e285f106360c7c9d88def1ada376422893d11b110c6e2f883fb07fa498411c82070fae20941fd83fd24c209646bd93c51bc60fec1fe85fd046e003c0018d93081901c63cc93f11c1e0fec1fe926104b217f411b800f008608e49e288271b5e00cc2f88337040e1f5c3d6879b1af2369408d80f101e60c6c0388d6c9b4b05246bd431b87f20fec9dc831b0ce638c26bcc5f1066e35ec20f9376904f0fec1fe926104a636fa3ccd3f107f60ff42fe82370086498411c825904a64f144138d790bda4fcc6de8d691b4a114401381490a064f8c3cc840ca7e74fcc6bd81491b5d4fce2f680330672081c3eb879b00e235ea6bccdbb1ae2377c6d485ef067200940a482070fae1e6c03680cb1b1d209e9f888271c1d35d604380891b9e4f6c703482787f60ff42fe8237001e010c00192610472096412993c51b2617b46ba80271bc610349f988270fb235e419c82069af336d40658d829aeb17b46b48d75067200cc10387d7104a10342278d78a7e7009c206879900dd378e2288e1a9b2713cc094407180e201b42288de30196364a9f8c3fb07fa498412b8df88fdb188c3f6924aa7df289c9f6c2f317f14fae15e93b4a7d30bcc5c853e7826a459c9f2d1df02994e3e39a869c976f4e3c5db53e3808e01c29bbc02f0292092c9bb53e18bbe1a7a287c6710202143c93253df8006003c09453dd808e052403853b187f20fec1fe83150626176c00782369bdf0fe41fd8dee9c3f0fe41fd8e19276237b26f7cdef2762387a9edc3f907fa4f6631a8099050d4f2e9e58dc4a7af000c21653d5800e10b29e5c3fb07fa4f549e58428a7ab0fec1fe861724c14f4e1fc83fb276120ae3c7882aa7a3032c150920ea79f483410253cd874a492a4f0c37713c14f2e00185fd046d04763e787d70f161eb404e811ca7931e443eb53c7a63246cc68084bf14f94f161fd83fd2787181c02f8236a783003411b442b88b610aa9dfd2bb03014ef602a8448a7770fe41fe862b085a001414353b987f20fec084867d06354ede01c842890eb21d431d4c2986ea30a29dac3f907fa19929d9c37706ea046c94e868ea76319cc18a53af87f206ec0e182c1274f1cec9d353ad878a32f29d5c01302511e763ce87d2a75319c439a86a2a74f065c1f653a5832a05e49d1cb61078e2da29d0c73b07e14e7e3648392a73b17ec224539b8cd603e426a53998ec21dac370539784121a3c9cac86d0fa94e4e1fc83fb0626001c8ea53918072117c214538f86e60dd455d422f87f60ff4029822ea71b0f5c91e538b8dd61f3265bc3d7078e32da9c4c807102920064008204a70b176c2239384a70f07e40fb82e0a70b13a429c46778cf619da9c1c6eb0e2d44de7e591370686409a0b1c01d0842058a9c0c02f04054dfe05081d303054b363c492cca6fb18dc330537b837e156a99bc0b3266d4de635581350a5130762b186e90eea075c08783e118394dde038920d040d4dd60b887010aad31c63ba8c70a6e71e1c370537183ba019c26692aa816f02d405b801ca583164c3c392c0a6df0ad42054157813a055c0c1536d82b21bac1d2527183c2131493840a587c60994052536b826a1aac293480b8b7e0d5440588688d971ab41bd86caa6d32034052435586f604cc3568354a6cf4d9c79d82a31e094d9e15782a9201540ae7ae82a12055) (ReplayFast.packedGroup 6 0x229a3e4c0f906111f1e35687cc8f6318ac14247af83c61df4927840a8f2720f42524791806a095402980808f1f00f4216478b81fe0c62354c6670d5247ca3acc1dd0ef24acc386d2850da11c260b987050b391abe98b87128d534a7434845d781664b8a2a1c0b30c9233d229ec1e30efa1ba42b183d7271a149698b871488670404275438d8582083210fc343040d086e160926683e318a423941779032223436841758e0205c41dd41378eee1ba49944131a1b64d0208eceef1f6e121c7da40f78aee1b3494292b281c7017c97a404d8b4a15cc34285bb250a1b32024c1b501c5000601c803f1cfe00046f786670a7a13cc00f81ed0bde013444083431d2e03dc17f811d00920a5443387cf0fae1f543f2883f0f5a21b426b91f30d221a3c0ba817b0ee61ba438b88a31136204c40693cd0a8504761a1866709e600e400291ff0f9e20fc26b853b08f2123476c4049803e01346f785ef0a7a13cc4408e97068607b43338413023a219c43d87cf0fae1f5441f87ad10da135c26a91f30d221a3c2d3813502ee05d40bd87730dd21aac38b88a11146213440985290a8602243c880490365047607b801f009a37bc2f7853d09e6220474b8001007200141448e99050a0ea476340f7809a37bc2f7853d11020d0c00086670072001407b8289055e0a542798eb31d320a141cc830901d621f434887050c863ba207bc01f0bde13cc1a181ed0cce00e4433887b0f9e1f5c3ea80eb107e1eb443684d523e61a4434781770ee63acc183837b23c902c60258220813b186c32786de813717f46e0404d807a00e40264001807200f4000804d81e6399a000c53d1bde03dc2ef861d0cce108c2798039007e00f400f80070006104c0008e531cc607b42f7808901361f3c0268e6d067e0ce418c83171cbe39741cc83a906ae395c72a829524ae08143f687eb04361e4204dc5d90c3a104c41f87c90f16135429284331c9501368ff82091cd20a543158e568003387c6f7853d00020cbc0f9861d0cce13cc00f84130bde3a5c02691ff1cc236f43e787d502ee03ac41f87c910da0c2418384d709aa1a4434786ef02720dec2d3870902a21abc9b487b0809b37bc2f7853d00020cbc0f9866709e6007c026886710f61f3c3eb87d501d620fc3d6886d060e13548f986910d1e0dec0bb877323c9013601c829505423abc01c862b1d1d00062798039007e007c026809d1c3e17bc74b809b0fb200044338ec9052a18ac74a409b9c3e17bc1a1803f0072013404e85d90c3a199c21184f3003e104c42288830f8e135434786c9013610cc08e82070472186a04dc42300061764292844900723b4a000c01f1c3e17bc2798e97068600fc01c804d013a187433384130f5e1f648f9811b10ce081c0bb817b052a0a8404d8001026202c42eb886d0f1e1a4434784d70dd21dcc1c6919b0e2d02c611c85d90072000c10d80b1026e087c31581f11dd9087e7488dc11d0907c63d48eae826f3af474987a91d7d02c6333842309e600e400f800310821354292843308923b4a04ec1ed03e23a043158e6e809b00e401f804d03da39fa026c5e90c3a199c209804d013a1f22026c04d003e17a438685df007200fc00387cf016239bc7398dd91ced02c61578866813b007c07b85d90cce108c2798039007e000c209883f09aa1494224809d01621e2a04ec0891cf60d0c04e8e60816310cc2468ed0809b007c2f4870d0c3a199c279841303e20a74058804d0f9102c614e808703e2007c2f485df0c3a199c21184f3007200fc00380030f9e219c0588e72809b021c0f887e524ae013413640f78bbe1874333842309e600e401f803d003e001c00186290c6a1e4c07b8e531d0239bc07985e9053a07c404380b18f964c92026c413107e1e2c26b84d5026e02c410f8433243a203c02640f78f260bfc0018007003e00f401f803909e6108c6b386350c521874333841303da17bc3ac87e901e603dc3e787d51aca39a472b87e50f9221b4157889d10f2495c348868f0c8e1bac3b986a910d6203c1d24793807200f470f875901f203cc72d475989e617bc0018007003e00f401f80390846359c33386290c6a1fa43ea886d0d1e1a443b981ed0c3a104c3e787c9107e176426b84d50b4e1494374844910863a64357c6af03da021c43c878b0c8e04dc058821f08661e4c3ac48439d3a3b5404384330f151fa68ff8209052a3a723e5c5d90c3a104c3f587e910861e443e584d50a4a10cc73c4d679ace39b6736832d065e394a736ce5b068639ca6b3c6350c52177c2ec866708260c6418b839907f2359c7298e811cde03cc19d81f1010e371473a87eb06ae210c3c88e6d09aa012c2928e79889239e26b3c6350c6218b431485d9068617bc19c8d671cd2395c72e82af1b8a1f943e7820504723b6a992d25707320c6276dc6df0c353a6e2fd84469d2f0aac76d4e61a3d647fa725c4491cc114f629e8880913f0cfc1558208910300e401e8e668f531cec903453d913e37bc70f84fd0cce03cc01c801f03da0d0c2f78e4b264a47cc3d487ab0f5a20fc3ea888109ae219c3488289052a1c14321862b0c523a6c29e8e96a64b392c01c817b1dcd481e31582bf0c85392e2f7834303da13f4079801f1c96219c90380a723e5481e33387a90f5a20fc44084d70d2214ec382859f0fc61662725c5ef068613f433380f31c95)) (q (ReplayFast.packedGroup 6 0x1ecc1df8819080d50861758a4aa83f0bac4ee541d8efa076c2bb92c926a9506e0898152a5ef163c97b541985e63002901c0672405505e1798c0aa82b0bcc566541385e6301aa08ca05097a2802517ca2f097a28daa07d3e50d99503626584bf193148b6088922ca817044408b8b56a8131de42df540781422d021a8c80706a10e8e0c9818486a320341a882d1074550160ec8111014248b2a01c65127d34fa4a0182f505de2892a01d3e914160bac50653e985f60be49f4540182860da2992c0a11c9d48b61f0922c96874a445a18b3aa52304440898c14a00f07742df885f0f7a04449928b050352032c0be4f27a52216f278bd007051e3c5a72dc1dd03b2287a0c2ce5b208e3e84197901e82bf06140af4f05a8023c141458f26a8030a841478ffaa7ff0a3c78453fd822205329fdcc1b0d0e318221bc43701614fe60888b88a7ef1dd42b992b2a7eb0a7c1528f10a40704d4780920302a14fce2bd83dd25c54fc61508f849e0304d478053dd837e0da295fc13306a549960eb83cd257d05ae2ac855302d649929e7c579279d4f463be93cfa5923ed2780c4310d5614a2405c1dd1015395e72b8f00a79b161c2ac53cb981a0f5459e53c587aa4bd29d8c11102a54ebe2be871a82d31df40b4484183b604441ea8841029d4ea6356813323c54e4e1bf837518194e268118f5d1ea612147aa51d187aa4b8a8c1d17f08a245b275ac14306cd1f6e3ed87ce9cdb003c03e4e6b87d21d0a43ac8750fa5035e0f085bf23a2035a058c5f50161068e0db91d883433ba48bc8451230506160fe8e6d1cd60cac75a4153830a06840c3414f82a6068c0a7524983a615ec087922d10c2217c06587b30f7a4922995c1a903012e8690e8ba0a45b15ec087922d030d478634381111fa929a6225923705bd278653489e106f60e145284a6994d201dc1b789eea07f0e14507501d80b608d27cfc1db26553e5e1978f969e0340fc7cf832f20393a0e82282a91e1d1f9e73f904308aa40e23c6c05f04650d563f38e7e82ef05dc82542918d5a478476a417785520a44780415f9cda3a0a08ac77b03b60d52077c177080d0236356804c80c71a1c3b980af0b560764366889311121ed441e81b327161f340a68151094a03bc04686e902220454031815f0f194e160ee86ad02661de42df886126ef1ecc404888d06a6053419786cc868f045c3448346a6db1dcc34386cca6d300140068080a69f078c9a7536583b64d3e26092c6a697014c0288368a68b1de40ee85be905b12f499c47e784863fd2110c7e7044110de3f0882d086d4d0e73f903908a240f29a0c38b187d0d561aa9389080d22461bb8ad0905f1b444178890a673076c963533183260212994c1e30e194c9695685bea64316fc08b92aca60705340d4817ca5eb078c96340e1838a0382971d2b124423ed2963c77d25ca3ed2955ca27070228e2628cc1518a21a1c627470d8e1a16fa5a1c11716854a7661592578d5a1b42927c45d00aa3a6a915d2850b7d488e05c82dea3d71a1c1c09116a35346a461bc3d7078230da8e5c07706fe2b7a7b2cf65090a3d82074c0b903ca03a27b5c4871ed546a660f83c7181d40c602a84469e2b40c415382a51e2940c678382a92061466e01d820e9ca7025414148a1804a394a447c777111d1fb617c88a08827104c3f64da38cd6368a0b1d38702c52c160ee92aa856f0bac15b46ed83b21bb2188c1df062116e62f18b048abf157c2dc4d85865a361274bc02b1d2d01363b9804c9dab07649814cd383be4c82454c4cd19a508be11788a885d33b541744071805601c2883c0b32671440e0ae933088cf077c23350db83b24b1a2ddc5a50b7504b63bc812c9d3b0a7474e4fdb8a124ea2113c13f044d36960198da49f7f0f449b64fb783ce4d0a359c1d50d65043e0eb810e90cf07b44334fb58efa46a2776c0bb24693b6e2d791ca9db306d40e080e693573b644d583c512353b661e383dd12210ad625f80af03be48f415a80d69dab0bc4176891c9da70bac177891c85d322ec17488be9da307ec0fc8ebf87de3af61fb8eaf82ca0ef2354c4fd0d513a76043862104d93a562a38478825703ec0954517806a145c22d8426996b1b1465a4e938bee17e43b84e7b8b1a39ea1a9c6ad06a53a461f2827102e93a162c491b69d0316f466184a69cf7136473cc1670aad39de3b487650cfe4a1a73ace7508aa114c8af4e759da6113c7664e73837e06dc0cb4e6f801e04f49c24e6984be020a731c5ff088d089e11383669cbf397c730ce61019a03447a34e619c9e033c7554e5fa1be397676e80cb1f09396e72d832b0686441a72dcfe3065a3f0272bce57065a0cac7ed4e579f7e0d0c8814e5584ba4b2a729c23f279e01b26b5c043047e08ec6b54e4b8cee0c6270fc1db029937be0ea81df03b6275a6ecc5a50b5235325c4cab5022e2e226e0c6350132163c23c4dbd8ca6179a6b3c76523ad35963be92229aaf025c2a6847899eb1d7c3b2873c931f07a4073488f8ad61ba466d9345114606849a545b9911e4d3c2dc48a783ae0602450c1d5013e02bc915898e913b1de48b346a9805e0d0c35448838cd20c1a440c6730d3d081e01791eb040d21ee42488888047008c9ee4879877a0fba435d395040d21162ef864290870534420d2c3080d1fb607c866b1aad1fae11c82108fd3004c09147cb808a) (ReplayFast.packedGroup 6 0x394c49c8a2f120f0f544834b458c9a193c32587650ebe4b8c2ae8b4507da1d0434c8944968b3ed440c884d25c61934327864b168a25164168944945f1dbc3b2876d0ed24a1c7b781f903f628ba5a2c7650ed21a64186867f099e137c26d936b18a615945a24c0b8ca250cc326864b086e1d940428b43167a0efc6058e5312921a8449c86891fd5302e59f8c151676498c6074b3f87aa0f0459f4b3d96863ed440c87b3029e018407240f781ee318460d9355103222349fd838b0d9d25462c1929281ef50cc21b8b3d181603dc32883930c9e2544a328c2b282a401a4a8c76518b20fbc8d492e30aba158c4a88c491da307d40fd85e5126e1a7c80c4c598c960794328876502ca3164971855d0ac633bc99a8ed112a231263b28c49250d31661df8cef077531269718c490aba52b259ecc0b0ef22cf46158c1f169604cc4214b3d8ef24fcc59e8b3b0d5a3622624d43525c5302e328864f18b251946058617282a312262cc43718b2193c32894812352528e99c93afa82a4ebaa40c64b03ca1d940b294b7077e3b44971855d0ac633bc4a883bd061a4a1a09fc36506c604fc1194c5981ee193432587792946307c5a5895d108604d4a408c58a9471de49f98907120a2cec9438d890d5652045a24e53861a0edc72983b881ef03dc61483930d4a31448a04c37810a2d0c7e8416d82da0a0a07bc4370ca250cc62894a3186e307c07b83bf296e46a261bc7650c96528c0f28c510d4a50cc3268c37077e0fbc0b280f712ba0c3467783bc986f52dc61b915ca9473144352808516863faaa37c579097a16f442e8837220e4cdc56d84632833162ca5154158c2e30e249ec93d12764a1a9f6c1c501cd495e25e8c129dab1d943b4830d145f52cc1b44951883610642a9895092bb256c4ae85e6886f1944a09947d251e10dc327838b1daa28a451790069b130e2c9aa86871b11401e0ee9409250a495a21bc65128fa4a3ca0981dd27d208e4322864f283202bc262940910ba20dc253900718520bcc21b5007a8661944803928fa82a276a76ac64f144e4fb44fa8ed5251d4fb632783d5251f51bc99c4ed5877e0f04a5b8a2a90170f54947443783ba502443087b30ef224d44998bfb250e202c09c8ed5086d401e9f686512826401ca5f8b38a91f165ca4754bf8ca2193ca0c84c5267252fc1df94b6a97f194499c82f3297b0f045fe54bb8d121b3aa5bc64b0eca059499a83b903f20a0c18694b6a00f193c8034b3985e62ce2803c77907aa401a92bc77924ad52e626d8534a96f005c9435007a8de401aa5ac0851f9d4a463b981d72521104e089841f1fad07ce0f98412a96706fc1de54a98d321cf2a16c113281d3146a168c51183d51c609986ad29514cae94286cea5230f8494852ada6560532948c57b0d0e3efea3892b283973efc1e8815903954a3e0ee9291255a15d494181a9251d52c621c94829b7b195c6de52038ce61b828aac1d924053dae8aa8f6b229504ae3b7876d025552be1bf8842a95b137c73c51dfa3be387aa11d4230e7d21264248f00a95744fc904d209223d210e0ed88428273223409c868122cd24e649c89370bcd52a608b8689281d529e1b693c4908704441ea8842a94b4bc420354a389be154aa50c861111a1ac2a4fd2f718b9527626d949b8a6a14c40a0844698530e2c614549982860da48f7949783f6106c33e85e6a92b06dc974549391d223ac2f3549192ae25642f34945928625142f34aff92a625542f34949928e25242f346b186ee495a09cc6b102721d943b4884d10122bfaa47c6990e8152361979020a55b077408992ad25054c861bf932090931aac42488890da1522e65a8b9ea44707e40fb922295ff149c57f84cf29130bfc33f46d38ce21a82367c6d30e961b3aa43c7390d49521635586d0a907136c298548189b647baa3fc2ef1805509e97d9426a8fb28e41798c08a8f72ffc1798a2ca827504c51b547383c61df42bb92c906fa4e32a17c77528e530062da942f05de3002a37c5b528dd51e62bb83d7259248f2a3bc2f914814f3e0f183d5279d51d697d8caca8e715dc2db4c518d123142a38c86110be223443786cd0ea246baa37c4cb145d51b61c08ae2a8d70dfc03b546981220a0a94ec2ef25c62e8a624cc411892191463081db0efa16fc42e8837264e10c462c842f10c22234631838b196a4a72a33c3d310595196a3282eb05ea2ed2a32cc0b05de2e9aa31c4c7097a3412a30cc45186a316ca2fd103107320e4883545d9826441c60c545b8ab606fc29c4c01980213046034c7f995e32c4639938518fd516698d8180a8af04d47cf5455993612ec648545385d612f45745451897a131c583544f85d60bd45d8544d897a3a02a25c1dd0eea15dca24d2b310d2207ca23c3db071648f2169c2d3270551161758aeca8874d5403b533987164ce29d8c0a72761510617a82eb157150fe17a82eb176550f617a82eb175550ee1eb92e2a8732e941778c08a86f50bc5cc54358ad615dc62d4c399872131c25d8c44a8670e2c1c08acea8630f745a34c39987a12f461c542f85de2ffa7bbc49909223ddaa16c6870d0a3052a13cba305de301a9d7d42705de4ebaa15cab705de2b32a14cb9b09822e6207bc7730aee0774638875101ed509e5d184bd17354ebe60084bd180d46ee3b98685275d05de8dd8176a84b02841ee82b4a847)))) (q (q (q (ReplayFast.packedGroup 6 0x1df459c45758ca250ac5a4864d0c9603dc328875f0ed215d448f8b4512920dd451749498ca250dc3278adb12922c1417781dd17262e543be8133264115d65a4857528052566821823b20f515d61b581dd0c9e192c328894915b650dc58282ef0b6a2e4c2ba8959258e0794a3283c119de49745cb4b0597222fe403581170efa2c125a4c61301ed2d1e39b86a2968b480c09f4b43a6aa441c41e881c9673130421885bf19864c9a56dcc0128512b5e5cf82ef18092abe0c2815f08a6395a518c1d507aa101a517cbfb05de2e5249ac1f703ea098248fc91f0bce3b4c499491f926a0bbc48f49f589ca19fa2bacb2b172215d41ea929c92bb092474649598ae650ea21bc38123a103de21b80f70ca24bec94748eb822201da21bc651086e03dc97d947c886f03dc3af84370b8e0e2c47545898b124b32475c0f725f6194407b843725ba4fbc49e88eb1017076c3bd938d0afa0f5c6c488170ea221bc8d7443781ee10dca1992fb1015217608883d50ddd202e328885d101525360db85ca90bb1d7c42e89398b22170a42ec65111d64fbc08883dd0ee6160c377c1d10dde101a405cb3913e910de07b8651129a2d0c042943310ba03dc327864b12b20e4c21b92cd0aba161c2398fc912721dec4058c1308ca306249ccc4308ca312a21bc959072607445a18085286619343258651127a1dec49c93ef0d120f544058c37086e3f142ae85690ce20fb49ba8c2492731a8449c8689186d2566a19885d01ee19444ac81d116864b342ae858712ba1dec517880b080e306440e815b13212576625877b145e056c9df840692b307445a18651127a1dec5178407103220743d987c3029a06a42bf818090bb193432586510eca21724aac55b01fa0ef24a6cb3925f627d24a4d47f173924f660182f3146123aea0b8a3a90bb50cc1fb808516861a946288fd51fa246a41c98e5312720f5c4ae483783b61dec3b2875f026610dc70f86812845202e0ed83d51086101c0d4881d0f86490a3e3c11303b60f742c0923d0ddf206440e87b30f864ab22f9c181263646ba21bc1330d5a503a07bc6510eca1d7c32280f7159a23a44758adf15ba193c943942b03c62b542f98437155e1bbc2cb86990e820efc25e943325e91bbe3bc85a515c2185c56984c10b7e217441b9327085e10c456c84db1cf636e456d8ad10dd21f1a21bc64f15aa078c3bc88e911d64a1c3b2843728de2b822f9c64f15aa2b740f18adf159a1d9456b85f30dde2b842b884bd0b76217441b9337220e118c97b8ada8ddf078c2b985bb10d2207ca19938d159d17ce56b8add0ef22abc9418869103e50cc56783d51f6910dea1993f281ef19443b2875f01ee255c4ac8c5f28724a1c21b8b490dde202c2f985970d321d041df8907a8d64bd2405c64f188e01dc63183d706fe4d9430b8c3e8ddf10dc5a4864f188e317c3be81dd18121d9462786ef0be616fc42e8837266e441c231949e8ddf1df40ee8c630ae64acc434881f288510de604864f188e317c3be81dd12ae25649438765086e318c3778579097a4acc42e8837266e441c231941918b91bbe62f8c4f0efa01dc1bf880a8acf136c2a2c1b70a6910de62f946b27e503de21b86510eca1d7c07b8907180e254c4aa864f0ef60e2c0ed9287188a24f45a385670b2e1a643a083bf07d2101c61a881d102a204c406815d18b6137c76d415d88ca0574377921d129215122b3cc07127a2d1c626895312aa4a1c0ed838b0ef6306c344811727ce315461585670ce247bca388c268acf193c6228c5b08ca31342b3864b08e6301c7ef919122624ad499883931f0645aca5b849328c124f64a98955250e0e2c3bd893d1835252626782ff1ced24f63278c4503b60f540888407103a1f0c41e893d128205540ad8c5b128b162c7654941830205f424b848b266d24f60ed83d5080e20743e18c4d1086210495c81a9026a018462d924318aa13942ae8049024d241e48380f7086e1944a19864b0c9a25044a28c531292253434c8939270a24f24a2c64f0ef20774328894512924bd4a04886110ba223441b894d0d0219c43668edb0d5a308a4a6c3bf0c9e192c0f2875f252e2d14677925c9293193c32893ae928b1934325877903ba252449c94711279250607b890728661934327864b0ca21d943af894d0b2e30bc34c8939128a0efc1e094b70e8624fc4a0929a985f165c624494d81ee241ca19864f0ca2253461786711db6528c1df94b7275e2d160ee940910ba20dc5a2945d17f130be07b89070c9e1de40ee86510eca1d7c6bf83bf296e4a5c3a0855d2566217441b8b4517f2304c25e945c968b52f41e08c33168a30ba6bfc64f0ca2528a4a6c64d0c961de40ee876f0eca1db43b4894912721a2408b93e7129a4a1c7b781fb2802252a4a6c41b082e36e44a64c59911a1b3a615c4e51db5308e5fd8c23184a2d1625e9106967b083c01b80e4920f1de407b84370ede1d943b6875f0ed250cc5a28b3d18a60efc483869923ea1cfa483c64d0c9624e44838c2a98a71de47da92e3103215744468c490d021a6436686ad127931263b787650eda1da48fa8cf4985719343258939127a4a1c099884312092cf63bc81dd0eca1d7c5a18b3d077e4f2c09986ad029a503c3d9868110c21d04605c55d25652d16a1980f70ca2302c5a28a2f945e2cfe59f8d7e945f0efc326864b0eca) (ReplayFast.packedGroup 6 0x193c03c864516522c3c55a8aef162e31240f1945101660dac20085791d0210c448f8b248da30394368838b00f21da49db876f0eca1db48fa825f29551b46072890728d601e4039864f1cc61dbc3b2876d0ed247d49db86d104be39bc68d48c38ed2230c48f46d1a76e192c326864f04be247c73786d12265241e8df80e5120e3124327807919c22c34559877928a24f3c57a4ce19cea0392624c64f16522ad458b8079161e13043be93cf00ed265618081ca920f31248df80e5120e106420a825f2711241e0ae80e51ede076c3bd88950c9e01e403a80611e02479496c890702660efc4ca8ceb26ca33827b7c0e502ba46fc7b7499d86ea26727b7c0791cea337c68d81330efa3c0603092d9077e3e7a73ac07900e6193c731825f272239be899911f089e449a3efc04b0fbd0b4e2bd82d29caf1d943af83eb0e861cfc2cb86a09ca71d943af873f0e861644350425584aa0e4c8e683689c3f025462e4985868626126dcc033005e3f5a6bfc77b080d33be1b588f298931dbc3b2876d0ed247d25c4cc49171103be3bd80ee99bb00946c24cc38bd6011c64ec025241d31ee105842898ef45ec196910098bb18bc1434c5b9a3634743438cc098ab39d48c18edc98a705247f04c51800a082c9864c4f8bfe110a624d3f902322c7a61ac7650ebe1a6439f46d1986a1b4425e8d02932b04d40998cdc8b73089c2dc48f3a37e23cc480c227132923ce4808077071623ca5b7c3c107aa0f5c5b740e1836e0382622c2c7059a0f941434c43826a210a128c39304a20da261bc38b07022bd24b2c67312c922560fc81f5058d1c1e8c2916d090646520c3c3d514624aec0c346d18efa078c2d287650ebe191435586d11126222444a88650f9a207c95884070aba0efc383874328c530d625e8cfc936b270c25d89b498670f5c8f5417d83aa0f5451892bb02f930be0ea83d525e228c2600c3d507822d425cec3d507ae2d7a5acc62d08ed293e0f18b3892d7287c2608a169023016422346ef8c5e0a0a1d3c0950399057607b865102ba510407b815d0ca20e9ca2288110c9e514c3774965a92e147a377c6ef1025241e326864f01ca40c43b492871cde14dc05b81b701cd230e1c982551b72050ca4b836890274fc482146efa65a084a1d3d2fb1021057607b82eb02b90d1e0ee8385180105be3b98577256505a61c58a4e82bb204432880f702ba51d40b483d300ed05a63278c9b097a241a0aec8c30c9e204432880f70eca1d7c0b7877b03b60e2c3778347080e05a440e8815148e204c4068971193225cc5ad92870b2e2b5c34c8cab0e8205741f48c82868f0f4c5a6859518dd05a61c581db0ef6101c40c8815100a20344b28595194631bc44688050f6603dc08b81690d120d1c0a68c7b0d9a0a2c0d48751074e320c1f494b692cb192c32780f716aa2d6c5ab81e9259a33bc2c3847316b211945a68117068e02141458faa8ddf05bc07b86ef12d60efc1e983c3173a290c4b281e50b2e496a5cec7650ebe523c5a6496b8716193c3b292e3105a15844b48b5512d6325c56b92868ddf03dc0b7864f0dde0f4c1e18b9c92cb25944b19286973b193c37783bf169a2e7463681db0ef615c4a5092b2973b3194a5b8c668ddf0e2c971882d0ae232522cac595259905be07b81d10ef60e2c1ec8407103a1f0c61786ef148e25c44b9816f250d291e2c892cc82df0f64325864f0eca291c2ae856d1956137c0b78b9c8ddf4bec1c5877b0dde328a617c38b01ee0f64527c57925c5290e484890b250d230e325864f1022194407b88c3287e290c5ae81e50c2e190ca2a931e948732c40ed80a728ea193c64d84bd148529260db93ec9187192c32788110ca2230c3218a4928ca32745af861703ca324c25d931e9493230c408865101ee1dcc52481db07b6511c40b886f149e4bec3b28b5b12e225cc31c928715ae32ac2b58cda949f03dc1ed88110ca24bec651863923752926a2580f69187204432888c325f6074407b8caf07b2511c40e87c30b06291e9d88c6e8f8f0e2c3e348c38ca2193c07b88c3193a0e2c1ec882c91871de40e880f70af65122408c65101ee230c4fb40a58af60294523881105521f0c93249f785f2507a461c65113ee230a523c3e3014a47149c14a43a45a01da461c0f705d603dc326864f152a1da452488c311824a1c0ed8a4f288e205c4378819109a0f6c52193e90c2e18e4a3b91bb1e022914a4e8a4694930be407b49f781ee0be461780f70ca22a543278a4313ee508451e838b28cd27de1c581db0ef623044619287147a0f4c203881d0f86292496e89f69493044405393b102fa15742b6857f02aa29247658a44985f0bac07b45bba65616ea54ac2eb05f22932209ca07152a104c53f4c2b98da104c6344c2593f229642098a54969f2d3c63c841318ed308e2728e76980b04bc1b445f38dd215bc0ad85f298031a1c3bc8fbe973b11dc2a946ef87b2044c2bf86ee96d74f94368405180a205125a4c111022e2daa5a2c58509be4dd2582c67129350a6e84c829a95b74d9c8154ad78b1a52b2517c37b200d05a609986ad26ed03de07b861502d125261ea92b8923f1da411391f90286398ca4b853882d305a4a018651284d15d697d8ba282d319445a4857528561934327864b0ca219143b481dd15b6247ca1b949d15ae25240358387026a05a24a4cb911736)) (q (ReplayFast.packedGroup 6 0x74432787650f8e48f440e87c3107a09541f8800b027207e40fd88cf118223141de811102aa2502005c41b0016105400d85e311aa048c34f851e8273074491e8819100a1f1c3b9864d0c961da409c85e70d0e044462183450be60bfc46881a30d4a308c54848d1951e2d1454c425582ba234412a894983f207d416148d18016006c2f188c702461a7c8f042558ed2192c326864f0ee61f1c46885ab03a248f440a881d0f86179c4a48a5b0d0e04446218255034625445374a5b8ee619143b48a5914a6068c9c586ab14b52526326864b0bce074491e8819100a1f1c3b987650ed204e43438111188609541a285f303460bfc9ad8a988273193432585e7111a21343b48a590346296c09c91eb061a2942468ca5711a22a0c62185e703462a122b3c0b71cea3f5c0c081d1021e1934325876911c62394530877b1afe04446218819103a2a7c40287c30bce068c3528f01152e0d144a482ff18462a920d1c5670b95060608780b70ebe1da447084a703023974549836b00ee46fc1f08a9d07e24a1c18681a306c92a7605b864f12aa12fc9a64a93816e129c3bb818100ee0bcc30b8ce11921060605b8fd7016e129c1ee877711be23840e8810f0ebe1da4203881d0f864a1c03b811118862a748ec85c30aba06040db815b0a6a1394551495595160bcc64d44a799622aaa031c3850d5604d40314255810a1a947ea410f8c9e02dc3b2810f04aa32b405b864f0eca043c12a8c8f0ef6480c657838503b247441798c5319524d545ad8c99103220743e381110f6620f465185f31956136425380cf01a2052c0be44a78c8a129c252842f08c61b42111c04b0445095605b864f0eca043c4aa825494e31de406b817926e12556265909884ab078c03b8c7b16ba32c42bd877507c204441bf8187019e4922087cfd7021e2a9c4f6877b155229745028def1cea35fc3438c4302221f1c40c881d153617cc54988050f862a841a284d905fe2544538817112a9043e7eb81e304aa275c4ef89f113ca4e3440e8865097a043a12ace750efa101c40e886504aa4ce48c18b432821095612a8076995f0bcc657519180ce053a8b5c58125d92d0e3b991f093fb0f541e089fc95e30bcc5784a4d80ee2a2c5268aab16862a8a4b9c97311b532a61798caf232232a2405ca4b15122aa452e8fd726aa202c40e8a93107a441c8b58aa092e70bcc4b848dd91ba0bcc4b9520385e631ba8f5d36b22ce133c3408e76a3a302bc0568c98a377323c55341878222061a15ad1bb16be2d545a68b5307ae019c15a51bb8ef647145ce91bb146147166398c6b18d2019ca1251bb903220743d987c3115146a62c88401250d4646343877303be0e049c68d6322cd460e25e8a8ca3030784a0450999fbe42628b5c1670b1a156284cc1e105e64b1c5ce8b4d27e631ca815c1e105e64b1c815938d0782321a815cc67078e31ca539c1e325ca078c9638a7314c20f1c5294a73a58e4e341e08a72990b0bcc97a83c1190925de2da8aab268e078c3be94788b7b15dc96442558b6a2aac12a81e30efa4e3440e8865268e16f2470c97711c12d761798b5c99630bcc6585019a06209827efc38b05e651b2084c10909dd293e03b8a5d14aa28f452b8a5b0ef2293a7ebcfd706fe0e044f74fd780ee0e2c4ef4fc9a2e646042288ee29d031ab47404fbf9cea444a7d5d2bb1afd3dbe1ee8f218d5a0ddc0774f018d0e1a2454b470d83c21c32740c77b26511c363bc84cd0e1931f61798077191e4c645ae94a718f939d673a83d707ba27e273aca0907aa2982737c2f303be35fc55883dd15e125de17989769cc306d42e44e5d85e625d2477c2f311dd22a60e881112605035e3bc8067099a22a40d780d699c3019c4204cad85e62bb2647c2f3195931ee1798aee98a7314c1798b9d18dd314e52e83d5140931263b494b11b792c3673f845320791f761ee81688edb1dbc3b2876d0ed247d43ee49b5935a032c74c82d11d1926b679082d11e6125961c9876918ba473418682508fbb193c62780b702ba26b43ee89651cc226d23eec2390512095c12d8965072639841a487dc935b193c627815d18aa31ec4d64afb9dba314c89949ad8c9e02dc0ae89ad236626d648f9132935b193c62782390512095c1c9834923661f767c291971dba410c8bf907b004217ac2fa82050fba4a8a4b2ca7f13fe29e453e8a55026a1de41c28842920f398472e47c9991e0bcc53e45b98cd21f22200c7650ebe52a212acaa7155615ec50340b782ba100407280b70b724bec12a45b98ed207dc0fd830f94920da212ac76902ba039420080b70c9e01e403a8f35016a4edc5ac88c3120e4a1c8e0830f04aa16e248fc38b28d502de48f92fb016d247e3b787650eda1da48fa8894816f02dc03c864f00ea109c79a80b516b2230c1c991bf223e11ec89540b780f2193c03a8f3514923b6405a93b716b202dc4618907936a12f426389ac918745b47c28487230902de325864d250e02dc271811f12ca042a200d2fb08011b463b2876928b51006072807900e6193c731864b0c9a241c36888c3156a45fc2008b0d162a10c4591440181ca01e432786d108022ad45598c3701ca01e4327864d0c9601cc73189070da2100446181e3156a1de448f8ab2956b514458684bb16292ace12f9132923f19141c08afb15ee2ce457144018da20394483864b0c9a) (ReplayFast.packedGroup 6 0x6c0aa8277240632bc3bd80170c9e191434391d105e64d541eb8c831932207440b86eb107a21bc8d787130912129213bc01b0996006c0aa801703b25024434881f071640aa0aac0b702a9006e00b800b0c9e02dc7eb801b021e3f5c13b87650c8a0ad45548a4b1512202c9aa80b308c61e4c40e42b58ef629ca13bca5d14c2295c52983c71059006e8dd897700ed005e0ae800b112a193c326864b016e1d943b4816507ca4cd413b83b9059a03f4a4b88810416378c00b801b15e231ec47784130d0e0ad44798f5f226212348a1401b93e23f5c4f589ed13de277c343853c802f193c00d801703030bcca064017816e006c0aa8017070a057400583e502ca1d941dc8881112a02dc179818118660f5c15a933911b90606005815d07ca225463f897b0acd005e0ae800b07ca0b341058765266a09dc44a864d0c961da400b4155a376132c253941d00ed006e32780b70036043e30b93c6803702dc327815d00161d941f2933501fa192c32681650772525c6f1801b1fae0bfc44a880b03ba50244308809257e4ce408783d711ca159c535410f801605741f28895016e231c2b38a5080374d1c526400b8c2e002a00bd2030b760ad42b388f3200e0bcc632400b82ba002c3208895021e005c00d8c7b0f8e23bc20991a902aa068c0ac8fdf05e606042bf8aea82ab043c00d88ef02ba002c32088950c9a192c3e385e7082631ec3b2875f07ce159c93f8743237e19cc2ae83b902aa06063bd80a1185d006e00b810f02ba002c32088950302121421b801b0bc646a41c281d905e61dec5a98c012816101c96191908bc70bcc485401b8016043c00b8485086e0e140ec877b07aa006c6bf443782ba190444a85bb235210da2ddc2f312c112160ae800b0c82192c0c08c51002e043c44a864f016e23845ae807723520444042842701423bfc77a849b090a3bf477b858708e5060600b810f02ba002c32088950c9a192c3b483e7059a0b247298c35084a082c13b85e3010a25944798567030210dc1798b4f281620da21bc85d010a10941798c2a830302145ae8077171202847784017821e193c00b8c7b0be61f1c0c081a308260f247ef82f315da4d3c573441385e62b8a0c0c10f002e1f1c0e988ef18f605740058641112a1934325876507ce0ad42b3927f237e179c33990f9082610dc1939112802f043c0c08fdf0b76005c1df810f0c9e1db41798b5b16aa4d3c5a9476d821e06044208842802f05740058641112a193c326864b016e1d943b4927f0592317400b91f70bce2c143b64843908621761798b4c9087480c32782f318d631a453893648b7705740058641112a1934325876907ce0b34164820b04ee33bc08782f30b76002c08781d9030205741f384130c8222543278b5b12162d545218567086e131461a9007169116ee005810f03b206044208412886f057400583e70c822254326864b056a179c61a94b488270574320875f0eca0f9c3a1855d24fe1a042dd92028303043c0ae800b0c82193c32580b70ed246ec265818118a2104c1b591bf044e398c03e8cb50ed9104e64280768303043c327815d016e23840058641112a0f9c2b38c7c821f05740058641112a02dc7eb810f0302275c45a89ef13be46a46f783d51afe279c42e88188303043c0c080b702ba002c3208fd7112a076c21b8413108622e44fe8d7f23522064501885d911a52ea421c1db0c82210c1df87650ebe1dec6bf885d10321574446873d0d021b3a421c1110c821d943af87430b2202141ea8fd28827043c0ae800b0c82192c0c08c51112a02dc47091a9010a109c209443783b6193c03b89f9147a295c4638a5323520f140ac877b080e296440e81130f8620f44a0410f816e3f5c327810f13da275c4f289df13c60f549a7410f830202dc7eb864f086e043c5028a0113fe27f49b2410f816e193c7eb8181086e043c420c15d0016190444a864f0c9a1d943af87690ef6210c420885d025e01842ae876d0e7a2c149748417250d10de52e89f914aa295c52983c526c9060605b815d001619047eb88950c9e1d943af83e724fe1d0c16682c90aba082c0c08e530b2203f421485e30ce6021415a85670772055421b89d713de277c3bd9023185d10de3af87650e8616442098c25086e280c4fd8117106d10de08890231de106060ae800b0c821d7c3b283e70e86157405b818113da275c4f7843713bd06060ae800b0c821d7c3b283e70e86157493f80b71fae2254327864d0c96043c0c0877b10ba281445c8a0113fe159c260900713f506063228769118e293c58285e6821f46ec503895500ee29fc1ea93648017002c0878c7b05e62bc45718fdf030239ba402cd6326d91f1e1798ab08be70bcc57441a385e62b92087c0b70016275c4f883dd1bde27bc3b988b3116a043c326864b0ed2277c7eb938d0d0e206440b888d10de179c9b691670ea227a48d781a30b02279a2b3c64d0c9605743b482cd05920ad4105827712010ad6326864b02ba0b34164820b04ee25942f3400b801602dc15a8b5d07160bcc5af825516990d1662c8818856b281c50489f91fae09569aa81819032223434386ce82733d5c0658eb88017060409c87730016193c179838b0c2e471415a80cb108104e60c0800b07160bcc3bd8c73173a28c400dc819103a1ecc3e18841019622a2005c181021e02dc2b38e751fae))) (q (q (ReplayFast.packedGroup 6 0x475c6d6c0bb09922a822a9c5531c1a140c6d6455389f2154a6d5c4b109661da40e285388aab12c425987650382156a2a9c4fd1b55034e25884b30eca034a185c5530aaa1d94185446f82e211ba7efcd951c1212046c84d5f9abe1dc2780c9b30992236a695c5ab0b5234aa537c78314dd39862d585a71e0129be2c38e6114dd3f3623f8e169b2b124c23d8d949a07340c3428d048da31b442584de98df21bf42f34dd78c9e475a6e3cdd71b8e0b446f44fc787162daa7cbc5030a02384a5b5c757034e06c43a78b6a9a57347c69586851a5920ae02384d3105610d27c0c5ab0b5216946948d1109923bb454d4d079a0e13245474097812e11e27bfc757034e06c43a791e29edb1da425485389ebf3cdc78b91cf024a14e407f85fb0cfe179a79bc0090032049278bc5f90d7a179a786c7810cc13c0669886851a65367e24a84991b3d3bfe061801c9dfb1e1c2e14ef787ba4cba77ac5011b613bc631485e69b43125c6d046238b56169c047862308d13ad62d585a70b5216946a384391a5d3a0e24c8d9a860b19a419683049cdf142c93944d38b4e16a433384d29cbb124471c466b8f12170a183c66b060d395e15e87ee84d70a941cd82d104d5364e2f88d929ca700fc1094e1f83c64f42707c6951b7937f61fd86bb0ee137e604c8e0e9963017c6584d8b8c12179a6bfc7890c9e17240dc84b69ac73c5c150828b1e6d33be8d8823699c3028ca034cb18c0e111a657d239041132b6035806913bd32a6360853698fb19448ed8c7d05c1326e2ec861a993317bc9cb40bd801a02f411a91da990703f46418476991f19e433a8770990b38c407e8c83817a0b8a63fc507084931f605e828498f73a6c2fd881100be476a639c25b041931c6337866d0ee131ae1ed840898d301945914c658f0a482a16dc0b305b531666fe8df90399314e324821724bd314635b86b50bcd30a620581af10321ecc6144c2b870e30aa06ec1df01b9310e89c914109f2447a61ac6b9186710e49008c2f838a12da06ed36f01b930ae03282fb231e4b0c90f4c2983b249aa612c60f238d308e23684b88e7b1dfc39e4b9d8716487a5c4cf971ff12d7e00a847896bb37dc6c584931be92d6e296805d80ba11225aac6b90a6d263e05c898e969f180c3b84b43996e2d0a32dc0e305ca196c6274421a70e0074210805305c92d26004801100fd2d160ef840896870f0467848b5916a433202ac5db1021013e03f804f00aa12da02cc44900b2475a582c03d084d2bc61eb87770a4a4d52576c63108e52ba62cb874495cb182c8e345bb83c616ea56bc7650eb61982558c609238d2aae1cb83649547175c99b883d0ff12a7e30691c6953b150c8dc48e58f0e4762036c0cb054223940364a9783da08fc0228a93a792080a539c1b923b528c620b8a308d5317bc3544a718d7a52e2537c6f5279929ae1bd92be94b71af4a414a578c924c9a038c5eb00e1294637c8ad6949f1bd497b4a4d8d8a3ad23c6c6070f19290e1f49310837b06ec0de498786da4eca04ec5b3013907be4c381ee946317fc2f34a099dc227ee4fd8491093211fc7b64a07a2ee3e34243918a940312742478f5692ab02cc05382b68c0325543008f89052a4112485d1ad121527f6316847293f727ec240849322d127ee7ba847b1f01242e4858f07052e3ca2485c2af121527c68b689e9893a3e124f2c009002202024cec0551cc504ae01a812a92f7014c46849778eca1da429c81bf0aad2596787847b1e19240624b849d21952186430890092c30e24594460192aa4282118c601046125564aa8297260d2556787829d2005254655b838b1749242e14e82b11ff921864309005053a3c42480d0a51f1e0a5482548f5893211fc7be48f39ed240bc14a909691df07e40fa82c491cb483410148e19f8e3f4427c8fcc91bb092c74348d18c0208ca463c8c70a0613ec89d48c7a24a13f488e48b98cd21a4245ad0ef0a063eea456c6670d2122a6755905f047e4042453d0d5219a1144755485d90ba437a450c1d71159227602288a091233aec814823f20d920261e28808910f49e45d14861852e46f242eceab08aa433233ecfa3029240a2018c0310a064842084c67d0211210e3ce820290833a0c1518f8905423a0a416d00f055e3d12405c82d101520de23f8491219120b68d6908905264052405d081218a0a5c806480982b208723efcc2911222b7a3e3c1db07161e4e35580ee8edb1da42ff949b189d19160ed88fc8be74d0456945e382b6159445345bd81e236122ddd2e5243d159e0e8817e894f267447f44a587160ddc47a448983c612163be92e682db4a2c0b69268886f15ac08744138dd605641a9d4590e2d0d462fa87de856b0bcc6344277890e44a2128c3eb244d060640a880d03020d42105c779245622720d4c4511ee1068e1a9818183520e920aac58b0e79041e342857318e1005e7bf8107110e128424e91688017005c005875f25fd043e3bb83c722064bcc9c140178cba1d7c0ae800b0eca1da400b83eb24fe1d0c16682c91cae165c6e0820b0ce610b49888e1f18ba004c0948195036e09441b280b7a37e4e2200dca570982295200bc64f016e005c00d810f15e231ec20981a30796055430b8ab482ab1dcc7ef82f303be35fc2de8aec821f27c47eb89ed13de277c087877307ae15dc0f192c91afd006e327801b0302) (ReplayFast.packedGroup 6 0x26cc6858dbd161614ac2208de90bce11ac8eb81c90ee2168c2d286f30f0a34743428d1a961736f425884b708d6071465485e690fb05fc0828aa709b221f421289739c22113c70e487d82fe041455384e509b2106c2d2844112e611ac212887d0bcd25ce553817f020a13642128747154e11040bf852b020a106c2d185a51ac2193c8eb80bb1bce25cc6f4876b0ee12c162fd93bd14092a9e2d485a5154d05fe2d485a502fe2a9e6888f810bf611249de8a67800610a4502ce1108aa35f24dfc1bf038a359c2ad417f820a134c0bf8769128b1d94254852fa6f614d20bfc4d30882105c08285a502fe07148eb852f0a9637a400489b30852146443ec9c9083e3842297c4d302fe14bc2d181c70ee204140e291d708d6110420b91ef1c7e169443e87850f02316a43ec5a3038e1dc443e85e7037e04140d385a50ed610949db89451cf603843c284c9154e299c5548f6f140921f600484290ed7197c2f6ce5d1c2105fe2698441082e04142d285350ec61af40a091d708d6179c4d984d3088214d435e9277020a11b4235876302821ae43b5841723de38fc2d28f170012274c4cd84290992236c0bf81670a9a14644e48f5f0aa505fe0fd85a3034e16940e683bd03ca269c48c83c51e4105060e084ab0ab504162d585a70b521694082817f1a8e34bc2698eb51a2a17b46d681408bdb16940bf85a71b9105062d2817f0b4e04142d48d470b5634bc26984410282273c4e891d70bda14d43ae86bd1616179a2f6c5a70b4a27444e785a91a8e16ac6978441238e168c0e3852f0f021dc2269c5330a6207143b484b6828316942d3817f139e16ac69785a91a8e27440828e3f1aaa26fc0a08eb5189230bc29941419c7e04140bf85a70b4a35544df81411aa61a1c66a41418b4a05fc2d385a91a8e041435c85350282043428f85a50b4e34549db84c901c22a820a0c17f0b4e169408285a91a8e1ae4593853502821b2468a84f323de33b471f8e2f1b62199c269883f10fa485470885ed08aa1a3c6be836f006a020412f8dfa937f169c2d285a91a8e350c3428d530d7214c475a8e2f09f213f47088b051b6105fe0bf89bf037b16a42d38d4b0f12169c2d492c5037a2a642648d0e8a8b239435c8544937f04144df894d929a14d2589d323080d26fe0bf875d0ed21ae42e192c525fe47642ae81b91626475c4df4b13820a1d748ec81b70a66105c36086bd0ed214b4585c6290cc126fe2d585a7035a069c3a78b7f150e2c4c6988d3307160f7449cd37f2576101a296cb5f0bcd05fe0828e3f0b4e1d3c26d92dd0f064b148ec81b702fe47bc5bb8535082e1da435e86b90d8224e421c84250a5a26fc6748a91163a3514148c375052126fe2a98f372536198249cc5ab0b4e34845bf8b1319c634c4423c1130a0b0dd45b5417f8372041471f85ab0b4e16a46938d3b153213246879235010a11647f241058b4e16a461a817f020a352c26d92dd0f0634ec2758b8b258a040454c8b21022602846c04105986a05fc0828789037b16a42d385c3258a4bfc2ae8a9917162c841ee81bd0f7a205c86d861717cd06f60d6937e82ff30d40828e3f0b56169c6558439037a34840bf8d330d16331a0bfc5a70b56041471f8c35161632ac21c81bd1a4226fc29584cf0836168c0d681a725ba1e0c8e38b7f0b864b148ec855d150e06ec3b88b13014227f4089817f1b2a1efc4238504837b041471f8c35195610e42d585a7037a34cc26dc783127106f62d581051c7e30d45858cab0872169c9b08b7f07ba172c0f48a870372136c4df852b083606b43a780a10b0608743c4928705e606f49548c9699572ddc2e593610b56169c0d681a7036e06e40f4853716aa1d743b485c3127212dc2ae8d331a622c4c5bf8a8707ba0e2c7d5937e96ef16ac2d38b77036e06e40f3853716aa1da425b8d211a622c4c25a8b7e96ef23948ec875d0ebe1e0c29b8c2f19552c2e2e585ab0b4e16a40db81b924fa349c21d8657096d041661a8789020a30d46af85c3258a4bfc8ec89390aba06ec4d88b0b0c9e475c25b84c90b46323c20d85a70b52236454c852b088248943b849b18b56169c0d6874f19fe34645bb8a7b0c9e0f7405091d7043a37e417980ab1919041661a878925fe04142cf85c2820b169c61a878923b206ec97f841b0b56168c2d481051a1e33fc4d8852d0d72193c5588770820b169c71f8c351abe041481184c915212c2e2d585a709922a1a296c5a71a12345c5bb8b0b096b044c7e341058b464b140f4875f0ec21e1c3c185c5020a32ac2cf84eb09de12d425b85df0a5a43d40e64d5f8372172a655c5ab0b4e39846904c358b56169c2d28d2f186a34546d68ff90b4e16942d48d47195614ac2d58d2f088230d468a89cf083638fc8eb84c91542357c2f386291cba3844815d3b701c9408e279841f200f10947084d5f8b4e169468a85a91a8e168c26d8679200e350c2128d53083e1e146af50078b4e16942d48d4709b6350c2d186851aaa35843c08c8e9ff3169c2d28dc98b56193c6974cab8b4a169c61a8d150b5634bc91a85a50b4e16ac6d68d2e986b16942d389cf0b5634bc2d48d4708363ad465a92db19da32ac61a8d4309ba312425884b7038a024c0618ca908f2007411b86290846185c5f682171b8612446e44c359c7e16ac2d385a51a5e16a46a3864f186a354c3448cd49c1b)) (q (ReplayFast.packedGroup 6 0x251426941059c7e04140bf847123b206e421a81cb08de375a0e5c43502fe11c48ec81bb037206dc08285c30b0a4b140e585a309c2139646a88d3062e139c3b48dbd09ca14d2273cde90ee2475c35e846b0bcd138621a817f08e247640dc81050b8616142c3855d25fe072c26484e709be138468644e796e6138621c923489bf1d4c0d6874f07ba4dfc3e188a30e2e12d631b91dc886b05fc08284710b8616142c3855d25fe4b142d581ad0e9e10d46928b7b15060f7405084c9043a33ec17d861717b510d60bf847123b206dc08285c30b0e157497f92c5039638fc2d58435196a2d5426f84e11a722e1425a8b1889c316ac0d681a70e9e1a145c18b1719ce0f741ba8938886b38fc082817f08e2170c21a91d9037606dc0da8587258a072c2d585a3082e138426f84c91a0649f42738de90ab6139429584ec89cf271434289c689c305fc23891d9037604142e185850396168c35c85450a92139c8fa84e089db4a1c3b844e788b21092270ce3f020a05fc23885c308b610d62a387e9256a10d226fca8d0d0a2a2a259c75f0eba30ca18bc5db0bba110458541cb82fe1e240bf81051c7e16ac2d485c3258a161c2c281cb1a562a14264861319f9072e0bf81050b86161496281cb0b520c5c69f86131a0d0c5e0bf91d9037204142e185851c7e0c5c3f48dd688b736547e68e08862f109422d84590965072e0bf81051c7e16ac2d481cb062e1a1423885c323b2161c0dc8d2d08de475a238c78902fd11be22d87e888770d4c68f431782fe041418b83538b0a19aa18bc10502fe1e242d481ad034e1d3c2e192c525fe15742c38a8f170e35040508b1b07ba0e2ca5241cb8d9205fc0828e3f0ebe170c2c385850c9e34aa0bfc1051c7e0c5c27381cb0fd2375c2d485a5062e05fc2378439139610ec1a9841b039613cc71f85a3039212bc23884ed0cea3344344868b1bb21ffc6a74471820a05fc18b8353083602ec23881cb08de139c22e8d7d01a222d2237c3171c7e041427381cb0fd211b632784b086a738fc08284e703961fa418b85551c7e041427381cb0fd20c5c0bf85a90b4a105c21c843b139637a40a08dd68397139c18b817f020a38fc2d485a508da137c20b84390876272c69e8de90a32147c0a0855d0b1616340868d4f171a11bc23584a90bce072c33f8c510c4635320e5c5a50b522c8c08687530b4606b40d3874f05fe072c67b83f9061a3344675868707c20dbc6ec83530dbe4822237c5a90b4a272c0d3846f23ae33dc3b48dbd2912072a26fc46d062e16a42d284d31a7a05fc18b84e708c2147c91a80350176030c30b807a88db139c18b817f020a168c2d485a5083620a4230882b139634f427084df1b7a12c425b846d0aa2151c0dc81c92186148a414c41b09ce0c5c0bf81050b52169421c843b139634f426f8dbd0bce11ac8eb80bb08e2117430b8be918d235dc23d8d7289cf0c5c0bf81050b52169420a84e7105220cc21c843d139634f427084df084600746de846d017e475a419c4150b52169441589cb1a7a138426f84230a0e36f406984b708da3bfa415c4e509b22724585482989ce05fc2268e3f0b5616a422f84591afa38bc4158e1c8c471a1c66844e79c7e041418b845b02fe1164258864f062d11c62d485a511b62a6c21c84e51615116e279842d007a3bd471a8547086b36c427e8e2e862f05fc22d8611062e05fc22c85ab0b4a04142d48d291382270c22d8471089a37a427384e50bce38746be8e23008e10d441488330c4611fc6ea862b1c71139e2ad81bf08b214ca238c3170b5616944e189c10b5234a40bf810508e2348c211845910f911c618b84f308b616ac2d289c3138216a4694817f020a38fc273861127ae11c2308c5a90b4a16ac694927d0c22038458a8bdd151201946be44e782fe0c5c22c845b0b5616942d48d290a6603845448d7d019a366a238c4e709ca151c2f38471003a00f477a8e34862f116c2d285ab02fe041471f84610bf60c5c6918fdf0fd3384427c84ff1c5e151c71a455397ba186469a43178b4a16ac4e089c31bd216a469481a70192136428c851f1cf633942ae858b021a2e0469b831708de33cc0e585058602332218bc5ab0b4a162c69b89c1138637a42d48d291cf62e04086855d0192339426c81a701fa153428284770bbe154c0038cc9062e0ef44ca8cf28aa716ac2d289c3138216a469491cf0a6a1ae466486871a6914162d285ab1382270c6f485a91a5239ec00287e888b716ac2d289c3138216a4694817f020a116c28284d90a3e00d422e887c8a0b38fc082817f08b616ac2d289c3138216a469485a31a46493c52d85050a6614c42a981bf036e071c09e8f170ab611c486145058b4a16ac0828d231c7e05fc22d8505006a3bd458e8e348a0b38fc082817f0b561694691845b14b616a46948cb519ca13944e189c1154e06fc8e78b1516423e5c2ac84710bce183c2828d3494b716ac2d289c313821bd46f48d370c1e296a590c10502fe116c58ec5471fbd2a9e71f85a90b4a16ac6948b551a6a1a24664445b8b5616944e189c10b5234a422d803910fa10b252dc6851a6921f626c8a5b26c614cc3b186c1037e473c2f384710ab505fe2d585a502fe340443e8a6792e64edc70e84531af921f62fd85a50b5605fc68084472062299a0bfc1051c7e168c2d2817f08362a9c26c84e510fa) (q (ReplayFast.packedGroup 6 0x41406986710306168c21a84a909a5034e0c181bd0616034c0cc816b020a168c0d8874f0b4a05040fc81fb13921364288858b0b1a0324269817f133610e478089b3017628148eb80610a9a152c1de88fd13560dd47cf430b8836106420b86d0828336f418b8b0b1bd2179c23591d7039205043b841bd81a6060c0cc816b020a169c2d289d11a86273c28484d30872110468a8dbd23ba0b9c70640d38306066408285a70b46169406989cf037a0c2c22084a9086a0b9c8ee430b83060414185867109a50c2e2d381990b4a034c4e889cf030605ac6a18dbd096e07140de810509a632a428682e708e106f60cc85a50b4e034c4e789d1030604140de8dab096219c46de41bd8332034c2d3816b0b4a350c08287570e9e06f434c869719aa35546a98d89164d06f60cc80d30b4a169c4e789d11b7a169406981990b4e060c21c8e0d1a29034e0c1819902d604142d281bd0616034c33884d90a5627241a684b523ad0d363298a30837b060c0cc816b020a168c2d281bd0382072425684ab18e212d43b1855709b2272427341bd88d6060c0cc81050b4a11bc0de87650cde1bd425b8439069a07e40fb8f0113aa4b5c4b88f351232160c6e3434d8832179a0dec18308de10640cc816b020a168c2d2834d037a10e425b897709b215444e4836e837b168c0828183069a11bc23584190bce06640b585a50012272421481bc869b19c42ab81bf03863db463841bd830604142d184d90aae06fc0e18f6d18e21dc435c851b021a060c237846b083206642d285e713a63f1c47e4183833205ac08285a70b5216946a389cd139634f40c181bd1a9e1a6437a8dbd069a11ac2f384e50bf612da272c5a50b5206644e689cb02d634f408281bd1a9e1a642d38d4703061bd46de834d08d6179c2d181c91d2506f60c1816b033216942d48d3d0b4e351c08281bd171a27344e58a5102ce0dbc38286090d3d0dbe6f485e708d615620dec705030606642d285a902e60dbc0de83f10b06380a26fd381005e03c48f441bd8b4a16a408281990b4e351c382864f02e606f40c189cb139a4bbc90b846b18a21a7a0c1c16b033216942d48d3d0b4e351c2c5858d1a9e2e340c1836f87c233420c1c105033205ac2d285a91a7a169c6a3858b0b1a193c0de8b8d1a9e14442ae89cb0d021d4c0d681a70e9e1c5445187c326fe060c54d8493093212047768e171c1217ec17341bd8b5216945c68d4f0b4e351c2d1866d18e2334490b83e107e235720ccc5c303320dbc2c284db03790dbe0cc816b0b520dbc9628a8e86df041432785a902d606642d38d3b0b86161c2d180c71a0e137c1b78c7089bf184c34e41998332031c2e1855d23b24bfc0db81b909ca4bac26f858509b626c226fd1d9036e06e497584e525fe06642e1855d02d6169c5b98d090b0e137c68644e5899206662e181050b4e066428485110b0a47bc26992c514ca10e44f58a7b06ea28147348dfa833305ac2d385a323b24b140db81b903761394548416b82d6170c0cc81050e6a47721b7c1bb23b1072e33786711cf105ae0b5819986de1b2427986a5020905ae2d485a50396169c6a3810506de1b24279855502d6163c5c6873519a204640428db3093236020b5c5a70b4a16a46a386f51396273427985a302d611ac0cc8b8d0afe380c287937519ee0f24668450f89e61b4a0ccc6f502ce3b6c338850f0bce36f40cc81b903762d3c25b4555820a1ce439b854f9b3e3684720416b82d619c418544af82e21c041dc436f895e072c2d485a51646072c2578dd90b4e16942d48d47020a153c5c68cd1022e15546a78edb0a1e35641b745558b5212bc2d281cb19a20f5c38285a9095e16940e581051bb2334408b854f171a169c6a384f30d46193c2d1866f0ce231c473c8d59032635721b7c5a90b4a272c4e685a71a8e168c37a8e0f1bfa1dc467586d706de369a2a7c11302e616a42d289cb139a169c6a384f30ea6168c0d681a70e9e15546a786f51c1e3344042837f1ab2369c36b8770895f072c08286810ea6169c0d681a70e9e16a425785c325fe184c2a7418786fe061a2aac681033d153e6a48b25171e161c0cf8d50895f072c27984af084a3edc08286810ea606b40d3874f0b52170c2c3854f16ea2c24689819f87ba067a2a7cb0512e513b62fd93bc895f072c2d385a91a1e4b142648a988397072c0dc81c5017612bc27691d90b4e16945508d530a72132468a45398d724802276c4af0396071427981050b4e169436484ed0a7234544c992008a7312bc0e584ed0b4e16946d644eda6a6072a257c1cb037247640e584af096a1ae40e485a3020a31c427986a10209139e20c8b0a89c338d424b8d9a82831d8c2958140896b02ec0e481c50b461dc425a8417088210e42d28f011bd112d629c854f096112be0e581c50ed212bc29b447188e2384c2488e40833f16040cf916a88e3123c24a8e1688df195c22084b68397193c0e581050b46475c25b8435088212d420c8e390c5214b2173c4191de1072e27981050b46169432791d7096e10642358439088210940e58e39086a179c93b81f705ce11bc6e88dc308e225c41688de088e3170c2a38545271d11be3a981a70b4a107c24789b30b864b1497f858712ce233448989b905e63bda21acc710ce210d20e5c64f0922072a21ac66d038e14d20e5c4b7087213cc803417f8ed2) (ReplayFast.packedGroup 6 0x72e6ef8043025635c412180451bfe06f40d38dcf036236ec01281411b3106c61fc81bb0386086c9d383ee8257377c6ff81bd034e373c02183fb07fa04ac9ac8dbb04760a2c5c88bfb04be37d41ba8acc825706f4021876f03920a241608d8f1b7606c46ba802b0256012c70291d7249d06f615f93b483634f6c6dd8043039206ec1fe8ddf034e08ec0d88df51c16039c12f80cf141904ae6e78043034e08ec09541b1a7b6069c1fd83fd1c1606b46c780cf147e0dd44ee41ad839206ec07341a780860b446e740818f0a198201bc03704ba020207dc0fb006a04a20d1c1db03be27b20cfc819111a0e2c3bc948483330dcc10b905682ff00fc214416b85a205020b3c5ef10d622b20a0c087025704ac2e785cd027b0884136412b840a04ac3e785d30fca09b2095c7db0409049e1b883010d5a1bac093888926d9049e403880d034504163a5874909a2149c2a088531095034e34b85e6809317ec221403980720414093813d0092060c2e285c3036a1e1c09586710a1a1a72024c039027a3a140c1810501a61d4c2d581ad034e1d3c2d485850092059c5be4049820a049c01c813d0b0a10b400280d302824764024875d0eb6177c33884770a5d05060938105007204f42c2842d00120014212841501a6168c0da81b70376170493e81991bd238c42ad8671271e179c35c86250ee104f608284e1027a1cd40cc413d820a13843a781a7035a169c2d5875301a600e4340813c824f00e406981050d021d4c2d585a7035a069c3a7812709c2050409ecd33027a172a0a0c1050e6a17b209ec1e716fe07a4543855d07ba02840b5412780723a140e580d3020a1d4c2d581ad034e1d3c2d4813d0bb6012409381b702822df493e8b70828300e40c180d3020a1a043a985ab035a069c3a7814109b249f467d8d05033e2c1a0a0c0390306034c08286810ea616ac0d681a70e9e16a46968b11033e10ea09ec0391d0a060c06981050ea616ac0d681a70e9e16a409e866f0ce205fc5be81670b0a05020b3cd2d1a3e1a040b3417f820a19b4338894d007104f601c818301a6041434087530b5606b40d3874f0b5201240f38127027a26f44e3891511f213640cf89ba827b16a43a781a7035a16ac3a9810501a600e4093841b009206d40c18de90bce04f42c2817f08e1060e3c185870b8504f62d4874f034e06b42d58753020a034c01c8127009206ec34085a30d3a1e1c2e18547027a116c31287710d72347c6968167833e2c4209ec0390f0e079c0dd80d30b56168c2d48b7d0d724862093c04903ce06d434081270256161434e85451a3e34b4588819f16f904ae2ab875b0b85049e2c38126809347642e288e50e56161434e403981a604142d585a90b4a34a401c8b810256012421f8167162a16ac2d28d231702044c09e86dd0c322f7466480850706369a0b3c5ab0b4e169469785a91a521a040d681a70e9e13648f78ce5162a059c34c869714e2332469b8d35037e04441f086cb1d96224c2ae899082cf16942d589c11386179c2d48d290b4e34bc26c91ef19ca37a434087530e9e0dd40b38d350d962224445880710de29ac17f818302e214146794183938627046f4855b0aae49dc2ae858b077a34dc67983d10e29059e26c85a30d721b749538d5b037e479c316855a827b16ac2d28d231a6a16a469486810eae069c0d8874f285a0dac1ba8ce5261647e2024c5a50b56034c68081cb084a169406985ab1a0216a469485a71a5e041426c851123664edc070804916ce4a9a095c5ab0b4a034c0958a671a0104ae0698039020a04ac2d585a50b4e34bc2d48d291382270c0b38d23196a33945c086810eae069c0d8874f162a04f41ba942d1a69059e211887c827b16942d585a91a5232d46728b1506ea2e042d38d2f0d722d549b1813d1a46044c0b386dd1b4d059e01e81248257034c2d585a70b4a34bc4e189c100722e040b38de908c201842d48d29196a33940828b15030604ac35c8f7f1a6904ae2d585a5162a2e042d48d290b4e34bc2d1853726c606dc0e281c71a46044c5b58d350dba479c0958da683070dec1bc855282cf16ac2d285a91a5232d467285a71a5e1b043079363162a34d44238d22807300e42ed824e80730b9c01c85ab0b4a034c2d38d2f0306163c69b855d02ce270c4e085a91a52041434087530e9e37a42f386711bc647bc07e8ce5162a06f4928871119e6229440f81a70e9e0dd41e3840685cf169406985ab0b4e34bc0c1858f0b1a04142ef86a2849f16ac2d280d3020a169c69781830b1e163435141cb81a628149278972837b12642488d908073034c2d585a70b4a34bc0c1858d085a00e40028105084a270c4e086111bd206647188fdb1bc506667418e38830704140cc91d30b56169406985a71a5e16a46948753035a069c3a7854f0396059c4e189c102fe176436081828333041406985ab0b4e169469781cb02ce270c4e085a91a5211c40bf85d90332066c87f81e524fa4f1a0ccc7371b161a7a0c1c19d03061cdc67983e50c85060e31b8681033a39cc1df8737162a34dc389889b114a203440f83a5080e0bfc1b5837506ca33920bfcde905ce15620b5c24f0e29034e06984e08283155c0da85c481a7034c08281410a221daa0a0c0d3020a1cac3c286a481a704140cc818301a619c4336814102d626fc29a416b820a168c7fc84348283)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c7c2439ba30a124c7be431b8c820b1218ac7b10502024417243098f1a45c405591f908950b9e05c82e4859702ec6eb42b18d7214d2156c5cb0372475c31491dc853f0efc156829f1e290ab6156901505563d2a137c26f0562282c03589da856301a40338ab684df2e64516806515a509ae3629400841342b41958fbc83df09d432c41e783ce112a0decce11459066e318854b08f105e66fc80ab08e905ae2a58aec825708d4930805705c503b62a384ee81bf1444a43408b811638dc6cc84991c4d022e0768e01011600b406f8dbf0582394a06fc08b005a03b4700804307f206ec0e1812b0e6e0fbc1f88de50476366401580df0096011470d8d7b0a2e10ac2888196825738f409585ef01da38040de8dd302d60fe40bc8e330e760fbc6cc8de50512021c0f782e682f3366424b8e2682d703b4700804307f21d840dd83fd02e60fc41f6816b0b9238cc0bc8e37037a0b0439b8dd31b7e379471e812b05a215e463741799b3205ac2508e3282d703b470083f902e60fb414483f10e0a010c39d87391c6e38f42f48d9902d618ec43988770fca1f640bc8dbf057612b46e94179825647fa0b5c3f907fa188430f8dd327b23882095c3f907f612a2076c1bb03860efc0768daf032a04ac0bc8d988257066c0b583bf0ece0fe43b08b6102560f0c3a186411b0504ae0cd816b02560efc1fc83fd0e6a366471b82b11b06082416593d9091a3882104c08b005a04ac2889274833704ac0768daf064e4f4c6f8416b81da36bc1df83f90376070c6cc819502f205065b793a2825703b46d78e3d068204ac3b383bf0ec21cfc3a08705028236fc0768daf1c7a0d04045802d07f206ec0e18d99032a05e45b086a91c5a4ee42838df127760e6c6e9414181da36bc71e8341077e010c3b387610376070c1fe81410e7e4fac6e98d991bca0b440bc8195169905060768daf068204ae0768daf077e0fe40dd81c3274a3662076c08b005a4ad41fc83fb197637c40768e3d06520efc3b387610376070c71987410e1e32f41e2819b16d103b604591d30059037e1448043037a374c0b58de48117037c6d78d99011612ac71b841d0376070c0958e01032a03b40bc8df127a64ee471e851f1fca0d045b240ed895638dc04580df025638049f58dd3073603b2095c3f9104d03b606f8daf1b320fe40dd81c31c02065409540df895638dc04593eb1ba6010c1fc81bb03860ff410d831b1c0237c41cd8de505a2319c1948c0107ae38f40cd8735190d022e6cc84ab1c6e03b406f87371b7e022c6f883f904120cac1f88daf03260502104cdbf095638dc07681bd1ba60a542f8803304121f4c3fe81bd1ba60a540218de504760b4417e81ef819e389a076c0df1b7e022c6f880330be20fe41fe8e011b32050425a8325055608243e780eb0fca021c1cd826f1b46492c2ea8e2d1c420c2433885090a8e03b42774141893a38ca06fce3d1b7e05046cc84ab1c6e0fe40f784ff1c66037c18a8e0081bf022c6f8803307f20ff406f87cf0fca09ac25acdd327b2121c710426b808609ac6f241ef811637c419680330be212d470082ab01be1f3c243849d1c4238cc9ed8dd3073607bc6d1850b1c5912d62558e3707f21274719831583264e820a0cdbf011637c419685f1095638dc02183f91b5e366428180f1093a3a5c7198e010e760fc40b98de50476081a045c3f907f64f4c71e808b068632ec6d7408ba77238b49e98e3d0cce13e420e808b006617c40e383f9039206ec0e183fb07fa32ec18a83131b5e147c2ef80ed002632cc14389871ba6316414a8140895b35b474e44ab8922389a254c343065a36bc65d8df088e3176c30d446f9ef2113c7b8445b8b624cea220c6510f1219820d2c1430d8a47e41b48225072d037e2f7889e81b303640d280de887f010c6b482431b6908763bb815b0ade087221dc2ed015a036a1e5c32f202d0ae605386390571049e1e58126874f09fc04883a6886b08f411f8ea08847237482b441b918e23821d2c5d90bbe0c6409f4371a01e0dc47814383a1a63d3424990e4829f053c0ed924c86f7125c24a8f74860f03e4183437986e240dc82043718902124c81a436f8ed225ec1b3434d8c5211e20ccc2ef03310c5e2f0864284ef09dc7a98f5708f63d5213bc2772236120488c4277892609da185c49123550b9e01582090f3a02a2136d11f227213ec7e74263a46612642488f70849f093c47a9185091a3e12127d1971f1e12048c6422188ca223a0f3d1ef22e1072e35d8364836317ec22c861a834f1dec09a91df2909050627e939f193104ae193817916c100b66c7802d1c2a1264705402d9bbe0fe41fe802d02564ed46e781a7051a2ff41e08bf8825700b41df8ddf0376070c1fe812b057a373c0d38d8f028237b49e9831b1c3236a40ca834102f22d320a0cd8f077e010c1fc81bb03860fec1fe839b18ea0d2c6fa825b104636a40ca817916a104ae6ef812b1b1e0ff41fc81a727b2381c2408e0a825736ec144802d07f20ff40958dcf27b218ac70382871b1e022400981b1028237b20d8c3f907f60c4a0a0cd8f1bbe0fe41fe832518ce010c11d802b064a080c0a080cf1c1505063eb879f078a02a2095c3bf04c60b0a016cddf008637fc0de8dcf034e04ac6b88045048606c414482c11b1e00b40a08dba8363377c6ff81bd1b9e072c14581b11b75) (ReplayFast.packedGroup 6 0x222c43b488f926e0f5c44586dd10ed1016202861512923b42446c61700f921f603c81f503ee07e443e900c90ef01e40fb81f910ed222e292807903f607d40fb81f921f60cb443ecffd05a23fc243dc07903ee07e47d98fa905a23e9a1c7c1fb03ee0e3c3694877a18e41d4168909a8a4b01e40fd81f703f2423485482d120cd10164a4807910f60bbc29285e503ea17840fb85dd12b624fc397877720b23774806823d080a207440a887703b6524a43bc07903f607dc0fc9059210242a410b82d705aa0e7449d938b03661e663538c048c8b10248dc86448a4b14944988877133e07ec0fc83b502ca246c03c821705de07dc82c83d5132d14960fd81f9076a0594292879907ae24323ccc3dd0a4b01e43cc8525042e21ee4a4891c8f3307ec0fc83b502ca0edc371887702e201e40fa893b1332249448782ef03aa15bc3cc452583ee07d47f881fb20ce07e482983b502ca0edc37181710732252429247998f324cba292c0791da624744a7890506e615bc0ea821d0a4a04dc015832d0bde32bc6e2487783f607dc0fc83b7076a1d8c9ee4873919a019447b487187a625fa435c2451fe9214e952891c8b4f160409b85a68643407c81383211f410f1646583c5116d211e278851c905707ec0fc8eae8e5f0f1c49f471b8e3624141e2893e8e370f0c1ec891080d701a403588b28e2b233c05089148d97179436545a791b205c4465407980f214b60fb81f923d9043e2d3815b03a61cba03cc10f126614b446080a30e3601e47a2452d80f2211c087893303ea07e42968971259a180439d83168a5b1c6c03c8715002a178496985790aee158429689088e37211c087893303ea07e417c817711820c5c39d92cd12e21c6c48480a70af23ccc1458f128e37043c49982f9118207d40fc8177108e0c5c39d92cd12e201e438a80150bc24c144af84771056293c70f856112dd14b64bc896f260a11dc5274079821e24cc0fa81f90a5a0be417a81771182248443580e512e201e426389668a5b105408789330bca17842ee885310d625c43be84cb097a23044b482cb260a14b44848171014e1c6a435c847021e0c5c39d8cce90a7043c499884b83ea07e443048478e2a043c499880983ea07e440488471e0e0a3c7fe484785160a84794480983ea07e49174715821e24cc1e9895e821f07d40fc82c3021e162438a474f8c6e225238ac9791212257c1f8874f02e225ba2c4c6411129043e2c48971021e15748db4589821e15742c485770ac225e44b787810c821bd43a14589821e0fac2bb8978821f1b444b18949077e0fac4bc895f0eee20ac38a88c103ca404c44a89690c6e1604452810f103e25bc7da858912e11c5641586eb0eee202440b886f235e1c544ba868b12da4b044b88e1f099a184c4b3483383f607e41f3928a8e9f056c2b7874f11d920ae1bf88ec90134d5447646d183f607e41f286d08e030c5c430417182e21c0238dc9711212258c2bc88088e331c6c3a48718905317f412c926e904f10546124801a90a21ec9bc436f8ca20dba292c7770a4a10123f9c8cd125226044d989b9099651ca37fc4150df61bfc6c547e9819a23323f2c93111c601a44dc470183f607e438083bc8fb7052475547d98ae235922ddc77d0b751ee604f82651e49108e21a84228f3f1aec1b3479d892613e47c147838aba19aa3b7c6f707ce49fa3b5c5812482228a3b3c0af25491d8626581e12302028c43187a50875178e08885e28417078c1c0820a8eaf0f5c1c08fb482df07740b747538c922ce23a7c3dd24764aec9aa474188ca21c2397c0a10f711c5e80887118e223cc415090848e230a2c14a8f468e1f1b7434f46d78dae091c1208ff48daf404411e905e8da71aec1b146d182ca0ed22e9d1fd20d9106601984f902cd02260f6802b011245ba20ac41508320e6e1cd88c322ca12047b841418282174a241ca07090645942458f708d971a7c96086a28d0b03448b64483890612747be4657a05e0924763465584a608d21aac35504762572329c5f1040918ee3b1875b0dc1088e2fa82228c4b3f948bd8feb09f64682311c7630e7d187e0c9851e8c330d7411a4611a33e45dc27c91a48abf07842af460fa4e20e842eb45ed867e40822f4c7f32439176e17c8a1e82830f740a045d382822dbc9d645cfa076449419b8fd88b9b1cbc39187708177117405d80828b830bcc5d545b187024bd22d1d16d2332140c7f0458d83ae15947934581878e4e0a05dc0bb0aaf117494f4555a6d20a1a2a9c6030d724ef22a4c633075e0a1a20bc5490e050ac62bb857117c902ee22e84170f0a154c33085fb249e4ef405d82b08aa7193c4ce42b1859618a43c289e51492039c6c582b1037619e422d41e983d223922a8c6250c4e1dc2225c44b13e2125c7b8454f81661924a26454d91760bcc490454b941e0bcc5d4440d8be210322a0c6c5293114de7f58fa3065a3f0a297c33906624572293c6550bce18ac171451b94420bd451c45178c4a18ac96f450fa05e0a847b4450997462cac9f98ba689cf225c5ac84e68a0b11e48eb44e781fa0b82272c78725fd13861f882cc89a71a542f3440d8066200420644d18bbe0c6225ac89701f912b635d836889570bbc17d8a44862b18ac18a41ef8bbe07ba254c0bb016a11da215d06d05a242421cdc42b0735112e24789e880171944005442b88f6)) (q (ReplayFast.packedGroup 6 0x231416a8981118a2434008800900fa23c4033932485ab24344cb861300ee1dcc15b83bf00f2028466941858bca061434f86130bca061435186810f120adc0fd80110bba07e400484470b8647642ae851107e206d403e8c55077a26e447b86e315e106160fd81f505aa06121d1c8390e35047615b858107d61b2c08e88c5056e07ec0fa83a3236d047603c82f3056e0fac2f0801508ee16d444a8e85023916060fa81f90b024b743804581917e250c2c092dd12b5160603c82f3056e0efc3bb8cd3168a207440b883d10de441c99b894f091a122c0b88581127d245e04c863505051e8605782f903be028c95284650e9b036c3a6933f0f41244e061801c82a306bc0a8410783c2041a487c6290bf611642148003000a112423c88e111da47d2485c25b1045135e07984d69213177430d48fd9dd245e422a919691eb41ec746845520f107b60f68a92900b0fac0ce45ff8bfe2d3a293c381100a4e3220ac4150a4d134e20a84d291df10545de41ef882a07ba069c41501a523b620a8de891c3105478b4421882a10820b0c41502c1237620a8a9e91ab105455848cd882a3142463c4151c1d230620a8ae4914b10546c548a3882a406a44fc4151b79226e20a8e7682c710540b1488b882a4c4a43fc415253521f620a92868cb3105432c487b882a21fa3ffc4150ffd21de20a91c690e310548e64809882a473a3f4c4152381007620a801c8bcf10542f347d98fb20a2c99947d9a0060a3c78742a38546413a3cec41523ce18cc06942a385420a8c7ca43cb879640223ccc2b710660fac488476b80d61fa23a0c1f503f21c5a39ac7770ed512b60fd81f709590b4e0eb82d2873f077c1cf471b8ad61d022c0c7770b0108761ee821c886b08ec21a41558dea0552019c0331b251c3e1788c528ca700cc329443f9ad610fa0d1c1e303450ba617480788ddb3b4c03c4427807e109a358c0391c51104e1e8841285a71dd4169418783b6061a052c7750149191626594048b4b1334376411586ea0452292c77b0d6112160558a68878b108c7f6900b048a39c21c1c5e50e1d0dc615b83bf044315dc969411d8c6e0adc1df811d13aa270411089ce823b0adc2f2801903ea00248db93610d96064c21684ef21d204741b8898507050ace15b83bf00f20fac15983c50b2a4c14242826512a6250c0f191b90efa207443284bd0b7d12161e2859503f6290c15b83bf134e078c24281fb14864c142ca84a6878b0adc1f581fb14860acc1da83bf00f207d40fb83c5117e077c1be8403103a1e9c292882100c2461a292c2b707d64b742658952878b0adc1f5807903f6290c15983b504ca07fc46581f501463c0a1dac07912fe099449b42b3847200440fa81f703f200241598ff720a20c6e11f807b1d1d0ace0fd8a43056e0fac1df80790b2a4c1418d83b505662a744a142b383f6290c2ca930506360ed40ff82b2876b0adc1df8079134e27041be85d70fee1fd440788150c8a100c3a4930085670adc1df82b286370adc1df8079131a2a744c142b780f207e41e28525056e0994840807905d60ade1e282b7076a01e418d930525ba25244a988bf03c2132c179848486370ed40fa81f906360ed415b85e1002a11dc52783c500f207dc0fc8943129e119484a907105a242f2292c1fb03f20ed49458949127e0f1440444a7934e12f44d043c5878a0f0c1e08949126d129626587d8878b07ec0fc83b525162524438893e85273c941498f02873f0bcc2054303894a129a15bc2b703f624340fc83b5251624441cf82d5060601e4132894912090c0e0fd81f503f242344458ffc85ab00640048122856f252415b81fb03f20ed494582d5117e0f1440442d585aa07ec0fc83b5251601e42f28019002a1784004887d127e1c6c66b894308ee291c9668947085a15742c38a09129e13bc39a846528be451c3ce915285b307ec0fb85a5127609ac3cc42b7873e0b644a48525056e0c0c49d85a5826623a2181c2b702b20b6403c82f3073e074c05681fb03ee24ec0508f4f1e3a36341a5830285b30e7c0e981fb03f20ed4945807903ee09ac4a485a510ee0b642d48dcd134609944a548778a4a0adc3ccc94b026a23a215bc1d300f202b40fa81f9013e242c15b4525876a07ec0fc928b0a4916961da81fb03f24a2c0ac8525901224fa16cc07905e602b40fd81f70f2a06cc40a87f9168a100c3a6877b06d60b6436989a904ca255a1cfc1fb03f20ed494589490e350b5616a83b50c8223bc16ac87703f607e41da928b00f207dc43d887d127e24144a9815903ae1e642929059073e0b5c16a889b0b4a24ea44dc301126d1e660fd81f9076a4a2c38d45a58b4a07ec0fb877d2372207440a81b30f321f32447c77923c921f60fd81f9076a4a2c38d880890f721dc43d828d051621f243dc07903f607e41da928b120a254c769871b0bca17842ee88e902d21854a484877876a07d40fc831b10ee07ec0fc83b5251607d438d908d1ffa006400489370656048c43d488b86563ea243bc28903f607e41da928b00f20bac38d908090170bac03c43b5876a0a2403c81f503f20bac18b880a8e5f21dc2bd872e90ef245c2b189188e5f15bc4e743038606100a1a7c8150fea207405681df24be0d3c0d94405804a2a5a1dac1fb03f225244ad84050e5e0f741da8165120910164a4895b080a223c2f289370d3e) (ReplayFast.packedGroup 6 0x2941c28397201500e601c8245072e01a2035c14700d50086309802080d701e416784468043051c5a4804f03f600640fa8009004201ac0af807f024604a416a92c111b501ae087806b10e5043e45d892900ce239a010c7850042193c33081471692013c03c82cf021e111c03f410f828e013c0c0864105d20474087876b024906062da81470fca060403587f283030adc1df8079059e22ec2a68176828f18540c0406980f207ec0fa81f700d2051c1688fef20de0cb48324185894243420c0c185072600440048180830b185c0fb81fb04d6061415b83bf0022002403e81d311ee26dc3e389ae83a7013c15b83bf03a6237c45987c711ad074e15b83bf03a6019c47f88fb03be1e4a0e9c07905e601fa0c2c01100120dac0c0c88d126905de2658220828f07ec0fa81f921163fec1969092823b07ec0fa90ab21ca0cb4807410f83f607d47818f39065a3d3201cc1fb03ea07dc01c40a5a1de0cb479c80cd215501fe0fd81f5014901a60fd81f52176402c19690a6809f0084327810f00d2013c03c861505de22ea034c11d009f00843278069009e00840088009028e060403f81768303193c309810e82ef07d40fb9186828f008402788bb0d020adc1df814712621ddc5a2881710de05dc31b87130dd21bac4958171124d05de03c82b7077e02b444a8852828f0adc39b872d23b904de0f080da809f013c01082b70bca00542f0864f0f12043c8ee8b470b8623942c281b90a09013e010804f0c9e01a630a810e809f00840fa81f70012193c08786130dba013c03483c5024b22ec266892880d30084327810f0c2624b41be8068821f0adc2f292471e1a1a7a034c92d11b60084004804f1366242403486dd1d4102967388cd91d3d00e682a8fed065a418a010c0a5021e00e401080150bc2002423b812525ba4d8418b842d1411043e052803900f20bcc01082b70bca006400483eb024a4d8474291b70d9610b409b84ef032643a2052c03900f20bcc08780a50042006400484bf0e2a23e409181111ddd04de25f89ba821f00e40878020824b12fc26589c0814b00e40528020821f12fc48a40b38ade0adc1df874f026d029625f89828073233c01084bd11b61e2401c80a5118a1b44465810f11c6233c010800926c23edc36588d3085a23643458f77086d029601c810f11c6233c05281e30fc6236a052c8bf0eee02944658171105623643ad8765016615742b191b711b502ce3bb88bf10160adc1df8409102e21bc9be85a6807322dc0ea8125116e043c471877700f2233c059802100720adc1df80150bc211dc25e88db116605dc469858511b21c6c0ad885510b220ec3e2881f0f2e25040a3840682ef157445b88e3001213cc089842d0b3e27ec0b886370826232a092c8cf004212f433588da821f233c010810f11a6136c25e88da821f233c01082b7003200542f0800909e611dc21684bd11b64b7453788b7024a236445981130afe27ec232873b1fb9029615b83bf00f2202c13285430811018e7de8faf065a3e62010c2b7077e01e4087802100c602940bb8181134e24640b8883303a6273c4ea86e905e61cbc3a7932e8303060415b83bf00f20bcc9704181856e0efc03c89110f3205c448d872f030905de03c80a5015a018c010810f056e0efc0c08177120a1df4952417783c20adc1df8079041605dc176809f08761e9440d91b884170adc1df80790aca061617992d283030adc1df89c112a6269c0b887a1139d05de49f8171129d02960318021021e22dc46d88cb02e223642b280a5117e0adc1df880b25a502960b888d90aca056c15b83bf1066238c462877d1c3e307419d858c80c70e6401082b707e21624010810f056e01e40fd801903ea07e40048063023a22dc46d88bf014a05dc13288e30e6e358c462812317120d0c7d6411d85e601e2031c0630042043c15b83bf00f222dc46788db117e075c0ac82650bae1fe43fb8865101e458c3a485be80c70084087807900c627044a9891904ca074c04f85d7074210ea031c021073201e408e8063121a0ed449b809f0c1d047603c81f9122a1ee44a1406380c6241400c8009024623a40888fba80c701e413280a30c1d008608e810f056e0efc010848911b5008615b8079004206044ea89c107d20fac4d3895304ca2a8c2eb84630fee293c4079087139d00860c28371056e0efc03c81f503ee27043bb8cd3168a207440a87a7107a1fd44108a5705b60184010918703ee07ec4cd826b139610c403c8649116207ac4968223071e1f844e9879b27c6018c4c64185856e0efc03c818113821ddc2d5864919a62d1440e8815102e20f43fa886f266e175c387892d030a269c1f2882b02e2254c37189cf053a1f3466d853f069d06169c586ad0c2a274a0c0c2b7077e122208ec10f00f20bcc40582b700f207ec0fb88db117e0bbc1f283eb1176232c47188c50dd60474464826b071e235c46f86870415047615b83bf00f20db418081811f69043e08e81850b1207e40fa810f0c02241445f85812691043e00a85810f120adc0fd85e103f218dc392873b08ee172453781cf036a0ef4087807905b222dc467895511950b6615b83bf00f207e40518f2f04ca26843d089a4821f01e445f8905129e02b416c810e8b03162403c81f503f21f6417988be888f0bbc2a64185823a061216ac079059e0bc42a64185830a))) (q (q (ReplayFast.packedGroup 6 0x192477446319f26393a307c8ed13e9180639982188b5b16b47c98e468bff3d642d6c2a9227d11467d6828f1df50ffe848828f1eb10eb636186bf0bcd0a9e3188218854b3d5c1509026853b0c54170429b8c56179a146d02905423d620c7c7111e220a3c80241898e760fda0a2c29d031e06240a24119875a02543d840b18e4a1cc410c402382320a24011820c80df16b40378ec3089e3b02037c45308aa4512011c06f0512008c14d89170232394c2ff806f054e0a947c7406f80460a2408c8213000a395c300802302320a2410980051cae0a341528f3080470a2408c8e5304721c0416783ff0ed61cbc9ac825304b6084c93386cb112e1a0c3078003003e3a6c022874f08a202c43f0879b004601bc3348ef287ff1ba43b583ff0c1d1dae08c82890426001412991ed23b618ac3d881c10b3d1d6e46e87428e9f45441548f628e5f452c1548f608e530c0432143cb85d60f2a38dc6430de2179a38ac2f913c11c3e05380a313fd1c0608c86f38512185c10646e984b6046236fc30105ee190a368c2e511de0714048930f05091b2e76482a91c911a2e07e8a088cef19dc7b346839e3a0aa483946018c02425a33ec2b70f02230439f4677819e032c76246198c0a1862334c2a901963b22307c60f054e0a947ae4655952a0e2c4fb464982923fa2323c21500860acc1af83010bcd183e7a882a9222918061478f688bff3dac1548f648bc31dfc39f45b385ea16ca0b0c23502c221c40e64421801e10820c3c77d030d17762a88fa083cf197c30b82e903cd05160a281cc8baf0be453b45cda22e0d0c7e245b385f228522d7c0d1142916b68a68ec508a245222d5c8cd04c916a639482da852f0adc14b45a78c2e4fa2104c65d0fde18ac18a80950411167e32e82088a1f0cec81943cb95ce0e2c64843bb85f20bac520429791160eea104c2b70c1a197c14b85e682334fd4287411784120f2a089c59f0226277c08c89d68227044c08b89f88b3f279c52c81111405163619b833b202d1626531837714fd160680b912321e515be420882d21c5159619b833b2099158e3ae87690cc1154619b833b208d15361778a4a84130d0c104421f95b61532017c5ef005e087a2a6d3672171150e1798a78842f1ae4a4d40d381a6085a040c28319361fbc37780808a7f42dc814823b20d914168219199065a441227dd027216a08ec83544f192b2437a277c89b0cc113561798bae898309041238ff2852b4c543ec900f052a420a244ca4105de285200dc01b14b911966088c1b0982304a22bc8ed0ab1111e1fc86ff043110ee19e833f1f7910ce29b834306564432209c413066e0c7c7e044139f960cac87b440992d6130c2668bdc880f014c6329288878b143421243b79e7e432c24090c8876b3dec41b90dd08f643421d8c4cd0b750e9e75e83b687434d149108b9c873b0ea48e441d38646074a1c7c32d1049016e02d805703990dc628584328043199c010434f876207321a5c5fd1052197c44585e70d7e086218dc09503990c5e33e8e7e840308042ff43078402243a182c2010f390c06100855085ef08042e642f184020e9a07dc20101f50bb61008e4a85d3080464742db840231c216cc20119dd0b5e1008dfc85ab080474942b3840219da14ec20119f10a5e100915884d708043794269840249b2117c201045d099e10086de84cb08043ff42558402479a111c20123e90886100921a843308043b841cd8402073210bc8cd0dc1082e100862f0f39014e029825925f908067158d9d0b5e16cc24c84811c7607c471241f3800a11d20f5c5132661026e12b809a83ab1b741cb41d386960c1a0d9c5fd0ca906661be837f157d060601a812282bf17bc19688b88297078c3558526826f218c3d28136828f20bc22b412f823a3612094cbf50d0e2fca092c38504a904760ed8f20821f21f4330860d114503d63c085ac81670f1c97140a5800a484a03fc1dd022215ec0a5923a80fb1ddc2c180a1030d01ae2bb8e1e80d32acc76e404f83b61dec9d4403985e60bec5d8402181e613ec26a400983f207dc2f081f500f2008401c8069009e0bc40358937001225f410b90511fda0a5c3219060801307ec0fb826b004201ac49b803900f2013c17882390bca07ec00c801103ea07dc0fc800900f623c40328e9f1ce23a3c7438201076a0994133821903e605c42788ea880d700840348997007201e402782f104720adc1df81f703be1ddc5a2881d102a01ac4bf807d06920e440cc407d804201a44cb803900f2013c17880ad047207ec00881f7001225f413589890b5201f403f82d727161a9c1b4812f036601ec478839d00ca3a7a03fc03900f2013c1788239002207d40fc800906363fda03ec1f703f625f413589890b521fd44cb88af00f202b42f281eb03f2414482a925f04d20e743238795025e03d425680770d3e418c33488830d06200a035c1710da2262c059890c80d30084462803900f20bc4034802105662432034c589007201e401088c505e222bc15b81fb03ea07ac0fb81f9126e212c17b809f0f721cdc1008f251e323ce47a68267042e08643348803060900e601c807905e6013a01cc021118a00e430b802100d213244c040698c2e00844c08011001201f447880671d4d013e01088c48073248c010c021028e013c0fd801103ea002403d806b00fe00e445d88e7125e) (ReplayFast.packedGroup 6 0xa2412c920b01d209fa05bc289016e31cc48b80e0816f02dc89740e1803a43642b7847f21d902de144891726b2094c1098e5301c20ea41b080b6821717742a883391fc503be15988a481cf526c0e291d681030eb41b24023a3ee098200ec0e70cba197c040800900460a24091810b0c2e184c3058397003a4aa48f681c1038a030445582cf0c8e0d943b18878803b042c30b801d0246039c32e808101de10845e440ef8216185c11782890046020400480e70246045432f865d0c16184c142801d077e118495a803d0cd6176c0ee890701de0854096831701020bd450840ef8c56002414e86d109ba221435380ee822b182c31585e70c2e0ff432e865f022a017c16e81e70d960ebc52f411587fa0a748ed84e308b60802085c0e70046007410d81230cbe020408585b3022a02ac954829518f606e416c828b256a172208ac62b04fa1c94903410b81ce008c00e821b0246020430a810b23da0a5412b8259044a0682085c61501ce008c091865d0102002414481190102039c091801d0cba042c2108cca82170a24040800901ce048c306862b0bce0a3c0118615003a086c1308215044a042c90a8c548217039c011801d043602041df81a90e2a0a949298a7f022a298a00ec12301ce008c14481452722007430b8613045e4914150818f062e0e5200ec1450246039c32f808100460a2400e85b30216491405592a9052a06e48ec82d8803b048c04081452722185400e91ed04a6095c112829503433c1429b89e0803b0a2401180810012039c091865d0c2a007408cc2570696068414e401d8512008c040800901ce048c0a2801d0c1a18ac2f3828f25b6197c1fe865d05b60acc30a939104c20a8411281a9237e2abc15289df09862bda00ec65f0cba0ff4306862b0bce0acc08c861518e6094c01f8427053a476c36881c5018200720a2c14505d6063c04080090c2e048c95480c123da22ac073865f0cba182c323828918e647ec1848460862f0b3c90342eb8776039c32f812307fa19740408009028a182c31585e705b60acc30b827b05d50a8618b82a10c610eee37981458246039c32e865f010200240118289028a16cc08580ab255247b463d81c5018217f494488ab0c8e0a2c63981ca821718ac13e8725021509f61fe865f0d820b5430d41458246020430a827d028a02ac8f6829518f6095c12c82250a6e0a2c2c48f04828b020400480e70246183431585e70cbe0ff432e82e905b60acc13e874f0c4a0512147c3fd0cba197c63d80c514be11bc32d427d8c1a185409183fd01ce197432f80810012008c1448c7326b2094c14e91db23da225c13e83a9038a31ec2f3836105b60ba48df841b02460ff4073865d0cbe020462a874f0bad051613d87308247020414493e90b4e0eec4fb860d01ce197432f80810012008c144808b051e086c0c7862b0fde1994a3486690bce0014006801309ba116c35f814502450a3e073808105120fcc0c7845118e64d641ff863102920a3c74c43f38cba18ac3f79469122e001400691f723ae3a6c2148c5486b7184c1cb434b838a0d6c17242f98f0a182436c8265088e0fba175c2f50d850b6604082f508110a16040828905f2146a05ec28518fa17f405e42a9838a4aa2073c0e70f2908be17c808105ea27620d0c39304fa0ea40aec3ad06d1039e073844101ce057412c8289112e4d6430b81a0839f18541c941a181024f1c420415d82ba096c897415d81ce0a243068617225e094c93391db112e068440881a902fe05720d4c08105f2278a073c0e7225d068632485ac82bb06a415481a081cf1854040828918e619542ff40b585b20982040c15d00460a2404083fd0172488c94a86510f2e145c07280e7069608bc0f283f2810303949c880b50c26057407280bb05122cf49b48081051650f205ac15d0f2e0a2459e92fb031e03940308a49035a0574011828903f219a405a862b0446073c1d688e1288250fca278885111e0baa3cbc15d0f2b0a24106912e8f27249c498892d05a6240a175c2f505d62eba3b8c08b0431192631882a90c911dae16d869e85b317f416c474f85b60ba428f41a99c9e06a47bc472f8ce2085a37dc7690ebe1b82341c5fb195113761fc821904421372237c4e308b50f2e37d83bc851b447c89984551d75057607282890c2a057412c82e704be4d6430b846f07960a32237c2890c2a057412c82e726b211bc92782cb122e063a237c28926b24e44409846f054240e4227903c85170a2c341844f052902d63f78119276a02d40e646698c661cba145c66905160a84796473381161c02398c2f914b11a0e341828b05423caa397c3af050109fe3c083f6842709fc00282128e4f09341208e8c8c031c9c300422f8f020b3c392822e859f1944167807907fa1c4631e87810e4a1c061d682188bb70bd42ed46e980ae08d2210c00d0841063697a8bd4802f063400b46cb859e01e41fe821905ca0eb430282348d870be450746c18ca20b3c03c83fd0f0a233410c4169966e2b2c5fb816917e909a613482348d074ffc7ff46699e160a3c8004437886e29ea29bc0cf01a2390c1458e4489c7189c26ec6fb0bcd108600184208867116c36085e684f714dc219948d2099041e2818f90809b078408387510099042e1d783ee803b0b3c03c83fd04f60ebc00e82190216137427186c684030ff410092368c93)) (q (ReplayFast.packedGroup 6 0x2e6426385bb25ea03dc1df861f0c7a37dc10940e984d6134a027c04f252a02f405b857501d21f7c112895081d315d402792950172263c96b816f017a02dc0748225156e2e9c5d28ba30a1215dc0f280b30eb22e5c355814281d302dc2ba804f131e4a5441485dd0a9e03a425e84230a6e13022eec04f131e02f405b861701d214220a1c143173d175e65884fb8bf62934221428589da0392027d2fb016e05bc2ba86c309f61b0402786cf050913ee36b8adc850b13ec0ee85dd071619a41428a4c89f72b342ff8ad50bae17740f184fa8d8305bc36786c1009d1b5e1c58c5e8d8705bc89986cf009e05bc05b8c390d833bb4072830f80a62934276404f8d821b3c05b857502de1f7c36880b702de15d4367854f0fbe0b2c48b80e500c2013c85a906b211e0b44187404f8d86013c61384c718411b4661c91328d83014c072435185a20d422a7c7df15ba1b042a746cf8aea02f405b8617156e2e9c5d281251725175e65a85d68d8730fc2638c5e8d832b4c2638adc8cd330fc6048c5f188e1d4c62b45758f0a05bc05e80b70aea185455b86c10cd21982360c615016e02f455b816f0aea1b045ca8375226519a607b8b9306fe42d22bac615016e02f43098b99098e15d2114c781042a010c0fb8228886710cc10c463191aa099a1a2c687068a1d5a0b7c16f0bf3097c07245e587f61e040c786608b1318c460f45378b66131c97a4117821a045a0b7c39702de0e441fd80b7017a247436c86dd0c12235413292fb0446086c39e80f7077e14da0b7c0b7017a2e4c55b836b174e16245d286870d9e224c432816f0ae9162605e80b7174e0e445c9836b0f0a184c97d8b990d820f5c5d191dd269e2e6a2a7cad11d022b7a27dc42f0a9d13062c48c1a897b2d0462093f3187910d63438c108847317c61385f902390dbe3c08742861f301c6048e8117f50bde21184350492091c744423b9bb608ec6db42e7a1be435422790cc854313ec26082a080b7016c11941318da242da05ec0e525f602dc1738239017a0c3c25e89e526d21e041fd8a4925f20dbc330939126b2326c94483ad187211dc17b834b026208ec83b8f1f093a41f225eca490f020fec1b78661097a182c2f2818e897b1e041fd80b70cc21174305818f0c7a5244a498aff1dda1bb44a184bd07410dbe1cb836e8b2b3b9c824824921d50c3e18780e486ab0d54454430f861e014c11c82e726be4a2496b845d1dda14fe07e824e88cb495c60d430f85ce08e49ac86d7072e14fa173c0bd0472184c23280e50d760fec13586090f0a02dc9b489e5061e16ac46a887d23ba0b9c32880f712f61bbc76a83ed0b2a19a2232c0e5016e08e405e86130d821e1433080f70c96482c8ee936913ca25ec37788a51daa0fbc97d8239167a184c05b846518720a82232c6dd09e243bc80890c1067e1192360c6bb0f0a0fec394430f8f0a1aec1fd83010cba18249b489e5114a0bac15987b126964b5c119830e817b02dc32a8239017a0e543618b3d0d8220a4368cebb049240a2361c0b7017a08e41ca8655216d145e1ee92f4817b08e405e8d97016e195436040bd8f0a07dc93092d70ca2319428b82eb01791b0611c8b3d0a7d19a661c90de8cab0e1c1b98ad08c930b6c350463187ba2cea30fc8d50436022c12a45d78bae2b722ffc57715c117e6a188c608bbb1dec3bb8c628baf078c3be8ad9159a175c56945db8c8610a437a80050699175e3a98ad48b670f5c1ea8b4a8b5b455c7638453229d162660f93f3167508fe021823f048a08f46b445718ce621f211fc0431ade08fc6db455187120e1c56f45378aba221a28dcab706ea2e52237c24b047a3a32200c40110f9005e918801683cf1ddc389931726a902de0f38289016e0832109c5ab0c35079e0f38212851f0c341c84213851e084a1edc3d307b62da21f9c5610af22cc21e1c57707e50de61e183d916c10d2e1bc834b1e1111463ba927a88830dd45e2441b8af215c459743ff97da15b459943f38b062cca1ddc01d216d0ebe1be838900ed0d3e2ce861f0b310d2e1bc8964862f280489a84931eb50c26328897a85eb0bd486f42eb919a111a150d00f20ba08f485a428f85d60a3c0d682a10c12197400e863d0e8216aa17ad0d908fa43aa150c2a105d70454903828e85430a3c0d6865f0e4a0b5408a828f016e06b432e865f003a07e40c782a085cf0adc269873e85b32c3482142cf9d32115484e42a5803a3aaa150c395110a42da14fc8cd114a0a6616d86e0852b0fec2f383ad056604fa149cee90496412a147c0b70f290a2e00e8d871bd60abc6da4285996232d20a1c3fb028509fe55d83811591050e0a1834f23f109f62fc86c6816f02dc12e80e4845f165c29142298452063a10dc7810e7d084e00e90c084133ecc1a190c6816f02dc072412d825a2c3c1bb8b00816f02dc14481450402096494a820884030074479820105560a647fb4201803a0a4a0f3c01d1e8e0aac80841a99dda0b2c276862911c1048e14493b50245068600e90af1e760aac805418f8c7a21dc3804145803a0a7c8068f3d055e431205bc61501ca0a249ac80b6825b0dd41c58cde824700746e5928d1b0d02de05b811482330edc249847b1e85038655a83750716038208ac01d0e2d038666f84bb19cd02de05b8289003a1974072825905ce245c86c8f470902437a05bc0b7252a) (q (ReplayFast.packedGroup 6 0x462052c0190106117c22e805300f6029430586130cba197c00c8009039238c431492db0b4e0a544428536839309dc08c801d0351050e30588a280f700640418613072e4e4400c80830c26014c31f80a5028611dc03d8276823304641db90d7090e3d1203dc63f0032002444283ad07f6020c32f865d0c16088c14a8421114619bc33c807b006a1d3c31283af092d050e00c80830c26014c00c8083267a01ec01a864f0c7e002432f860b08ba228c91a92db03920a543a782e9110a050a116d1f9045a525a136c33d067e3f42131c26303eb45e47c78493232d06a62a8895080a7014c9ac81a910c2042c22f8613072e108ca5541a980a6042c22f81a9122e28220d4c10b08be117496d868a80a739540294143a16e09b403940538216117c0298613072a2214a5540538286042c309839700a501ce255807280a7042c029845f0ac60d8c163830927b228220a1c10b08be117432892db058e09d46418a088217006404140e5821644da039ca1905e62eb2030c2fb0911006697d8018806f23b411140198032184c01b404f82b248ea01bc0e50032182403986bb07f6050c135804f0c8206a4030934b13ca4da401b85ab09a60b1c328876f18b9050e52480e500321e1403983fb03ea19740278609095a228c35d82230352018430981cb0286216c1b4902b0f22014c3a793090b42120a169c38715e907d6524801900e61aec0d480610c260da420380e4835b092476e418186a20c3a040c08103ee0d8205cc55b0ab2141c2d0401981ca013c29a863f149206a403981810172006402981f502b9060629a806100e64c241cb81ac803314d403085571dda013c31f86410c6e292476c81a900e602e402981ad06d21d8c1d681f900320adc1c183bd077e1e4c27884a7030209ec4cb890d05a6263205cc5350cbe018432e85571dda013c31f8641272201cc9579387190a4a5405c822d0d9623b42ce84828a6b01840398a490352158c55541db858e0c2414341a98352395407241a9809e07ec03981a90f0a076c330887d061a192c3098c6500c203942aa82c68a4b14947a592d11e89149629290cb093e438a292c49909264342274c2471d5501d603a90b489c33ae4124902688af00341194309858e0ea416641a98352076c0308073009e2924072856306ce0c2402980f5256e4c2422b449797c60e2c56144579caa1382077c78503f6197407744418cba197c2fe829483b701cc0ed804f03f618fc1d683fb0cba197c1598a49114617f41b34351870e2582187cbf307162b1a165d027081a446a150c3af045306645dc41db809e01cc0fd863f075a0fec0d488a50cf6088a0d4c39700c317e403981a901ca01840d6c04f0c7e014c524836106ce07ec1d641a981ca01cc30b8061009e395418782c7276e3bb434541339eb215d489f40e18ab6141c22b40c787020dfc58f40b786fe2c3a03ad0b9092242c2039c0e5016e013c099825d058e225403993910d1501ce03a80730c2e18341658eed24ee026422485630fd213a40ed40b782660a8411480b7018e29240d681a90c2e4edc12c860d206208e42eb80e120f6230c86f917f01fa0d4484f4303862e149424b8f52835304cc039860d0c2e3bb42248259054208a40d481f900f20c0c2e941a98cbe197402788a303520dd6174853485431854099c0e50266013c320878123ba4e4472a864105410a7e1f38286850b2f0c1ba8ac0826704cc072423b88822b0a099c133050a04cc15b804f0c7e197432f823b035a08a414f8884847708a49c885d6826708ec0998884847b010c11e82411b6912a604582da82673954099434b870e0dcc581413382664e443c291dd009e0a8634582c684774e4411d42998f0a1b8211dc229026652aa0b8c23b008504ce0b88885009e08a40b8882905824e442ee8133054206b4304804f0cbe197431f82290a9e228c466829885430d2c15041338c1206b4027863f09523bb4099855304450d2e1a58247023105c62ee9391045205c497c827709534da47184171809e4e4432f865d0c7e08a425482eb002a05c423c82768953013c31f939107e208a479a84a904ed17769c882290c2622142ebcf59226616ee249911e8aeb1234895454f92460db44924537a16a42c42498f3a8a4b0c5c89045099eb6120489644c18eee2c4a25ed2bb02a5112e3bb86af24790f762258f8d232a124c8bb4285809e39541664229839e0e420edc8090a6905be15b88d50dba49fa04ac095050d05365b183dd1989050e3c282cb23ba404c31481bb0c121b6411180e502674da44f288ed08f1047661f83771841013e05b81430846013a05ec8dd043101861129294809f04740a180bd009e1e040b780b70266183432e82290bca293415b88e912ae24d44a583bf0ef60184a2b411d809e1e040b780b7023a04ce0a68660823b4bec0a180bd0c2e05bc05b854f023a1b4432e80bd0c2e18340278eed20260a140dd81e4823b0adc49d8957077e047205ec0bd016e04cc5ca8143174a05bc3bd8ab703b62e6497c85d717362124a4541db817a02dc0998b9502de2474027860b0bca053607b90b6826702dc05e8ab702862e940ed81330a4a3c8444988890f6a201c0a68a6b064e2e4a211d433239507963c0887f10ee116a0a1c0bd016e185455b814306fe2e4a0a1d2fb009e05bc05e80b70c2a184c304891d1746) (ReplayFast.packedGroup 6 0x90c83541e9a1623adc1219068833341b475d8075051240a413285eb09ba1f2a0c4c2930545016602c8048822f465c7c284a12329029e43a820480eb062400c8009055e1e240cc80a700ea182432e88e504de06e40dd84a705c64fa47508415022e0a520c4c019033201d40c441998c26029c0cc8075055e06a400c87890cba172c335860b037206ec95a86df0ec607a42d382490bbe211436584db27ad07a685a823124a6276a0ccc2af0b9606ec0538075055e06a400c87890cba172c335860b08c206e436f85370b4e121c12486bf22e1062613781a91d75029e1578789014e198403a801904de01ec1148ea0814f184c15780750f1219840d4807b216d01d6157823f00ea19740f488e509ca3bf400481bb094e08340c4820080eb13b4157823f0f0e007403a9245028a087c430828b03f206649b9863b0df61adc35c86bb119a2f0407b80190886109490a8429258208c4001826904ca0a140538ac508623d020ccc4e51dfa1ce41fb407589da007442e819900e90a8e1518bb689db184c11f44e98c661c0a26ecbd3098a2f52253c62b0f0a182446683050dc10c5e8da8317094e431a182c30503fd134e1378eaa849742dc755824520bd08c685b87db1f7504c609882310262093412544af896e030c97e4139a4a604e485a44ad85aa179a132c2651121029e05380a313e5127650a84cb17a912161d684dc88df1ae422443bd93b240fc51043ab8a1244d2095c5fd02550ea61d6836286e704fc93042558c5e18cc12a436d8d26174434642f7803a31aa157c0e9055e06a417b81fd026203a415781a91d760064505913301a242da19dc01d21bd0bde1069028855f08fc074c61301d10a8e1bf836c85270df41c3837315e5092e755824b2021099623784ae84174bf400783a483ff1b6c36a826505b61a8a074c485047e007417b81ff054607fc074855d06760dfc1dd41ff85ee00740ff8019055d07fe105820d05ee0eec07481ff095a15941498fa3048a4cc428585131fea0ea49a142a3957600641518a0e86770eac56342a58a221092105c2f704160cec55d82a50032283a19dc20b0daa083417b83bb01d2022c00c800906fe2b1c4ec84cd06760ef4111856e877b19bc38f86a2875700741e9927884170bdc10583ba8753068407142f783320eea17ac01914a903a607482f503520ef217ac0e9047f09fc1dd41a1a3de45c429885330c0a4072074c1a101d20ef20d0c3bb01d3068407481990417083400c820b04de08c62748e7e84171e14004823f0daa1824118866f11aa179c351830104162182118c6090daa08fc12a887d0ca20bd433982f7027e08c217ac87d0c9e19c43b682d881d3066400c80e917262aec507801d05450a9603382a5172503a600c808b0342083436d80e904de39fc7558331066e0c7c03d82f481d3068436a80190012022c106801d06fe2b1c19d860901d22b0c565857321d50cee36a86db01161a5c30488a510fa0c14180886085eb095416d8ec71cce3acc1d5878a834312740d0827e855f32b475542a380ce3aaa149ceeb06720cec73f919b1ccd068624e93990c7608a400e80190012068411188cd0c520bd20d0c0190c7608a4106873d03420a8c14982a5049632b482690490e163312151c01d1776283c5df8bb915761dd403385a51cfe0abc77441a18c761cf40d08229041a0fbc00e83a905460ce41919008895f21ac73f44ad8a5e40bc19a904c8957173481244a78672403224ec019077612aa242c229077b00642554229890a0df41144317a36a42ba0d0c20d00320682181c303062e446a0d0c1a104fe18ec37d849d084a129c11d8415003a0ef20d0c1a1095709bc75d449d8c761bec42b849d04de3aec20a84a78f0a0b5a24ec14526ba080224dc89f096111769ba845c878f0f1c5e5449787ae0f545bc437b996e2d0c662430b91320c2c1bd917d09323dca1b0cc77207106fe0df836089133ecc863832f21510b4e1698f98890f476c9f4436d86da2af2239c2a708e503b674a85df01d912165678387172511fe1d7900b1f620d0c85d447b854e11e222fcfb121760cbc853418588be3cfc0c290ce88bf117c24d849d1e95117e878849f1e910ea643083a90289117673c83f0854f18b415343af8b1a3e6419c8fbc85a70d0480b422986fe2ada0ccc22903320b4a13fc3af123e09fa134c2d704d10c6613883f084130824806430986120c6208bc3fb0d760c02031c11700c510462088916888f117422f84471e95117e24c847f1e8511767a290d7091a438a223c48121b910867c2918509164652203c4e7080d105632a851a88234b6c07e409582ca0252203cdf9095e4f621a5c4f5234108ee1a5823a877b43bc86684ff21d5048e09180b104010ede9578162871f42d4858847b21650e0e3c6860709090aae00e90111e8e0aac860437985660d8a1b0c1b703290d76012838e86a31e1422342a38546160219fc4bf0f410926296841480db092403642fd85fa2cfa19ec3d30b650bf61e9837885c318a42ed40f78c9603da052c3e30149069e1c581a6857314b432c423d803a0bf20b8c23d02e100ce00e8032855b1174276408988220222036c02500d903de3c482ac814b007415c407b803a03da029c0a50032020c22f805300f6182c309865d0cbe0064004839507f61794321862b0c520c041ae82e10b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3347a4441799621d1c16f416382c608da20ac25f00a510360038e6c880f0d9c25b41ef83de0b0a1ffc4831bf20b0a062c0552785030632d80c1018a11121fcc73307290f8e0458266837b07a40de43d18cae4302016c02d087e10346da432f896a4f62058c08b01610c9e197915d1fd60c9c88643cd80aa1e3209bc1370b6d0cbe1e68341065e43f21e6cfc306523f4a1ded1c90a410eee8708f8701963b7a1dbc00523a90ece3bc86cc874b2cd40508a20871352548ec42df81c647bc9e140ab98da0f046404055815632c415c805505bd00ee01d9356870f165c402437986f24b54870437992023cfc2478f4486ef07040dc819486eb0fe40a04367817e244a02bc057096d0d8e25b80bf06990d2e1f983fe82eb05d48f7432d800a4eaa192c7230cf2105a18dc57f0afa2cda176c611063613fc176431b869645ea182c75d0ec61da42194175821205d48e4430386060c1419485ec860b4434192904c8607457487e832d205d025e314809685db13dc8ba42eb869a166c2414295879a0f8c678428d80ee306c6068a2f159d09a600687b0847f21dc39f41e98cee033c0688e4883930074a3d41bd9e7a42fc0668ea282771e04157412d86ee2fea048c091063503a626384c9146d030e58f838115f102ce38781bc807b02cc3c48019001200f432e80c30c2a1834074812d0c7e228c8df8733075a19ec1b1412d81d2030c30a8295016600f406186170c2a1834074865d0f120064004812d18aa04ec1fd8a4d031e13ec0248643108a11ac13c413b8fbe278405184c91e8904b600c8009025a0fec0c78d79023103a601e80c304c202cc32e8789003203a407a82c1027204ec97f8e748277444488784931ea103a60618617003204e485b801d051a28b2061c03d0cba006400480c3027601d431f88cd01d104ee06180b3007a19743c481c90c1617ec09d41c9910a0fec00c8009039218fc45183ad06f104ee62a82a08187006409d86130a6e0a340f440498092112400680c3069a475a09dc01902764a7c29b8c5503d304e40f48a14827700f409c860b016619743c48019001201d42e585c3114606e40dd91db05b60ba429b8c4303d201cc13b8a0d0b0a37e4215403d84d200f2074c61503120fec369879f027603a201ec03d295502de11f83bc80bb022c324403d807a185c02e80b6855f0064004875a854701ec330429791ba481214ac01d08450a4e43e866085171adc237428587ae2fd213cd1d70936030c224426f876613a20eecb4107a230b2059c1dd0f0a02cc1fd86bb04f21b82074c785003200241a882ec8167077430a8785003200240c4828504de197407486410c7e0bac059428583ba18540c490b684f3182430a87850032002401e80750cba0b6c45140b3827200640f48a231426287c2bb80b284df0774134c6150079092e2278ed683bb077400c8e5f1fad017602e91be816f185c61b80b700ed041e08380cb1cce140c7754107820e3bea124c6851d99090626590de8477397c51642179dde03347dc41c980320024442821723da0a5431481c8842f0064004862b090a0c520eec28d295608ec320863f0272085c31b801913c629fc53e8a8103ba0c0c13b853703d215dc6ab8a150eb20984306875105820af414b837b08a108ee1468139042e00641dd8a2c842f52ac00c80090cba197c30b860b042e04e411d863f0c82228c29b830316ba09dc2ae8d5705660f2c0f4821f943e288c0598a1283d307a41208493043d090672382431e3508ee30b82ae842f52ac32f865d0032002431585e7042e1ea4181421796ba09dc15981ef8132101a0a6c4970299073626484c7143d04fe04981cc820704fc1bf8102827f01dc1c58afc82070e04594403f8d32179a01ec03d007d03de3698188807f091c09f803e81c309244ec403f842e0384081803f048e184c00c800900ea092c9b986bb119a2f0411d80f703de012420f8241050a229c8af843109aa286a125c0e1007e091c3048019001206241fd86d30ce621f40ff4217807e29340c440e182061e24123860900320024069864b0cc100fea55803d8206091c3098075084a184c214803f059a0b1c01e80070c121e2400c80090b8e034c2ef80f704f218d43198217049617240da81bb01c20954423424b8b220fc210bc6b9042e14349b9406180c2092a126c6830bce23841ba424585b61a7211fc387071227ba0ccc651076d040e123813f0332091c3c28075011608fc081824504220064004824d10fa19cc36982a2849b00640048609060a0b1a081c199047e091c3c28103048b18ec37d82d70545040e0cc82470c26006400481030c9e21f41348c4f0ce631543698bc08207091c36a808b003200243048785060a07fc1a891ed01a60914369879f02060e92122c199047e0a8a120c2450482093474542459d4a091482d4199848e066409fc019001218243c28c650ac61984930813f0ae21b820ccc2470c261e14a558211216e3aec8368243227e006489991dd08120662134c019001218243c2866123ba1cbc43e424b8b822852123c27f048e4a2412582112955092e123801904ca42dc75d861b0bf6449c89984530b5d09261798ab880bb29342b18c5506ce17ec02e424784fe44fc75d90b7089a01d4144913301a252ac22c8211224e04c46619028847f1c9c1254231848e093473e421f9d72) (ReplayFast.packedGroup 6 0xb6c159865322023b341ae917a804f315422680270fce046c062835511ea008426481488237113462a8027011617ec32f865d0032397c08d4027846e009c15e8c7300e9009e11b8e5f0bf6186c045865f0cba006400480c5007a0e3436e86d904ce0d4418088a5064a03bc1748327004d0526045865f0cba006442e8c550bf611340fe8db90236015416780c506aa23d41688148818b015432f865d0bf60f3416f80e3018a095c5ad852b068a0d920a4c1fd0032002400e823d144a1fec45187d105b60acc13d8202823707e4174874f05b60acc13d80278c4a2962010c08b0cbe19743f3885d003a31542fd842f22da3b7401385f10ca61f3c3ea87d3107e1ff40a48fe11cbe08f4168909f03f20ba416d82b3232609ec8cc85a3023600820a4cedd021a397c00e86530fa61ff43e7883f0be2009c045889d047a0b4484f81f90cc60ba416d82b323264664882850509f232640d3939a8237199c07987ab10da22b408d868f0ee60524400412d825a09da169c25b23a90abe2a38df8831b2f641e3818c8413082421d82d284bb46fc30a8188818f0cc41c0837f15dd030e06180c7071601da07dc08b01f509469959344846b1d74311421b8e561c7c16d84ac81030fac15b87810c82086c46087430b2e020493a82cc81030f841e583eb056e086c460927f0c16185c30982510bce19cc8ea92cb000606fc1cb8081046a00f2128c3eb056e086c460927f0f0219043a185970c26456a10dc6410f0209441f5825d0436185415780f50b2e10944fe800b0769086e1e58387084a0f6c10d8e5507c10f6e9a892fd000619048ea83da84370fac01e816f08e21a8432083eb15ae086a1e5c3cb23a60fe41f043cb8c820fac15b821b11ba0f2a1fcc823046f096c11b43e18c820f6e1f582cc814f17ac05343cf8dee39aa0cfc19f17390f2e41182cc87131e0438e863d0cba16a425642f98032002417c427584ea0e22121c239112e0f0c9e3907b04863b721e1c0190f12476453980608777225c63d43ab82b64af20dec1bd14590e2621c84b326a612da1bac1d900ce1dec1c58c2901b909d621c875f07110956029807481ef03dc13f422d80a62acc2dd8f5882c7022c12a40a98056210c054404b8bea012a00ac08300e9004e00a86290bfa179c049809900260034002865d0cbe4aa40b182e90e660b7c203885a8367038c02f825303664bf403a83cd034209d4116425d8c9e03d20a3c6ab0862051a04bc4b1096e071404b423784a6097401e4057a786015c11b435b8a86322a137cae705e6278a124c26f06b5041e0838248864b148c192851e86b7288c6f784c084df288c2c189f2843329d45368437150104f6159826f0431012e168804b02790cf629586030cea1b1a175c75f0eca1cfa14ac59b05d60c2a118c33d046216220eec1dd052a2de41e78b6c83bb0774620432188260c82177c48b23190b0e1dd82ee83cf11940f342c1945228e435682a993b628dc3ac8a3884ef0074a3e416d82da0802118c3d907b5085630b835a83cf304c5fc8c1928be303a0e1c01d27dd06566428629278211da0b8c01d127905a63d78c1a82cb44cc7ac84812255010e30b8042800300047724143875a0e4a021c64100a6184c021413984621382021c043001204e415f865f0cba050c2e592ff036a06ec1f882b3079504e61ad8043057e0b041df8637001218fc30585e702e209fc0b2813907ca05a20b8c65d0cbe05c413282b3025611041d682a906c905a65118a1313b2288450786870dd6079a0b2c05302d2397c4ec89f314421f7450f41139dc63e2c06590e48087190413b81130012010c8e986170c16184c32f865d11460b6c0e181bb032a0592021c6170012044c13b8053007a0854021860b114619b4337822284ef185c31f8113001209da142c285177509de36e869f0cbe197433783f884db0f0c1f08b36822719040894249849243320bcc26d154215ac5544175813205e2089c61700a6044a0b2c3fb06ea22146f941138c2e184c13f8397022604e47df41138c2e014c08993610c2e184c31b8009072e09fc13b819d0aba182c32f865d114604e4045844f02ea0acc0b284e3077109de30b861304fe0e5c089800910460b0c30588a314a237e413b85130756108423e912a87c315e45fa43bb85f6152a177ca0f05de28f21c1c0cb1df1033e1dd80cf084509b62bb85611549044e30981130c2e0e5a0bac3e114b9044e30b805302260af493a91d5007a000c455817507061182089c6130c2e09fc029826d0f124bfc042811284db184c30b827f00a600241ff878f027209b40988a0e87ff014c31f803d08c245c4303865f0cba1ccc476859907fd0f86530873514a5063e1fd818e86bb17bc1ae43258c4e0c9217bc77705ed0a6e28a948683f307e414d4213803200220fbc65d042505860fb816080ff0f8403f418f8f02063a1a2c1fb0c8d0ce61c08344845b08b452641e787ae079a19bc43d080d044e09c81131cea3f12067c0d1019e39420b6c62b02da199209fc4b5122d025e04b813f06990cce1cb80748663111403b426d84da0cc4199850f1f390cce19a83331f4909b6255826d205a0d047cd41038206132c7eb4331866e0cc419c8fd4865342bc85d8329214d113e8a0911306823f3a0bac17523f111161c58ae286b30fec1ac83008857472428e44239d5a)) (q (ReplayFast.packedGroup 6 0x1b7c02585df04fa14cc63f839a8097009c32f91d90372197401b84b70092008430b864309b610941cd40498c5207c40c18642806f0084013866b00da197c8ec81b9036e009430686150c2e022c32e801900121b7c19e80370c52190c1268587009100de6eb84172031009e010806d004a008430686150c2e08e4045865f0cba0064004804b004e088c01b86c700b20ba415982db108a11b438293c700aa410c8c9916d2332141420c4055a42a1094072851d051a1cec15540378116006400480210c1a009c111804b004a185430b865f0cba0c140f2845b0c56015423693c700d24e4401b4069847201a462a833b187e30f45168c41184204740f0808d059501a641482b9067601a4559909f20f60b44096406985ce04741c740558116006400480210c1a009c11183050c56012c30b80c504c24e441cd404b8042183430b808b0cbe197400c80090c52012c92c8917111610cc06084108097008430b808b0cba197c00c80090c1a18a42f382e905b6012c1ee80190c52190c045865d0cbe0024010860d0bce0ba430b80270866012476d80250c2a1cec6ab859f05fa08043ef9112809301241b181f0809718a490a8429084a190c002851d0b1611e201bc11502ca397c955402580d200dc00c80090cba0084306818f0c2e022c32f80270c862114111861d0c5218ac362827900b201b401292ff23b206d41fb923f07364e4402a402580da185c11c8019278e00941af833b21be45fc8c2909f20f6023c025406d8c2e05fc11b40258c2e08e486f917f220a410c8c29133213e0074207831f011e012c83d82591dba011c01281ed01e23f8490a839a80d300dc1a480210c1a185c11c808b0cbe197400c80090c7e043c1d6873305d20acc16d8365044e23b48f783a9036e4e7404b825304b247649e3806d1db900de00c80090cba0084306818f0692185430b82390116197c1b5825704b61dac01b863f021e0eb4399854105d20acc1b488ed036e012404b91d9278e01a4036d1052332410c8c980f919b900de00c80090cba0084306818f0c2a022c32f876b04b6097c12b8617004e190c42282230c5218ac1ac82b90d8a09e402c83a71d7e015497f80370606070a02ac2310b5a0152022c3050a61008601080190086085412a40278c4e1c6a010c08b0cbe197400c8009008a18fc0368763004217ec45188ed05d200b41a68053000a47540134037a78e437a010c037008a022c31f806d0042197404184b70962024c0cd8378810704640b583788043008404580450c7e01b4320865f0cba006400486370216018496d808325fe47641e181b90bfa4aa498e88ed057e05040f482188107008400c806125b6011431f865d1906042c045806d0c8200dc32f8009278e020c30488a511da0ba416d8089069e120a044c0450c820084085801900c24b6c9e38083011618fc03680090dfe0dec8ab40838032018494482a1048647b4138818c804300dc00c8083006e02ec01040838106315202ac1dd07ea08040de4045806e022c00c8009008a190c03683890e4a1bd4391866b00aa466c1078523033a001414a4055808a190c045806d10f61bdc32e8315003200240fb85fb0ec600dc0418c55024608ea022c08b0cbe00641808c9b0db2005201bc08b272205fc01b866b084a164402280750c86015464d406d8cbe0064004822305aa233430d40458c7e05fc01b866b084a164432f92ff00324e44045865d001218dc72f80450bfa4a2406982670dfe0dac3718e7507e20f44124404580324e4472f817f004e197432f803723b206e425b866b084a16142c892ff06aa0b9450a8a23143a285c4f98a0d09760e8a01bc0192722397c01380890512190490a8429084a000c27980370aba31fc15280cf06aa285445e8a1f14460b640e6942f21be3f8476e8f8520f646648c9885f0686011403685ef01e61ef472d8e97080a055c10340cf806e157431f8641004e022c32f865d0032002431b85fd25124bf445180d304ce1bfc07792db0df20dac13d8219043e4f1c6568edc806f190404580190012033c1aa81310b2a17f430c803702f1033e3208019142a287c51181cd0aee4652044c0192722009c72f841d0116197c03a836b0112033c30d928905aa0d541708a151436287c510846d08121de40a38a16819f4e4403a808b00a902764558269025502269c88075004e022c02a8cb5072a01d2013c027011617ec30d807500ab1b6432f865d003200243188728805b17ec02c80e70499009e2fd865f0cba006400482891146190431f80270f1a015401e802106d60224221804911da00b404e408986d60a2430d8089005b06ec21f806123b228545ea84a50059022636e86b50012099c17482b3049a23b4a4d8545038a475c0f7834f05da14646858d0d14ee15dc06740558bf610a421280031d36112453881c5038e0c1c8eb402787fa0eec06082e90341008662a844d004e008448581b3007900860458c550bf6197c32e80190012113402a862b03f20ba416d82b300420eec0608417060a183c0ba40218fce217400e8c55089a0b7c1aa88f50042022422a84931c9d02266d2836122ea4404766917b1ee2080c07c80450bde1f3c04480eb22ca16e41cc93d880ab1f9c045885d003a31542fd865f0cba0064004844d00aa03141aa88f500420b3c16884c9047a28943fd88a30fa2) (ReplayFast.packedGroup 6 0x2040d4806500e60efc8dc8815101a0214055839708bd02ae1f48c31077e0bfc8e4921d1db6312a042c073010201941f48597045e394c215806280ff2e845cb407988fe117c72983bc80cb020400c8a27172608a40328053159e0e5c9504065810201cc1df8019144e01e45c987050d9208340298acf00ca39647588e711d5a14041b6939510cd01e696e8c1b0aba132c969407380261d14175807306ee0b8c6e08ae90cfa10945044073a5ba02043a2855d00324fa41068145041208a40b4405d8952179a02bc05d0d49013e9ea83128087010c02b80190c2a01ca021caeb00860dfc63640438032291457581d90156100c40e87a70086013c644806700f2036405087e316ad01e600c84c91489013e3098056808731b400c8a4519460ec4644877d0156010c6018079193e051c02780570a7210e40e2923480f32bac00c8a450762322409a8c2b0c2e2eb2027c7671929010e5758019148a328c1d88c8903b202ac201881d0f86015c03c804300fe013c0428c9f0d720304653877f07d6209c2f087710e86231c2ae940d1ac9030600c8a45015605da042c01915d6291402b8135185618545d6404f99022bac02b807916ae021407681110bc6013c64f8fd31942157435c83f10dea1dfc39e87710d2a21f203fcca30032291457581d90156100c40e87c310321ecc0608b57010a04447e983e7194e145c2bd807f019a061a060c01915d6291465183b11912010c0ec80ab080620744328057018205dc65340c18efa1dfc60583ce815700645228aeb03b2015c060881d10ca31b405583d307aa0f5c6018b57194e19043bf92dd079e328c2ae9298818300645228aeb03b2102c90f87771946329c96e8148817b1ad414c4057824a02f46528019148a077c3bd805719462bac0a58073175a102c03288190f6603049678c9f04ea12fc64a40c1803229140ef8ca50ef604940a58073081620643d98aeb175a01940a880dc811b002c046405782962bac652877b003229140ef8125017a01cc5d6921f0742067c3d78c2b00ca030440e84c5193e15740d7810d0f4e325406a843902f648d402b8b568297185c05e41478032132c5224125829e329205ecaeb191200645228147192a130c65280790ef60e2c1ba915500e6002c64f8125017a1b141488c78824b32945758ca7024a31b20a3c08f1946322465281610296051c60141618032291426685b118d9052e0a5814982922d5a0a5c0810295023e327808e829f0e04636414b98da0f5c653414987aa31b20a3c3d318d9013e1e4804e80bb1e0402e41418656137a09ecf8f05de468a09dc13b0926127c83f413b9e46124478f408b81160be2098c08b027902d604580b480b7022c02d412d81161c42095c08b0489049e04581fe8247022c153411d811611ca08dc08b086504660458600822b022c0b0410f81160bc2084c08b00320024902826b007d01168ea82110006011207cc019278d03ce009920a81df004c63240bd81161e0405e40ed826a1df4a57409381161834009801900121e0413580928107193c96d84ae806f022c0414033806600da075c6170849039e2fe837281cb3d2c06690e28197032c0688f8881c7096c10881f4819f46248ce848d1f15030603282fb029d024e060821b01250316283842d000a001c07640c38b2e163c08440978ad20eaa008c011012d0306009813a817f1e248ee40bb817e308a04ec20b24c1025e001833681270adc11f40618d361cf2026c01900c21854049804d0f91024e03080918016023e3c4808d80261982026c09100c2078c046800b24aa0e04026809315020f5c3438757029614f440e835b14f621949fb8a77011e0d1c137408f89b249542da80910aba4dd45368127011e298a049c0f5039101360e482f3009a03d4649404d85e60e041eb86870eae052c026853d102e0d6c6448c8d10de024c31b85770e31024e9488b5315ae39ea048c2b514a9023e92a87c903c6023c52a83810d0e4e340a5853d103a0d6c53d886527ee032453b408f85e60ad41c0868707ae052c29e804d06b632340648c88811b18540304089998232fc26282f4810702441414069859a0a7c16340598472014a00dc01b098613346644057838206e40cb40558c2e109c11b404b813a0a72024c1c506ca1ba2022d2fd007900de85490c7064642ba019c329063a0cd4886402d80320b0a013c5610ad62fd2012c0c125b5008e34d85970a39004e0108013004a073a009c0210c1a185c045865f0cba006400480270c7e043c03682e905660b6c01b804900660c143078045005a11ec00980228093146490a851c8067197c01080190012009c087865d006e0094306804900da022c17482b305b619ac30b93c7006609840ca84250e0d00ce0369391105244cc82190df23264664882907b22da00cc65c81d28093022c32e865f0042009c012804a806f012401b8021004e01b4012860d0c2e022c32f865d0032012c71881950045012e00c8009021e0b6c174806d0c1a185430b804b04c24e44156840d080e00d4312874f018608b2025c0e325b6015a024c0270c7e00dc6ab865d0cbe022c01080190012043c16d82b305d201b4012860d0c2e0c14126860f08f6526c0db801323ee225c05a40378042009430a91bf02c9009e013866b0cbe47640dc865d006e12dc0248021036e009430a86170116))) (q (q (ReplayFast.packedGroup 6 0xb1c011804304ae007c30a800b0c1a00640048051017e225c2ce88ed0176015431a81db072630bc0ae4055941212e40e080b880a3004c03680010a7e0b1a000c001007f004c1274001807e010c12b825f06d6007c2ae86150c2e004c00c813f23da014405f8055085203ac2838511000101460218257027e007c02885470086095c8f6803f04be0dac00f855d003a185400c80850b0a015c72f8072810b185c212805480a3185c23a80050852015201fc6170086095c011806d0026093c00e8019007e02cc09f89ad23da2ffa01fc2c701fa225c0264023802601b401182c70086095c16683e5065e093a011c0190046007401f80e902e60224021825704be0dac00f86170026015421480eb0a0e0014028824e8003007402b8073136a30245668c0700ce000406b407394720b0435591ef1465014630a801d00da08e400c813f09ce09dc0288f85213e464c7f08e5f010e410c35486870151015e00e82a9003a26d4604870d180d008e00980230112010c12f801f0c2a002c00e8617003228b462080570f12164c2128c3b0256041a02bcc3f06d630f42658ad3086a0942021c01f0026010c02b851104c5015e02b80438032004c30b8615003e010c04687810f1201cc0448085084a098a044c617002648541314085803a147c9c88e5f255628b4074913280e70074039850704c501ce21285992956151c77080e90be5010e00f861500da185c009860d058e0b3402a842901d6037c2838005008649dc6fc819b14a2162c032c2cd058e158c18c8064808701549c8806d04c2004c30a8019026646fc7eb822505e6031a01fc6150121007e3358013003e185400c8042803f0f740759391003e007430a80130c1a00642b18ad70cd6042472f8072803f095c30b80130032007c44b91db037217149e38116803f004c30b83dd00da0b342148005058e15241df80eb09e6007c90a8615007e02141e2839d003a08e413d91091fce41248d2807701e204bc0a040858026185c1ee806d059a10a400f800501d6485400e860d047214748d180a30112412201fc61700260f7403682cd085200141638549003e03ac90a801d010a147403680130c1a08e400c80090126028c01f80890c6a04f2051c61500264f8422e8479049d0216009861707ba01b416682c701d613cc214801f242a185400e860d04720f141ce8393069209ec042809322163fa42de91a6810b024c25082030bd63e443ea870b10da057c0424093a096128478840578c2a002c02b408980320024382803f0c3a029a042c0a70baa18743489497221902061a1866709ae059c8f9853b0e1101fe8b9916108a63b3a032c065058d01ee06580e480f3085c068838280e7289c51c8a37067228ea032c91724ee18d40ed867e80ab004c131401b80360222028c27728260944947404f80061164214403b8e6e00ea021c117020644f424a913e80771cb433981fb052500de00c800910f900860108081006e014c0ea8074806f004c01140358d621f32019c72d0e421dc2011cf0d00460204019807b030900ce01185f701d61d943b481088047193c040875f0ed2163c08e807b088d00860408065009e008400c800900e6163c2cb8055032600cc00e807b02e21e0430a80230c7a1c8c3c7811b0e660dc43ef8c42806701cc02a92b5006601cc2cb855d00ca006496e80350086305452c8ccd015a028c265877d026d00ce03980550326165c0278317007600ca01ac05524ce01cc02a81930b1e019400c92dd006a01fc04285df006e01e41408200806f177c02a80ff00e6062c0c88065009e008492e830d006e014405a40858b2e1e2c92e8dc1076a497419687ee80ff006496e8a4300f205b40a24079983630645138c0f182e132c2af4035806a01cc02a818b0322064c2cb855d00ca013c010801925ba01e403f8a4323f202d407d81c5021e080460d8a27099635949c98ace80ff47bc8e14079806a01cc02a859700ca177c37886bd0cfe01e492e832d050501e68f78cba806b01cc02a818b0322064c2cb858f0aba019402780210032002496e8e6f0202030c27585df148647e41409267040202d40f3803506ce03ea02ac02100e6165c02a804f00421854039859700ca006496e80eb00f2070c13b81710c2e1a24026841f0b9d01e623f8077116a010c60a8a590ec23332039c02100320024009829680cb1e04079404f80ca013c00c80730c7a01e432e80b080f300240a140738ac61e0403283eb00420064004807300f633d4327858f023a111a039c119052d019601080130045013e30a802080470bac11a8092804300840118073032633d4032801900120e441cb877f009d01ce03283970032002446a85e080cb020412a402380260204106912f0045018e1f1839680970b7408a40238102008c00c807b27d201cc1f4800900961e04151404f91aa0b5a025c12d0095008e040806500c6019403983e9077e020400c92dd05fe472476d802309e643a472983af08fe013c1ab81a300a6100c40a880d06aa01fa011d2dd0032020403983bf07d20bfc8e48edb010a01e403281df0182205440680230155030620191b906fa2e8a042ca37145628d42f491b880f30194060808125ba021403c8c4c818301cc1f4808101824724031c20d00c5030604090e91ca60e5c23f4079810201942cb807307d206a41cb8078810b) (ReplayFast.packedGroup 6 0x24c14388a5004e222c3278e6318aa0a3c00a809507710056046814d051e0054244801a802b437c161808d002a01bc1a08e7500f23992019c02302de0212013c01900121b641a840238002010463980190026051420a80850c26134a010c0ef0109007636e8084801b437c163804080170074010801d0aba002c8db805c8017157400e8019004615dc013800b0eee287c0ef8bbb050a00343a886e31cf239ec267806d17d2287c0338b45158e206409a9280801b009c0118577050a007400c800b0eee287c004807700c200340338b45103a20543d380350d4e01f40198bb080fb1e1452886510ee21bf4452400d8046009c00c8577001601dc03082850eee287c0ef800d061e48f440a80350d5a1aac5e380c917d101de2bb82851776006450f81df00b612543098129061e112a030c755004e008c2bb82851776006450f81df00c201b6293800c80c315dc50f806100cf03bc00f40618eee2d1440e87a7006603bc5d840339042184c0338ac6804f007401392c100c1009e960827e804700749b0801d001600645118bf50996009c0118aca804f07843be85bf10d2207c90f92f5073e01045da8e9117a20f045df402386fe2efa00ec027003a09b40118b370ad60d4c5984023804e00742c1856d00462fc2013c01d06362cbc2c18be4804700741a9826c803b1574019806d0afe01dc1a58be10032287c0508ac70dea008c320802706de00340c083e717761dec5e681110039008e37a8013004e0dbc5dd83ed26ea2b1c26c8be9026a003403e884f0f6e008a03ec4cf09b24dac5f440778aba333a036c0330f062cca030c397009100ce2ae857907e6106c37a8aad00da01840068903003248141b7840113e61a040198b2d09961a9c1c2807f268901b600c864113e60104120403b834a0e4a01cc001042100c60008082805f184c04440278d36009a008c03b1101003e0078010803b05640be400d803a2cd400687e317e500760b9801d00fa2b2200ec01d174a0064510802f02e60e940068bf30f124d445d984670f461ef42e1800d17e615742c8858717c62fbc0ad8567159100be3208019144200345f984bf017e2f7a00ec019144200345f9801d07b2027c0178bf700622f8c2bf806d1592506c3df87bb0f7a21344288817168a1d243a58039097e2f7c13a8beb026a025c2948bef085e027201cc01d07b2077c2bf809f28361ef440b8b450f821e940068bf300723e1c06d8bdf0b0e06ac0d7827517de04145f5406d803a00645108bd70992437a01cc09f07b200740068bf3067e01b43f68bef08c62f3c2c392ee806300bc5fb800d09b62fca017c0191442077c17b881710de1fc440e88350f86027c00e821d07b218e401c8583014a4cbc38c922902ae00bc37386e5068612fc26487cf006220c423484a2801b0064564808117ee003459a8a210c8a01da040c0810c821e04051800d166a01dc13f93c48147006451084c523ba2f7a040c00d166a2e9404080191442132c5d2800d166a15e404f804103ae02a406d87a30f7a028c0a940a9801a2cd40d588a081030f7c03b400d815200845fb8081001a01aa040c08117ed02a600c84cb144101f65fb8b350032288403e807681472b244758b3480cf019c5ea409d8b0e35fa04dc3ef00420fb2038c0710079024e317863307c5024618485df03b50236020827100990226000810a810f1944326864f08ae2d62042c001072d02061eb807680ff4a141d940738082437a02fc05f0135015e2fd805680933d64009804880e3012c97e406d83be02bc3a6831080cb176402b4015802a3f22013c77f02a9002e013800b17e101761588bf50afa2f8202dc1cd0939015e000861a80ab03bc1cb40518002014a025c00100a6004c0778246809344fc24c9132808300649f480ef0081010e0d690428083014c19940398b0612f435940178daa048c02e401580fe1154125400d800209fc000836b0032184c00a80550f0a00e4000805306d6003401e85fd00320024010825d0d76005c16b88ed00a208ac0218273009604c402081cb057606fa021c78505ae1aec2fe800105c6010c02440518d76000402880e6802f01541b5800100a6003401e85fd0ca2193c325865d11a2016c001809523aa005c16240558002014c1b5800d007a006400481b704ba072c028887d0ce602f2028c7850bfa0b5c021c34515ad00e601c804306d61e140008053001a00f42fe8019001206249ef86bb0466194409386e080870dac0008053001a00f4090811f03121aec3c285fd00020064004807501a60664110809c801b0dac01c8785001a1824309800100a60064004801300ea05fc2128429059a034c00380f707ca1342006c0390c26000400c836b002a00e430487850002004c63286610466192c001800d23aa311201cc00104fd00ae8c9919909fa3f82011c1d1070a4ff200fc0390a9a287a005c57717d900060008013001643b487584a11e8d002e00580850b0a002c0008617002643b429280bf1e8e123421481f321b1002e000806d0c2e004c11c90ed1e8e4044292848d094200ac038921501d6436487587cf0fae3eec27980c50a2220fc3d690e7010243ba000c04304ae185c00583bb002601b400082cd058e008c00f86150c1a0064004803f0c6a37e4157809900d223b403280df04c5002e0008615001603d4009806d0002)) (q (ReplayFast.packedGroup 4 0x45b4008801d021a0efc00980010032002486f802f06d6006c035844d003e109421487890a0e0014003809109dd006e00d80511dba00348b6803b000206c42f5805122fe011c72f8c9c8037184c00d400d8002107402880131f0a003424f88fc801b0cec2f8841d00a2004c7c28e4d093e003409d807b0f9500360098021003a0054345800c8043395400e802100263e140718039093e45b2017cafb01c100860008044803b0084025401180220074016c04b00024b2c02240118002437c02080190012004c00682cd005a00bc339801102c62292017d0df003a04e400080130ac600cc0218afb06422aea016c0130002437c02082cd003a012c9c8802f0616004414d83210059013600080728037437c00d800100aa013200dc04d01de000400d4057876e11d2027c04322d900d601a80248017002c8ca4043802607ac08b403ba2da1fac86f8059008500d622c804f05160a62019c001003a00f402580e68063006402d402588b2015a00dc2a10091000e001801b0ca203bc0328025190600fa012c003003603bc012889725b6017c01d40038006008e01180130599006e1b58001077e02143c2801323ba03e486f801925ea007a00ac0010f1a00c2001c21505a600140018001004208444858e550066008c00c8009010a1b7430480130592) (q (ReplayFast.packedGroup 3 0x3c00284770dfa2d64031400f80024752006c001072e0e440138ed5006d002e36d800a8013184c00083970002184c003800d036248d40dc85cb00120122006c0010c9e003c029800100e100260c084cb0011002e10980168013006405b40078026013401082cd000e004c004841d06150026000803b0016001e0048007001a013c7f040098042410a003c0510026465c01090431f0a127c8b6803b004200a4008804d0512004c2f582050faa21b400380a70baa1874310801b00120314127401b8022008400e8013009a000400c90a30226033c04c806914450026086834300561a42003cf85093e00ec010804d0512) (ReplayFast.packedGroup 2 0x7e000c002804b002a000c002800900a2193c000803d02fe001c00584b70372172c1328030801717ec012800b0069000e002808f000a0024001400580020034028807501fa001400982c6801b004c07e8005058e0004011800d072e021c045400d80260b1c006809b00450016000802d00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31238 : (runProg 6 (evenMask 217) (s31238,get4 s31238 0) p31238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h70 h76 h88 h90 h96 h102 h104 h108 h114 h116 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31238 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3560,Z7193,(R u1 Z18 1)⟩,⟨Z877,Z4760,Z877,Z877⟩,⟨(R u32 Z1624 32),Z5319,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2633 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3848,(R Z7400 u88 88),(R Z191 u76 76)⟩,⟨Z1071,Z4867,Z1071,Z1071⟩,⟨(R u38 Z1928 38),Z5447,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2965,Z6762,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4116 u76 76),(R (R Z7592 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1236,(R Z4981 u76 76),Z1236,Z1236⟩,⟨Z2155,Z5764,Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R Z6902 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R Z4382 u90 90),(R Z7781 u104 104),Z694⟩,⟨(R u32 Z1407 32),Z5168,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2367,(R Z6031 u70 70),Z2367,Z2367⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7014 u70 70),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7222 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z940,Z4782,Z940,Z940⟩,⟨Z1736,Z5342,Z1736,Z1736⟩,⟨(R u49 Z2707 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3876,(R Z7472 u104 104),(R u38 Z262 38)⟩,⟨Z1088,Z4894,Z1088,Z1088⟩,⟨(R u38 Z1944 38),Z5489,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6794 u88 88),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z503,Z4194,Z7648,Z503⟩,⟨Z1291,(R Z5042 u76 76),Z1291,Z1291⟩,⟨Z2187,Z5818,Z2187,Z2187⟩,⟨Z3210,(R (R (R Z6927 u44 44) u70 70) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),Z4482,(R (R Z7836 u44 44) u108 108),(R u15 Z726 15)⟩,⟨(R Z1468 u31 31),Z5203,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2400 u102 102),(R Z6095 u70 70),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3392,(R Z7046 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3703,(R Z7265 u104 104),(R Z87 u70 70)⟩,⟨Z975,Z4803,Z975,Z975⟩,⟨Z1808,Z5381,Z1808,Z1808⟩,⟨(R u120 Z2794 120),Z6695,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3990,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u79 Z343 79)⟩,⟨Z1120,(R Z4929 u76 76),Z1120,Z1120⟩,⟨Z2035,(R Z5547 u90 90),Z2035,Z2035⟩,⟨(R u127 Z3061 127),Z6829,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4268,(R (R Z7681 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1307,Z5078,Z1307,Z1307⟩,⟨Z2318,Z5842,Z2318,Z2318⟩,⟨Z3226,(R (R Z6950 u70 70) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1501 32),Z5237,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2496,Z6218,Z2496,Z2496⟩,⟨Z3455,(R Z7100 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7318 u88 88),Z141⟩,⟨(R Z1017 u88 88),(R Z4825 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5414,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),Z6739,(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4044,(R (R Z7548 u88 88) u104 104),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1177 u88 88),(R Z4951 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2116,Z5626,Z2116,Z2116⟩,⟨(R Z3120 u108 108),(R Z6867 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4316 u90 90),Z7740,(R u79 Z645 79)⟩,⟨Z1388,(R Z5103 u90 90),Z1388,Z1388⟩,⟨(R u38 Z2350 38),(R (R Z5935 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3252 127),(R Z6982 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4738 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1519,Z5294,Z1519,Z1519⟩,⟨(R u113 Z2536 113),(R Z6363 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R (R (R Z7153 u44 44) u104 104) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7202 u88 88),(R u65 Z22 65)⟩,⟨Z889,Z4767,Z889,Z889⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5325,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u120 (R u116 Z2678 116) 120),Z6539,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,(R Z7409 u88 88),(R u1 Z201 1)⟩,⟨Z1076,Z4879,Z1076,Z1076⟩,⟨(R u38 Z1932 38),Z5466,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2981,Z6767,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),Z4130,(R (R Z7623 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1260,(R Z5015 u76 76),Z1260,Z1260⟩,⟨Z2168,Z5769,Z2168,Z2168⟩,⟨Z3188,(R Z6907 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z703,(R Z4398 u90 90),(R Z7802 u104 104),Z703⟩,⟨(R u32 Z1412 32),Z5176,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2378,(R Z6050 u70 70),Z2378,Z2378⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7020 u70 70) u104 104),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R (R Z7233 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z952,Z4786,Z952,Z952⟩,⟨(R (R Z1761 u102 102) u114 114),Z5350,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u113 Z2732 113),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z268,Z3881,(R Z7490 u88 88),Z268⟩,⟨Z1092,Z4900,Z1092,Z1092⟩,⟨Z2015,Z5495,Z2015,Z2015⟩,⟨(R u63 Z3023 63),(R Z6800 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4214,(R Z7660 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1295,(R Z5052 u76 76),Z1295,Z1295⟩,⟨(R Z2214 u44 44),Z5824,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3214,(R Z6935 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),Z4506,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1478,(R Z5208 u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6130,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z7071,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R (R Z7283 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z982,Z4808,Z982,Z982⟩,⟨Z1815,Z5396,Z1815,Z1815⟩,⟨(R u63 Z2826 63),(R Z6720 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z363,Z3998,(R Z7523 u88 88),Z363⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z4935 u76 76),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u38 Z2043 38),(R Z5562 u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3071,Z6837,Z3071,Z3071⟩⟩,⟨⟨Z579,Z4288,(R Z7690 u104 104),Z579⟩,⟨Z1341,Z5086,Z1341,Z1341⟩,⟨Z2327,Z5855,Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R (R Z6955 u70 70) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4658,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1506,Z5245,Z1506,Z1506⟩,⟨(R Z2504 u104 104),Z6287,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3464,Z7110,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3764,Z7333,Z160⟩,⟨Z1038,Z4836,Z1038,Z1038⟩,⟨Z1897,(R Z5421 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z6746,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4058 u76 76),(R Z7556 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1183,(R Z4958 u76 76),Z1183,Z1183⟩,⟨Z2125,Z5633,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R (R Z6876 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4338,Z7746,(R u79 Z656 79)⟩,⟨Z1393,(R Z5114 u90 90),Z1393,Z1393⟩,⟨Z2355,Z5962,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R (R (R Z6987 u44 44) u70 70) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4745 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1536,Z5299,Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R Z6387 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R (R Z7165 u44 44) u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u65 Z26 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z4771,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5330 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2683 116),(R (R Z6551 u44 44) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R (R Z7429 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1080,Z4884,Z1080,Z1080⟩,⟨(R u38 Z1936 38),Z5471,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2990,Z6780,Z2990,Z2990⟩⟩,⟨⟨Z471,Z4142,(R Z7636 u104 104),Z471⟩,⟨Z1280,(R Z5030 u76 76),Z1280,Z1280⟩,⟨Z2179,Z5775,Z2179,Z2179⟩,⟨Z3198,(R (R (R Z6912 u44 44) u70 70) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z710,(R Z4414 u90 90),Z7814,Z710⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5193,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2386,(R Z6063 u70 70),Z2386,Z2386⟩,⟨Z3325,(R (R (R Z7030 u44 44) u70 70) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7246,(R u1 Z44 1)⟩,⟨Z965,Z4792,Z965,Z965⟩,⟨Z1770,Z5356,Z1770,Z1770⟩,⟨(R u113 Z2743 113),Z6670,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3959,(R Z7502 u88 88),(R u15 Z317 15)⟩,⟨Z1096,(R Z4906 u76 76),Z1096,Z1096⟩,⟨(R Z2024 u104 104),Z5508,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6805 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4250,Z7666,(R u15 Z517 15)⟩,⟨Z1299,Z5068,Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z5830,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3218,(R (R (R Z6941 u44 44) u70 70) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z737 15),Z4570,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1490,Z5218,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6151 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R Z7083 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7293 u88 88),(R u65 Z116 65)⟩,⟨Z998,(R Z4813 u90 90),Z998,Z998⟩,⟨Z1822,Z5402,Z1822,Z1822⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6727 u70 70),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z372,Z4020,(R Z7529 u88 88),Z372⟩,⟨Z1130,(R Z4939 u76 76),Z1130,Z1130⟩,⟨Z2084,(R Z5573 u90 90),Z2084,Z2084⟩,⟨(R (R Z3096 u44 44) u52 52),Z6848,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z590 u44 44),Z4296,Z7703,(R Z590 u44 44)⟩,⟨(R Z1362 u31 31),Z5090,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2339,Z5862,Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z6971 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4696,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1510,Z5257,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,Z7117,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3774,Z7345,Z165⟩,⟨Z1051,Z4845,Z1051,Z1051⟩,⟨Z1917,(R Z5429 u90 90),Z1917,Z1917⟩,⟨(R u113 Z2946 113),(R Z6750 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4066 u76 76) u90 90),(R Z7562 u88 88),(R u1 Z414 1)⟩,⟨Z1188,(R Z4965 u76 76),Z1188,Z1188⟩,⟨Z2135,Z5671,Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R Z6889 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4354,(R Z7752 u104 104),(R u79 Z660 79)⟩,⟨Z1398,Z5149,Z1398,Z1398⟩,⟨(R u38 Z2359 38),Z5990,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3263 127),(R (R (R Z6996 u44 44) u70 70) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4750 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5306,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3528,Z7177,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,Z7215,(R u65 Z31 65)⟩,⟨Z924,Z4777,Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5335 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2693 116),Z6566,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,Z7442,(R u65 Z239 65)⟩,⟨Z1084,Z4889,Z1084,Z1084⟩,⟨(R u38 Z1940 38),Z5484,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2997,(R (R Z6788 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z478,Z4174,Z7644,Z478⟩,⟨(R Z1286 u90 90),(R Z5035 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u108 108),Z5782,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3202,(R (R Z6918 u70 70) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z720,Z4450,(R (R (R Z7826 u44 44) u104 104) u108 108),Z720⟩,⟨Z1447,Z5198,Z1447,Z1447⟩,⟨(R Z2395 u102 102),(R (R (R Z6082 u44 44) u70 70) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3352,(R Z7039 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R (R Z7252 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z970,Z4797,Z970,Z970⟩,⟨Z1796,Z5374,Z1796,Z1796⟩,⟨(R u38 Z2773 38),(R (R Z6683 u44 44) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3980,(R Z7510 u88 88),(R u79 Z334 79)⟩,⟨Z1102,(R Z4922 u76 76),Z1102,Z1102⟩,⟨Z2029,(R Z5525 u90 90),Z2029,Z2029⟩,⟨(R u127 Z3050 127),(R Z6822 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4260 u90 90),(R (R Z7673 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1303,Z5073,Z1303,Z1303⟩,⟨Z2241,Z5837,Z2241,Z2241⟩,⟨Z3222,(R (R Z6946 u70 70) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z744 79),Z4586,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1496,(R Z5225 u90 90),Z1496,Z1496⟩,⟨(R Z2476 u44 44),Z6190,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3445,(R (R Z7088 u88 88) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7309 u88 88),(R u65 Z127 65)⟩,⟨(R u116 Z1006 116),(R Z4819 u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u116 Z1847 116),Z5407,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2850 127),(R Z6734 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z376,Z4030,(R (R (R Z7541 u44 44) u88 88) u108 108),Z376⟩,⟨(R Z1153 u31 31),(R Z4946 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2110,(R Z5582 u90 90),Z2110,Z2110⟩,⟨(R u116 Z3106 116),(R (R Z6858 u44 44) u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4308,(R Z7714 u104 104),(R u15 Z621 15)⟩,⟨Z1371,Z5097,Z1371,Z1371⟩,⟨Z2345,Z5883,Z2345,Z2345⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z6977 u44 44) u70 70) u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4734 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u32 Z1514 32),Z5276,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2530 113),(R Z6350 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z7136,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3823,(R (R Z7357 u44 44) u108 108),Z186⟩,⟨Z1058,Z4862,Z1058,Z1058⟩,⟨(R Z1922 u102 102),Z5436,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),Z6755,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4090 u76 76),(R (R Z7573 u44 44) u108 108),(R u1 Z426 1)⟩,⟨(R u32 Z1196 32),(R (R Z4972 u76 76) u90 90),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2144,Z5703,Z2144,Z2144⟩,⟨(R u127 Z3162 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4366,(R (R Z7761 u44 44) u108 108),Z688⟩,⟨Z1402,Z5156,Z1402,Z1402⟩,⟨(R u38 Z2363 38),(R Z6002 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3270 63),(R (R (R Z7004 u44 44) u70 70) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4754 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5313 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6474 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3542,Z7189,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R Z7195 u104 104),(R u65 Z19 65)⟩,⟨Z885,Z4761,Z885,Z885⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5320,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6519,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3849,(R (R Z7404 u88 88) u104 104),(R Z192 u76 76)⟩,⟨Z1072,Z4876,Z1072,Z1072⟩,⟨(R u38 Z1929 38),Z5450,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2976,Z6763,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),Z4122,Z7604,(R u65 Z446 65)⟩,⟨Z1248,(R Z4984 u76 76),Z1248,Z1248⟩,⟨Z2156,Z5766,Z2156,Z2156⟩,⟨Z3175,(R (R Z6903 u70 70) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z695,(R Z4390 u90 90),(R (R Z7789 u44 44) u108 108),Z695⟩,⟨Z1408,Z5170,Z1408,Z1408⟩,⟨(R u38 Z2368 38),(R Z6034 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3293 127),(R Z7015 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7226,(R u1 Z37 1)⟩,⟨Z941,Z4783,Z941,Z941⟩,⟨Z1753,Z5344,Z1753,Z1753⟩,⟨(R u49 Z2719 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3878,(R Z7473 u104 104),(R u38 Z263 38)⟩,⟨Z1089,Z4896,Z1089,Z1089⟩,⟨(R u38 Z1949 38),Z5490,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6795 u88 88),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4198 u90 90),Z7650,(R (R Z506 u76 76) u90 90)⟩,⟨Z1292,(R Z5043 u76 76),Z1292,Z1292⟩,⟨(R Z2188 u108 108),Z5819,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,(R Z6930 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),Z4490,(R (R Z7844 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R Z1469 u31 31),Z5204,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2401,(R Z6098 u70 70),Z2401,Z2401⟩,⟨Z3393,(R (R Z7048 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R (R (R Z7273 u44 44) u104 104) u108 108),Z88⟩,⟨Z976,Z4805,Z976,Z976⟩,⟨Z1812,Z5390,Z1812,Z1812⟩,⟨(R (R Z2804 u102 102) u114 114),(R Z6714 u70 70),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z344 79),Z3992,(R Z7518 u88 88),(R u79 Z344 79)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z4930 u76 76),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2037,(R Z5549 u90 90),Z2037,Z2037⟩,⟨(R u127 Z3062 127),Z6830,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4282,Z7687,(R u79 Z557 79)⟩,⟨Z1308,Z5081,Z1308,Z1308⟩,⟨Z2319,Z5843,Z2319,Z2319⟩,⟨Z3227,(R (R Z6951 u70 70) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z749 79),Z4636,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1502 32),Z5239,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6255,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3456,(R (R Z7102 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z146,Z3761,(R Z7319 u88 88),Z146⟩,⟨Z1023,Z4828,Z1023,Z1023⟩,⟨Z1871,Z5417,Z1871,Z1871⟩,⟨Z2912,Z6740,Z2912,Z2912⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4046,(R (R Z7550 u88 88) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1179 u88 88),(R (R Z4952 u76 76) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2119,Z5627,Z2119,Z2119⟩,⟨Z3124,(R Z6868 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),Z4322,(R Z7741 u104 104),(R u79 Z646 79)⟩,⟨Z1389,(R Z5105 u90 90),Z1389,Z1389⟩,⟨Z2351,(R Z5954 u70 70),Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R Z6983 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4741 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1520,Z5296,Z1520,Z1520⟩,⟨(R u113 Z2537 113),(R Z6366 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R Z7157 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R Z7203 u88 88),(R u65 Z23 65)⟩,⟨Z902,Z4768,Z902,Z902⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5326,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u120 (R u116 Z2679 116) 120),(R Z6542 u104 104),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3859,Z7411,(R u1 Z207 1)⟩,⟨Z1077,Z4881,Z1077,Z1077⟩,⟨(R u38 Z1933 38),Z5467,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2984,Z6769,Z2984,Z2984⟩⟩,⟨⟨Z455,Z4132,(R (R Z7625 u44 44) u108 108),Z455⟩,⟨Z1273,(R Z5016 u76 76),Z1273,Z1273⟩,⟨Z2169,Z5770,Z2169,Z2169⟩,⟨Z3194,(R Z6908 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z704,(R Z4402 u90 90),(R (R Z7808 u44 44) u108 108),Z704⟩,⟨(R u32 Z1413 32),Z5178,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2380,(R Z6054 u70 70),Z2380,Z2380⟩,⟨Z3317,(R (R Z7021 u70 70) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z7236,(R u1 Z41 1)⟩,⟨Z960,Z4787,Z960,Z960⟩,⟨(R Z1762 u114 114),Z5351,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2733 113),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3882,(R (R Z7494 u88 88) u104 104),Z300⟩,⟨Z1093,Z4903,Z1093,Z1093⟩,⟨Z2016,Z5499,Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4234,(R (R Z7662 u44 44) u108 108),(R Z510 u90 90)⟩,⟨Z1296,Z5057,Z1296,Z1296⟩,⟨Z2229,Z5826,Z2229,Z2229⟩,⟨Z3215,(R Z6936 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),Z4510,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1480,Z5212,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3417,Z7074,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R (R Z7285 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z984,Z4809,Z984,Z984⟩,⟨Z1817,Z5398,Z1817,Z1817⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6721 u70 70),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z365,Z4002,(R (R Z7524 u88 88) u104 104),Z365⟩,⟨(R Z1127 u70 70),(R Z4936 u76 76),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨(R u38 Z2045 38),(R Z5564 u90 90),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3093 u52 52),(R Z6841 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z586,Z4290,Z7695,Z586⟩,⟨Z1343,Z5087,Z1343,Z1343⟩,⟨Z2329,Z5856,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R (R Z6957 u70 70) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4678,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1507,Z5248,Z1507,Z1507⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6294 u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3465,(R Z7111 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3765,(R Z7336 u104 104),Z161⟩,⟨Z1044,Z4837,Z1044,Z1044⟩,⟨Z1911,(R Z5423 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z4060 u76 76),(R (R (R Z7557 u44 44) u88 88) u108 108),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u32 Z1184 32),(R Z4959 u76 76),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2131,Z5639,Z2131,Z2131⟩,⟨(R u63 Z3128 63),(R (R Z6877 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4340,Z7747,(R u79 Z657 79)⟩,⟨Z1394,Z5120,Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R Z5974 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3259 127),(R Z6990 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z811,(R Z4746 u76 76),Z811,Z811⟩,⟨Z1546,Z5301,Z1546,Z1546⟩,⟨(R u49 Z2548 49),(R Z6394 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,(R (R Z7166 u44 44) u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7211 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4772,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5332 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 (R u116 Z2690 116) 120),Z6555,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,Z7433,(R u65 Z233 65)⟩,⟨Z1081,Z4885,Z1081,Z1081⟩,⟨(R u38 Z1937 38),Z5472,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2991,Z6781,Z2991,Z2991⟩⟩,⟨⟨Z472,Z4150,(R (R Z7638 u44 44) u108 108),Z472⟩,⟨(R Z1282 u90 90),(R Z5031 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,Z5778,Z2180,Z2180⟩,⟨Z3199,(R Z6913 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z716,(R Z4415 u90 90),(R (R (R Z7818 u44 44) u104 104) u108 108),Z716⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5194 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2387,(R Z6066 u70 70),Z2387,Z2387⟩,⟨Z3327,(R Z7032 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7247,(R u1 Z45 1)⟩,⟨Z966,Z4793,Z966,Z966⟩,⟨Z1785,Z5358,Z1785,Z1785⟩,⟨(R u113 Z2744 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3974 u76 76),(R Z7504 u88 88),(R u15 Z320 15)⟩,⟨Z1097,(R Z4911 u76 76),Z1097,Z1097⟩,⟨(R Z2025 u104 104),(R Z5514 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3042,(R (R Z6813 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z518 15),Z4254,(R (R (R Z7668 u44 44) u104 104) u108 108),(R u15 Z518 15)⟩,⟨Z1300,Z5069,Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z5831,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3219,(R Z6942 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4574,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1491,Z5220,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6163,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,(R Z7084 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7296,(R u65 Z117 65)⟩,⟨(R u116 Z1000 116),(R Z4814 u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1825,Z5403,Z1825,Z1825⟩,⟨(R u127 Z2846 127),Z6731,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z373,Z4022,(R Z7530 u88 88),Z373⟩,⟨Z1132,(R Z4942 u76 76),Z1132,Z1132⟩,⟨Z2104,(R Z5575 u90 90),Z2104,Z2104⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6851 u44 44) u108 108),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z591 u44 44),Z4298,Z7706,(R Z591 u44 44)⟩,⟨(R Z1364 u31 31),Z5092,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2342,Z5864,Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R Z6972 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4714,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u32 Z1511 32),Z5269,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2514 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,(R (R Z7123 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z173,Z3810,Z7351,Z173⟩,⟨Z1052,Z4848,Z1052,Z1052⟩,⟨(R Z1918 u102 102),(R Z5430 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),Z6751,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4068 u76 76) u90 90),(R Z7566 u88 88),(R u1 Z415 1)⟩,⟨(R u32 Z1190 32),(R (R Z4966 u76 76) u90 90),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2136,Z5683,Z2136,Z2136⟩,⟨(R u127 Z3152 127),(R Z6890 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4356,(R Z7753 u104 104),Z671⟩,⟨(R u32 Z1399 32),Z5150,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2360,Z5991,Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R Z6997 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4751,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1550 u96 96),Z5308,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2608 49),Z6450,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3531,(R Z7181 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,Z7216,(R u65 Z32 65)⟩,⟨Z927,Z4778,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5336 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2697 u114 114) 116),(R (R Z6582 u44 44) u108 108),(R u116 (R Z2697 u114 114) 116),(R u116 (R Z2697 u114 114) 116)⟩⟩,⟨⟨Z255,Z3873,Z7443,Z255⟩,⟨Z1085,Z4890,Z1085,Z1085⟩,⟨(R u38 Z1941 38),Z5486,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3003,Z6789,Z3003,Z3003⟩⟩,⟨⟨Z483,Z4186,(R Z7645 u104 104),Z483⟩,⟨Z1287,(R Z5036 u76 76),Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z5784,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3203,(R Z6920 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R Z721 u70 70),Z4454,(R Z7828 u104 104),(R Z721 u70 70)⟩,⟨Z1452,Z5200,Z1452,Z1452⟩,⟨(R Z2396 u102 102),(R (R (R Z6083 u44 44) u70 70) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3357,Z7041,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z7256,(R u65 Z69 65)⟩,⟨Z971,Z4798,Z971,Z971⟩,⟨Z1797,Z5375,Z1797,Z1797⟩,⟨(R Z2775 u56 56),(R (R Z6684 u44 44) u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u79 Z335 79),Z3982,(R Z7511 u88 88),(R u79 Z335 79)⟩,⟨Z1107,(R (R Z4923 u76 76) u90 90),Z1107,Z1107⟩,⟨(R u38 Z2031 38),(R Z5530 u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3051 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4262,Z7677,(R u79 Z550 79)⟩,⟨Z1304,(R Z5074 u90 90),Z1304,Z1304⟩,⟨Z2295,Z5838,Z2295,Z2295⟩,⟨Z3223,(R (R Z6947 u70 70) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z745 79),Z4622,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1497,(R Z5231 u90 90),Z1497,Z1497⟩,⟨(R Z2477 u44 44),Z6194,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3451,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7310 u88 88),(R u65 Z128 65)⟩,⟨(R u116 Z1011 116),(R Z4820 u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1848,Z5408,Z1848,Z1848⟩,⟨(R u127 Z2852 127),Z6735,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z4034,(R Z7542 u88 88),Z377⟩,⟨(R Z1154 u31 31),(R Z4947 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2112,(R Z5586 u90 90),Z2112,Z2112⟩,⟨(R u116 Z3108 116),Z6861,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4310,(R Z7716 u104 104),(R u15 Z622 15)⟩,⟨Z1375,Z5098,Z1375,Z1375⟩,⟨Z2347,Z5907,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6978 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4735 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1515 32),Z5285,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2531 113),(R Z6354 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,Z7144,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3830,(R (R (R Z7378 u44 44) u104 104) u108 108),(R Z188 u76 76)⟩,⟨Z1063,Z4863,Z1063,Z1063⟩,⟨(R u38 Z1925 38),Z5439,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2956 113),Z6756,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4098 u76 76),Z7577,(R u65 Z434 65)⟩,⟨(R u32 Z1199 32),(R (R Z4973 u76 76) u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2145,Z5761,Z2145,Z2145⟩,⟨(R u127 Z3163 127),(R (R (R Z6896 u44 44) u70 70) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4368,(R (R Z7762 u44 44) u108 108),Z689⟩,⟨Z1404,Z5165,Z1404,Z1404⟩,⟨Z2364,(R (R Z6010 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7009 u70 70) u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4755,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5314,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6475 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3546,Z7190,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R (R Z7197 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z887,Z4764,Z887,Z887⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5321,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2635 113),Z6534,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3854,(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z193 u76 76)⟩,⟨Z1074,Z4877,Z1074,Z1074⟩,⟨(R u38 Z1930 38),Z5452,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2977,Z6764,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),Z4126,(R (R (R Z7613 u44 44) u104 104) u108 108),(R u65 Z447 65)⟩,⟨Z1257,(R Z4989 u76 76),Z1257,Z1257⟩,⟨(R Z2158 u44 44),Z5767,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3177,(R Z6905 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z696,(R Z4394 u90 90),(R (R (R Z7798 u44 44) u104 104) u108 108),Z696⟩,⟨Z1410,Z5171,Z1410,Z1410⟩,⟨Z2375,(R Z6042 u70 70),Z2375,Z2375⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R (R (R Z7017 u44 44) u70 70) u104 104) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7227,(R u1 Z38 1)⟩,⟨Z948,Z4784,Z948,Z948⟩,⟨(R (R Z1759 u102 102) u114 114),Z5347,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u113 Z2727 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3879,(R (R Z7481 u44 44) u108 108),(R u38 Z265 38)⟩,⟨Z1090,Z4897,Z1090,Z1090⟩,⟨Z2001,Z5492,Z2001,Z2001⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6796 u88 88),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R Z507 u76 76),Z4202,Z7651,(R Z507 u76 76)⟩,⟨Z1293,(R Z5045 u76 76),Z1293,Z1293⟩,⟨Z2189,Z5822,Z2189,Z2189⟩,⟨Z3212,(R (R Z6932 u70 70) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z728 15),Z4494,(R (R Z7845 u44 44) u108 108),(R u15 Z728 15)⟩,⟨(R Z1470 u31 31),Z5206,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6102,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,Z7052,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R Z7276 u104 104),(R u1 Z91 1)⟩,⟨Z978,Z4806,Z978,Z978⟩,⟨Z1813,Z5393,Z1813,Z1813⟩,⟨Z2806,(R Z6716 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),(R Z3994 u90 90),(R Z7520 u88 88),(R u79 Z346 79)⟩,⟨(R Z1124 u88 88),(R Z4931 u76 76),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2039,(R Z5550 u90 90),Z2039,Z2039⟩,⟨(R u127 Z3063 127),(R Z6832 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4284,Z7688,(R Z562 u76 76)⟩,⟨Z1311,Z5082,Z1311,Z1311⟩,⟨Z2321,Z5845,Z2321,Z2321⟩,⟨Z3228,(R (R (R Z6952 u70 70) u88 88) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z751 79),Z4642,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1503 32),Z5240,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6274 u44 44) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7320,Z158⟩,⟨Z1025,Z4833,Z1025,Z1025⟩,⟨(R u38 Z1873 38),(R Z5418 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2914 49),(R Z6741 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4048,(R (R Z7551 u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R Z1180 u88 88),(R Z4954 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,Z5628,Z2121,Z2121⟩,⟨(R u63 Z3125 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4324,(R (R Z7743 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1390,(R Z5108 u90 90),Z1390,Z1390⟩,⟨Z2352,Z5959,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z6984 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4743 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1534,Z5297,Z1534,Z1534⟩,⟨(R u113 Z2538 113),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R (R Z7158 u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7204 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z912 u90 90) u114 114),Z4769,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5327 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6547,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u1 Z212 1),Z3860,Z7412,(R u1 Z212 1)⟩,⟨Z1078,Z4882,Z1078,Z1078⟩,⟨(R u38 Z1934 38),Z5468,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2988,(R (R Z6774 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z459,(R Z4134 u90 90),(R (R Z7626 u44 44) u108 108),Z459⟩,⟨Z1274,(R Z5017 u76 76),Z1274,Z1274⟩,⟨Z2170,Z5773,Z2170,Z2170⟩,⟨Z3195,(R Z6909 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z707,(R Z4406 u90 90),(R (R Z7810 u44 44) u108 108),Z707⟩,⟨Z1414,Z5179,Z1414,Z1414⟩,⟨Z2381,(R Z6059 u70 70),Z2381,Z2381⟩,⟨Z3321,(R (R (R Z7027 u44 44) u70 70) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7237,(R u1 Z42 1)⟩,⟨Z961,Z4789,Z961,Z961⟩,⟨(R (R Z1763 u102 102) u114 114),Z5353,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2738 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3884,(R Z7500 u88 88),(R u15 Z308 15)⟩,⟨Z1094,(R Z4904 u76 76),Z1094,Z1094⟩,⟨Z2019,Z5504,Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z6802 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4238,Z7663,(R (R Z511 u76 76) u90 90)⟩,⟨Z1297,(R Z5059 u90 90),Z1297,Z1297⟩,⟨Z2230,Z5827,Z2230,Z2230⟩,⟨Z3216,(R Z6937 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z734 15),Z4560,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1481,Z5215,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6147,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3418,(R (R Z7077 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z113,Z3719,(R (R Z7286 u44 44) u108 108),Z113⟩,⟨Z987,Z4811,Z987,Z987⟩,⟨Z1818,Z5399,Z1818,Z1818⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z6724 u70 70) u104 104),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z366,Z4010,(R (R (R Z7526 u44 44) u88 88) u108 108),Z366⟩,⟨(R (R Z1128 u70 70) u88 88),(R Z4937 u76 76),(R (R Z1128 u70 70) u88 88),(R (R Z1128 u70 70) u88 88)⟩,⟨Z2048,(R Z5568 u90 90),Z2048,Z2048⟩,⟨(R Z3094 u44 44),(R (R Z6843 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4292,(R Z7698 u104 104),(R Z588 u44 44)⟩,⟨Z1344,(R Z5088 u90 90),Z1344,Z1344⟩,⟨Z2330,Z5858,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R (R Z6958 u70 70) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1508,Z5254,Z1508,Z1508⟩,⟨(R u49 Z2509 49),Z6307,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,Z7112,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z162,Z3769,(R (R Z7338 u44 44) u108 108),Z162⟩,⟨Z1046,Z4839,Z1046,Z1046⟩,⟨Z1912,(R Z5424 u90 90),Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z6748,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,(R Z4062 u76 76),(R (R (R Z7559 u44 44) u88 88) u108 108),Z406⟩,⟨Z1185,(R Z4962 u76 76),Z1185,Z1185⟩,⟨Z2133,Z5643,Z2133,Z2133⟩,⟨(R u63 Z3137 63),Z6879,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4342,(R (R (R Z7749 u44 44) u104 104) u108 108),(R u79 Z658 79)⟩,⟨(R u32 Z1395 32),Z5128,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u38 Z2357 38),Z5978,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3260 127),(R Z6993 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5303,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6410,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R Z7174 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7213 u88 88),(R u65 Z29 65)⟩,⟨Z917,Z4774,Z917,Z917⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5333 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6562,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,Z7436,(R u65 Z237 65)⟩,⟨Z1082,Z4887,Z1082,Z1082⟩,⟨(R u38 Z1938 38),Z5481,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2992,Z6782,Z2992,Z2992⟩⟩,⟨⟨Z473,Z4158,Z7641,Z473⟩,⟨(R Z1283 u90 90),(R Z5032 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2181,Z5779,Z2181,Z2181⟩,⟨Z3200,(R Z6915 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R Z718 u70 70),(R Z4416 u90 90),(R (R (R Z7823 u44 44) u104 104) u108 108),(R Z718 u70 70)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5195,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2390,(R Z6071 u70 70),Z2390,Z2390⟩,⟨Z3342,(R Z7036 u70 70),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7249,(R u65 Z63 65)⟩,⟨Z967,Z4794,Z967,Z967⟩,⟨Z1787,Z5359,Z1787,Z1787⟩,⟨(R u113 Z2745 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3976 u76 76),(R (R Z7505 u88 88) u104 104),(R u79 Z328 79)⟩,⟨Z1098,(R Z4919 u76 76),Z1098,Z1098⟩,⟨(R Z2027 u104 104),(R Z5519 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3045 127),Z6817,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4256,(R Z7669 u104 104),(R u15 Z519 15)⟩,⟨Z1301,Z5071,Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z5833,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3220,(R Z6944 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z742 79),Z4576,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1494,Z5221,Z1494,Z1494⟩,⟨Z2454,(R Z6178 u88 88),Z2454,Z2454⟩,⟨Z3437,(R Z7085 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R Z7307 u88 88),(R u65 Z118 65)⟩,⟨Z1004,(R Z4816 u90 90),Z1004,Z1004⟩,⟨Z1831,Z5404,Z1831,Z1831⟩,⟨(R u127 Z2847 127),Z6732,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z374,Z4024,(R (R (R Z7534 u44 44) u88 88) u108 108),Z374⟩,⟨Z1141,(R Z4944 u76 76),Z1141,Z1141⟩,⟨Z2107,(R Z5577 u90 90),Z2107,Z2107⟩,⟨(R u116 Z3099 116),Z6854,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z618,Z4300,Z7710,Z618⟩,⟨(R Z1366 u31 31),Z5094,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2343,Z5865,Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z6974 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4718,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1512 32),Z5273,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2518 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3493,Z7127,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z179,Z3813,Z7352,Z179⟩,⟨Z1053,Z4860,Z1053,Z1053⟩,⟨(R Z1919 u102 102),Z5431,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),Z6752,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4070 u76 76),Z7567,(R u1 Z420 1)⟩,⟨(R u32 Z1193 32),(R (R Z4969 u76 76) u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2141,Z5685,Z2141,Z2141⟩,⟨(R u127 Z3153 127),(R Z6891 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,Z4362,(R (R Z7754 u44 44) u108 108),Z676⟩,⟨(R u32 Z1400 32),Z5151,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2361,Z5994,Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R Z6999 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4752,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1551 u90 90),Z5309,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2610 49),Z6454,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R (R Z7183 u44 44) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3618,Z7218,(R u65 Z34 65)⟩,⟨Z935,Z4779,Z935,Z935⟩,⟨Z1712,(R Z5338 u90 90),Z1712,Z1712⟩,⟨Z2700,(R (R Z6583 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u38 Z256 38),Z3874,(R (R Z7448 u44 44) u108 108),(R u38 Z256 38)⟩,⟨Z1086,Z4892,Z1086,Z1086⟩,⟨(R u38 Z1942 38),Z5487,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z3012 u114 114),Z6791,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z484,Z4190,Z7646,Z484⟩,⟨Z1289,(R Z5037 u76 76),Z1289,Z1289⟩,⟨(R Z2185 u108 108),Z5785,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3208,(R Z6921 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R Z722 u70 70),Z4462,(R Z7832 u104 104),(R Z722 u70 70)⟩,⟨Z1464,Z5201,Z1464,Z1464⟩,⟨(R Z2398 u102 102),(R (R (R Z6084 u44 44) u70 70) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R (R Z7260 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z972,(R Z4799 u90 90),Z972,Z972⟩,⟨Z1798,Z5378,Z1798,Z1798⟩,⟨(R u120 Z2781 120),(R (R Z6686 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3983,(R Z7514 u88 88),(R u79 Z340 79)⟩,⟨Z1109,(R Z4924 u76 76),Z1109,Z1109⟩,⟨(R u38 Z2032 38),(R Z5531 u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3056 127),Z6825,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4264,(R (R Z7678 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1305,Z5075,Z1305,Z1305⟩,⟨Z2300,Z5839,Z2300,Z2300⟩,⟨Z3224,(R (R Z6948 u70 70) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z746 79),Z4626,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1499,(R Z5233 u90 90),Z1499,Z1499⟩,⟨Z2478,Z6198,Z2478,Z2478⟩,⟨Z3452,(R Z7094 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R (R Z7313 u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R u116 Z1012 116),(R Z4822 u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u116 Z1854 116),Z5410,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6736,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨Z378,Z4036,(R Z7544 u88 88),Z378⟩,⟨Z1167,(R Z4948 u76 76),Z1167,Z1167⟩,⟨Z2113,Z5611,Z2113,Z2113⟩,⟨(R u116 Z3112 116),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4312,(R (R Z7726 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1376,Z5100,Z1376,Z1376⟩,⟨Z2348,Z5911,Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R Z6980 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4736 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u32 Z1516 32),Z5288,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2533 113),(R Z6359 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z7148,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3842,(R Z7379 u104 104),(R Z189 u76 76)⟩,⟨Z1064,Z4864,Z1064,Z1064⟩,⟨(R u38 Z1926 38),Z5441,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2958 113),(R Z6757 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4106 u76 76),(R (R Z7583 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R Z1205 u56 56),(R (R Z4975 u76 76) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2146,Z5762,Z2146,Z2146⟩,⟨(R u127 Z3164 127),(R Z6897 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R Z4370 u90 90),Z7764,Z692⟩,⟨(R u32 Z1405 32),Z5166,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u38 Z2365 38),(R (R Z6011 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7011 u44 44) u70 70) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z864,Z4756,Z864,Z864⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5315,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6476 u44 44) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3547,Z7191,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7201,(R u65 Z21 65)⟩,⟨Z888,Z4766,Z888,Z888⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5323,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2636 113),Z6538,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3855,(R Z7407 u88 88),(R u1 Z200 1)⟩,⟨Z1075,Z4878,Z1075,Z1075⟩,⟨(R u38 Z1931 38),Z5453,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2978,(R Z6765 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R Z7617 u104 104),(R u65 Z450 65)⟩,⟨Z1259,(R Z5013 u76 76),Z1259,Z1259⟩,⟨Z2167,Z5768,Z2167,Z2167⟩,⟨Z3187,(R Z6906 u70 70),Z3187,Z3187⟩⟩,⟨⟨Z697,(R Z4395 u90 90),(R Z7801 u104 104),Z697⟩,⟨(R u32 Z1411 32),Z5172,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2377,(R (R Z6046 u70 70) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3296 127),(R (R Z7018 u70 70) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7231 u104 104),(R u1 Z39 1)⟩,⟨Z951,(R Z4785 u90 90),Z951,Z951⟩,⟨(R Z1760 u102 102),Z5348,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2731 113),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3880,(R Z7489 u88 88),(R u38 Z267 38)⟩,⟨Z1091,Z4899,Z1091,Z1091⟩,⟨Z2002,Z5493,Z2002,Z2002⟩,⟨Z3018,(R (R Z6799 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4206,(R (R Z7655 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨Z1294,(R Z5047 u76 76),Z1294,Z1294⟩,⟨(R Z2212 u44 44),Z5823,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3213,(R Z6934 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z730 15),Z4498,(R (R Z7848 u44 44) u108 108),(R u15 Z730 15)⟩,⟨(R Z1471 u31 31),Z5207,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6123,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z7057,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7277 u104 104),(R u1 Z92 1)⟩,⟨Z981,Z4807,Z981,Z981⟩,⟨Z1814,Z5395,Z1814,Z1814⟩,⟨(R u63 Z2824 63),(R Z6719 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z353,(R Z3996 u90 90),(R Z7521 u88 88),Z353⟩,⟨(R (R Z1125 u70 70) u88 88),(R Z4933 u76 76),(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨(R u38 Z2041 38),(R Z5561 u90 90),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3068,(R (R Z6834 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z568,Z4286,Z7689,Z568⟩,⟨Z1314,Z5084,Z1314,Z1314⟩,⟨Z2326,Z5853,Z2326,Z2326⟩,⟨Z3229,(R (R (R (R Z6954 u44 44) u70 70) u88 88) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z752 79),Z4646,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1504 32),Z5243,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2503 u108 108),Z6279,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3460,Z7108,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7321,Z159⟩,⟨Z1027,Z4834,Z1027,Z1027⟩,⟨(R u38 Z1874 38),(R Z5419 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2920 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z4054 u76 76),(R (R (R Z7552 u44 44) u88 88) u108 108),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1181,(R Z4956 u76 76),Z1181,Z1181⟩,⟨Z2122,Z5630,Z2122,Z2122⟩,⟨(R u63 Z3126 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4330,Z7744,(R u79 Z648 79)⟩,⟨Z1392,(R Z5113 u90 90),Z1392,Z1392⟩,⟨(R u38 Z2353 38),Z5960,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3256 127),(R (R Z6985 u70 70) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4744 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1535,Z5298,Z1535,Z1535⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R (R Z6383 u44 44) u88 88) u108 108),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3519,(R (R Z7163 u44 44) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R Z7208 u88 88) u104 104),(R u65 Z25 65)⟩,⟨(R Z913 u114 114),(R Z4770 u90 90),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5328 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2681 116),(R (R Z6550 u44 44) u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R Z7427 u104 104),(R u1 Z213 1)⟩,⟨Z1079,Z4883,Z1079,Z1079⟩,⟨(R u38 Z1935 38),Z5469,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2989,(R Z6779 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z460,Z4138,Z7633,Z460⟩,⟨Z1277,(R Z5019 u76 76),Z1277,Z1277⟩,⟨Z2172,Z5774,Z2172,Z2172⟩,⟨Z3196,(R (R Z6910 u70 70) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z709,(R Z4413 u90 90),Z7813,Z709⟩,⟨Z1429,Z5181,Z1429,Z1429⟩,⟨Z2384,(R Z6062 u70 70),Z2384,Z2384⟩,⟨Z3324,(R (R (R Z7029 u44 44) u70 70) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R (R Z7243 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z964,Z4791,Z964,Z964⟩,⟨Z1765,Z5355,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3919 u90 90),(R Z7501 u88 88),(R u15 Z309 15)⟩,⟨Z1095,(R Z4905 u76 76),Z1095,Z1095⟩,⟨Z2022,Z5505,Z2022,Z2022⟩,⟨(R u63 Z3035 63),(R Z6804 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,Z4246,Z7665,Z512⟩,⟨Z1298,Z5066,Z1298,Z1298⟩,⟨Z2235,Z5828,Z2235,Z2235⟩,⟨Z3217,(R (R Z6939 u70 70) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),Z4566,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1482,Z5216,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6150 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,(R Z7082 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7292,(R u65 Z115 65)⟩,⟨(R Z996 u52 52),Z4812,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1819,Z5401,Z1819,Z1819⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R (R Z6726 u44 44) u70 70) u108 108),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z369,Z4018,(R Z7527 u88 88),Z369⟩,⟨Z1129,(R (R Z4938 u76 76) u90 90),Z1129,Z1129⟩,⟨Z2083,(R Z5570 u90 90),Z2083,Z2083⟩,⟨(R (R Z3095 u44 44) u52 52),Z6847,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z589 u44 44),Z4294,(R (R Z7700 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1361,Z5089,Z1361,Z1361⟩,⟨Z2338,Z5859,Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z6960 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4694,Z758,Z758⟩,⟨Z1509,Z5256,Z1509,Z1509⟩,⟨(R u49 Z2510 49),Z6310,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R (R Z7113 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3771,Z7342,Z164⟩,⟨Z1048,Z4843,Z1048,Z1048⟩,⟨Z1913,(R Z5427 u90 90),Z1913,Z1913⟩,⟨(R u113 Z2943 113),Z6749,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4064 u76 76),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z411 1)⟩,⟨(R u32 Z1187 32),(R Z4964 u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2134,Z5670,Z2134,Z2134⟩,⟨(R u63 Z3140 63),(R (R Z6887 u70 70) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4350,(R Z7750 u104 104),(R u79 Z659 79)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨Z2358,Z5982,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R (R Z6994 u70 70) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4749 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5305,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6414,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3527,Z7176,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7214 u88 88),(R u65 Z30 65)⟩,⟨Z922,Z4776,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5334 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 (R u116 Z2692 116) 120),Z6563,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R (R Z7439 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1083,Z4888,Z1083,Z1083⟩,⟨(R u38 Z1939 38),Z5483,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2994,Z6785,Z2994,Z2994⟩⟩,⟨⟨Z475,Z4170,Z7642,Z475⟩,⟨(R Z1285 u90 90),(R Z5034 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,Z5781,Z2182,Z2182⟩,⟨Z3201,(R Z6916 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R Z719 u70 70),(R Z4418 u90 90),(R (R (R Z7825 u44 44) u104 104) u108 108),(R Z719 u70 70)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5196,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2393,(R Z6078 u70 70),Z2393,Z2393⟩,⟨Z3345,Z7038,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7250 u104 104),(R u65 Z64 65)⟩,⟨Z969,Z4795,Z969,Z969⟩,⟨Z1789,Z5362,Z1789,Z1789⟩,⟨Z2753,(R (R Z6682 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z3978,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u79 Z331 79)⟩,⟨Z1100,(R Z4921 u76 76),Z1100,Z1100⟩,⟨(R Z2028 u104 104),(R Z5522 u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3049 127),Z6819,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4258 u90 90),(R Z7672 u104 104),(R u15 Z530 15)⟩,⟨Z1302,Z5072,Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z5834,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3221,(R Z6945 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z743 79),Z4582,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1495,(R Z5222 u90 90),Z1495,Z1495⟩,⟨(R Z2475 u44 44),Z6186,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3439,(R Z7087 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7308 u88 88),(R u65 Z126 65)⟩,⟨(R u116 Z1005 116),(R Z4818 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5406,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u127 Z2849 127),Z6733,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,Z4026,(R (R Z7539 u88 88) u104 104),Z375⟩,⟨Z1142,(R Z4945 u76 76),Z1142,Z1142⟩,⟨Z2108,(R Z5579 u90 90),Z2108,Z2108⟩,⟨Z3101,Z6855,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z620 15),Z4306,(R (R (R Z7713 u44 44) u104 104) u108 108),(R u15 Z620 15)⟩,⟨Z1369,Z5095,Z1369,Z1369⟩,⟨Z2344,(R Z5879 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R (R Z6975 u70 70) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4733 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 Z1513 32),Z5275,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2524 49),Z6335,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R (R Z7132 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z180,Z3817,(R Z7355 u104 104),Z180⟩,⟨Z1057,Z4861,Z1057,Z1057⟩,⟨(R Z1920 u102 102),Z5433,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),Z6753,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4082 u76 76),(R Z7571 u104 104),(R u1 Z424 1)⟩,⟨Z1194,(R (R Z4971 u76 76) u90 90),Z1194,Z1194⟩,⟨Z2142,Z5694,Z2142,Z2142⟩,⟨(R u127 Z3154 127),(R Z6893 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4364,(R (R Z7759 u44 44) u108 108),Z682⟩,⟨(R u32 Z1401 32),Z5152,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u38 Z2362 38),Z5999,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7000 u70 70),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4753,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5312,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6466 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3538,(R Z7188 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,(R Z7220 u104 104),Z35⟩,⟨Z936,Z4780,Z936,Z936⟩,⟨(R u38 Z1723 38),(R Z5339 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2706 49),Z6598,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z261,Z3875,(R (R (R Z7469 u44 44) u104 104) u108 108),Z261⟩,⟨Z1087,Z4893,Z1087,Z1087⟩,⟨(R u38 Z1943 38),Z5488,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6793 u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z492,Z4192,(R (R Z7647 u44 44) u108 108),Z492⟩,⟨Z1290,(R Z5040 u76 76),Z1290,Z1290⟩,⟨(R Z2186 u108 108),Z5817,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3209,(R (R Z6925 u70 70) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z723 u70 70),Z4466,(R (R Z7833 u44 44) u108 108),(R Z723 u70 70)⟩,⟨Z1465,Z5202,Z1465,Z1465⟩,⟨(R Z2399 u102 102),(R Z6087 u70 70),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3378,Z7044,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,Z7264,(R u65 Z71 65)⟩,⟨Z973,Z4800,Z973,Z973⟩,⟨Z1799,Z5380,Z1799,Z1799⟩,⟨(R u120 Z2783 120),(R (R Z6687 u44 44) u108 108),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3986,(R (R Z7515 u88 88) u104 104),(R u79 Z341 79)⟩,⟨Z1111,(R Z4927 u76 76),Z1111,Z1111⟩,⟨(R u38 Z2034 38),(R Z5543 u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3057 127),Z6827,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4266,(R (R Z7680 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1306,Z5076,Z1306,Z1306⟩,⟨Z2304,Z5841,Z2304,Z2304⟩,⟨Z3225,(R (R Z6949 u70 70) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z747 79),Z4630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1500,(R Z5234 u90 90),Z1500,Z1500⟩,⟨(R Z2479 u44 44),(R (R Z6214 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3454,Z7098,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z130 65)⟩,⟨(R u116 Z1016 116),(R Z4824 u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u116 Z1860 116),Z5413,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6737,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨Z379,Z4042,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z379⟩,⟨(R Z1176 u88 88),(R Z4950 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2115,Z5615,Z2115,Z2115⟩,⟨(R u116 Z3115 116),(R Z6865 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z643,(R Z4314 u90 90),(R (R Z7736 u44 44) u108 108),Z643⟩,⟨Z1382,Z5101,Z1382,Z1382⟩,⟨Z2349,Z5915,Z2349,Z2349⟩,⟨(R u127 Z3250 127),(R Z6981 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4737 u76 76) u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1517,Z5290,Z1517,Z1517⟩,⟨(R u113 Z2534 113),(R Z6362 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,Z7151,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z190,Z3847,(R Z7381 u104 104),Z190⟩,⟨Z1070,Z4866,Z1070,Z1070⟩,⟨(R u38 Z1927 38),Z5442,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2961,(R (R Z6759 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R Z4114 u76 76),Z7587,(R u65 Z440 65)⟩,⟨Z1235,(R (R Z4977 u76 76) u90 90),Z1235,Z1235⟩,⟨Z2153,Z5763,Z2153,Z2153⟩,⟨(R u127 Z3165 127),(R Z6899 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4374 u90 90),(R (R (R Z7777 u44 44) u104 104) u108 108),Z693⟩,⟨(R u32 Z1406 32),Z5167,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u38 Z2366 38),(R Z6030 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3291 127),(R Z7012 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z875,Z4758,Z875,Z875⟩,⟨(R u32 Z1617 32),Z5317,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7192,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31238 ok31238)
