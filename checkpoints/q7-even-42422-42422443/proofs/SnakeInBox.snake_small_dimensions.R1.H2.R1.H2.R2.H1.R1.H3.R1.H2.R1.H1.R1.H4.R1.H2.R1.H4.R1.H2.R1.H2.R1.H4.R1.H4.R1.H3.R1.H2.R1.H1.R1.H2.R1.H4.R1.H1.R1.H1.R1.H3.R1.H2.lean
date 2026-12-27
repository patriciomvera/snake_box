import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s26074 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 417827) (lf 9150449844055423057960) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 1044940128856637490) (lf 13893165191) (lf 13893165191)) (node (lf 16175194343) (lf 7748542335944778924082) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 963862690173468712) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 105565330604086) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092925651) (lf 8707601870102859120652) (lf 133605092925651) (lf 133605092925651)) (lf 9150697582724241866934)) (node (node (lf 12013756563) (lf 14362632278) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 138553095848026) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398229021) (lf 120956211920916) (lf 51133398229021) (lf 51133398229021)) (lf 8658067577)) (node (node (lf 1286173) (lf 10201169944) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 1044940127917113380) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040927463) (lf 101166478721066) (lf 16040927463) (lf 16040927463)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 30239724199943) (lf 9150666016837537234984) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314768011) (lf 1004418178241675324) (lf 129207314768011) (lf 129207314768011)) (node (lf 1153054011731837160) (lf 7748515319844572790844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 42334217805837) (lf 1597484) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 1080966172667117626) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820741) (lf 101164465455116) (lf 6241820741) (lf 6241820741)) (lf 16980599027)) (node (node (lf 117108525670547) (lf 756683907336044560) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 860288693293219852) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 6272640672762163413028) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 121506840682637) (lf 6715371533333206204444) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123837) (lf 1044957720237375526) (lf 16980123837) (lf 16980123837)) (node (lf 13282196226605860028456) (lf 107764085456946) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 734172511369134104) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 12885426220) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 1004423676470984774) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315731) (lf 8117513256112264724548) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 1135007172595253302) (lf 5301723143) (lf 5301723143)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 7305757406889440149516) (lf 5839151175) (lf 5839151175)) (lf 16980599021)) (node (node (lf 10268893319) (lf 136349106503696) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719529) (lf 1004396185324437524) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 120957285662756) (lf 1925351) (lf 1925351)) (lf 3277083)) (node (node (lf 86441664369572614215221262) (lf 8855274910680699322396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 14966734898) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 111063291478076) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 1187975) (lf 864780749122306076) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 16643981356) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 1062977068226936936) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2072789)) (node (node (lf 1225023081257508878) (lf 113262784528460) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12685090981) (lf 1117024657037197388) (lf 12685090981) (lf 12685090981)) (node (lf 1794139) (lf 990868890010124300) (lf 1794139) (lf 1794139)) (lf 115457138689183988937637950)) (node (node (lf 12416458905) (lf 864774695634173976) (lf 12416458905) (lf 12416458905)) (node (lf 32439015923739) (lf 1062954525352886292) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 6789167522324991524902) (lf 7315693605) (lf 7315693605)) (lf 3375401)) (node (node (lf 2214830105) (lf 819747494782402600) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 14966997074) (lf 1728707) (lf 1728707)) (node (lf 68726792233005) (lf 129755660517446) (lf 68726792233005) (lf 68726792233005)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 11274911784) (lf 1466531) (lf 1466531)) (node (lf 15637995717) (lf 1004411580903374904) (lf 15637995717) (lf 15637995717)) (node (lf 16040943791) (lf 7453367412465659838520) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 1116985077504344104) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 1116992771199696950) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056162730178) (lf 747674509326467084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130793)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 105012756471820) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 7748434233061047418900) (lf 68725718556701) (lf 68725718556701)) (lf 8658034753)) (node (node (lf 51131384569877) (lf 113259898847256) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 1004396186532397094) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 11409162282) (lf 16040911047) (lf 16040911047)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 734172510832263184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 864791188308672556) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 1004411581708681284) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541480) (lf 7748542341442337062972) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 702640716170477700) (lf 136352529055788) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 138550948364346) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785989) (lf 111060070252556) (lf 121510330785989) (lf 121510330785989)) (lf 16846315739)) (node (node (lf 117108525703317) (lf 1116971880478507024) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772715033) (lf 1004411577950584844) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 6789167521225479897124) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 121508719730837) (lf 92369446043676) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564735) (lf 801734198536060970) (lf 1564735) (lf 1564735)) (node (lf 16712016103) (lf 129754318340146) (lf 16712016103) (lf 16712016103)) (lf 3227973))) (node (node (node (lf 1105927) (lf 107212584615960) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 113254932774956) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132727140365) (lf 1004418179181199434) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712098005) (lf 1062960569982255178) (lf 16712098005) (lf 16712098005))) (node (node (lf 11745239183) (lf 927843788759089210) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 1080977167783411788) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 7305793435686459179020) (lf 118211661586583) (lf 118211661586583)) (lf 17249050845)) (node (node (lf 14429642899) (lf 85772107743256) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 860288693830090772) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 7453286336677250744356) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 1564833) (lf 8855301932278463594524) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 12819333180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 127555966140476) (lf 15906726059) (lf 15906726059)) (lf 3457359))) (node (node (node (lf 1187973) (lf 954870333855924252) (lf 1187973) (lf 1187973)) (node (lf 90068884532266470469812234) (lf 954858784151928878) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 7231790286609372577804) (lf 62127843434513) (lf 62127843434513)) (lf 8121147479)) (node (node (lf 87970662170764) (lf 1335372) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515685) (lf 131955220676686) (lf 1515685) (lf 1515685)) (node (lf 104576584825608357357895706) (lf 90169885884436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105567)) (node (node (lf 6107389979) (lf 1134990677302935576) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 12819136548) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241477) (lf 103365233573926) (lf 15638241477) (lf 15638241477)) (lf 3260715)) (node (node (lf 4362346521) (lf 1080956277062205480) (lf 4362346521) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 15571083368) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104396091627) (lf 129755928952906) (lf 139104396091627) (lf 139104396091627)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15570878660) (lf 1044940129259290680) (lf 15570878660) (lf 15570878660)) (node (lf 8855513644349823500462) (lf 8707746009480191049784) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 102265520603180) (lf 13624369291) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 136351656640566) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929206034056095482002) (lf 6789167508031340363788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249018041)) (node (node (lf 10182981046451145187346) (lf 16912769148) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 100617327796375) (lf 1004392886252634124) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 8117396136133673811988) (lf 139103053766813) (lf 139103053766813)) (lf 17249050817)) (node (node (lf 85837127663781805736280076) (lf 9298113859841822457880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900734477227884572) (lf 1004406082137194534) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15503777959) (lf 129753781469226) (lf 15503777959) (lf 15503777959)) (lf 3178813))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 1116992771199516716) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162635) (lf 1004423676336767044) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255332403) (lf 7453376426261984362564) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771370446980) (lf 837769597188259894) (lf 85771370446980) (lf 85771370446980)) (node (lf 8781505959233624260750) (lf 1116998268757835840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 127552744914956) (lf 117112149942421) (lf 117112149942421)) (lf 16846119099)) (node (node (lf 10537312389) (lf 9664299024) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 945860934504169484) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 97867541135396) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 8117414157133615939732) (lf 1080949679992438812) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 882810541734133802) (lf 516143) (lf 516143)) (node (lf 16712081641) (lf 111063023042616) (lf 16712081641) (lf 16712081641)) (lf 3162439))) (node (node (node (lf 1368199) (lf 10939990040) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 622636) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 122609640030288) (lf 59928551661581) (lf 59928551661581)) (lf 1990869)) (node (node (lf 11745222791) (lf 107215269232704) (lf 11745222791) (lf 11745222791)) (node (lf 12416606357) (lf 1080980466318344268) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951382) (lf 8117450174931155845132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980353213)) (node (node (lf 7896026202252887867526) (lf 6715371531134182948888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 1004411578487455764) (lf 12416524441) (lf 12416524441)) (node (lf 1990819) (lf 8117414159328276348964) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 1564827) (lf 1080949679992700956) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 14966882372) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 13153992772) (lf 16846250155) (lf 16846250155)) (lf 3244369))) (node (node (node (lf 1253521) (lf 1116982328255512604) (lf 1253521) (lf 1253521)) (node (lf 129205167022219) (lf 136351119769646) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 6567779557548658819084) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 3422773267) (lf 138551552344140) (lf 3422773267) (lf 3422773267)) (node (lf 1548437) (lf 131955623329876) (lf 1548437) (lf 1548437)) (node (lf 9224371956933029675162) (lf 93468420816916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 12550643867) (lf 100065759117336) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 1004403882979688484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676901) (lf 127554489745446) (lf 15906676901) (lf 15906676901)) (lf 3408175)) (node (node (lf 12953329821) (lf 819747496258879528) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 1004406082942500914) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957302051044) (lf 15838576720) (lf 131957302051044) (lf 131957302051044)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 119858042454056) (lf 15369314469) (lf 15369314469)) (node (lf 99740291179273090748661770) (lf 1004410481660166204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242064) (lf 990893079265935416) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 24740957921293) (lf 113260637044780) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 8855301948771138011194) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933397) (lf 7748398199865981878284) (lf 5704933397) (lf 5704933397)) (lf 2056315)) (node (node (lf 86321931657363) (lf 8855121781696298680336) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 1004396184787566604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 8117450179329202356244) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3162371)) (node (node (lf 121508719730843) (lf 136349643374616) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107357) (lf 122606687223846) (lf 12685107357) (lf 12685107357)) (node (lf 13282196226605860044900) (lf 846770193803214890) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193))) (node (node (node (lf 1220741) (lf 10939924496) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447522) (lf 12482723884) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 42336231399437) (lf 1004413780866187334) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990867) (lf 8117477227315245695044) (lf 1990867) (lf 1990867))) (node (node (lf 5301739535) (lf 12215148598) (lf 5301739535) (lf 5301739535)) (node (lf 11289668611578869858322) (lf 116561118134336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14832803989) (lf 7453313345080875483148) (lf 14832803989) (lf 14832803989)) (lf 68726792364093)) (node (node (lf 1237015) (lf 9150539902853831098384) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1062954524816015372) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 108862657576996) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 270363) (lf 9150404801462079504412) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 1004418177033715754) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063144) (lf 127555697705016) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 89620667007004) (lf 11208417415) (lf 11208417415)) (node (lf 12416524453) (lf 13825065004) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465358) (lf 1044950575089516626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16711983317)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 14630469708) (lf 1548467) (lf 1548467)) (node (lf 5839167513) (lf 909804095912099852) (lf 5839167513) (lf 5839167513)) (lf 1056879)) (node (node (lf 101715094462613) (lf 8855193843688383250456) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 1004418175557320724) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315726437) (lf 8707745998485074772004) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 1826967) (lf 119857237147676) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 14966931530) (lf 680003) (lf 680003)) (node (lf 62129722712141) (lf 129755526299716) (lf 62129722712141) (lf 62129722712141)) (lf 3211609))) (node (node (node (lf 1138699) (lf 878301994170105896) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 9297996782744185028662) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618214931) (lf 7453223273088327909388) (lf 50033618214931) (lf 50033618214931)) (lf 16577880247)) (node (node (lf 12013707411) (lf 1135020366734786638) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 119861129461846) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294605) (lf 107762072190996) (lf 51133398294605) (lf 51133398294605)) (lf 1958111)) (node (node (lf 12550627467) (lf 864774696439644184) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 1004411579561197604) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 882796791798988838) (lf 1892455) (lf 1892455)) (lf 3227955)) (node (node (lf 1335331) (lf 837761894768394280) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 909832140035276850) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 129757136912476) (lf 7584211023) (lf 7584211023)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 9298023796645367906344) (lf 1351843) (lf 1351843)) (node (lf 15503909063) (lf 1062954527366152242) (lf 15503909063) (lf 15503909063)) (node (lf 16175194319) (lf 846777890384609336) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 981877088682983464) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 9150449851752004452406) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211795902611) (lf 6272640659568023879692) (lf 118211795902611) (lf 118211795902611)) (lf 2039929)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 136355548954736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 127553281785876) (lf 68725718605853) (lf 68725718605853)) (lf 8658067569)) (node (node (lf 33537319477269) (lf 1080947480969445400) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 1062954526426628132) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 103365502009386) (lf 16577798375) (lf 16577798375)) (lf 3424567))) (node (node (node (lf 1597579) (lf 89619861889040) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 9298239969427482083368) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 1004423675799896124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011731837160) (lf 7453376421863937851452) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 81000834017453136196747268) (lf 131952334995500) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 1116994970222952506) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820693) (lf 103363488743436) (lf 6241820693) (lf 6241820693)) (lf 16980599019)) (node (node (lf 14295408787) (lf 92368640737296) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558569) (lf 1004403881369075724) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 91270471270436) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 121508719763613) (lf 6862945485923151052828) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 1062972118746890278) (lf 139101174472861) (lf 139101174472861)) (node (lf 136905372803303) (lf 11946033202) (lf 136905372803303) (lf 136905372803303)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 756694357796782104) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 1080969471201902636) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 1062958376529264710) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315699) (lf 8707809066472044118084) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 138551351017536) (lf 16308953267) (lf 16308953267)) (node (lf 5839151127) (lf 846753701128798220) (lf 5839151127) (lf 5839151127)) (lf 16980599005)) (node (node (lf 12282175639) (lf 138548129792016) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 12819005460) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 127554355527716) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 1319067) (lf 9297996768450533867548) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 12819300408) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 12617121852) (lf 16040960235) (lf 16040960235)) (lf 3260747))) (node (node (node (lf 11342651527) (lf 89620667269148) (lf 11342651527) (lf 11342651527)) (node (lf 32438747504683) (lf 16912449580) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 6051198665889813790732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1876181)) (node (node (lf 1225023081257508876) (lf 116553870311459) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 12685090965) (lf 116562057658446) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 1062926485121794060) (lf 51133398278219) (lf 51133398278219)) (lf 2105595)) (node (node (lf 828750302635278484) (lf 83567984345112) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 67623924949035) (lf 1062972117538930708) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 8707628905994274553894) (lf 6778560549) (lf 6778560549)) (lf 3424553)) (node (node (lf 2214830097) (lf 864783491727196200) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 14765514844) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 13556645962) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1080956277062467624) (lf 1351717) (lf 1351717)) (node (lf 1630405) (lf 909832140437930040) (lf 1630405) (lf 1630405)) (node (lf 16040911055) (lf 882806687403638840) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 1116999921246863400) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 113261912113206) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 8707610877302113878028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130745)) (node (node (lf 46731190542357) (lf 16107724912) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 860268902083624972) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718491165) (lf 6936804515414115024916) (lf 68725718491165) (lf 68725718491165)) (lf 8657969217)) (node (node (lf 51131384569869) (lf 116558433779736) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 12819152934) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 115460130095146) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 756694357259911184) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 100060658843692) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 1004413780731969604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663525096) (lf 990895278289190972) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 702640716170477700) (lf 138549404860460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 954868679756578880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804051) (lf 9395896332) (lf 14832804051) (lf 14832804051)) (lf 16846315707)) (node (node (lf 10268876933) (lf 7822284257551779889168) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136297) (lf 909832137485139980) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 7453250307880231714852) (lf 843877) (lf 843877)) (lf 3408145)) (node (node (lf 121508719730829) (lf 9297915703657241051164) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 1004400584847409194) (lf 532543) (lf 532543)) (node (lf 16175145189) (lf 103366441533496) (lf 16175145189) (lf 16175145189)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 878301993096364056) (lf 4765048839) (lf 4765048839)) (node (lf 1333122668064743462) (lf 116553870311468) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59928820162573) (lf 1004423676739420234) (lf 59928820162573) (lf 59928820162573)) (node (lf 2040051) (lf 8707809069770579001418) (lf 2040051) (lf 2040051))) (node (node (lf 13892722831) (lf 12483584058) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 963886874261880908) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 7453367388276404027404) (lf 135804116066455) (lf 135804116066455)) (lf 141304224653501)) (node (node (lf 12282159239) (lf 9150287705672744402968) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 882810540257738772) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 6936804524210208047140) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 1826977) (lf 9150449837458353291292) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 12617244732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943819) (lf 129754989428796) (lf 16040943819) (lf 16040943819)) (lf 3490127))) (node (node (node (lf 11342651525) (lf 10940022812) (lf 11342651525) (lf 11342651525)) (node (lf 102816082649227) (lf 11677564974) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843418129) (lf 666609716033650700) (lf 62127843418129) (lf 62127843418129)) (lf 8121147447)) (node (node (lf 1204243) (lf 1597516) (lf 1204243) (lf 1204243)) (node (lf 1515669) (lf 136353267253326) (lf 1515669) (lf 1515669)) (node (lf 121510733439179) (lf 6567779561946705330196) (lf 121510733439179) (lf 121510733439179)) (lf 2105535)) (node (node (lf 85232590957988797898440714) (lf 95667712540696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001394393259) (lf 14966620196) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638241445) (lf 107763280150566) (lf 15638241445) (lf 15638241445)) (lf 3375405)) (node (node (lf 4362346513) (lf 1116985074618040360) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 15839256684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 14093533264) (lf 139104396091621) (lf 139104396091621)) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 9150539916047970631720) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 1062954527768805432) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 909828285167910968) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 105564055535660) (lf 13624500363) (lf 13624500363)) (node (lf 11068532865973856010252) (lf 138550679928886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1744981) (lf 7305676342096147333132) (lf 1744981) (lf 1744981)) (lf 16712016057)) (node (node (lf 10182981044251920580612) (lf 16913031292) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 1004393985764278284) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053717661) (lf 846758099175309332) (lf 139103053717661) (lf 139103053717661)) (lf 17249018097)) (node (node (lf 103914386186389) (lf 117657945423896) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 1004410480183771174) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266164902) (lf 6789203553321033809962) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277117))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 864793387331960876) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921869) (lf 1044942878508122180) (lf 44535388921869) (lf 44535388921869)) (node (lf 7718199347) (lf 8707755023276515573828) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771571798148) (lf 864791194952532022) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 1135012667535753280) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 129751768203276) (lf 14295916693) (lf 14295916693)) (lf 2072701)) (node (node (lf 14295474325) (lf 1116971880478769168) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023577) (lf 1004418175020449804) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 101166076067876) (lf 942187) (lf 942187)) (lf 3522833)) (node (node (lf 8117414157133615939724) (lf 95667980976156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581247) (lf 1004410480452206634) (lf 1581247) (lf 1581247)) (node (lf 136905372803241) (lf 12348686392) (lf 136905372803241) (lf 136905372803241)) (lf 3211591))) (node (node (node (lf 1630343) (lf 13087473688) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 131948912148524) (lf 12416524455) (lf 12416524455)) (node (lf 59929625468941) (lf 122610311200848) (lf 59929625468941) (lf 59929625468941)) (lf 16980582629)) (node (node (lf 13892706439) (lf 927847087293972544) (lf 13892706439) (lf 13892706439)) (node (lf 1515699) (lf 981902372551442508) (lf 1515699) (lf 1515699)) (node (lf 1108007568553853078) (lf 8707745985290935238668) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104127525053)) (node (node (lf 1253401) (lf 7084306412609045069848) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 909832138022010900) (lf 16711622825) (lf 16711622825)) (node (lf 1597603) (lf 8560136017098110894116) (lf 1597603) (lf 1597603)) (lf 3195173)) (node (node (lf 1826971) (lf 1116978477548535836) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 13289119814) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 115461874925636) (lf 15772246187) (lf 15772246187)) (lf 3162451))) (node (node (node (lf 1384593) (lf 92369915838504) (lf 1384593) (lf 1384593)) (node (lf 837765199679471754) (lf 138550143057966) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618231379) (lf 6789140486433576091660) (lf 50033618231379) (lf 50033618231379)) (lf 16712130775)) (node (node (lf 5570453523) (lf 981897979403911246) (lf 5570453523) (lf 5570453523)) (node (lf 1351829) (lf 136353669906516) (lf 1351829) (lf 1351829)) (node (lf 9224371956933029609626) (lf 97866467393556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 14698127515) (lf 9150404799263056248856) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 882810541331480612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876165) (lf 129753513033766) (lf 1876165) (lf 1876165)) (lf 3457327)) (node (node (lf 12953329817) (lf 100066832859176) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 1004410480989077554) (lf 1630279) (lf 1630279)) (node (lf 138554573168874) (lf 120960372670546) (lf 138554573168874) (lf 138554573168874)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1026913085091496068) (lf 131952670539816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291233316286277107722) (lf 891817742196850748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323209296) (lf 1062950674377605176) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 42333143965709) (lf 117658683621420) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852390) (lf 9298023806540972556346) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995625029) (lf 8117333081340843999244) (lf 51132995625029) (lf 51132995625029)) (lf 8389615707)) (node (node (lf 10268876947) (lf 9297843639466133225488) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 12818939916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 7748542319452104507412) (lf 138553297944732) (lf 138553297944732)) (lf 3187075)) (node (node (lf 88521223348365) (lf 138548666662936) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091067) (lf 1004418176765280294) (lf 16980091067) (lf 16980091067)) (node (lf 13282160193960349040680) (lf 8117414162626811232298) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961))) (node (node (node (lf 1351813) (lf 13087408144) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 1080966172666970156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625469003) (lf 945864786217418822) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990835) (lf 8707773037675025088580) (lf 1990835) (lf 1990835))) (node (node (lf 3154239499) (lf 13087719478) (lf 3154239499) (lf 3154239499)) (node (lf 11289920813158002606098) (lf 9150539929242110165056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14295802005) (lf 828739302619283468) (lf 14295802005) (lf 14295802005)) (lf 14020102025499227422780)) (node (node (lf 3691192343) (lf 117657408552976) (lf 3691192343) (lf 3691192343)) (node (lf 12416639145) (lf 1062972117002059788) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 111061680865316) (lf 1990885) (lf 1990885)) (lf 3293461)) (node (node (lf 270351) (lf 7084387479601361141788) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 1004423674591936554) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 129754720993336) (lf 1925227) (lf 1925227)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 819744752848519196) (lf 13355901063) (lf 13355901063)) (node (lf 15637749925) (lf 14227767340) (lf 15637749925) (lf 15637749925)) (node (lf 1071978770998051014) (lf 1062964973599031378) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2040037)) (node (node (lf 1224996691971784716) (lf 1116999922857476160) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12013838485) (lf 16107044940) (lf 12013838485) (lf 12013838485)) (node (lf 8120885273) (lf 7748542315054057996300) (lf 8120885273) (lf 8120885273)) (lf 1007727)) (node (node (lf 12416393367) (lf 9150341748868272947224) (lf 12416393367) (lf 12416393367)) (node (lf 9150449853405433495704) (lf 990896931314827284) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7047258181) (lf 1062939679261327396) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 1564815) (lf 131951865233436) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 1564752) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 13288210502) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))) (node (node (node (lf 2885787659) (lf 837761900606865448) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 864791189114060854) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 738667310071709708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781975)) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 131955757547606) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605909) (lf 111060607123476) (lf 68725718605909) (lf 68725718605909)) (lf 1958079)) (node (node (lf 14698111115) (lf 105563317338136) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 1004413778584485924) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 8707745999584586399782) (lf 7047274567) (lf 7047274567)) (lf 3277107)) (node (node (lf 303139) (lf 9297996775047603634216) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 1004413779524010034) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 129757942218856) (lf 7584210991) (lf 7584210991)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 927833887450169384) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 1062972119552196658) (lf 14430036103) (lf 14430036103)) (node (lf 16175194287) (lf 8117414170323392626744) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 11275624488) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723179) (lf 9298023804341949300790) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361361107) (lf 91268860657676) (lf 133605361361107) (lf 133605361361107)) (lf 8121032761)) (node (node (lf 14161436819) (lf 14631067738) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 138554572243056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556749) (lf 129752305074196) (lf 68725718556749) (lf 68725718556749)) (lf 8658067521)) (node (node (lf 33537050976269) (lf 1116976278525280280) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 1062972118612672548) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 107763548586026) (lf 15638257863) (lf 15638257863)) (lf 3473719))) (node (node (node (lf 1335443) (lf 10939293740) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 11677319212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1044940129527726140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507124990184) (lf 891816085681651772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86321394720907) (lf 131954482479148) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 1135009369000869946) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704818709) (lf 107761535320076) (lf 5704818709) (lf 5704818709)) (lf 16980599003)) (node (node (lf 86321931657349) (lf 79169937834000) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 860290892316508172) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 6936723459416915230756) (lf 1827035) (lf 1827035)) (lf 3293453)) (node (node (lf 103914386137229) (lf 7084306414808068325404) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 12819185706) (lf 16980091037) (lf 16980091037)) (node (lf 16175145191) (lf 115460666966066) (lf 16175145191) (lf 16175145191)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 878294296514854936) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 1116998268757737516) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1062972120894373958) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 8707854102468317904964) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 864793393975787578) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 954876376337989708) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 7748479264659274694668) (lf 5839052823) (lf 5839052823)) (lf 139105067180221)) (node (node (lf 14429659287) (lf 6715317487938654404632) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184567) (lf 14966489108) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 129753378816036) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 1319063) (lf 864776895462899740) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 12348809272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 115461338054716) (lf 16846266603) (lf 16846266603)) (lf 3359055))) (node (node (node (lf 1253511) (lf 107212853313564) (lf 1253511) (lf 1253511)) (node (lf 90068884532267570048622626) (lf 7822239238048180518958) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434573) (lf 81373255860236) (lf 62127843434573) (lf 62127843434573)) (lf 1135043461781422292)) (node (node (lf 9731956877) (lf 116561319460940) (lf 9731956877) (lf 9731956877)) (node (lf 1548473) (lf 9150539936938691559502) (lf 1548473) (lf 1548473)) (node (lf 104575551798932480008470554) (lf 8707809035685718540300) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105591)) (node (node (lf 3959660571) (lf 10200907800) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1004393987374891044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 97867675353126) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 4362346525) (lf 92364077367336) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565911115702338) (lf 14967079004) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 110016382146554406048989228) (lf 120959835799626) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 10773096719422698307588) (lf 1116985074618302504) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1908935) (lf 1004413779926663224) (lf 1908935) (lf 1908935)) (node (lf 16040911023) (lf 7748515317645549535288) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 1134999476013858856) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 9150539923744552026166) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 93467883945996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775456441)) (node (node (lf 10182728842672787832836) (lf 16644333688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 1004384090159480844) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 7231952420594004721684) (lf 139103053766869) (lf 139103053766869)) (lf 17249050873)) (node (node (lf 85835946946058649289785356) (lf 8855392002071987912728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658630518499585654812) (lf 14966636582) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16577781959) (lf 120957688315946) (lf 16577781959) (lf 16577781959)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 89619861700624) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 954863182198259756) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 945863686705791044) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990771) (lf 1044938474622943292) (lf 1990771) (lf 1990771))) (node (node (lf 79174300680324) (lf 11678277678) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071961176664260750) (lf 12885524544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 115458116829196) (lf 121510330785941) (lf 121510330785941)) (lf 16846250203)) (node (node (lf 117108257235077) (lf 105562780467216) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136281) (lf 1004413776973873164) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 765702101975515172) (lf 942181) (lf 942181)) (lf 3440913)) (node (node (lf 6936696433977169445004) (lf 85767007600668) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 828755796300333098) (lf 516155) (lf 516155)) (node (lf 132506789388457) (lf 107764488110136) (lf 132506789388457) (lf 132506789388457)) (lf 3293509))) (node (node (node (lf 1171591) (lf 837759151089598488) (lf 1171591) (lf 1171591)) (node (lf 1333122668064743460) (lf 117653516156972) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 59929625468997) (lf 1062960575552520266) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980533461) (lf 8707854105766852788298) (lf 16980533461) (lf 16980533461))) (node (node (lf 11745222795) (lf 13087752250) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 981901273039798348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 882782498147827724) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980484317)) (node (node (lf 14429642887) (lf 9297861658262689251352) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 1004410478975811604) (lf 12953526425) (lf 12953526425)) (node (lf 1925283) (lf 8707691955289546227748) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 1269911) (lf 9298023790048298139676) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 14966816828) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943787) (lf 108864805060676) (lf 16040943787) (lf 16040943787)) (lf 3539279))) (node (node (node (lf 1253509) (lf 13087506460) (lf 1253509) (lf 1253509)) (node (lf 129205167055019) (lf 113261375242286) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716465226540220432) (lf 6272631652368769122316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7986667575)) (node (node (lf 3422724115) (lf 131954482479180) (lf 3422724115) (lf 3422724115)) (node (lf 12684927125) (lf 117661971955796) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956933029675210) (lf 7231862348601457147924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056439)) (node (node (lf 10537361555) (lf 7084369463003828371480) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 1004400584444756004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1941733) (lf 11140726822) (lf 1941733) (lf 1941733)) (lf 3457325)) (node (node (lf 10805813401) (lf 6863008542915004121128) (lf 10805813401) (lf 10805813401)) (node (lf 97926681115943859833552900) (lf 15839518828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135039063399416036) (lf 14764703824) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 117659019165736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033081294923) (lf 1062972119954849848) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722695761) (lf 8117477220718175928376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 10939367468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 864793388137316410) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 7453250294686092181516) (lf 6241820755) (lf 6241820755)) (lf 141303956185273)) (node (node (lf 10182981046450943836164) (lf 7822104113566684741648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 860280996711710732) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297944788) (lf 7748479269057321205780) (lf 138553297944788) (lf 138553297944788)) (lf 17249018049)) (node (node (lf 103914386186381) (lf 119856968712216) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 1004411579695415334) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 6936804527508742930474) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 963859940119330832) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 102259682132012) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 1062957277017636932) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023667) (lf 909834882237677636) (lf 2023667) (lf 2023667))) (node (node (lf 1171471) (lf 927848737836482614) (lf 1171471) (lf 1171471)) (node (lf 32439284424723) (lf 7822347334334842257472) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832804037) (lf 6936804511016068513804) (lf 14832804037) (lf 14832804037)) (lf 68727732019261)) (node (node (lf 14295408773) (lf 113259361976336) (lf 14295408773) (lf 14295408773)) (node (lf 66524279021593) (lf 990896930777956364) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 103365099356196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 8117414155484147122316) (lf 6863008536317934354460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 891817740988891178) (lf 1564859) (lf 1564859)) (node (lf 16175145129) (lf 115461069619256) (lf 16175145129) (lf 16175145129)) (lf 3227975))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 136347495530540) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 129757338239056) (lf 1695823) (lf 1695823)) (lf 16980582613)) (node (node (lf 13892968591) (lf 981890282822516800) (lf 13892968591) (lf 13892968591)) (node (lf 12685041829) (lf 14362001484) (lf 12685041829) (lf 12685041829)) (node (lf 9076798001593970114710) (lf 7453376395475658784780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513899808129212)) (node (node (lf 3825410069) (lf 756688305382555672) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 1004413777510744084) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 7453367401470543560740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 1237135) (lf 116558702215196) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 14966898758) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 120959433146436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277139))) (node (node (node (lf 1384601) (lf 107213658357800) (lf 1384601) (lf 1384601)) (node (lf 1053944579064422562) (lf 7084387493895012302902) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757764691) (lf 7231862344203410636812) (lf 63227757764691) (lf 63227757764691)) (lf 16712130743)) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 846777896962130068) (lf 138552693194836) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9224371956382669815962) (lf 101165002326036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 12550627475) (lf 7084387477402337886232) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1004410480049553444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876133) (lf 6936804525309719674918) (lf 1876133) (lf 1876133)) (lf 3506479)) (node (node (lf 12953329809) (lf 9150404808059149271080) (lf 12953329809) (lf 12953329809)) (node (lf 47834057990151) (lf 891817741525762098) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554371817700) (lf 129756465823826) (lf 138554371817700) (lf 138554371817700)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 136350717116456) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 1004411581171810364) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192107241) (lf 8707854095871248138296) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42334217707533) (lf 119857706909740) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 954865381221695546) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995624981) (lf 8707628891700623392780) (lf 51132995624981) (lf 51132995624981)) (lf 8389615675)) (node (node (lf 117108257235091) (lf 85771570872336) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 14966423564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297895580) (lf 990873288056635412) (lf 138553297895580) (lf 138553297895580)) (lf 3219847)) (node (node (lf 103914654638229) (lf 9150666008041444212760) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 1004423674323501094) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196222757368004648) (lf 101167015591986) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473729))) (node (node (node (lf 1613957) (lf 1116982327450206224) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 1135009369000722476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 1004418178912763974) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 990899676335702084) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 1080971125167358006) (lf 5301723147) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 117660629778496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 8117396131735627300876) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852675792889672121417788)) (node (node (lf 5838921751) (lf 119856431841296) (lf 5838921751) (lf 5838921751)) (node (lf 12416639129) (lf 1004392886789505044) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 11006509092) (lf 1876163) (lf 1876163)) (lf 3326229)) (node (node (lf 221199) (lf 837755297698627612) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 1062972119015325738) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 107764756545596) (lf 7315742795) (lf 7315742795)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 878301993364799516) (lf 13356032135) (lf 13356032135)) (node (lf 15637881001) (lf 14362001452) (lf 15637881001) (lf 15637881001)) (node (lf 999912930287337614) (lf 1062972121699680338) (lf 999912930287337614) (lf 999912930287337614)) (lf 2040021)) (node (node (lf 1225023080250851340) (lf 1135012670153392192) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1466533) (lf 16643981388) (lf 1466533) (lf 1466533)) (node (lf 8120868889) (lf 8117477196528920117260) (lf 8120868889) (lf 8120868889)) (lf 1007679)) (node (node (lf 10805780629) (lf 819738698689380376) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1004423673115541524) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 93469628776486) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 1826959) (lf 136349911810076) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 1826896) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 120959567364166) (lf 68727060930605) (lf 68727060930605)) (lf 3391835))) (node (node (node (lf 5033271307) (lf 864783498371137576) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 7822284278442500816950) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 7748371178268217606156) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781943)) (node (node (lf 12013723795) (lf 14228676692) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294557) (lf 9932767252) (lf 51133398294557) (lf 51133398294557)) (lf 9445859000902036996286)) (node (node (lf 14698373275) (lf 9150449835259330035736) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 1004418176631062564) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 1062940778772955174) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 319523) (lf 864783492532666408) (lf 319523) (lf 319523)) (node (lf 14430101703) (lf 990896933328093234) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 7748479285549995622450) (lf 7449731119) (lf 7449731119)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 963862685006004264) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 882810542673657912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 8560136028093227171896) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 13087604776) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 12214435894) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410819158163) (lf 7231871351402665394188) (lf 120410819158163) (lf 120410819158163)) (lf 13872528070710259417144)) (node (node (lf 7748434236364146507923) (lf 14631329882) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 138555109113976) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995575837) (lf 7231925398996240449556) (lf 51132995575837) (lf 51132995575837)) (lf 8658034801)) (node (node (lf 51129237020685) (lf 7822347312344609701912) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311917) (lf 765703202493775910) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 108863060230186) (lf 15638257831) (lf 15638257831)) (lf 3522871))) (node (node (node (lf 1597587) (lf 734170311808974864) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 837769590141796396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 891820491177246788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541484) (lf 7748524327043827548220) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720901) (lf 136350381572140) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 8043735281518988918842) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 108861046964236) (lf 51132995510293) (lf 51132995510293)) (lf 16980598971)) (node (node (lf 10537345173) (lf 9664036880) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023607) (lf 882810539720867852) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 93469494558756) (lf 1827031) (lf 1827031)) (lf 3326221)) (node (node (lf 121506572181645) (lf 756690504405811228) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 14966669354) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 132506789404841) (lf 120958225186866) (lf 132506789404841) (lf 132506789404841)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 89620398571544) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 1135012667535654956) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625501773) (lf 122609103142986) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980582643) (lf 8707773038774536716358) (lf 16980582643) (lf 16980582643))) (node (node (lf 9731956871) (lf 102265520750650) (lf 9731956871) (lf 9731956871)) (node (lf 16308986035) (lf 13825065036) (lf 16308986035) (lf 16308986035)) (node (lf 135804116164807) (lf 8117414146134136815628) (lf 135804116164807) (lf 135804116164807)) (lf 17249050861)) (node (node (lf 12282159251) (lf 7084252369413516525592) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297257) (lf 860285395295158292) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 6789203550022498926628) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 1319055) (lf 105563585773596) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 14966784056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726091) (lf 120958896275516) (lf 15906726091) (lf 15906726091)) (lf 3408207))) (node (node (node (lf 1384583) (lf 927831143905607708) (lf 1384583) (lf 1384583)) (node (lf 90068884478223274941366282) (lf 9298023799943902789678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523155985) (lf 6789068428839538032652) (lf 44535523155985) (lf 44535523155985)) (lf 2023543)) (node (node (lf 10805715085) (lf 119857706909772) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 117661569302606) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825608357357961242) (lf 8707854071681992327180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105583)) (node (node (lf 6107144219) (lf 1116976278525018136) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 1004396186398179364) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908965) (lf 101166210285606) (lf 1908965) (lf 1908965)) (lf 3244331)) (node (node (lf 2214797329) (lf 11274649640) (lf 2214797329) (lf 2214797329)) (node (lf 11953868503918561476612) (lf 15570821224) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 110016824868412175078228012) (lf 127556905664586) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055662114) (lf 113260972589096) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1908933) (lf 990896933730746424) (lf 1908933) (lf 1908933)) (node (lf 16040714415) (lf 8117450199120411656248) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 100066497314860) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 119858981978166) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206032956583854226) (lf 6567806579146423091212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17249018089)) (node (node (lf 83418980732527781374738436) (lf 16644595832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669463) (lf 860277698176778252) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733455517) (lf 7748461254658811691028) (lf 121510733455517) (lf 121510733455517)) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 9150539907251877609496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900736126696767532) (lf 1004403883113906214) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577781927) (lf 127554758180906) (lf 16577781927) (lf 16577781927)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 12214255660) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140427) (lf 1004418178778546244) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986896947) (lf 8707854098070271393852) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771571798154) (lf 13087653934) (lf 85771571798154) (lf 85771571798154)) (node (lf 1071961176664227982) (lf 1080969471202000960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 120955675049996) (lf 14295916741) (lf 14295916741)) (lf 16846250171)) (node (node (lf 14295441557) (lf 954842291477512208) (lf 14295441557) (lf 14295441557)) (node (lf 35737953443865) (lf 122604942393356) (lf 35737953443865) (lf 35737953443865)) (node (lf 876647) (lf 8117333094534983532580) (lf 876647) (lf 876647)) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 10469343260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 1004403883382341674) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 108863999754296) (lf 16712016101) (lf 16712016101)) (lf 3342661))) (node (node (node (lf 1237127) (lf 878307490654584856) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 119852807847980) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 1062972121162809418) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072819) (lf 1062970465587003472) (lf 2072819) (lf 2072819))) (node (node (lf 13892706443) (lf 105564055633984) (lf 13892706443) (lf 13892706443)) (node (lf 12685090995) (lf 14227767372) (lf 12685090995) (lf 12685090995)) (node (lf 999917328870719638) (lf 7748515293456293724172) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980484285)) (node (node (lf 14429905047) (lf 756688303235072024) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 891817739512496148) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 846766895268331556) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 1269903) (lf 10469605404) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 13154902084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 111063828348996) (lf 16846250187) (lf 16846250187)) (lf 3211601))) (node (node (node (lf 1384581) (lf 1080953531236483100) (lf 1384581) (lf 1384581)) (node (lf 129204361715851) (lf 117659421818926) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513271052884082704) (lf 90169349013516) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 16712130803)) (node (node (lf 5570207763) (lf 138549404860492) (lf 5570207763) (lf 5570207763)) (node (lf 1548453) (lf 119860995244116) (lf 1548453) (lf 1548453)) (node (lf 8191345281055680184474) (lf 91269397528596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056431)) (node (node (lf 10537361547) (lf 819738700165857304) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 860288694903832612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676933) (lf 120957419880486) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 10805813393) (lf 7084369471799921393704) (lf 10805813393) (lf 10805813393)) (node (lf 15369674949) (lf 860288695843356722) (lf 15369674949) (lf 15369674949)) (node (lf 1135039063399416036) (lf 15570108496) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 11342749829) (lf 8855401018067335692328) (lf 11342749829) (lf 11342749829)) (node (lf 58829979639883) (lf 882810542942093372) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 8707773031077955321912) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 13086851116) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 105565599039546) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933445) (lf 765688907835981836) (lf 5704933445) (lf 5704933445)) (lf 1153058410315186360)) (node (node (lf 10182981046451145187332) (lf 83572547584016) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7010591510958326464662) (lf 765688908842614796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510666338460) (lf 7748515297854340235284) (lf 121510666338460) (lf 121510666338460)) (lf 17248952513)) (node (node (lf 121506572230797) (lf 131951596797976) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472891) (lf 1004413778718703654) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642281) (lf 8707691958588081111082) (lf 66528037642281) (lf 66528037642281)) (lf 3375425))) (node (node (node (lf 1155205) (lf 981874338628845584) (lf 1155205) (lf 1155205)) (node (lf 6715398561535624495238) (lf 954865381221548076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 1062972120760156228) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056435) (lf 7748542345840383574084) (lf 2056435) (lf 2056435))) (node (node (lf 3154255887) (lf 981884785264377910) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 113262583201856) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330671253) (lf 7231952416195958210572) (lf 121510330671253) (lf 121510330671253)) (lf 70926889492541)) (node (node (lf 7822122132367603810436) (lf 116557896908816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511308765289750265880) (lf 1044940126306500620) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892581) (lf 107763145932836) (lf 1892581) (lf 1892581)) (lf 3195157)) (node (node (lf 8117414157133615890572) (lf 7084369465202851627036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 1004413778987139114) (lf 1564855) (lf 1564855)) (node (lf 16712016041) (lf 120958627840056) (lf 16712016041) (lf 16712016041)) (lf 3260743))) (node (node (node (lf 13355835527) (lf 756694358065217564) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 138546787221548) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139655) (lf 1004423677276291154) (lf 44535523139655) (lf 44535523139655)) (lf 2072825)) (node (node (lf 7600842263877932630150) (lf 12886237248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685041813) (lf 1080981565829988428) (lf 12685041813) (lf 12685041813)) (node (lf 8120885333) (lf 8707754992490189996044) (lf 8120885333) (lf 8120885333)) (lf 1056891)) (node (node (lf 10330428900450345598996) (lf 92369177608216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136902151184553) (lf 122605479264276) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876069) (lf 882795692287361060) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 1564823) (lf 117658213859356) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 13557555274) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 127556503011396) (lf 1941613) (lf 1941613)) (lf 3342675))) (node (node (node (lf 756688309946728580) (lf 819747502097350696) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1053937981793255562) (lf 7822257256844736544822) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026216531) (lf 7305649320498383061004) (lf 63228026216531) (lf 63228026216531)) (lf 16577880279)) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9150666041026793046100) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 103364025614356) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 14698111123) (lf 9297996766251510611992) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 891817740586237988) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 8560136018197622521894) (lf 15369543845) (lf 15369543845)) (lf 3162419)) (node (node (lf 864779649611399312) (lf 7084387486198430908456) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12027736550504854511682) (lf 1004411580500721714) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168868) (lf 127558113624156) (lf 138554573168868) (lf 138554573168868)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 138549740404776) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 1004413780195098684) (lf 129206509461643) (lf 129206509461643)) (node (lf 141303419347177) (lf 7305793462074738245692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 24740957888517) (lf 1335340) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594819598) (lf 12482871354) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 97865930522636) (lf 46734814781461) (lf 46734814781461)) (lf 8255135803)) (node (node (lf 10537312403) (lf 9150287701274697891856) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 860285394758287372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 8117513229723985657876) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 103914654638221) (lf 9298275989428408090648) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 1044926379995160614) (lf 12953559197) (lf 12953559197)) (node (lf 13282196226605860044840) (lf 103366038880306) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 1134996725959720976) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 105558217064492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 990900782491205702) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 1062957271447371844) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 1116999922186387510) (lf 3154239495) (lf 3154239495)) (node (lf 12550856883) (lf 131954281152576) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 8707691942095406694412) (lf 1761367) (lf 1761367)) (lf 14020102025498287898684)) (node (node (lf 10268893331) (lf 131951059927056) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 1004393986301149204) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 115459727441956) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 188431) (lf 102265050841116) (lf 188431) (lf 188431)) (node (lf 11806492703664705601592) (lf 12819251250) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 108864268189756) (lf 7315742763) (lf 7315742763)) (lf 3195211))) (node (node (node (lf 11342585991) (lf 837759151358033948) (lf 11342585991) (lf 11342585991)) (node (lf 1044936279962468516) (lf 16107044908) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978770998050958) (lf 1062972122370768988) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2072805)) (node (node (lf 10035389081661512728588) (lf 113260637044812) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1466517) (lf 16912449612) (lf 1466517) (lf 1466517)) (node (lf 189124053729304) (lf 8707773006888699510796) (lf 189124053729304) (lf 189124053729304)) (lf 909407)) (node (node (lf 12416393365) (lf 837753097467297816) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 1044940126843371540) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 6567806593440074252326) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 8191210140627507527822) (lf 138548935098396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 14094426194) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 127556637229126) (lf 62129722466349) (lf 62129722466349)) (lf 3440987))) (node (node (node (lf 2885902347) (lf 878307491728326696) (lf 2885902347) (lf 2885902347)) (node (lf 24741897609229) (lf 7896071254737473241142) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 8117306059743079727116) (lf 120410953392339) (lf 120410953392339)) (lf 16577650871)) (node (node (lf 14161207443) (lf 1117009268907638868) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605901) (lf 115458653700116) (lf 68725718605901) (lf 68725718605901)) (lf 2105473)) (node (node (lf 8043618171440365453450) (lf 9298023787849274884120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1004423674189283364) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 97867943788586) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 352291) (lf 105564391079976) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 1004423675128807474) (lf 15503843527) (lf 15503843527)) (node (lf 16175194347) (lf 7748515314347014651954) (lf 16175194347) (lf 16175194347)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p26074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf6c1f8442b87be10aa212c3df0849108e1ef842288bb14a422e445b8a52116a230c52908c10c661db8318863b0edc18e431f876e0c7a1bac3b506e90dbe1da836e86db0ed41b6423d840a08f211cc205047108fe102823e84f3081c13c449187c21242245c3e1091508de102823689ab149c26a44d38a4e134a268c52709a10c5e1db831686370edc18d4e6b876a39aa166c209059909ee103827a880f0f74203442787be109a214c3df0851123e1f0848e899b149c26644cf8a4e133a1e4c3b307910f2e1d983ca878f0ecc1e344f58a4a13d2278c52509e113be29284ee89e714942794f1d87ba3c7278cc3491e313bce2b88ebc89130f842444a01840e3bca2a9c55314010e8e0f883a29d27149c7494e95876e3a52315c2050c551d9e02287669e5f1814314480980aa08ea39fc8090e7d0ab611b823d0b160ab2068c2a901a2032403b4f2d9db60faa3b1c8090ec51e0e40487829e5701540ef4f298c0a188a793c0ed12b53c960f883cc9e47015478d823a9e4315bc1f84f1f8bd217ac2aa42a78dfa0a9c0ef4f1d80ba16442034f1b81a2033401443eb87a60faa78cc3b70cea050c18d4f179a02371c0c28cae891b0f842464f158772032474147478f461d1a4c9c6a706dd25b626b8a1492a7137426b899292a318042ff855490ff0edc0a18316900f2024403484f909e21fc4a9832712a121fe199832d13dd213e19a832b066225b2422c84f108a0ccc43f484f866a0cc44274f138b0e16e2788c051007201da76cc5550b72086c56949f58aee3b624adc3d30066044c76d83ea891b191424648db93ea256a445c5271c6a3c1c33d84d2891b041424648559116236c197885495070f7c2e985549403151400e823c86e30ed41b849f594020cbc19289f4940328041948a8292fb011c1f8495b92e6256c191897c9e1f03ec2474f0d802a007403b4f0b9e0a3c1a784c01900ed3c1e028823c8913149429384889e0b163c2c586fc8577080415d4f03851e31ba780c3e101f61232551c6a706e1274e55889d306f62a8a569c70f15a53bfe38883ca9dfb0f842464efb8ae202ca77cc2050b0e08e277bc3b303e60e841e5429f816e0a7a1b9c3b506e53bd61da86a706e53bce2e9809304f10abe1dc82ae9de30ecc0f883c69ddf3234651828519653bb62ad859c9dd70aac774c60d0c1215521f3c3d307cd337666e8ee919a210dc6734ee999ba3ba421a8cd29dd310ec66eccdf19ba11346654ee78dda1b8c34b4ee5828a1342771c43d0872391276fc02f1dbd3b860ff808104d13b7e2af83ec8f5b1f943d64edd9d1e044a39dc7e50e753b6e3d7873d8f2a1cf276cc047016538d62c88e349daf17ec1d880b705393b5606480e887470e8c769c71107993b462fd85dd0c313b3e38283c09d9b07d41e64ecb87a6110c2af83e88d2b0f742948527080d1a3634686950df91dde40687769d933b242ee85df15bd3b2652885db14c53b1e2aa86470bd93b16082849086070ebc1814ec38ad602ca760c3071c693afe2b58ebd808202ca75dc089084939b6293814d005205b40ef4e498f2e1dbe40d876e8e8720543a1421b8d461a842aa40b38406086a057c0af001e02ca11dc205047538fe04484269c6b08147364ce39be210dc6f143cf87661c541a283ce999b338c71f8ccd1c69338e7248439086e338a724ce4908a2336275cc3b3079d3ade2b386930b713ad635285110da93ace0b384e8999b10fc21b8ccc88bf14a406a845e9d63022421444858d5212142784e4f9c9e38fc2278ce29c9f11342298ccc9c7b338472784511c793abe2b285c70be106fe1d7821f0bf60a7c0df83049d5b00fc07a802895a717fc37e41b789c610bc56941b5836a070c0db4eab865e0ca453d42138aba084a1fdc57f00960fea754c6050c4d3a9e0fd82129d4b1fe43aa4ea38e361e9274bc1fb005a3a5a750c5bf050e179239cc1ed02c51c7e3d5871f0e72045274fc36903bd3a761f485e71d371ea43fcc8050ff13a660cf80e701513a5e14682149d2b19fc0a7831a8f7b1ef440687a49d2719fc0a784d09d230454747c7571d1b1ff439c4e8b8d121a3c37e4e898c06189a743c1c7038a0abc379831c9d0b17242aa802304f13a0e30282ae9d031a942784e7f810e02a273dc3df1cf518ae2c382550616016411e46258c4a1b9c3154e7d8b7a10ec2f34e7b8ba6024c21340f78d5e0dba07ac0f701ea077a22fc60f08bd39e61dc82ac8f7314a422f47798fca1ee23b2c7790ec91ec640687bc8e371c6c3d84e778f6220343f7476787b61d9a695c5bf0b7a34aa3dfc80d0ec91ece3d987be8fef10ec6ea47f1828a077a3eac71f0fa91c7638e87f08ef71c7c3bd47b38e3a1eca3bcc80d0fed1d9e2b984bb07e10aa61dc82a88ebb20343ae472f8ef220143b345f790021cba0a6c149029a00a22f9c5f70a7217ca73ac14b028e00a2739c141027e00a21e6c3b3079939c605b80e09cdf189c2b286289cdb017411e4e6b872a07c41e648118f16206c40843c387560f0a734c09901b5399e646828d1b2139966378d45050e349a731c1c5039a06ca730ce611c1e10e470a4e61887a113c704421183f6084272fc6eb0dc605c41b84e5d9b9618546e44e5b8dd61ba472cc05500b2077a72bc04307e1347e24b84a11a3d39561e984a507cd394e147828519193946142828b1a4d) (q (ReplayFast.packedGroup 6 0x5b40d64e3999ba205471c84511c993ff608180ff03bd3fee243851a9ff311fc2664ff7826606b27fac2d702c53fce56e898109ba2b3a7f8c3a11da53fbe19c82ad1fdb003400b80b09fd725042338aea9ec71c1434d84ff1ec53fa61da817103bd3e7606986031f393f9e0b883729fcb1b8c35586af1cde15527d0c2770c0e3e827f1cb03128211a45754fe18c1e03542304fdf84fe2da27eecd35194609fc6c14fbf827a3efa7edc3791e8b098c7a24fd9810e3f5e2e482769c93392414e4ef5873a3bd23b5c26306f20a443b5876d0ede1e7414e86d907853f562da86249fa72504581846b15b93dbe04c8c6e825b078c381809b1edd047608e812d00513f4601b80a89f9f11fc2684fc38c1e3f0a7e6c2a91f97075418f4fc98ba209e24eec9dd0a162b723c3c14f09a51b863c386e09f8f3c6c1574fc587c20f7c2774fc381aa0aba7e0c17103613efe33683029f7b117c500861a9f771c0c0f185dd01323a123e6c7490f993ee61a08eb90dca1b9c7d94fb78ab60fa27dac03f1cfd3ec611482ab05521bcc7d84fb384520abc7d8c1d506393ebe23f8e928c37035430d4fad8e4e1eba7d5c57d0b3a3ea638e87a69f4f1bc436a4fa580863c827d1ceb300ed3e862e987b89f3f03f40144ce399c637427cec40108c13e6e1e181910e8a1e7a7cccf5507d53e5e6f8828b1a793dbe2ed8f6e846708cc16480289d9b1c5c7664f95814e39b27c9c16d02de00a27c8c17503bd3e3e0a284d29da707d47694ef582e23bd27c6c6e50dda1b523fdc7270ff53e2e3828387102d3e266578ca5086a32a23e2c7c508b13e1e1318d829f0b19dc37e4f83882a3e062fe84588c7f18fc37e4f7f83e23df638b83cc9ef717f414e4f798b3a1c743a94f778dce0aba7bac02f01453dce7b9844f087a373a7b9cdd5087237927b8c6af06e53dbe05b85fb1d093db61c4870507853dae05b80de9ed3172413a47f18a4e1fc27b3c7051ec53d9638b86289ec70f0c35e8f618fda1e6240bc1eb013a205a7afc125023200a27aec26306c93d6e37186e709e613c450084871e3639e27acc5b51c9d3d5e15482af0c1209e27aac75b0f5d3d4e3b7872889d31a7c20a84e89ea339d418e4f4f8d6213d27a6c4f509e611fc28e4f4b82860c6a7a4c0b7102d3d1e01f80aa902f0f0c79b80de85971aac0ba82cb06e91d1e3a388169e8b05a434f83649e87050c18e4f4180a208ea79fc0cb08c210343144f3d8b0e08ea40fc17309e51ffe75285e6837b1a7440f85fb04c61ffc3b7878b037a0a7279dc3fd08c21bcc2694f398e160f0a79bc7310f3d3cd60648e7885270f0c149876d0f393c8e06487329e17050c0b14f03806e3bae04480b09dc7110c6524edf8dae0f0a401c7a110053b4619783bc837b06f41b247338c0a39e230dc60f1cf1038607087330c353b3e3ea87aa9d8f07c475c4eb3809a013c0ef474b8e421d2a74ec5650b713a660f98eb89d0f07043f44e8581be1864399c733100539c630184609cd3005c03b4e558aca3c4a727c6030c4138f61fe84d295a7181415546bf8fda1afa153c3b9054d236e2b68ec691170f4c74e42ad840a0ab242ac3b91dd5213e1028f0a908b08147914821840a222a40fc7031da120761038e849037393c71e481983c639a240ac43f1dc5204e2288ede8d471a8c569480f908a21521f8c3df07e120361458f02853f0ec414f4805909e236a400c3ab1d9d1ff638b86268fcf147c75947e583923a1a109c1fb04251f2e01b8e988573080415c420d83f608321e2c3ab07890a761d8829c84cb07fc132426983fe09a2133c1ff04cd0fde0f58e7087ab0f541fb4305875e0c12113c1fd044d08960fe822488330f5c20c429b87620a6a107c1fb041d08560fd8214857b080415e43c187560f021dfc3ab077d0ef61d583bc87d30f4c1f447a3806639521f2c3d307c90fb61e983ec88f70f6423d43f987aa0fe2272c51f09c913a628f84e888b3148c22c47498f461d223d0c7a30f411e1e3d187868e671e8c39941c18fce07023a2c7e70e891e563f387ca8e631f9c398400b8f2a002a3adc7950eb51c9e3ca87268eff1e543bf47218fca1c82392c7e50e491f2640087c88ee720043b9476d90021db23f6c81510251f7640a87dc8f1b20543c6474f90361d3a391c81b0e451f6e40d87da8f8b206c3e2478b90361e2a3c0c81b0f0105ae3fe816a8f271ff43c947d1900a1f423e0c8050f811f6640787d88f9f203c3e74789901e1e2229ac80d0a691c6640687188fa720343e946e190421b823f5c81d0dc11fa640f86e08e9f206437045358fd214d23a6c7ed0a691d2e3f5853483831d340e047498e9e07023a0c74b03811c8e3a481c082d71d040b5400b8e46002a390c72100151c6638c800a9e67011425b8f3086cb0eb41b244e78a3e139a20dc3d7083511f61ec847c9a3f129468f4f2187b63c824c9c3b513253a062928e809dff0ecc77f4f07840a3c1a72bc3db1cad25f61ed897c9dcb149c7724a83840e2a0a551c3b515453c3e1f08f0e9def0d3477b4ec18b223b02770c5c11dc13b560fa8ed49d770f7c75d4ec58c8a3b12758c3df1d613a5e2b08e969c7f0f7c71f43fb87aa0fea242c52509093a0e1dc8e8281ef0ed407b42ab87720aaa158c3b90561118e294846284e7081c1394277840e09da13ac20704e913b629284ec9e63) (ReplayFast.packedGroup 6 0xaf41c783910572178c14c829700fe18bc318870b03060bfc7434c61982e12945a1438d8ada05ae2e385f481e30d7c3c9838d03d21c141e2879f0f2e07043a780f100fe1a6c0b54c35876a0ecc086838913ee0d444ba4c17982e30b68198ba4982f158c01a827d2089301e10a843710171d643d683ec8f431e84405477f857a1dfc3a64bb18e120f1251ec38914792d2e29882ba8bb3176416e8b688bb340e410790230ac615845938c2d186a0b4c16c82df18c2301c60b8b4b1762090c01885d904fa08343ac873b208312648204eb1806a3ac4753504d803e004405650438022007c0554eb19d62083a2f2c3ed1d361792811c2df1686408c5e784a50bb2083c01a824320863a9a2ecc0eb0bb1408e1698bc29d63090c5e14ea59f32084a73ec2d304bd31861da83b90b9241ba621c28d042130fe271841a98773a942f24c338af618542cd4c278146140c73e472f86be1cba60dcb1520ca2caa5fac57b0b351ece3d98418976b18e477e4b8b81de044a5c1d06b1d4d083e5c583b70772083c12b8ef896bf069405845d9876a0edc2ec4741806a2d7a107cb8b0e82083a5b9c32d066628a23fac5410be91d061279016841f413410787410aba156c5b947419866158c5c0420f841e2f9a23ac7830e81083e5c5904d08ea083c2b686570fe92d3e2a085ec841f2e2c8268475041e15b433087f597160edc1dc8b830be9083e5c5904d16d211d483a8b4f0fea1d6c753820f006a00c45a5902f05e22ec413e8c16969f2e2c8269053169e31846134b838a8241c25a7cb8b209a2da423a9053006a3a9c3ac87570f5a1e4c1f583e918c240bc5da8b83169e0b7c1788c4317ea306c61f835f04fa141c2828390970715b424f84a7187630fc31c8b8298c315ec2cd8b8b209a11d430983b70772014411f8c5b8a6e15042f84c598b8e38fa621c56d076e0ee436686650a8641c2612c639180315b45c1c6cd0cc92d8601a8b611d4d2dde31c80fb09663bf25b0c7530e3a408a5afcf991d4d11d61da83b718862d7c5df84750032176631d82cc88eb2efc5e783b5076e0ee411f8543059a03e411b82412072414c5b0847516ee30ec2ec8b4e96c32e0c62d8b610bb300d4109849f1f3111d61da83b7077208fc2a182cd003e15e42a0823704822da41e981fb006a084c3a887590ea61c6c3d6871d20d241b41f583e90b362f5c2ec84271d6214d422a847507a92d7e6198b8118c2300401a903905be316416c8b5f184a127c14590449887310c5f3506f810e09ea621cb69179e414c01a906f1886405c12982411826084c3a9871d0d0a408a837d06f17ae419483985bf174941ce8378bd720e618cc75890758482405a758c035076e0ee4028823f0a8241a410887590f5a2f7c1f4844d08a22f8c7588b1aa0e700d41e9907304021d343ad90170482084a837c41320de41b2839c3b7077215e4838c051047d41be37883b50df60edc1dc90690a82175411f801704e541b621b8035042a41ae3ac87ad07d141a61da83b9050209d45d25065876a0ee4831c5d3012609ea826c57317160edc1dc9063046e01d45c583b70772418c11b840f0dee414c0eb84d3209a4194833c68320c1419637b86eb04a61a5c56e506380a22e2a830d05d15a93de62ae82491ef1417e2e08418a0bb2b7426d8980a0b703b408950598faa1eda82bc55d1ef33de41095055802e02b2827c4db127541365c5904d17b540ae076902aa09b40748269055209e1bc40e884af096a13c282ac4b517c610bc5eb5053876e0ee4828c59100ba08fa827c3b70772108c2128541002e08fa826c6fb03b60edc1dc846107fe100411f504b8ad23cca824c07d0eb21c9405150478aba00d424b90459f320852758c4eb1d61410e3ac873b20830554089503f83560ed41d986d1074d40ee2b9903a94670e0c519503d8c72199281dc4b51cad40e61da83b7206f041432282cca06b171c2f6472f8002000c134872f057940ce1da83b9205940c65228325146140be1da83b91ed140b60438272a057044c7478212a05300c408990279d1e3a9a812c6eb0dee1a5a811c57b1dd9408631980f308f5407e2b9901d807a3cc280dc6391e1d405e1db83b92023014411b43ad875a1a743a7500d8f021e5a800cf550421190e1038205055518fe321863e8d7b1a7435e420d806208327c0c0c31f013fbe37286f30c453cde0f983c6818f031406380289dab2064735cf37078904f6336813d06090d5e1ab90009cb70abc7ab86e71cd5154e0fa83b301923b542a98e7905521b9c1e68eb9073e0d2c7f7455383ea032476a8087202201cc80b8339076640341e68553010e081c01b80511e0e396c014854102ea09e2806c1f501923b54043901100e6403480bc1f501923b54043901100e6081c75c83c70dca0e4c13c85410a96405a806c39f07260ce480650198ac60faa80bc03700a2404c7835015869e400638a8eb89f3f35141248dfa9cb7154c37486e31cb6077c11e8f9f2001404e73a802905820c6a808c2af0dce0f341c98f56a01f0534269500d84f2150411e800d01613ab604382071d593b2604380b095ff136c57f4b05960a3b2452f500b8a0613f457a5009865a04ec3358304a00f32c41468d42a00b32841468d32960b3b2458285e115b53e7e103826b1f3e0dc2576c4db09ba2bb2801c14f09a940062a082789fff))) (q (q (ReplayFast.packedGroup 6 0x126c56742b996aa2d742448b5909c610f42928ad883ff1574016821482432d145f48493097612cc15c8bab00f607fc0908c57189630c41ec85c10ab600bc21c83ed0f4a1ebc3e982df17fe03cc319847b001614d426080490f8715e434a8c4082432fa424984bb09660ae45d5807b03fe025c0e981dd012a1f0c6248c2b0ab600bc22783ed0f4a1ebc3e98bb30a66048416f8bfa824312cc62483d9092603cc078847b001613040248c390d2a0f742a3811d007200a4090905d0caa273c2818ade97671f4c1ec807b03fe0b7c5fd80f30c6611ec0058535098201242bc869518711f0e2e08bb3185e138c3e14bb38b8210f42ad802f07da1e943d88b2b17c12eae5d98bb717722eec2ad802f09c63dec3d287d301e20b7c5d542b9896612ec2498bf118320ae46178c2b1862138c2de87c396561f0c3ea80f105be2fca15ccbe9183e0ae41798b7e85730f4c409828d0571307e1e988130f521fe43d787270f4a1ec4228802f17d215645ec807d0b7a2cac20d8c1f051a0bcc5be4c1f80fa309a60ccbe9189e317c62e8c370872138c2ad802f07da1e943e980f1180b0b7c6024bf1896612ec2498be917e20bcc5ba8b7f16fa2dec2ad802f1c92138c3d287d301e20b7c5b64bf18ada2fa48278493097612cc5f880970396074c0d98c1f185e30ac6188c1909c6062c7b94c1f805a157482242b98aba0ae25f8c02d0aba0a248298c191846308460f84e31c921e943e980f105be2fc2829c56d209f1b3c585503f8e3e0f9a81cc5250a523aea39ac7350229409e29286cd0a35408e579852715d9303e81d81cb03a614943b38c0ea0071b4428a404b809615fc1fc47c18f821fa27cdc4af09111fd629b87f49f3310bc22b8ac6982f149460b4f898d9a149425c85149ef710e41f64f738a4a276215ccf5505713d8629385250a521094211801f0a921242787c5250a5210ae04985d308553b7636885189d63149429484250846003c29c8f309c93113c1f64c6185ca1b524cac133036125264a489950a06266a626c0c31ef530fe06185fd1c9130d6293893b0a4e14a4573846715a930b67b086ba9837124c24b848b1665305e36685148917149c292848a9827124c24f8b33091318e42444c0f835a145a245c0fb0915302e17b82ba96532ca478e8b12980f14942948c038b8e108a5fec6b102fa0dca2f2c55f0bc92fe67b98f888c6318c434e82bc97df07cc1ac8eb896b70814101825e96a70e6c5514b498e261a5a5a3cfa90b352ce62ad8b378d0a091c2ce4b35a09e2502112c04b04492cc62c38a2c965701f421e8c3e964b14cc23e4b1f8b922c7a542c28915092c863e98734963f0d9c13c4b158d4a13b2585c5c90be92c262e485f0950b0614748821494ef171c2134a6784ee150411d4a6582e613d23f4c07d0b7a1fa2516c30704791fa621f84188ef73b7474b47698122024c1b946f18cfe400a316c053080d0ade07982bd056e08522d1c03106be03b413487690f7e1dec3a882bd0a5a08520fec01f0161060e58f818305e22c920c1c2eb030600d42b182150ea21efc3bb87590f5a07f43f48a2d162a41941038c1b0f621d7410786f10dd6074437b8b2105f2090c53282bb0a6614c43168633044e2cc400283e11e1e1384279841b086e2ce42b685c90d9a30042aa85ed0b461a5a532c207041e002400380f3044e2cc429785790afa0f8431c8f0f166e13842b3841b0aaa10dc2e48b38945b0d7c7708b2b0942125c59a8b310c72202e2758f0e8fd300d42b1818320891d3601a901883fb124c25984b907da2cc459a863301e610d415e835f183501fe5b485d900fe124c5e780350ac61d343f48b1f16162c940c180ed042a1d443ac87550eb61ddc39d87f9022a06240fe8b35057a12ac3198b308fd32f242498c168e9b2f3c03f8b6905ca1d342b18eb08e9b158c01a84931f3101fe03f8bce856f1ddc3a8407f80fe2da42ec8b1b056e128415b84a5207e2d6a35bc1e51f350ade61682b70d6e2d1c10787e905f20b945a446b78ac600d410783b507661adc3a680ed0fd20be41728c130d9e0e9c0c081ab022a303c74684350f560fb23f4c3b5076e0ee453b8a6504c628b23a6c563006a083c1da83b318061b3c1d382e503562fbc5fe8243086a202c75346b78ac600d41408c068c5f0fb43d783a98eb6085215bc2b70ac600d45fc8b5301da0ea4626828120890ea62b18035041e0ed41d986cf074e0b940c083a918150ade15b838d17d5178e01b80b0875304541219026871b1b3c1c640f181e603c21c7c563057300d410a42b7850209962b18035208903c6319847c80ff2f245b485d9041e03c45938b1f161600d42b180ed030608543a887590eae1d543a9875b0eee1cec3d687930ff21c7417a8265057a14c4316807f16720adc3418693166e091477642b78ada30043328b350d6606241c8407f8eee1efc584807f183610dc25283ec84cb03b40fe84a5022907f61af8c1b162a03b41e983b707720ecc0c4838306f62cd41118b390d9a2a1453382b703f9088e21b85bd0bcd07f610781fd076a0ee411182210e9a1c642dd807904f5060e13e828b162a40bc59c40f196d231845e7407f8f260c84076820f07520d7c2df8183057a0ae413282690d6e1ad431782ff043e0a6414b807f0fd230d40e081e101e1060e076820f07520d7c2df826504d2) (ReplayFast.packedGroup 6 0x204a0dfc32b0cd606fa5cac03b165512ce259901a9727032c7384b918e223bda3a5c74b17412e3e01a83e8971b070c0e780e896ff010c775426780f616fc1334b5d9eae09ca5acc5510a9e0534014840509a51e1e33f878696af16042c186fc860719ac1814b4d810e020c73c405780ae077a5a0c22f06392cce0768aa685a30b4416781b09657096c7614b27841e09141218c108307060c59341419e0a08f40a08f2a9333266426c8afc9653174c049851108512c9630385548c5f00d43174b13810e09e257cc71517dd2b260f883ca93af0d540b1448989321222471c327064a2662391c4571591138e5898f9b0e46138c24d8c5689c71c8c24884e31626130424d81dd0396314c0748c348e4712442718b130a4e072c0e9852509ee1c8c2608767035e238c56a850115f1238e29389d68e4713dc2718b131f36072c0e985951666012408481af030e238c62844e396263e6c24885290b2a40e481d872309c631247cc8c5089c73e6c81d87232072149c29284c1164a311c2718af8964b1be437485270a522b5457384650c522bea391d03918ae312c26085270a52314c22b8ae68dbb130481044e789ce1b743914b19982a0ba45c24b1389220fcc2ca8410954f00c47488ea694270a0458c47cd89c62c94595474b89220fcc2ca84110e962e5c248849b0f9a2e723a5c5951426301c5d185590e9612d4758474b9e1e2e246038ba30b7e40e4589828700f60124015874b1725284e2ca9039162601240848b9d0396074c81c8b13035e061c5cc88e38892273a3e6c5291f322e623bcc465141d122624484a5185d1d563bc87588deb149c29487cc8d2b124c2b98e56897315742528b5089232f5429485271e3a2e32245c1a51e8d10f6077904087af39e411f412194261bd42bd857d0a5614c42bc85270a4a048459483e11d8a122c24484af0c7210f41eb8491006603ac00c83eb0d2a1e945ca8bf70eee12e223ec03102250486090847114261bd42bd857d0a5615e40ec81d305d20bac16982e511c610f408380ef08f912e66058a4e88fb00c41ed86f903ba102c01e8b95183a081412980511e822a140148aa7010e39e2090ca130dea15ec2be852b0a62149c29483d7024211f425c843d01de00cc4ad83eb0f4a1ebc3e9873d08f6045426d82e905ca197433088e3160e411c1c58c1d1e3a2e4223ec12108e21bd417584bc82430f5c50986f50af615f42958595168204843aa852b0a6203bc019895b07d6408c3d287af0fa61cf423e81150cae402a5a0c525168203bc019895b07d6408c3d7873d022a060432b8518968314940248b45154e2b360d38516942715ec2be84930912284c594849707ad284e249857b0afa16542448b2909321254024812120762a9a37ac57b0afa16545a08049154e2d3459486f5092a125c090903b07ad1bd62be857b159a16545a0847711c609245a286850dea1ba434b852b16a20f5c25d9023131e01d45094b51806a3a925a6cb4109162d125a0c1d9039604240b1857b0afa2b340aa86f50b2a1ba434b868513312ca6293852917363c7461e4acd8a4e14a46048f1d171d2a9e29385291651293e1298f069493152429d85f491c7149c29488e28eff021c13b475585d62d12245c4b3091511e638d83fa88ef0bcc5a243f581e618cc3bf40f189c62a9a024c049180e012478780f116822fa41fa855908ee12dc5ac87551d622d34017849708f20faa3aacf0f168216fc143807b0ab212d43aa8b4c896f12ac244447787ea03c45ae845317d21be4374862116ae07fe30a8ada81e30fd40ff80491e1e2fa41798b67096e2dfc078847716e903c601784530b7e0a1c03d85590a4a128444583e90f4a1ebc3e9872705be028c5b6850301e22bbc2598b7c896f3c3c5b385bf050e01ec2ac84b716ea1d56017874b88a2222c3598bb688f316fc143807b08a200bc5a8447789763ac21facb63176607fe0248be90eaa0fd45b1847703fe3d8462e44778a4e14a42be857b159907fe0ff855d03f6149429484770b76108a0ffcf0f16aa1d440ff447787b214d43198c0487eb2d145d385bf00f60124787875516aa00b45f4855d03f614942948f61084a108c5f080170a8214e434a8bd50af60fd4229845117ca3ccc5e843f587b2149c2928529149e2924526847907ea11dc3a544b7896e3ac25d3c0491e1e2e9a5aac28d04fe2ef23aacc07009301245a28b551f1200b45f4855d17b22fb41468e97087e16f403e84b90ea925f62bb897c9773115c0254bb78a4a145428d849303020fb47d680a297670bcc5c24b55968a0bcc5b54b518a4a1ebc3d4872716a11d5629287590eaa1c945a8c7f90146179c0c086b30a312cfe2ae8210959b311478e8ba2835306a429284b91db92b2e2e48278958b12b424548e38afa15ec3e6cb651e3a2de23e1cfad07d1126e29284b52006303a22cc2e50d2d10f629385290afa15ec59f8f1d16a1105e3e6845887af149c294857d0af62e4c78e8c288573011479041218a4e14a42be857b173a3c74620404982420ae43b3849b087a30c421c802f17d2156c2448c5700fa0f5c29385250a522d545658acd158a238c1f6847708f2105c3d287190a6a01241fa87c296ab122424b8c56887b126c5aa84a108792eae29284fd15b110f621e8ace96ab10f42448525185e138c56c449b891231246258c2b089e)) (q (ReplayFast.packedGroup 6 0x9fc6cb4a979cca0a0473349bf8b9a2ae41cd82d320551dee076877a900726fc54b46179006185a85fcac106562a0285ec9ff13e60c9c50e46199006186282fc08120bd290e4d88a429dff07d41d08efea17715bc7f250b992aa283419989fca16f0cc41958a28a16b0a046bf50b3871e3d545c750b19ca23bda2d1c27d0b4508ee2c5823aa15f15f4856c24520ad42ae1408cf0a15300fc256907a83fb00440fe50a78f7a1062852cdf105023622851cd8f1b9209f46a150a1885a34ea51cc65f1471427e1ad82cf1d4942764cc88fa8fff0a8c8324645851a1ffa082c6450209426e2b08ea6a1331b4417a4a97952e271a84bcd3d051a32aa843c65f210d423684a8ef69ca3394484650959a86363c1408dfaa12710c42218dcea12336141408d369b0f34e41408d869ca339446c8827d1a89423e6c182871b95394e1418e531b21168e04085a2a11b360c6e582811a69422e199898096e72dcc4b04c618dde1b9c6304a97952e0dfc520506f8406085c0144c2796e6309c4b3494b997e10cc70b4945928a252a547cac1151e25ea51dc37b070a28d24e0c37f152926c651d89b106f227024a2c333128925c600980210161238e471906f066625c2844c5650be105a645d88f710da23ac46689070cd614040b44f398e160f1255ecabd09b625ea628c56318a1186638586189473193c4a847738b86197c2f8430581f204da14dc3050ee60a6a4dfca39137e0de44d746178e16185a576c70b0c2e200c79c4a3b870a0dec51d4a39870a0dec51c495395da254c4c5502b932640ac55149b993720df41c489be93732aa41bd89de929726e4192894aa10f193c7744fcf9f9e146a837c8e3152138e60bb906e99bb10e4709481599ba38e440a8453089e38ea83fc133036929b6384907e8f0b02e405b8a6c8ee71dcc3c24ae988ce2ba2842c3fd0f0d0416082848ea08f0afc8238370a1070b1c17a508189ba24da7dcc6f31f722c924a2c947064e251283fc70115850f0638483c08c230f74308507d938e2a5c1c18ac293bb2774583507b81f604da83ccb03132e41de26d8afaa0eb1624203506fa0de13d2308c3df0c2241ce065845ca0df13cc243851c94ff19a453f4b419682404a807cf89201d2afe55f8ab708ca2ab2836c50b0a062b62308c5450c2141ae2e58426a0d31bec37c8c23810a020c0ef42a58df61be415182a518453a7e37d86f915721d1c74f50658b9a09da035c08f03bd018e0f6812706a206c4035806302da05bc014820304120bd2827c2bf16a6411e0e6831a988b0f846225023807e02c400f81369f9b07148114c1182720c7a537c4db14dd2ae62e68274952718147f24a8f89ba2ae2545ca9315162a1c6088a8e8fcb081c10282091f991836304860d0de60f843f28ee9040a0c7a822c62d0821410616190309e931b342fa47eb867a3d220b4c52302d21a7c3f544858a1a1212818c31b0632052c11d502b82f209da811c1d501d1406e0e183cc9def298477b8a5a8c23152c30843d984020f62806c5c30bdd402e10282090631400e2e6877e8fd71f743f550018b0216e27f2c5c30be13ee61fe8480964b182c5924fad858e0dc27cdc17116a53e6619d822905860c627c4c3e107ba13325b9cb7320613e0e0a7831f1d261f9610483e10c8a15521a0c3411f7208a43f24f7b86963ae27b9c34b07420f22424c847109215527b6c8a711521552450c89f114215527b0c33d1e953d5e749835a9e930b0c7a54f33881a1202795c207040a302a77bc4dd12c9120624084cc9dbb05cc0d74ed181ae077a3a3c08b04ed063e34d81670d761d1c0c746bf8e020e1c0f486bf1da13b5610e825e9da30e1c19988009d8b0e244d7481f8a22207a761c36704e93ac6535846714d93a960a7831e9d230e7c7bf4e4d869a3a6260fcc1f1ead3926114833b04bd35660e6831e860704ec1814c239846077a640c57b20ad317e01a83ec98bb04040ef46bf8d7e1e62112c7ef0eba089262bc14f0639314e01a8ea698a300d462842258afe089261bcc3714c131468008b8e98970e7c7924c4780b208f2618cb13010e0e640584a21810a30c250bc089015925664ac8a2109b6285a617c037185d2ffe5ff8d59088a3202622c4830051310e6218b0280bb017411d4c1f819a307a614c70903d230a2621c99709ba2bc2611c1cf18460aa2620c6e70de61a5a61ec62b03bd30de26d8a5c986706940574c31832a02a2617c085032a02c2615c4db07f530a6804900d0781309e193895c98470da40478f56983f021c1544c1983ea3ae260ac1ab015d304627f84151c99303e0b88370981703241544c05854618425ffc443089631d25f9c08701592fc652b8a3506fa28fa5f7c3731fce05e40584a23806e02b24f4c9e914161784511488b968e0fa21fac5bd11150f661ec83f4856f18cc15b477b805a1dea5f6c1eb1da92ef63778fe484670824119488b8abe222a5acc67716b1060e2ec818296a3156c5a84a85805a2a125ddc03120552d862ad8b60976f401c6fd412d88d604b20dec38103792eae0f58f48909f405c427499992a62662317c5630c5d2e9e0168c42967315f459c4ba38ab230ca111c55f044513a60618f8282d305a42744ba183ce3b425c7c563171d099e1438266973b1c5c75c4b4182962d02244c49309112e6e2838baa973307947b6481387a6) (ReplayFast.packedGroup 6 0x2dce6138b72a23b081c43a88949ab711142288d5aa237150429c85b8a14f115c85351198a8a14f42dc51178a8e14fc2dc51158a9a14fc2f64e3b840e38ea889ce931c6944462d98713068e1a5a62ec3b7028e3174887c67506354436160831699cf3e4c0d640a3805606140514c278776309a40dc3e3103611142208ce6a21707a40f58916a2130c8c10f8d668ebb280c63281891945001e2be82f9048e16743f7875d0eee089c00382baa14f10b48538b8e96bf00fc5af4ceb806a00cc6755107838a3ae232cc6590c921552882c9510c51440e17882e502c505ee16c8e9482ef05ec0bb50d5806e4352575c98915d61374571510185ba0dc287fc6a921c213ca87ece95020a3a4a87dc1f5078d43e62b685f4a1ef05f4358837086b30d640f983caa1eb407420850f38a7e154433250f1924611ac50d50ef8ace1992870c3df0ada4382876c6370c7218d40eb84d09c7b1b9c3728e3c9ff30114798417782ee00a2210c47f09023fe426786ed0cf607340a68555084213d27a7c4cf099a075437984608d5b05f47a746a98d521ab42aa50eb8c061ee2874c0cb08c1439e0488428a1cb004c0128136a1c7160c33b8554a1c3171c2aa50df834e3d1a86ec0530821202e256880aa1ab022401450c3810602243dc40fb81f600a2860c633057542fe38883c8a1732ae483187b8a1530edc33a86fca13b004c01080ac9cb3396411f4fc98cf6134a1b5c36b1f9142363028e83102320441554c3d987a3a0a843c017019a08f474146419bf2379421f8cae8c7b190431e86fca0fb19dc37e864109a9204606682788fa3161c11e436590220d92237c46f0fa21ea231bc6370c6a1bf2820c1e3071602640c84fe7823e04c478d4f9983d60de41e14f838ce219bc2aa4f738e2a0d3c7634f5b8c8e3c7a79fc1eb01721c2c2fc846901c13b661a48f429c7b0ff471e81d508c13ade2d88b489d2f1c5460c4e8f8c061c3c79f4e678ce6134a618c3991fcd1e563ca8125986209241238d228233049408c83b91e36077c0b78f5e9ccb190c0148f1b00a20aba71dc2050561337e0f583c2999b00c47538c739d1e04325a7cdd11bda129c67e480f8a6e2d3a3cacdb9101e34ca2d6ce5d1b85169e37786e30c4d138e6268f810f2a1dd208bc5a70b5a086a088c4e317d1000e08b800302211a362b285410b8a1a342dc4c61838e3a0a4d1c37d1345280e0c3818b19ed27de4d28a03070627da4dcc9b920f90a8e15190d098af09fc6c74c058b9a301261bc1a721512e9e3888f72956319e47cc4303865a0c0a240c6770901207e2b08ba68fd719e43f546a58d4a207a544c67f18ad01762c8805c94f73f147ad44178a46105a193c327151229ec5584a8986460cc45444a7b865629ea618cd710486350a454c6cf05e9203e1228d668ee7112c2188cb88c1b30dc4b245898b1201a432f88a88b17198477b45898de6162c32b80731dfe01c43b988052016203c03086fb0df230c4379865f0b12315c74a8e93029e08ec161860c9863160432f90011db2181482045898de6402c208865f0b1218b4307904116491dce3b9858b00d201cc6188aa118c228fe6dd8dad194234cc2af8a3f1eaa3a5a618c58b0ee601a40398dbb1b6636b42218c311a66318632f80b298632e3c3d7875b071e0a041458d811b5617346184abd999a2abe66f8443089610c46654985a1722abc4c28ab0955f0cc419a897895432a845578443089632da557ccbb08a2382a550ce1b1c22111465f4a3f87d22e3c0178c7293fb10c470449f997f241823b9c58b0cae01a40388eff00e61bcc48687730c0a18742f590d10cc21b3479889f9100a203c8058a3893f336cc6db89f9088236b24fccdb91a66359c4fe8dac937f113c2208cba930b0cbc4c2490d80763bea2c5c0710b1618144fc82e9137e198432b82e521612406486885109b624024fcc06900c2162c03880730c0a434486086030c0217fc379861d0bd6195c1ad8f8320ea1044454c6611e612296220842f1b9d21d67328a971cce09fc6594611848a35ca2c5c0690b16184420590730cbe19841f8461180e6162c3058eb70b16183c308860b0c0e01c432f864f0cc2195c2aa909d0821162e038877318c201cc379858b10ea195c81d8ff11f9a2af243ac07310ea160475b48758cae162c038807310ea3fc41ad487580c201c40398339217e053c86a458b80e6162c75b80730dde1b9c37c884f067e018411d87732186081403882e905ca19847289087211a22a4452859710e9269e4fc89a693a32abc550837b13a127f61228b8293f327e41bd89fc947728fc51d89ac99bf337c21984451c75337e669842d19bd436e0ad81dea1b3287450a84db12ad435e26d8aeaa13b0ff484e50d5a0ea1042869c24516a14346028823a95df14045774d9984fe3662867c4790f492e0e2b180351705433665882451909432e8628dc8a193286c3bcc7791411431e69e8def048a35b2862cd35048a35a2143c2871a9943061d08ecca17f0cfc3798abc952342fc191833115212af6860835a8473162c11c46178c2e3ce24f6cabd158126864f6837b1341186630c8f389a53136450a4c058b163012143cd29050e31ca861c2a3137d4306169831e945728fc1918a2a93e325544fe832513e10c9e50689fd064e27c26cbc9e3129e0ccc4f5456b8ad640026a6cd4d197e)))) (q (q (ReplayFast.packedGroup 6 0x30c233883a8f8f105427485fd8a9e14f42a58545117913a61ee83df07c2388c2608e28818710541d884e90bfa030c3e384170fba130c2724303a3220c0c4874475a322243a181c1bb07ba0f848c784cf038a073442984dd11fa3fdc18143c187ba0f8437888ba86071f6c1ee83e1099e07541ef8f890de6118c0e686ed09ea1bc42a7853d0a96151443688bb120e23dc0f08167075e0c0c196851f08ea1e040618797115e00741e088bd870a22823edd18f10a51aee8c884dd121d139e34d87050d7513163ed85210982131427341bb917a0bc417282d907b6368445f8ceb19e60f7c07788c31a8e31c46a4843d1db606ea461c56312b605546ce48bf87c2369245ec3e1117a125c25282f105b2342245ec3db07c20bc416c8d07093237fa45ac56318a51fa633a83188f7b115c8b087bd0fd1225e0b8836c90f30f841ed812f0979219600e827690bb162479a484b8e2a0f22383c675222113562b1821086af0bbc17981b48683175c54b42d187ba0f7c83941918b621042070c3dd07be462a013d1971225007600e855311b1007646c802701c20644436839f1ee6054c17b801d0a8a0f741f08ef11e4a0d2c372823d1eee1354168419190da1c1c42940e1804e236441d835701c21c441d081910672212c1e540e182a603841a08f0c909707c443640e183ce465442e88b5118607c47b9839f117e1c04778834b10f203847be88bc81c302e423485f90b2e03821abc8d9004e0d5c42e884b0e0f0e7c1a68ef086af009c436835711b106461d1885c804f23640138707078e06040118015015220ec0f184f7232a0f741ef8099122623dc1c580b9194632a4653845701be0e4c39588cd0e860642383c8d9174e2e4478643c78a8a152c29e854f11410d5e0f8839f223d009e013883a82ff0e8485f402791b205fc013430d921e1c1c48542d1921e214c26d890282ff05fc153c3db07c204cc25e417f87460a9c0f8801d0a8a0b4411e83cf02fd0b460f880230a960b4475c83c70dce0e5418642d18046396c0e781f10a96312c1cf82d10dce397c186c27905550a9e0f883a306ae05fe2a7853d0cc9009e46c8023002a02ac44b88650a7a152c5518b150be21c4400e854511da009c1cb88e122463df45168c60804f009c00e80230a961514846827902fe08f439981c703ba075475c830d054d23b6011854b0d4e1b1413c88ed1ef92c561ef83e116292a8e29e854b0be923c623388f6912f0f6c1ef881511d521961ed83df10ca225c29e854b174e17d2476c1c70e65225e40a88ed0e2e3ca2432c8650c2614f42a585f1112d2386388839720362a8a44bc3db07be20545d388f090cb184c8ca853d0a960f6c1ef86b30bde205444b88e110ca02e423485f91f75063e48388cd0706063a8cbc86d0a06241a284c86d0a1223f28cac60f07ba0f7c06a8462a32707340e281b0a32319cc7c4518f87ba0f848c6c145099d462e301845a9f8b05cc7e2518983da049c0d8510f857e443a8c3c3450cea0c6c0e283cea30b05b408f81b0a30707c41cf81b0a3030d24785517f9c6a3f0a76ec1ed1db945f628489ce9f9f3f3c28e4e4d8ada45e231ec7171c99123e31e848e9aab0afc18f4ccb8e1e1fd21a1c34310fd1af61be86bc98f3332c63c802f1aa9332e0168035199545ee2e185c50df93b466118ed09eef07140ea8f770799454630291509f230a847c88acaa2f33ba42aa85c91cf145de2e3856d21c219342fa51759f2607bc0ef80e9014a39d28b9c70d0d2d45c62e185c91e6945be4ab8a1d09ba28428b5cfc320d645aa304c26f0c123cd28b6c4371c2545ae73d82aaa2d312943a051678c72123a8a2c0cf2289194e32386530aa9459608d816291a31c54468411983da04640b15113838e058a081c10302ea3ef4889516387ca15f45a35161888a00bc1f44c878896321a8afc675063d457687d8076a2b71c4c8824ffb9ff6147271cce390a35451e2e49146956f119c55b515988ce283a8abc39f1de145565a680aca2a7156c2be888aa2a31c3c314514f954a41828a6cb4d0161452e31c90e0a2931b943798628a28f2b2c13a808b055d451620f87b8a2872d3473247418ac61d0230dc05d1c6a186c74a8f1ca2833b6c00150758c0641d289fc6730d2d44f606482aea277032c87551398b922c4a797c7130b623cba89bc143188d3cb679680029ca70ddc7298eee901b20346a2828919653a9633f8ea4a26b0ff487451338afa2cda889d1131e3944c62ba80b29df30a541334ee1847a3be402a8e789db31fac19e8f1905ea15d433247658cea3b6223ac13b08ea0c0a2f3c2850bce1d94770419182ca0e0c0c843598e2a0d6285cc273019e42e2897c1b1207606b2275c4eb09653e162938f849e5316d4794512d8ada17c2895c4b5225315cc79841bb88720f9a07dcd811b3a0d7c6d540e3807203ea06ec0dd0376038a893c997130211944c446b78e0a059c28186b6a24b19e4161831e8fef10dc3fb51238e2e0f227d6c6ab1f59448638b8c18a23f0ce41e350c186960f1a11cc2391df218a2035c273011601aa468c3450cea1a5a467c8d1119e00a2669c449088e334a66ec0f321812c3e2e384288307060c5874c278a9a14fc2fa4aa594ae32dc65d842d1971295e52b8e0b0866382252bc44519b9206e221881a946b2a9452b837d14692a961c383791549) (q (ReplayFast.packedGroup 6 0xc6418b86e5220d0e56613887482fb05f41ca44e58412081c1cd8992898b131424b84991a19131668784a51c19130e2c382571e0d11d61b8836d0ba21dfa239c4b51e41105e4b68a1087c315f42ae82450b390f7e2b1855b1a850f761228bba87b71c1461683be87a30f444528de5085a37521e8cde31bda10d46e843c78eba3c5a1e0ccc31c56061c68943ab83ca078c49643958412081c3588374870707940f1883286cb002c0ea80cf01a6038c0b1430d8aca17b2168c79d07790a9e69e8b611ba1080604c81e184c632320ddc7890ea506e633a831c8323398465e418f9bf21fdc6f2416983720d92079c589227903861ca88968187360469982811b75009e6c08d3304fe3282011c7171d8d00561cc8fc0801700548c7919110a6243c26e88fd0376002c1f083db002a463c1ee84cf1f12214c8c8890f09ba23f425e82df02120f7c37684ed039a1acc38082a7004e21b417881e106e2063a00ac0e10cba0054061819101c223f410089130a1205a443680f31206008c03882f111d602ac26142018cae03860c880e1001621e20b4c00b07b60f8409440c38322030c48141299a3e346424c8e408187049c0058fc507b60f840618d1f120e11cc68b84a31c81030e06188fc81c3240c3ed88fc8187002c1ed83e1025212f200ec4951a2d002e100890300160384168890b003a0f6c1ee8382803b008c00a8075110e01c441d80ab0186007429083df07c206ac0cb816906b222ec46c866d0e1607ac19183c50f361e5c3c1874f1f7e1a641598a6506e2241c34f88cc85a308040c8c90305a2214c26d886481c3080448180e109d2214c26d890e81c323ac038800b00460f6c00a83dd015606440d581a11efa144c46c80750756038420885b1061a23c441d430d8016025c186883a87571c14489430d83d603742fb879d078a221c198890e832323f4100890307b60f7426b8191121d08061ed83dd08223e24372919100161bcc29e80230a9600540568f4900e6189c88c4169834e06848c040c183da06b405ec1cd02c5002e47580bd001605a448140bd80160304481400b801602f40ddc661122502f6359800b07ba3e241ef83e1099e1bb40e684f5231e214c8c8890f09ee23ac2a2851a801723f400580bd1205002e47e800b078e135c48780c112260bbc17982e905ba3b641ac80751176236444383231b560e240dd40c18d9a0304475400b801623ac06086cd02d32a8c06040f386ee0e241ac88d8803b0eac1d8801d115d030e2fc85fb11ee465445740c187b60f741f080c3018203cc21f8169199d030e1ee83e10186131421c8ce50982335a0b4c4c1199103ce1ed83dd07be0f843e340c188a210dc06040c387b60f741f08e43098238ca060c3dd07be0f8466a84c119b5002e47583dd12063e2437983df07c2133c0ea8463039a1bb427a83c1075e464437880c300160c3405e84750302146c487818107be0f8427a82b311ee242c2fc8b5302d102f68c7854e8017030c48186ad03020f747c486f307be0f8426781d508c6073437684f50782463c8c884f70a2e124c429890f02720f6c1ef890711ee105463c800b08ce3f3441d400b82ce147c0f083af07a2002c3ef87e10fc61e0c3e4874920123e0405c821d115e3c5441d400b82ce08043f384e50db603cc81084170fae02f4060800a8d5b463c23a854f8d76214a23ad18f10a60f741f084cf09ee11d443688fd0a26244c2a2c1c5039a153c29e854b0a8a3fdc1cf88a111b2178435f4303825e0d3417a40c38606240c06188ea837706ec35687db89ae243a356c3c703761acc43487dd11fd0f1e47e82d189b2214a0ddc35911b20e1c1e340c383760f7c1f084c305a2030c24984d909ae1454487891310a61ab41ac87db1199030e16881bb0186130c43687dd10cb243c32e88fc8fbb136c42988fd122604a40f681ad039a05c40b188cd069a1f6e1be88d885a3030c436851305a2135c47e42d187be06ec061886d0d4a144c1ed83e111fa1364487890710a611cc1ac88d909d2242c3ed841511ee0b4441d87dd087e10dc66747dd88d607ac1ef86a5120e105447b9195115e02dc2fd870b0a9e14f42a585451d0a027445047db87b60f7c1f08e011c6e129416f8d1a89d30f6c1ee8190898b0f741ef83e11c9613047234383882201d488c40c381860e0c26d84d70376214c47584c30fb6026c038883a898713a4262843909850e0e181890281870c0c0dd83e10186240c3ee84e9098a130c21c88e50706125c6fe82df1a291f7647e818107be0f8426c890f10a60d6446c837b119a1ab428b438387b60f8424c84a51c41030e1818903018606ec1c147db8046152c1ed83e10fb6130463e8ccf04ca0e1413e801d04ee32623edc0230a960f6c1ee8cc918ee099413e838510ca324a3e3ce37098238c22fec28904c9130e1ed83dd07c2130a1c1c3db07ba0f7c1f089070d5a143446688eb12260e0c27484c50872130e71084c11c3d030e18181bb09ee0f741ef81670186243c48188f7232a22bc1d887c706b223640f285fd098a1f6c485870b0786130c05a845c8fb70f745c9883b013623aa262c3dd07c233042608cc48987147c1ee83e10f3e1e5c0e084c50986389a3e3c2d107b60f7420885b71e19030e0b384e103020c0c0dd84f70a36243c48188eb0f8e007446c88af06b2214c0f0834f1dfe) (ReplayFast.packedGroup 6 0x18e00580628f93002c59240c78016031a3e3c00b20251ef60058f5e823b002c08e478980163ab23c1c00b1dd11db60058bbc8467002c119475d801621123a7c00b1e3d1d2600589508e7f002c42a472f8016236a381c00b1cd9086e005821a8e03002c73a46f1801639ca0a6c00b029900a600580288aab002c2aa46e1801601a48a180e88d6f080c1028795022a1b8417186b68dc3080c1028795022a0b8c67746bd840608141a187948d77363c1228d5c8d6f33a41228d028d6b0e8445545098e261422358c5510a7e15342a3888f0d32212234ec209040a0cfc3f446998412081419e887e8cef0c8c45c42878406081c143466d86b620140134669841e2e041238b6e8ccf19cc5a446318dde18a230bc209040a457a307c4470cd9152e382854a89cf0e2427345ed8abe1ef22cec3890d6d1516101911c8a2f149c87642a5854a0d3a26ac03509a90f6e19f910e878b1c5c75443bf828e44321b5c08706d50eb63039144872b002c14a80b51e350d8633b8f3286b30eec4a2434f8b9a3a7a148c50715dd08361928c2881c3227c1068203040e0e5444f820d048202d41048207012e309c47489110bc20a443b6879d069e235c0708d9104c6232a1a7c11506ee1c141ac4291822a0ddc05a829104c60e64465434385ca0452181d0a51a790a661cf8892841b0e9408ac0b5040e083408a8f87113d04561048207022a264c465420d8412081c08a8993113e08341bc88ca841b235c14c820c8603080c1038d26841b0c0410688d6853f07ac39485f70ede1e7414f86d907890c061808379113d0c061048207022a264c41882031122231c84e809d0537323413e8c6e841b04541d1820c844323140b28860841b227c1068209040e04544c980b504c6217c1018021002608841c2827d050623147f880a918dd08864b88516841b0454010801304420834769882d015221641038c8d052f026c44a420d8442082410381151326083444942218412081c08a8993052e0a6c11088c48537082410381151326008400982990152148c6464297840e0a5c1bf8d8285333b4c08a4297852e045405a829910de17ec180837910c22e441a78eff06960ce442088710642215c42d821f027619ac14d4301840e360a14cc209040e04544c98ecd041a218214bc021002602a4435837f0a2d08861048207022a264c106c59d1b05045608a8203040e309c72841698d3a1c1435e81691ecd07a643585031209055e3828cdf173220a208ac3030412081c1a188ab022a0d841c4836d02e2216208ac30111560d0c14b85510a7e15342a3811506a2212208ac33b064207a4400879f0e621e6c39f83ad05320d4c4538825048202d40fc888f027630a40ab822109ba0424076820d00621d443ac80730eee1c6439d882d0c6202ec08a80db14060f6a180c34311561c1414b80b5076208241028b5b0b2a0efc42381e90a8a1fa42d9888f11460c942fd8f391b56185c6b38bc51b3a1e5c35a83010e9d15161df884711560d0c1048203114e0ccc6d582f5071243cc0998858877f01d414b43ad840634d21a1c30311250a661048d9e852f0c0c44980b510e60d0c18185510412080c29f854d040a151c10388ab11220d843828d69179634d46c1821f0532090c44783bf1d4a1e7c3cb889b052e0eb40f4866910921d947b643618bda224a14bc0b50762082410282071ad2360c6cf821f05320a5c1b0888f075a07043338c1086b3082410283c3077e07a4190888506b221421d7c46711dd0d0e4888209040e0db40b8885906060d0c1c48892856f18cc39782b686870d0c35d888e86870824103836d02e20dbc34c817d06060d0a1a2c1e51ecd0d0e4498873113a2164191850307b50c0e1048207075e3b3435886f10686183c4558703068a0dbc34c8302868b1bc41d7860f11561c0c1a186b11d9a224434e8303816a21cc10f85fb076208141a78303222e229c42385970cd640245cf86e0868714fc2a683af1d9a17bc2a28209040a3a941a1860f108e226c1a284db114d0d1610482050689183e29f854d075e3b342f7860e8de314fc2a683af1d9a17bc10182071ca2228a35dc209040a081c1b7836d0dda3562358c3af03ea4302307c203040e39422a2c203040e39444474345868a1fa21a1c209040a0d0a291c85f013220c21d7c911075e227c104820707160e0446580e110d50ebe44f8911075e242401080131efe02a428b43af8a7e153430985dd0bde372a1acc32310fe22e21a7cf73069d0c0e104820317220c0c879434f8412080c1a7835905ea1974872436384120814752887f0fd22402068c33b062d02d6456854511ea034444286b1121217e42918209040a081c7958643055220e430786f30dce1bbc05a81cf038e1f941ba88b911960d8c7bd88d686c70ebc1048205040e1c2c0f58da31b1235b41b0836305fe0c0474346b1840a081c56940d1915a08141038ad301a11ab61d291888d3f232c0be890481a322b479582410a8a080c1028207002623d448488390c1e34f46b690c701a2091488b8af91e7e235a336c43b08a63362307c839115a151423488f48bdb0df4448459d8b3a21641bd88908b3b0de41c2885e8a9f02641c586b68a970df466f454581aa183c71d453d8a9a14fc2f88203040e427443a451f9b32330a28bc203040e3f72284c5b11c9d139e28184e689d3))) (q (q (ReplayFast.packedGroup 6 0x2ee04f811506ee080c0108205002606041d084e501520e0c05d8165044220c4448852301a23dbc64285f704860b4205dc09f048202d400d8205040e004c27280bb105a20c413181399aba104c096c69900ed02ee35981150742139405d87310042060400980a9016a081c05b80d104020a5c06d40d1816a02dc40c8890817700840c080130152027c08a8377016a080c102879f017602dc05f8f6f01320a6464288c504860ef205fc11506ee07a45d083bd06461ac205dc79f0f1e04541bb80b5105a20cc05d8830813f04541bb80b5025a034441f83a109ca0e944198831105220b40f28165013e1e3c3cf80bb9dbe3d7204fc0d1025a20fc2728831041208143a280bb013e0ad44178ea50d321a7441a882709b620f205dc0d1025a20fc41680b509ca20c41318209040e35fa04fc1f901a204b441f8115105a0e944148207040608241bb88230042004c05483a11066079405a84e51062098c0b28139017e02ec1a1813b013e1c843be875f0e321d441028167031a3a9c29682bb0382353417c8d628383034408a812d0d9e20fa0c6c0d1025a20fc41680b509ca20c4131830082cf080c10282070bae0a34690828705f22d2c113413b98da323c0c68109006203b44548719193a1d4484d413981a20454096883f074220b41d2882909ca20c40b280b504c620cc0f2841506ee0ec414c813906420d4419d83bd104e20bc3cb813b0ede070436f829c8273034408a812d107e0e9441484e5106205941d0882d053202d4131883303ca0ec41048205040e04e441781671abe2ea46c982fd0381059e05a83b1040a081c0b381c105fe0bec6b04167840a081c5c382f9175904e60688115025a20fc1d2882909ca20c40b283a1105a0a6441981e5016a0ec410482051d4a0c5c41a81390a420702068c12d016a02dc20a8167022a0ddc0108013075e0e8427283a50152078c06881e110b2217c13184e319be1e5c3b78ed710de1c3c431809d0ed6175c7ac44e3822a0e94384865710e10e5e13180b70eea1e7c1cb41e183c2154429f854d0a8e22820f0c3af09ca232c04c8115075e0e940108013015202d410381e081a3078c05a80b707620824102820703d2088443088c50132098c14c8b17191e320c0e082ff0272034445941e383d6078c43043af825a24421cbc29d0db23e6214cc0b504c604541bb87750f1e0a7436d8f5c83d3045435a8892837b0a6408a412d907242741cb812d0d66309c08a8377016a081c44f83af11ae178464e81eb1ec6098c34f412d8d66309c0b3812d0e2e3a22096c115016a07a4096846b073e06f21cbc6b3184e42742a241bd822a0e5c1c980b510b206f442f43978a7a224c44a839710b110562718873016a04541048205040e1a6443b841510ae0e6443d82631aba35fc17c82e51b01105634c88770a9e2234439882b022a02d41048021040a081c0098181013202a420a8393069a21ec1318c8f19060be4648454f90e620ac05a81150042081c00984e5074a21ec054820110ad138e00d801300ed10560c086b3022a21f41d3859d02fa220a209c0b51056087c41743f788a637621d7c89f013a23a21cbc70b022a0ddc05a846b01362eaa0f4c53d1145059e1cb80b5107202dc0b381150042004c1d784e5074a02a40f4886711a6232444c81e30132098c3b580210a9a081c21388df086232520f4c021002620e40b380250036119c44a88c7119e20e40f5811506ee02d40f482630dae31343b8878d1eba059443543af872e20e40b3811507ee0e641d788f51072059c012801b0042004c23388cf118e22540f5870503d10fde41c816707ee219c233886287ef20e40b383f7075f0ebc47c43f7872e20e40b38115004a006c010801307ee119c46783a702fa239c2a7889487ef20e408a83a702fa226443388f911a6153c4794397907204540108013073e0e4c0548397022a0e84010839f002602a441c816708ce0f0e6138544872f104c46441e9822a0ddc05a8263187e0f0a0b3c83909c6059c08a837711ea227c46588d702fa241420a88e882cf20e427183f7022a02d444f88cb10d602640be839703c63dac48289110e56059c0f487432081205e448817d1139138e41c83f7016a23d444f886b04c6078c04c8c4d1ea63daa209c0b5040e219c100889887ef04541cf8839022a02d41fb8817122223d41ce88cb113e098c2718c4d08261dc4352878d1fb6241240bc11506ee02d446988dd073a2314449826309c6313420987710d4a1e347a288d487ef04541bb80b511ae1c1466f879f0e620fda3e2ca5b12ca136452e405b92a62664579405780b6015a394c801035d174e04985d304ed105605c81eb013a205c20a80df0db21f14394488781a600a243cc33d1e1505ce1d281730a224622404c37503be0a84404486d88d2248a2d0c089008602b42b785c70bea3a3c2f8459f8ba21552295c5a10a56167a005c00b22b50466005811890d3002c8bc4865801645d242ac00b1c99194e005865290a7002c7e340e38016038a32cc00b0cb1214600590fe9093002c86a46a980161aa2210c00b0841211e00590e282ef002c0bb48458016339a420c00b220920ee0058e64904b002c7ca480180163e4a08bc00b022d1f9e0058f5a8fcb002c7c147e380163f9a3f0c00b1ea11f7e0058a388fbb002c83747db80163ee23ebc00b1681) (ReplayFast.packedGroup 6 0x301c81c829d022218bc5aa8a131675044620983410396127c01980bb053a0f9c3d287bf2072301c7878471022210341f18b67042e2e145888267052a0ec205dc1cb01de0d0424f811100662f740e98be50176110c222842d189e2cb41f9902709c6060438f901881770d040e5849f0222103401983e70f4a1ebc38d87d30e7a02ec61c843d04421b746068b9704aa2fea05dc3410066072c077849f07ce1ebc39e875b0f4a1ddc1138111081a10f405d8c0905d22de41c782e505a6307415e8bf681770d040e5849f00660f9c3d287d30f621c6c5ee84c108ae001405d41cb83a62f9425b8be0800b14cc2988419000a0fe2088c1cb068200cc5f482ff1f6e1ea43fc82011e1e301c81c8111048e09141a0855b17ba0f8420a82b51631105658882e916450f865d782e916cd0ad630a8ea084032f6437c86e9040218841a0803317d20bfc7db87a70e3a1ebc39e855b0242072c08483e303a62f94293841307c2166420a8491048a122483b84b705691056100841307c21be43748bdd0c420bfc294872287c32f741a0803317d20bfc7db87a70e3a072c30a8597170a0f8408844138076072c12091308403072c120890d17d2072c100811085ff0d045ee842d17b20a761a08bdd088a110c60390391675072e1a0803317ba074c5f2852503963b2c14e8be90ab63edc8b083eb085a304c249851520721b34627429d8396104c1a087a317ba14a4271825b219216c414e41cb88262f7429487a70e3a072c17f868309362fa4271825b0829138e5ee8341085a110c2928529170a300c5bd449b89ca0d0217fcbdd06820a7403a807305fe184c2da8be90242156c2cd429d97ba149c29490d900e207668ac89228397126c341829d09c6096c08481d90a4e072c86c82e902c50a763d3871d0f4a1ddc209834117d204842ad859b16d6074c5f284e704b2093c5e3874b096e0b745f0829d1781139e294877917b9126e3d3871d0682126c5f484e582423bb224dc49b09c6096c50644e38f5e1cf43d2871b08260d04019810903a62f9425b8b7d093e0ad40a9840d16f2149c86c822104ae2d9224dc7af0e7a104c1a0803303a62f9424d84b70d262df421e8b708937096c2d8852921922f7220ac5b12191104e1a088b50eb21eb42b1803317ba3b2c8b08b8308262cec2169039189d104e0e98be506821d042498c1687e7096c77943c387e60f8c20843bda1a60d021d8c05104ae3cf21d7cfeb15b90e5e73b8bb887072ee422b87c10f690af61bf863305790d4629d85b8868b074c5f28b7d158a2cf21a0c1d317ca126c5e8430180ea016a17fc529224e3f4c26d8c3485fb0a342288c5084ab014412a8b3085f706a45e642d196fa130437a42b78f621f4c3e642b596fa2e2c59e429d85f2337214cc15512b50a5e260822120b24082148cb4d00510a1e1af82b684c715047a0422980663cb2113c033207d088626083fa842f2d945c28b7916ea2c445be88130982433a100c24516d5078e45a85631eaa317a0b3c16715c5078601890ac83a7078c0e981e103b2149c0e5865d15ba440c83341d383c213dc0e581d30cc2265410041e189ee074c0f082210d5a085a110c1e30a4a2b6456f84fb159d085e0f185270cae4182100c1e30a4a2b7c56c8503139d07a62a4853b0be1078e0f181e917b1078e60381e283f315bc2f841e9885e2f720f2c00d20a9078e29285291d76078c59d844918a9078e2238453165d078629281e113aa273c27c89d883c314945cd8291159d0706065840d08c106f6305860702750636593866882f70b940bd417d9c9208a4558821704320efc3c1885282d3003c00b808f00ee058486d416788d22bc20b2c0371f45055e17791008277196c325855482730c84890880481a32b9c4c485b121ad02fe06780d3023902ee077849f08f5027e16682d917f9004e05f809f01a204541018021040a081c009813b027202ec1c9839f109a217c0548523069a3dbc6428243004d02ee09d80d10176055c04b809d0785055e09c813b017e027c08a820300420814103801302ae0e640548c6f190a090c172802682af02d410288c5109a1a640b288b08273027c120801b002604e209dc0bf017604541bb88ab1122205c1cc839310b2224c0ab87990fda139a05fc207016a027c06880bf0042004c0c080a90402045405d835d074e090400d82050276087c03b834d15f2359c19588a68277081c05a809f01a202fc0108013030202a41008241003604ea09cc15300ed02fe04f80b50482006c1018205040e004c05f813904c63574693821f048601dc6c08699069a22ca09cc1bd10b102fe04f80d1016a02dc0f58139012e036c2fb87310f3a0e5c2a580be8273027c05a824100360814103801302723574131807702a61ac40b2c343221104e604f80b50482006c10182070026087c09c8d2704c604ee03b81530d6104e604f80b5043e03440f580bb048204541bb801b0026090c1de87970f1601dc08a835d07760e9c1bb80b50406081c0a98699024e1ac4460826306823f6c0b488b709ee3b72096c5fb15d9034606880bb107e04541bb80b5040600841038013105a098c418817d07320e4c41b8829015220cc34d850306820d12068c09f0482006c1028207002604e205dc0bb013e090408a80b500360814103801309ca0e9442c885f04c6357410f812d10b5)) (q (ReplayFast.packedGroup 6 0x105a355c3750d561aba3e0c08908c51ed61e185f08f53069481140e381c601fc11347a38b0a3f223cfc6f703ae134a091c12300511e3e376878e8917122c294453d84be014429e4799814a309c412453d84be2d2437b853c8bdf1b3c2b683c30bdd1e5e05288248f1f175433c478d8a1a3a023c5c037011221240a6822709a1188e38786228f133f5c2e4874702d10b5616a837502f205d43ee477d85f602c23bcc3b7039a07547e6838f1fb21de237ac0170de91de61ba83a68eef1c3c2c486288c631b8c3184775a1920c0a3b8c9b314d6142c5394417882e287215ec1df057902d63028295016a0ee41b4c5e90e1e17ac36282358cf2072a02ac0550479001611a8295016a0ee41b3826b06d21c04002463f802e18fa3b6c0a70cd11d7e18e82cf063d1c6611a87188eb71c3415a4059852a02d41dc80c903de3c540d48059047a1c040538fcc8e9738d4208474583be08f23a1c2cf06e91ce62e286ab0aa918fe006863e8e6b3e1433d85548e63100c2c946db95021b6c560472b8ade2c2a357c6af0aa91c8e1fe805a8e4301045f9442b9fc210aa33cc67d0cf2155238fcb35122d13ce354817709e5173e2e781ca8e330a5405a826d02751c2e0218ec88e0f06a47c281508e0b1a2c34881ca8dfb451c15546f98b92155237ac01f02a11b2e36286cb03951ba6565839b0be51b7e2b885f4822f045c36a46db865a25ea36cc38b12fd1b5e2c4900c8d6b27241bf8a988d6307b40d646a382e211d2350c5f50d42155234fcabd20c11a7673d8abc88eb021c23a82728123024453b469b822a1c3c3ef86228d330874107829106260f0c2aa468d80823b22334c23d10021c040d4463f803220ea31bc1cf038e06c2310c5e722e207e21ebc605169a00dc41d83b9022a44e41eb81750e0203f426183710dc618a22fdc5f122a217d22f3c0430159152e08a854a8bc3094c7a045b98ab6222a2d0c16102b60bea2cfc16102b606a22cec57d0ab62d1c8b04599806e2fca164c03700a21dfc0438541059209ca2a7c42d1705152e3b683728a8f1c4c62086288a7f18a430085ff0fce17d229ec5b30e263b9c38381df047d14ee17d80ac8a672d242b687e485930454014823f02ea0b2423a4531900206a2297c1cf03aa041a294c0130152149e37887388a4b12bc2674523a12e37c2290cd3d19560a246e145158392076c07440c7818e025401445038dca1bcc31344fb9b0e378227ccb951fae009a273d0051b7513960a684ce89c732ac69e827f1b1112de2df85e6856f03bc0c3802b056e1cd21ecc5bd07b1126e0bc849182ea00a2247c565206912266528dd10866373a10cc2190be911de67190931bd210b46ec4471828e041a082cbfd0209106608d812b07290ac61ca82b080b3016402a81a8882b158c7934413951212321fcc03b22610fce2328a58868f017482883471d290fa6328885481ab035473843e786761f5a1f2c3b3230e0ad4148859e800b00144044057800a015a1f0c0051f450596002816482d300140b443d7800a3e421eac0051da10f0e002917a877b00142474119800a04621c7c00510c901ae002806a868b001462e4341800a41f217fc00518790bee0028c2285a3001431b42bd800a396215dc0050d190ad600290a8828300140a0429d800a2d5a148c0050c7d099e0028fe884ab00143c44227800a3ff210bc0051d65080600286a283bf001478241dd800a213a0e9c0051d1503d600280f48397001437e41a9800a077a090c0890b4229da088c9571a52284205dc367057e0f5a024cb530cc900160e98be506820f8c5ee80bb000a025c0178049081a06a409085d703962cf45bc8ac50bda04447658b7b042e1e9478783b10f7e3be45b341cb817611da090c1a902422ecc0d4852901760014024840d06822f74222802f0a4a300c0e5811116f20d145bd83e7098201f422b87a50e361ec41ea852f0831072e05d80050092048401c825b1df506a605d8b4506822f740028445035218bc14481d305f62f920d4c1d317ca2b141a0856317ba0014222802f07d21ebc3ad838f051206a424b8c20800b02ec1a080050396306c58641cb892602ec0e98be50a4a2b345a2411181760d0424b8344800b2c740028be902220d041de83c309210016002840d17a900160888341006a40643d287770e36074c5f2903902422b140028c49039608845cb41cb83a62f945629039189200dc37c820500a2130c1d882f719ba2fec07c8290800b04441a0803520321e943d8871b03a62f9409081a7006e2f7421684571772417c0028ec9171100165ee8341085a044401a90190f4a1ec438d8457000a1ddc09086f903ba0ec473c84c305ee01441028037010e00a407580f905762f02090c0bb1689044605d83410222156c2af8be902422cf41f98b628243074c5f281a705e6074c5f290271709044681c80bb17ba0d040e98be502222fa45a2847702422b142718b7b07ca1e9438d81cb0922115c16883d483970d040888be9017611dc27183e50f4e1c740908b45166e0bac5b84111881a40e401b80bb17ba0d0437c811109860ec417b81cb09c62de45bd8b3d068a0f9422b87a50eee1ec466e905f16da2d9c07c80871075072e12b8ebe822310340e58111172a2de20e5cb9516c9044681c8b9517ba0d042718b7b07ca3a8c5dc40bb8682072c24f80bb1e1e) (ReplayFast.packedGroup 6 0x26a22cec00500e608ec7a08ccb0c5115fe00b84068a2b0d047e4855489f700cc631414982921f32220c67b0e610d9e4df8e19088a32f2100ca0d12aa136c50341fb8c0a43420d5cca11b6636e46d687950b3a359a09cc071035630bc02c863101ca039c01b800500e6184c03081fb081615bc5c98c59073a309c3fa872b0bea3c8c2a485ff1e8221047b286eb0352145410081390f2a36cc6b38db91a6636c46d7855d101107ee00284fb0356018461780590c6203940738037000a01cc3098f650c521bac38781a9184e1fd428a81391e0e0d6c6d98d671b7234cc6d6857d06ce10b42208db103f636da28ac701071e2d341d382bf0ef106ae00281ab09f717fc87c839d80b21dda0d5c00500b201cc8a48fcd1eca18a438780710ada06aa171c0050ade01cc09c866d1e0e0d6c1718ca10f2a024c52b8a0885c70014039866d1e0e3c547eb41ab8fea17d458591711e821452071d0cd18dd01662d88058818b34f46e88cfd22d202d669e8d6d048636ca02cc00509f601c4062839d014a02d40028c27014e07bc03985650bea018401487f5032a01647a085c7161606940d5809701ca103c20680e305c60b04238439d818a02d400283a70aca30bc4168b0b05b20dd205ac3a1074a02d2171c07306b604e46c08db71b66359c6d88daf085e170205ac0c5016a0014617897103fa3fb4791807301ce0394038840f0da621241e886c50bd2025c30e861f0aca26142d2874f073a0b8c1ad807f04690e761488bc30e0d02d6002807322723f641ce80b51e2a3fb43e840c5800a031427dc61f08df0b9460c40c588de00142b284fb0afe20b406245158ebe19b2062c00503de03a406284e300e6187c30e840d1726103c28a81cb00e219b433f8a77104641822bfc00500e611bc27d8b8d0afe0e9a2dccca51a6e09fc6c2457f8aca20b40388375057e19b227dc0050aca2c2a237c0050a2a187430f86d30d8a0a740e58071081a2e4c1d080050a2a187430f807308de19b433f8901046911be00285e9081e15941038e7b108e27e2002c0050c4911b61728c4088af0e9c15f837486cf00d41b343d3a2c211142374367848a16e2100c1cd0e86029405380d18e021bc41ad40bb8f0e4182040c49b074d00162d8840d17260204207800500e602ec75f8df11bb211dc2208e7b1bf239440d58f02810300146f08b93081e001403980bb1d7e35146f8861301b237645c787a70f9e11b422b8de901020ec473d8f22810300146f880d90c2601cc05d8ebf1a8a2e3c3d387cf08da115c6f48f150ba613ea002c40d010216940398201172639ec04080bb010e1ffc313870f000a01cc75f8d3d0ffa087410782050b4a039c07283b10c7e0d9c068876d1079001604085a500e60014100cf231e8100165c98e7b01020a2c00280d18176021c3ff87fd1726087410782050b4a01cc07380e50762130c31f807106ce140c3c3876d162608041d38dbf01a23702002c0810b4a02ec04387ff0ffa0874107820500e63afc01b80e701ca0ec4261863f0b4e189c43380050eda1c3c1d34081881e02020fdc1ab1dd502061e981fb00e602ec75f884f08860f4c04084fb817602240398ebf0a0600dc038840d172613ec3fe85ff1c7d13ee728883f0ebe1e1c4808700810302ec0398ebf09f60f4c0fd8d2b1a4e103404044fb87a607ec03980bb1d7e13ec221884e89f70f4c03980bb1d7e213c20680bb07a60a046ae8b8f00e63afc3d2871b00e213ec82e83fa8a6b101401443d383f6081c05d9033010e3c5481690030ba60d9e89d87fd017601cc01b80e701ca103403880610a06403c014817503521c041ad88051b6236bc068c45701a107ee03980bb1d7e0c0c05d80731d7e3c5481685d30efe16ec0438207012e00dc07380e5081a018469e8dd11ada376c4338477005207ec5c7856107a615fc1b380e30f4a14d46d186331bd5020669184fb010234ea3d9c42d0b831704040c08108ae1ecc5dc48679a7a370c1458df0907b0dfc41e89bb07022732432c11500510a461db85550cf20a4481848638ba2072a3b9c773129502ee2d88b9510ea081c41785151f9a218c03080690b4a219437286e70e2e1c3c3af83b101920e3c1d380bb05ca0c6a432cea90c4e0ec437985ff1d860c7a431cb9510ea148c7e6807309863c542e9840d081e2abc038813909ce41841ad84d30de61ff2430cdab1a660a2c6dd408f811e00a242fcb1b17d60a345b4485b9b0236ec1428daa90b332846dd828f1b55215e729908f1ddd213e8488dd8909b2e945f5828116d120fe402835b018520f61bc838713850e2e51a8a9507022aca1bfc38507160dfc54d46a38d462d7241ccba5050a2faa0f0c57d03c10f5e6e18d351b7a370401a842d0b710b261eb82c8906f2e9413e8b68906b34cc13e8d80906734f413e8d8885373f7414d82890506349a412d02f104920c66d58ca1051234ca11ac5e90bd6086c11a482f901a34d4651828d1b9520b636285c50be920ae7f78b489053170485348278e1e17ac4204825974a3f7c58d4823891211142168ca89033156c2ac8dd8902f00cc6744809872e2fd23fcc67906351fb633c8f4a8fcf075488942ff877201b40b0839505fd1f962b285f48c57075431582ae8a5300dc29447d79f963a0a3e9c5d50aa91d0e3a183a68f9b120c26746af92d629bc5384417825e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c75c81c50d7909b63128b95081a16ac2d88005002609b443a869f0aae1c5c31387490c1a120477b469f8c4a2e541368875081e10342d885030d3e1c5c75c87d3838a134c306469f90ea18942d8860d1dee1e1c2498b730fa509b6312840f081a001413688830762174c34f83b3072605a4139469f8c4a16c4281909f0d3d220e31285b10a06181406a862b09a639ec34f426d8c4a103c20685b104da174c43e871707262ae4313426d8c4a103c20685ab0b4a16c42818005078a09b4500887d957a26142f6426d802609b42aa86510c72133402d487b90f6110c8b6487b9c2e10b470d45ed994236cc6d68daf1b7617b46d848719a7234ec6918d3d10df1704693486ba0d20bec37586268aa30014009855090cf35ac1218d36908f1c5c74c4169811605a240ece83083310643f343618c760d823a7ceab0e9d1c0618d900b0e011fe63fc8205062d1fce26d8ae68fc31f846598ee319551f863f08dd108a237c23f0c44b088a37623e9caa11b5a18bc69947778eee36ca3ccd00b0fc11dde6dd84431b591a061b38681089232da36dc8e30db5141628389df0a0a275221bc4371c291db686c916f201e13442028c44820304040d4474f92f20c8c4b74735841e090c5b446bd89a64182323cdb31b5a1114650450b8c8e142a340c3671c1d191e4fb838906f627ea285c9ab13462692283c5070a162bd22fdc14d09a115463a487d2877b089c1de421b8bd61c3c3a7821b1f0911be39a81ca846b0edc38782350c4d11b63cc896081d30edc07483bb871e1df202cc647104d0016039800500b2279a1b0c639020d0c7e3408a4080b301c402c40c799d20914677405980b2031c38783b70b1218a4313831f0b4a154411a431f8e1e001431486271cde16942f488a0847316ac2aa40a7814a029c014420d9a6a18bc6de40e19ba234f41e8862e818f016407080c7000a10341eb40c78c4a1fd435e80c704823d043129171041a17ea063c62501c201a4030914900b20edc002820d04723f345c691251aaa0c7c2aa881d0582171c063423981ce03943b6877d029e1832106c56d0c4903862d8862500b21c4c2d886290c0219d41db83c3107e0d0c09d405980b21c5c2378ecc80b301640028a4080b3038412083bb041a0d6c236870f000a016477b82390b4a1c3c7958ea906c21d3a11cc24107760d6c41e823910cd11b6387824122a208e4423420d81c216c43bb41efa16636b2070c1ef01c20014340820c83df1c4c2d886290b621fcc236811481c3090407081ef04820eec1ad8005107a3c5400288679ace28bc10f8a24908f0904312890d0f2907be0308237098618943fa81ef1e46032478a9087188e099c56540e181c20ddc08a87f2907f16c42a3483d865e0c8c4ae40e181c20836002896514c228bc106821d043e3c5451240e181c21fce38985b103be18a2377c37b14791b5637786d48f3325a41be895e8d033b14531459d823e04c4014459b8b36352c69282471aa5166e41f8249048635da2abc35b07af1e1c30643d394b6298426b8a5c868304ac08d802885c742dc522832314610b261648a45065e259a164c331066a2582040c801010108ce4f1894f064a27820efc5ff0c0204ea0e0c20f03bd01663068005800a01cc486805881a318742d282d10e9d016616480d10e1e01647668115000a01cc03881c1106e08cc30e85b10b4a08d41e942338eee03420e0c2c91e4608cc02c800505c6187420783b1081a070462c834087a720141ad883481a303441648f23076208cc002840f01ca039c01b861d0c3e159402c8ecd00c216c42d2840d038231641a08837022a29242fa85c507862fbc41e8799071e1a021a0cd831b7a370c6b48dbf0f663702068c0d1059308cc0738059000a3f641648f1481a30184791859d05c608cc318803700b23b340688bef10790346171883700c201c4119914901ca039c01b80591d9a04540028073014a1db44008a490352002c068880510690b8e02c90a31e4601842ce80591a6a15741198dc3229200143098d69219615f42cd87ef0e360b8c5c98dbf18b22ee46e042e380b234d42ae86130b361fcc3d68bc900c201c411980e501ce0454039840b1b7a0f5c3c580352032124c088423384661c3c002882500b23b3408a807300e21ddc30e85b10b4a08d41714233800a016414d85c90fca08ca171c35b100a20c2119c059000a0a6c2e485f50ade10440028a490fea016414d85c90bea45243188b8d1f9a01a4030807106822094766811500e6002c17183d300ba03241c7883d06e209ac11943d3800a3c546aa8f68868300141e9870f00b2328c412811500e2370c7e685570c3a103c2d885a5081a36f43a78341088a41822abc77707a70164002829b0b9217d42ab856f1b7a328c30980d907a6370a41fcd75048a381a0d9c115036606d401c8800901331fc1418d2e8fff0a2413e8c9a856f127415b47fd839a025438047d186f20e144de476d814a029c3b6439d8d160e723e7c56d0cc91f3665a8d4b04fe36523bccd9b198e09fc6a84183830601fa3b6c3b70e0200a40d48101063d1d7e23984108e6305dc873472b9ade37b46c68de51baa1ecc6ee47079492002a1cec3c3027504e64ab89ff064a27ca02cc005073a016409c8a49184e002e2b6800a8d8b0e9c33dc2bf1ec113f656c8acf09fa273a336ca190a02) (q (ReplayFast.packedGroup 6 0x6bc84445eb9bae18bc6a145c380223c222c4c9d313a2165c4d345298b121b2a05dc40b0175145652989e50b2e2952283c0590be6162448683b71412418452887870cfe102c365906115b644d42908add224e165c26e8dd71a8632c42fe8dc889f3243402c8a510ada0b9427bcb090535122e306871f21b2418404e80e2891307140d6417d867605f21b2c1c706c911c613f886888b309fc42a43c5822a2112171c0050dad027e31d809e8577190c42942a184fe1cfa148c735178509fe7958012843701bc0338073002600a20f8c5eb0bd200140098554838308740e041df88b204520d7c5c3057506ae80587c6819b04543ef4059800a035c51180d522920334486800501ae004c02c840b007a15bc7988077201e01347ce80511d0629dc7eb81af000a0d3c0d541af800a004c324800a835706ac52840f98b7203e45c14059800a035c06a80591eca180c83582a50c0a4194066890d14a20a6c36780cd01aa016438b914907660f0c87c41ab89c60b8c50480f9a19a09fc35d4059800a035407c8013019a016400280d501f2004c38380cc81f306bc0d580f901aa4524066890d000a035c0ef860520ca07c20efc1af035603e41ad80d522920334486800501ae077c7eb81f1854a4184528909f0535077e3eb82bf0df906be0d580f901aa18c4066890d000a175c78881fb0c521c3c52487f50bc2077c39981cf038e0a94528829b0e862ab40d784f713022b7435f8ade83bf001400982a110a906ae06a80cd000a035c0098a770c0618a438787f51c7a45dc02d40f981aa4524066890d000a035c00980f9007a20fc03b804f00a21e543b640f981aa0334486800501ae03e47b2860303f641ac3ca82a5141103e606a80cd121a001406b80130c2603e430181fb20d606ac15281df130903e606a80cd121a001406b80130c2618a438787130fea104402980f9054a26140d5823d20c2294474a8027163e20c207cc7f514ee45dc39140d5800a035c51180d5081e10342d285b1019a243407c81f104361724528823585ca0a6a10dc3b30c3a001400987e5043641820f8c00501ae0334206840f01aa03e40f88a77054907c630e845b1ce2171c0e387e507423df207cc5a50b6218742b2800500260d6c11a85f50b8e0a9405d40d5800a035c5118005081a033430f80d51d72071c73881f1038a070c89183b3081e16942d8861d0aca243406b801314ee20b415282910a9217242f48869076241845048f4d0a3603e43958949066a2772148c51520c10356002840f081a16942d880cd0c3a159406b80130522261406a80bb09862f0c830821b0bea172410640d5881a16942d8861d0aca187c002801314ee2c3c2e38e7101aa1aa40ed84f908de1832148c5a50b6218742b2861f000a004c1528a770b8e035414888050c8d0d3e86c871f218e0c7e2338feb0fe62622171cd391a4621bc69d42c38a0e27520f7c1ef1a650a9641184891bc610e4655426d85860bd2106caa51b5e36cc6d88d670b82360207ccd33194236b46d78db31b0236c403d8828819b001400980cd0e1e3a243138ea90df609b4036806501f208340b0815b10d60f544008fd0841b03343878ea90c4e03e48018625081a140c1368f8f00ca16c400280130b561d240fd8b95081e3d0c152808908ee3a6410640f98c4a1034281826d0b620334387862703f63aa45ca840f0c261f8407c816102b62944417834f10e903e674c87e10bda174c17140d7801e39a2066c00504da01b4066831f01ae1894066840d0a0609b47c7806500da2e542d585a50b62169c00283c5054a02242a88e5101f10a9600982a51fa10f1600980871cfe0a963de852881af189406b83b1019a1034281826d1f1e01b45ca840f0b5616942d88005054a0c7e0b0815b10d602b2152c0050a06169c2458f43010e02242a888470112021c23b820d81f20c9c06140f98ca20f4a06bc0cd04da01b4002860522a90336312840d0a0609b47c7806500da2e5420785b1000a004c06b882f019a0ec443e85d301f2057c0b088451efa1f841e98493063e083207cc5030c26448c3f082e2819b18945ca80d7105e1034281826d1f1e01b420785a50b62169c00280131d520354152873315a6073c066875d09860dcc07c815f060e1ac42388a51157a3fec2128a7b07a503e63f380f91e950a96312840d01aa2e54417840f0d39035e312826d172a103c06b871703e6189c75c815b0fc20a942b140d78c4a0f14136806500da2e542078005002602043f080d70ac721d452842e390ea3d0c2b182e32179035e002862507620194207840d0b62140c2e985ed02c2056c1a7862708b61bac0b480d7035117b63f08f43064e17b21e2c6250a0609b41e282e50d3d1f4e69b8dd9051a3292362cce91a0a0a34632469d8d3a294234fc0650b4a0014009881d0986155e89b81190d8909b6002826d059300dc82a807684db18945ca840f081a16c4281826d105e1a7c16487d31ef90b2631285b10c260b243f085570ac734cc6508dbb1b5a158c6c042c98592365a34fc625172a09b4417840f081a16c428188830ba62af434f8a5512c6136c526878709a60d6c0e28f7c910718945ca826d105e103c20685ab0b4a16c40028605078a18fc03b800f0072220c2a482790aae2e548414883950621f655e8a508ac7158c5c78e9b1d411a7e55e850310fa) (ReplayFast.packedGroup 6 0x148e1648026853b1a9c14e41919cc2064429184351971108e21084228a4b0324605451993062b5c26d8ae087ef146465283f71ba9146628c844d089e32ca28ccdf908a232ba269c4a5092e33fa254cd571ab631ea245c6590ca61462213cdad094a33d2212c75d171d10862e585ce87b7172c305865887af00f489542b5856a1d12156c0cb09f107d62e885cd0e0906e688d908880b30ab467c404f8bfa17ca013c1f513ea01640fa840b009e3f347338563004e0f5c04981b887af01640fa840b009e3f347338563004e00f41eb8f310a7210847f0842687af197402c40278ac60d3c013405987ae009c2b18059069d0f5e4fa81f480b3013c2b181f50816103c013805907ae3f341ed88750c1a297c26986490de6119489a8a5887af013c2b181f508160f6c43a83d701910f6e1ed85d2809f07d401e80d7004e102c207856300ee014402780130e6a27d41a7916b0bda108629c83ef04ee21d43e2434f869e10942108cb2884b112c2188ca8869f32ac6f1843f1be1013e0fa803d00ee0134028804f0816103c01380590cfa0d3c4fa90f50f2a149486c434f804e07d4205840f00b2158c01e8077009e0144026867d0b86035c4fa834e884310cc6f4434f869e3cec245434fa1ea004c1a78b5908421e1c26784d30d3e10941ad84a90dca19043308c4b0c1e1dc43368d73043e2a2a33ec57707de310c8b7805b218e3cec7f5912708d64202319c71f08d641e230bc54122e23d022f6c65d21e9158e0fa840b081e15bc87a80590a8b19842f945239cc232da20fc0350fad0f9673d8874879338ac67081851a390cbe3aa83fa865314a42f942ad8932374a119d17f1fc1080602e841083eb009c3f0802700b2052e2f981250d9a2fe2092c5c7225903e6194823280d319f47a04027804e01a405dc65b0cba4072034c027081e1c4450480bb00d227d43ca4069807a01441568076804f009c37386f30e2203e40a58c191d7201a400981c50b0210343f984d3024a197409d87c50b9a21d20a5c1f5172a009c0a58fcd0e2203e402c8a3f1046148c30b81bd019507d61fc80270e22310407c8822804f009c0348b95004e01a4206871103ea306474b8fcd0dca1af20fac0f9004e1c44034840d0026035c09285a90b5e1c5480a83c9038a071c1c98e6703720f942618b5c837321d432e87c4824b035c07c806900b2446c2b1827907261cfa034c71101f201642088053037201a420883b30a4618cc34282011fa643ec7e6855303ea0e4c02e806b024a21d44f542018cba1c54468913f1c6a049408841b98822014c38880f9147e01a601d82ef22b9009e1fc80f90e2228fc291814b0e3201840348059004e103487480cba24e2afc19790c8804f104451f85230d063f342a285ed037238d4100913d004e032c3dc841f1f4106e633a81b90356182402e471987f220a236bcdbb1b6618546dc45ed8cba104436b813a87b73f8473d414b8e2203e43f98523147e052c4144329907a28a419489608297035c07c80590bda035c38880f9141229443a78875105e195c1d383db057e052c3f4871914cd17b65048a5110ea20bc1cc8a0104e6117c2f6482981f21c44411c985147d1fce01d8b950fcb437403b44fb805e13ea3ebc02d006231a23e3c931158e11a456d476d9bf634146a281e11ae51c4607c82e50eda1c4239ac6731cce403c7e680d68e230b9407c8711172a1cd2388c2e501f201641fc882f0c66148c388861514bd1ed630a86118c223512291c5230d391d2e261874a8bd714544b189ad0bd6042c681476d93ea1cd23aecea300951cfe07c8735905e2942388cd4521663762383c5d310e918ce5db820c86a3150c1a840078ab618cc00346778e9e27c230bc8d70c2e19dc44246d7880616443ca81108bdb2ab41979126852f35b46ed8da3052e37aa2dccba517a617045eb44e39ade37dc1228d4084034324755912681f3080432b85ec804f1e5427180270dae08cc2dc80f907be31bc6918fab22c11ba61fe81108b07160c6eb4521878e273a100c2010a423fc42f6452180b20804290817f0be51b5e6588d4318ae0832271c4e30d39009e01381ee8d7f286c4368a0e8d771f24230469f8f060aba34ecd3d2166374233fcd35170636f2324c4e3218e279a290c20106721924486820100b2035c2e48acb0be642241c986a70e2207745288521141219fc8658cb10512350a324c20100b22434324467f9fa628242cb8ada8c9317cc1d0829b14a1190e69a90b31b7917f62b686c70f6917b602c85f28b0b21c48598dcd1b9e35ac6e885c11b09160e6b582451a6d141e1e3829b135908366eb90b31a85080602c8201041a3a747e687a320c113e66d98dad1ace36bc6c087b31b610836486805909f20804207820d100a035c2f68dac841b01641008e9d0b0e16142c1840f2236159480084f9063a0c640ea8fcd057e0abc23080d704f62614213820c855b3f3441090608403243410040c9a02e014480880c90559080610084f900b2141c2fe8795141117f680b805120223c1c064853716120ab2283c507040317f44fa85fd007a01dc0268051009e13e402c87950402201432142b79b6a32846d88db7056e33d2321ca0b141a25544908db309b611a45038f3b1409080601e807700a22a2410045fd81ae13e402c89851b5a24342f6cd33216620c43748026835f))) (q (q (ReplayFast.packedGroup 6 0x3c4a003c0270196148c0739015014a001a058c20f16862f9c0f08b68814b032c2058146800f009c29180e501ce032c3418037014a02c432e80c9026e0c1483d80f517be083c5e78be7177e001c5e140c9819602c401380c90cba196c75e879502222a245088139084d02c617583f9004e025c03f80cb067e029429180e501ce018400280c9006e02c4345869103be0b4c1728411012e01fc34184030f160e7409d84770eda07d407b820d1ca21a743218615148502c605886f50ef902961fc8027006e148c03080a5036e032c06480e90f2a19740028411018a1ba486441b796be047c43240e9804e00dc065852301ce039403080c9012e01fc32e8005036e1a2c32d864b05ca0b4c027811510021a7c23a80e8836f025c03f83430f2d051e32d85ec81d339443e240c98196009c01b805100ee039c0748715079e0f340ee836b0191040658484770cee131456740e98196009c01b805100ee0394073901701d2310477381012022032478386e1169a150407e827902ea0dc4013803707324532081c4c1036d0406065805101d2310480b8ee7056a1c34013803700ee0394080841113ea039c102838f068a00a4042808705f6115c188876705e903a6013803700a201dc065810108220394073820501d240440648f070402021c2a0802904f205d40588399225d040607280e700a2405c01b8e3500ba0404185814718821b82080c05d040a0bec0d481030051032e0f781010196009c29180e501ce0184205803704aa04541cf897084ab3fc4151800504a90a8e053839f1002047c89742558be627d45bf80b108ba021c12a877513cd09562f990c704aa1ed46fd90951bce10c452842558be6297c84a8b050c2107be080820501960ecc013852301ce01840f78eb91dfe1b9412a802701ca102c4fa80e7006e1e1c0ff82a3005203f438042a3800a021c86c860d20f2425418180c30c2a3e7a0f7c0cb0766009c29180e501ce018401b81ef04ab154c80840cb804e148c072810108160954065800513ea1e5415188051b7236cc6d78d6705c20b3c6dd42e18c2a2e8c4ac87ef097e11e2167c12108ba4322151c78713ea1e5486c40cb840a09542e580270a4603940738061000a040401b89f50196201480880c91e0e36e46998233010e15042bc855d0052188413c8e3f044e03f46dd835d1b6236d41ec8d9c8197009c29180e50202102c1028061006e09542e5838f16fe11743c389f5000a02c404382a30c1a0c0c06580c2854700142b786170be1095612a810108160d6c3c380270a46039c030803705460d6c3c383b701621df4042808706120b941b689f521b2200c86542a386b60edc01380e5006e24041c7425586b60edc013852301ca039c030803703df081418583ba829f1bcc3c741098c664182080c14f004e158c0308101040240440f780e501ce001408483b31fe243ec12a80f505da1e54151911505c10a8e0138005109217cc18a4109900a0422100c0e501ce0ee412a85248213042401380e501ce2f0c6d682550192080410181150d6e069415182e08403009c07380e5178603d412a8db31b72001401b80a7109204dc6d88493085a170c28a8ef305da216a0a7c563020207bc0a78553183243ec37282d704020c620a7c1ef06c6009c2b180e701ca0edc0f78061000a00dc1c7814f0ac6009c01b80e701ca04041db80f500c20e3c09b80050a8907be17581018ac6009c0f785531fe2040487d81ff05de0b3c8088795061e022418ac47714110c3e08081ef004e455c2f142e190e622244218877065a030a167d0fb05b2154c1c9902d09d2186c20841018ac601840f783b30aa63fc419c82e503fe0ba408a9011004e039407380370202007c0fe80fd0e061a8c728860c820304540138005006e029c0148849010e11dc17040fd81fa0402106d095041907fe00285f283df158c0308027000a173c16781ff061e20140f7831485c726c435a8a4283df36ac6d98dad0c1600dc7798eeb1a6636c42b6842d0a9e0b8c0f78795106a40440438acb058a20ea187c5cb004e039c0028037061e0c5608a8027006e07f40588849010e11dc4c28db910b61452187c115000a3bcc17a82c100520bec18a804e83ff0b3c2e5856300c2173c0138005061e20146dc8dad1b660a8c6dd877703fd0a8e6d98005006e3bcc7758d331b62153c3ca80c91e0e0a8c2c786cb101d0c3e167856300c2173c01380e7000a0c3c0a7c5cb004e00dc0fe877d12e221240a784770a32261436b430f8b96009c07380371de600143be85f30a520c5445442cf8ac601842e7802701ce0014167811506b60edc013803703fa02c43be8849010a021c184814f061e0db40278477065228ec2c48dfb050a363a194cdc31cba1462170ce510bd50b3e167835b004e00dc07380e501d23a9417083b70b9e00140fe80b10efa25c44248087061e0ca423b85eb212a1464181884f0c2a1ed45c18d4481d3081418580e88b9f009c07280e7006e02942fe85cb0b9e04540148801035203f4305c3f905e9173e013803701ca17f42e580a501ce00141d283990be6182c30785cf100a36e46d98dbb0c2a27a22e7ca890b9e0e3a307c3f90f29182e1028669071e150413c80c88bfb0d6c1db8343071d173e444884309b622022e5c3b7100a2f0a2e1c7950e8234ca2c9c6010b25158e01380370fc9) (ReplayFast.packedGroup 6 0x37bc1538dda860316e418081b28b7306cc1a985c303660964037806704ba01d42e785b90d9e1934306856d0026316c584840721c20a6c82684748b9f06cc12e84108b8706cc033825d0b8610442f985b38e2616ca2e1c1b300ce0974208806f00ea19442b680130fea17d4830840721c20eb405682a489eb02bc0d0853a886f20dc5e442ab9b7a10dc6c240558e66015415541b389ea1b3436783f90b8606cc00345c3802615b42e186f30c06180430e87490c72001c77290448b8713d40f8c70f0c9e18a42d281f089eb001c1a6806d00ca058417282d305d60ba42b680130fea29242fa84f50a52438414d82a5078a03dc1ae86428b731c3c2d9d0750c51141e0af8006836707a4032815f02c215b40098c5b09ea2c248708bf90366141a27ac161012e01fc27a45a3841e16e45ed452f894a33f21f4c56d07d214bc26245538aa60d122c7cdef1a7a09246d94589838208fa15cc97d05720bd22c2c2491a6904a6094899a89ff10b44e789df09fe276206dc1eb1cd6036a2bfc4190e65158e49e893109fe250a2a9c2090fd90ffe1ff86ba8aa312d46004491879a124229ec987131a11a448a428795ca24e42348af684fb09f4143452b84fe1a7a0bec27f02f90dae412885e86770cec1b54529840e1be2292c5b30a79002e00586248a4740bc3c4420984121a621f4c27f07d10a6625282988a3f15b4428439f952242f2163c8270c4903d616380f485970ff41658fe3073e059a165cc43059617e4575416782ce24da200c40108a51466493846914b113a627488090ef105360e681d50299062e28a818b0312319a1e4cd3d170637421e0c3c1079114566858e05030e32d21aec35d14750c36186831a8a0317248158f6889fb04cc39144f3a09a02bc77a82cc89b313cc528436d9066370a144c4d90512147a046c36d011a2c3a27ac15b00da14ea279c92708d6297a274c7ff0ef10a26144827d192d136663d8d2d0506353a262c395097f1e0c73c44a980da127e032802886df1b941b743738e720dca216d06d085912460b780948913135c56a4429803e041c243842888f3073c398845c81a7117c02e80d288eb0e74219c7c90f71108621985c0878310841e0446f817e11821c0c353070111960738453873a118221fcce919f2153c67d443b99fa37ac24f8dd086c705dc1b144379a6e373c67c85a31b410f661ce884908b90b2e62183d9151d01ce03982a980e2001a150c2a105960aa221ac4ab207910b656f850116010e7e26e839e884306240c58c6a87b3442c30c43d58f72039a154c39505510f3e22f80e6847733bc0c28c8481a7117422d80d30475039e07387c6879b073c0e381ac879712546e943bb872a39e21cfc917131211a44cb40e781ce24d4232893e873b033c443439388c2033c587438f8cd629fa0a6c09502990e2e749805a85870b0c567438186aa001a1b7c6ed0de61bdc237436d8b8e439a1b5c33d000d04160829036833702bc098819b0a750d9e0d0819707a90d8e35484f486bb1f444e089c486b724c404c89ce86b345f456f408b816e3e2a02bc0570352022c01440cd8e1e033431341178e1e045a1a2c6791e850cd61a28335128d0d161c286d886870eb42bf4117800a004c08b4325951a0c9455d433f865a0ccc53e433994c62b0c1bc8aa8866b0e1c4a641dd8ce20772170c5bf05c10ca604187c0863f40cc4318b12862b0d644db8947065a272a187c60321850c360ea87fc811b02340d4430386060c3422784511c390c3665f844d19790b5616a83a686172ab48458adc86130e2c5f8430586120c1422684368613384470e84351c2d07660ec8a08828f051c4bf838112e90c16707843b1c110c0e7088e0f08a632da170c56118760852167c2d121dd0b2649b893b09ae250215ac0e515590ab643d8e1113fa382a151c6cd0be50a0621f8e1284f30bbc42c42558ad23cc2113c4351bd1083641a8daa84032184390885a83eb0bcc72841ef83e61c5c1e541df824e02ba0eec6ed0cde15420dbd0f114110696178882e83471c7430a852a8333001405741658b0e3b8206ac0d520c1051e1c3837912ed04e62ee899e826f17342e881d281fb03f4166413596061774583412995fe2c1a091c1350245044638a8ac882031a041b38e0a81f31f2422d40f586de0dc41358490803b347c09484a3003903a632886630f05032e40d80ca81cf11ac57440e5956e24b206ac31f0e3d032e6698e4508963342064c3c30619029e0408742814b2b3c56a84d9130101865ff84a8804f07342444021834606640d44007800e009c06a840d081e00dc75f80a501ca029c0308207040a008408a87cb01921a3c34986891d721e642f788fb084e03e442784a519e233a41408d04819304540d290e4814f076c37d81d7041e2f3c81984611cce1f145ed8bd3174a21343d98c5917ad018601380cb0a46018400380a50d1e1a4c3448027019203942d485af081a103c09d86570c96108435d80a7044e03d475c8007014a0d14261802701ca16bc75f80d5081a103c06281010559029e01b8029014e021c304851d07620f4427984fd0e55039632e80a48197039c16440c9839e03940b240a5804e148c07280a5000e035488b835122363afc206840f2112159c34f86bb0efe38fc23b88710b0a28248528e51224e2b74172833509f1029600380d50ace)) (q (ReplayFast.packedGroup 6 0x12da13ec0d70159096612c800684cf33dc1428cf080d70f3403541bf8ede1e040df41c58ac209f20a4c353000a0d9a042c481099a3a4c27284cf02921b943768085010e071409682bc84a301cc291423d84c614ca0cdc18d0335059600885c28037006c0b2411784c6045a104c3e309f5081e0398bf2840b0f8c23b41b9847a150c1028537097e08da0d9d00b0619062e01b83d880af081c02b4165801a1002096c27f0989041631482630c4d03d60c58515197a061468840d18d9e01cc06885b704c642242a685651fca2c2475782410b2a175c85f810501ee0ae40d9825101ea059409641b3a17e0bd433f835d0262047c29a80e707910416068826300e61b1c36690bf0aca3f945848c5b03d216542eb82dd05be05d405784f31dea3ec4104812d01a216dc13186cd0aca2c248448eaf02ca0414207840d03be1caa0b2c6cd048203dc15c816506ba018c7f941658cfe36f46e382f3094e33da096caab15a2292c534892f04ce07ac09640d18aca06cc068908903723f942e2875b0aca3f945848165211215342b28eaf03d21034039890d01f2039c05a8a08836703440d7856516123abc15481b30812168a24fcdab0b0a37220b5c1ed0e51043e2b7816a8147062430a89da801300ac05181850012043a236c0411655119601b8a1682eb06d40ba43cb836a26ba148cf1d0631089e2268226828f051c23641df89420f2a0edc2410a0e0a420c6c2f3031a11940af8bc2831b11940ed81df05be0c840c6846785e2049c10783b5076e0ecc5df8bc905f226844f74465882e077c0ed82eb204a0b3a20bc2eb1785076e03984170d26077c20686fb03b60a4423085b10d7e2f6a20bc1df081a1e7c175841683bf11942db82f108ce119424f807103bd127e08a81d70df61bac0e886f700b6145c26887a321de12cc61b851f0af9119e120849309762f3c3a08b6888cb0bac76a820e88af3504657828d1bf10f461b480c0839b0d5405941bd894a1284680416d83da01c40098fff095103160f68071002606c40da808502da00dc24f40b380e2004c0f6816300da1bc40e680b31882460403a81bd018244bc861874b07f2039c06241bd837a01d405982ef03da4604341858f1bde34f467e803103c2415c6b685791e0d06f603a80b300e2004c0f6816300da04fc6209181036e06f42058464837b0bbc3a58794816707b43498163081e16a403a9181188e16bc036807107a2004c05980c5081a06f407343d186aa1f9a1c9c043142d0da6038859886cf2944493846714b107e62e381f885031dcc70d828119750aae0ea80370a75098e2da80d083a707941b380ae82330e4c60140d18afe001400388470232130c206840f03a616c42b280d10bea098c2e38327054a30541e840d1800a004c15580d084c717d458585c709f104660e985a5000a0aac30f861d0aca004c1b4857f000e019403688470aa6050c04085c90b8a115c08c81ed1fea098a2bfc2e503a7103c00282cb000e10345ca91230b4a16c4155861f0c3a159400985cb0c2e171c2e485e9231615fc7a084f903a604bc0628331875e0ad419881d88c2f1594002801301a217d22e5c5c50d410aae155840d0f3d0aae2d885b5000a105c20782aa882f0ecc0eb81c90b96058c5ca8291082d183e12980068ad315a47fc460b849245a2304c4a30312000a300c33b149d16865ca862481af168406b422380fa088c3fd8f748bfb43f402d45fb8816116a29ac39d0f710fd62e1853486f3374423b8df119fa378c01983f485431c243434267953a0de4555421184be001a016c02d20920842115c241000d05d614d83c7135d056601c816281a31c3c068402782b2009a07ac57101ea2a4c37e40f5807615c415085c901ea18142f840f58ae20a842e48efb057605d41338b53043103ce2b8827f1de601042fe85fb2272172404386a7073603d407980ac81eb08ac11680f50aa917f602085710bfa2d342f98005015917f6302900c8bf701042b8885d209a2a4c1dd45f982a6001a02fc07100be001a0dec1bd08c117be6bc8c871af50b3e1d983b71009074e0e982ce8bdb00bc3e18f7489f7107c27d44138dce1b5207fcefd1e0203fc0b14211805a084214ec555053a2c4a082c413020917ae0e784408ba3157459942c59f4a0b2a13bc27704e617446074267803e0b14565406b804e01ac01382668bcb28cc52345e38f7a058a18bc13f22c901a618b80691e95173e2b08645103d06ee0dd821286e704541b945b985b21aaa2bec6eb1f4d0fce7cf8dba84c721fc13187f884fb16fc13e435394a20fcc52f41e7a2160d4c0f3892c8a8b37643a08d448933286c50485db143d11060ea8107073910fe2818f8e86a7442c4bd43018bca3512165c1b304ba0aac180832106960d4c2a280750bae0b2c20842ab8366097412c8253060211042e7824100260d4c17582ab0a5e10fc67c84a3093237546128dd2887f125c252843f229633fa297c52f1ba10aae30984410afa16e4155864f14910f7e1ef8d370aba375a220c6010881173e309830103660964129825d0482124c20884030afa124c3098241002616e42498651055715b416982e505d643842aa8529087e16ec15587410066173c3a090a08b9f454c69145c3803e120c2fd457d9bde35b46e88d3d0afa0f7c5a3874c8b73350c3a08dd6860306cc1a98300854f) (ReplayFast.packedGroup 6 0x2403582471a864254063804b0b061294317404b801209042058ddf0092091c03590951a8635c40638007218e1894038804b124a11a4529404b831a00c402583a90f7501ae01680490012363c6b882470482001c3ca815b02c201c4009806b1bae00f4205856f1bbe431c07485c11bce07e404680651e6205dc0878485058d03a60168247001201ac6eb90c70482001c3ca803d0816377c2b780491b1e35c40ad816100e23cc429d80e3084211246f384e3021e1434046406b848e1e54120800700e20f8c1654009848e028c07180e90b06002422290c68013091c02480a3001209a414d400981d2090400382470f2a054c06380a301c601ac2c183df00560fac3d787270e7a002417290c481d3091c05180e3018e0f5c27181870482001c3ca8507218e112401e8071002601940b589ce80d7031c12380a301c600ac024806b09261294251858309c615cc01e840b08e60fc4863834f10ea184430a82e10305028e01680370482001c038824704fa1e52035cd5d048a349a024c0c7009200c40744049805a012412382692196090400380710f2a05a406381610a0e350c0868fd70146038c0358185101a26ba051c037048e350c0638241000e01c4009815300ca00a407580a30802160a051c241000e019401b82470c22432c063879502c2141c0388013207607ec27190c70c4a028a086c2410ab209446a240e9805a03a4024824704d2432c120800700e21e540b4824502ce0434128818c82cf0a2c7eb8dfa821b03a4122824704d2432c0638241000e054c10a87510eb21c6c39d87ad0c12138c086803d081615cc25a83f11bbe379c5dc90c6821b031c1238583094a1d32074c02d0092091c13490cb0482001c038879502d2031c6918d710062157408682150eb21cec07480ed05a63592086c28b1fae35ca074c0c7048e348c0188241000e1e5428381530c12044c08684e3094a08ec81d8d6a8093091c12080070f2a0d541238269219609040038795018e056c28382d30092138c0c484a301d20abc11481cf0c6e00f415d8107095e2752074c2470482001c06384e309463f0c03880130c0a03a40b340499f86090400380710026012430283d701d2091c0638583094a059e1208007048e01c40b390c6809300b4123879505a609a4120800700e205a42838013055e073c02486290dc61b241b88229007a15cc25a827b0cc908a615782470452432a024c2af039e091c3ca82d304d2432c1398fad045215cc25a804884e718fc15782470f2a0904003834d1f8609a4865807102c2141c0098229007a11cc81d81fb101a431c28c82e28453091c1208007018e160c25283df02a6256c11480eb030a0e5401b80e284d3091c1728794818f090412387950a0e031c68142618c4a039a123c24107f1083e016853a83f7200489741db83da0f12000c35f0ac21ae42df83910f221e4c3df875704d2000410a41d784c60a8a0e8c5b9074d0726039840b059506c66f7857b1bb506b60d6833f131506b6192898e831b15842ae8dfa8307351469d843110e102c60f689d680f709040fd8794805f135c5dd402d805e2f0c174820f16d200b41228182805b00bc5e182e5005a2da4058807b17ce15740c68b43005e2f0c1698bbf01da2f240d884dd154e2a140c481ac83632f240168b69031a2d0c0178bc305a62efc018807b17ce084c3ac873b0aba03b4666860906a606b65f1903b163502c6016840f0162063620b802f805e060e5f3807b881e00b2017c321005a083c10e81d7076a07240e883b30b2a091c0178bbf05be0b7416c825f179244bc285865702c60b3a017c59506424094017820f0566091c2ca8321043a0bcc12f8467059d00be10782f91686165419081d70dd607241db86f70d2e058c342815512e500b610783b5039207441db83b300f62f0c01685d91636060c5df818d20660be45d282ef17920d7c53a8a2710720e141c389b514f21b340d8402d805e0bcc03d8bc3005e0b745df802d179e156c5a1807f81da0a62017cbcf005e025c016820f00f62f0c1238b6906d62cfc3a9871d167101ee5e7802d041e0ba45b4807b006a09141098b1b0eb21eb42408bda80f7025c1b0402d805a2f9c2278b1b031a2e5403f402d80f60bf45e7820f076a07240e883b707722f245d2906317ae3da4819827504e62fac58d85bb0a92007c2af828f059a2efc13082f9178606b414783b507660b9c0ed8b69005a173c1c48a3284c30a3c1da83b70766289c514837b06fa088a03dc07b172a2f9a03dc07b04c20bf40e481d100fe10dc1ec407b84c20bf45e783b3031a0a0c0ed843716d22c6c26a807b0eb21c947ba818106b90a0e17e82db031a083c1da83b717922c6c5df82e905060d7c5e182f9144d0f6604b81ad835a26bc1a9c35316850bf617e83d90872113e5e7844517b50f6617e8439012e2d0c5e782ef16d20dac1ec862e88730bbc03f42fd97ce063458d82fd17d6098c25b8bcf089e10e45f18bd70da6123a25bc18d179e0bb45b481db06d6314217ecbcf05da2da40ed818d05fa2c6a240c55b22c1060e0c18361831a01fa13dc5490de209ec15d82af039e0d82215c39d08b91006252895a80ab181419e805487b312945e7435d876a0d745e4407780e601da1e4c71702090d4e0c28bc8861b156c8b142bd9402174c87b842a81af0aa406b427f86be)))) (q (q (q (ReplayFast.packedGroup 6 0x5609381ed074a3e348c98637002a059c07e80370356014418e40fb874a049c0f6806300e61b348c98037041d0006031866100e60b141698f9b067a05cc09381ed02a6018c33083a5009e00740c080fb0d92464c31b918502ce459c0008b1316ba150478340fb85a63e6c0b9812703da054c0318661074a013c0c080fb08263e3431b8177063e0006728810d022e34fc6e28df51b4a00046c541179ca204b408b8ce91a6a349c0928d30825b34146e58da91b22049624e835f146d045e2b0811719e633dc0008cf0822f03bc0b7410d9a8237cc6fc8d8d1b8e07146d340fb80c601cc19e801d03da013c1d286570cc20b4c7cd81970d8605040c6815b183e40b472883d280c70e9403180f1824e0562031c01d000d013e1fc801d80e60e8c08686cd0d821b3c02782f3036a0104079822b0cae198409682e905ba285c35285fd0d9a1b3c7d28fd9044600740d68db701f636c40788db4809f018c02786570b15013e08686cf0d9a013c0da829b05be04342b686cf0d821b1c03980131f36140408b813b0c9e1e0a08bc5c90ada1bcc31a81cb0a51013e086856d0d9e01cc009811700c6049401f8a17029e0794826819b03aa054402784cb0de60dbc23185e90261053e092810d00e6045c01f8a170ada1b3c009819b029e013e36086c7009e1f7c09d414f83aa004c37986790bd2053a098c0e706d9049608b810d0ada1b3c36680730c6e04c47f28125029f0f541b64131821a1b1c039801304c61f7c3144063821a1b3c3668062822f04342b686c700e6004c7ec91390b923e6c31d8529031208b473e410d8cc204340c181310c460e9408b413180ea195c77b814f026204341d28f8d0cae060c03a8073074605840d082d305d20bac7cd8e510c6e28041ea41a1821a0e947c68657030601d41d181a105ba394443086db1f66413c81641a1821a3e340c1807500e60e8c7cd82010db63ecc18d902d03ea464a0b0cdc31f2e0bcc17482dd23262d3c6d9831b0359053e098865f1cad04c608683a51f1a197c32b807507460d5c0da8e63105e0bac16f813106362dcc798830314a1043603a85130da2043432b814f105e3bda0a7c0750a261b44086865712fa3bdc7f981bb10ad043603986d10d86068403a81830d92413408685990cbe195c0f2813b0a26004c85880410fba083c50b83290996053c37a410d8cbe01cc82681e503061b24361813b02c2144403a80131d76166477a814f0baa07041b7810d0351060e03a80730026060c2b38581074a193c32b86610fbe069c2aa85cd01ce36246e18df1050a3bda0c1c0730026069c0c14223a09a459a0d3c64f0cbe1f220c1c6e70de601cc00986b30446069c17785751d6a193c33082dd1cae060c3c1900304c237bc6f88d891bc611dc6e18da3103209fa0d3c223034e40ec12141a7848a097c11186e70de601cc35983a50d36104c75a8c05034e060c72882288447088c12142458486091c111c6e70de601cc28885130306088c89587670022459c122422380e6098428886f30dce060c36886b30302088a122c6d1048a25f4417834f14a1091655e8acf0d360912123c6e70de601cc12185110a261b44175903b209a060c8b3869b048a11dc567424581ce10ea121c3a5082508ee11d88171a6d08ee01a803119f108ae17780628453039c1bc4223957a378c6e18dd11be232ac1478222842f050c01b8184830f098c0c34215849e34f20fdc26303b7151c2b68713000a004c349864b108106a60a881a8832b30dc03890de822302744d740d78ab60faa060c009172a090400381ed0012076c00983210182035c0ca840d02ae085405a801f0316039c31e85b10661035e1208007001207ec0ed801303020c8406b82170222090c4338d4518de157c05a80e7081a0854067807908ba1c1c2f6411181ae090400382410221085e69180d703b609040038d73190a0a346b684d902230c8431e85031e863adc19340d783f60182060c1fb03b60444060822a80c3018412180d70bdd030619080c108ca11da088c241000e090419081111e6e07b4193812710f104461908765022228ac41783691ca1085603680650f7a149a0fdc40f0011076e12082a882df00c4639821482db07b4038806500da083c0ed41598d6205bc0b6404d83da01c400981d5009a033c2f140c7828a07b40ac80c683a709042fc41c1838216242aa87830ba9072e116810c83770fdc5948abc81af035c22284511af9035e6458443191100b601680d6835f00b42cf4085805a021207ec02d01f906a601681d2831b00b41554189805a0a720c3c02d035d061601684f480af00b402b40c9805a0322010c02d0041060e0168422809f00b40274177805a0ef20b8c02d07c105a601683c282cf00b417d4161805a0b420adc02d0fe10506016814082af00b410b413b805a072a09bc02d035104b60b88156821b20442954105878e215c4d740b195f21fac78c82c10eca02c42c383b1005a01c4009865b027601b409b812c8163041433a867b02863c641a482f702a61a0c8b982dd05be02c44dc8dab1b9233dc24f8d35066e00c40dd410585b23c62060c127018103ae37785e481d312a411540e38c9e197c2aa40c7805a07b4298408d84c63aa2035c82f078e0f2a025c44d0c5d012630181048013091c863800900d637ec02482470896028c07140498092) (ReplayFast.packedGroup 6 0x103c05a86250b5a2c0a03ec0b5203e0454207840b00fa0ba406980750c4a16b425d8cf7020604646d580bf02aa2672081d01f095e01f40e7901f022a00f425d82dd0881034e03e82e9022a00f480f840b07de01cc06981cf038e012c0b840d3822a194435d407d88163f84039840f007a04543b38cf7020601d403280d31ce21174230860721a21cc40d7807d0b3606da069c115203e040c025803d073a07540e7806500ea1d9c2058fe1081e044c00485e101a604942a083070851044e05a840f0b5a189408180751435040e01e8115203e103c205810302320e7405a85090ece01cc2d68113209a0f3208cc45d07b61182089c0af105e297a081c40f016a189408a803d203e102c1f780ef00e6042401740ef9e9e1f6c2418452819302d431240bf9b561a146e440b5a03e12bc1eb8115007a102c05a80b1081e452404884cd180600bc6e08dbf1b8e040c6e240b18c0602c205ac073081605ec073802e81633e748c58453021e171c08c8731090e1e3203ec0451c5a353c712807d0062320203ece2d1a9e0924701404b817e1f9a022ce030d0a38b2017c02f07f200d603e82d3008a102c6ed803519fa34f4018804b1bde36cc2c78685190101f66d1807d203e011203ec03519fa34f4076802f008a124c2578deb0816001c6ed81530dba2c8423e402f809637bc022803519fa09040588d6d00fa34f4018840b1bb602d46d1821303c21d4438d83fb09b600ba05ac04b016239f403ec07d12fa0112058c24f1a7a00d467e80310482012c6f780450816094c0d88db30d0a415a03ec03519fa01142578deb01de124c120804b1bde102c03e821504a6157403c8db280fb01142578deb1bb6130401a8cfd01de124c0258def1ada0a5c11087b70e361f543f7847b0a5a44cc1698db280f30554814404b881e011601a8cfd008a012c0a98155000e09746d9404b9ba2012c69e80350a5e33f403c82d3082a368a03cc04b1a7a011401a8cfd1ba200cc2978db300f23a34089843d01da37ac6d182d91b8618246f684ab091a10343c38741098602d203cc7ab0e99012e5ca8045806a33f46e880330a5e37bc06b87af0e7a01141748db302aa069a022c0350a5e374467e8d3d008a368c20a81d30e81011601a82d3034100d61798767006a374469e804b0e820904283858e806b34f40228dd10942125c6f68deb00f201146e884971bd62ddc31c84a11bda34f401a804b092637bc2b686cd05be300417882eb0d0619cc08a90af0b1e0a9c6b684c9068e16440ad8fce808b124c02291288097012c6f580b1092e125403e8dd0816334f40258deb05be368c2078dd1033a10346ed407da09637b2025c07d1bda012c25080c8809734f40588df100fa37b41788dc31f2e012c064c40f1ba102c617580b1096215a2058c26300fa37b469e8dd1094203243a08241000e1d2c0588e54819334f405a874080fb34f403e876700f2374203ec639095a300413180c880f313ac6f18df10b7a081425984e1171e1e943d8841b00f201f40ca8caa834f0b7408980ed1b4506862c78cfd1a7a374425c8dee833f22a42f941738d8205ca0cec6dd1d9e1d320cdd1331f52035a0cbc071002602fc875411183fe1d9c165409b813604420c9c3ab138d06460bd80e6831b0d9c18784d8830b095c0c280068313095c00341858b0e095c89b41378326067409b4183851a34ea0bec1b509fe13a20bdc1f92176116a048c6250c6213b427881cf1ce202420b0c2b506ce0a4c0afc387067105660cf820e81eb064407a40a9800217ca047cdd919f2368469b877b194902362da80070c0a18fc046862b04c63cbc002801305d23aa438785ab0b4a01b416982e501520bfc04783ba8153057c036801f015210d4083860102c102a606280a900d5023604686e502a2207426185870c0a18fc00280130b5601b40ac417995f2001a0bbcabd139d0326366868f0d120322031c0630be505ce363813a82df19840874161839e0aba0acc7eb083206ac2aa826f0e6503d607a89ce81c326e40bc8fad0aaa09c47b840859d2a101c2c682908017002c19080230db60214099832105be002c74a8b77071502160a8862501c2021416c8399000e0544190815904be08c40be8005002600047b48a4921c2452403781b281c3001401b80ad02a20c840ac8007010a0b640bd825f001600040c08625000a15b452485f50cca0eb424980d50482368c10a8cfd0ba237ba042c00702a20c840ac825f045e05f400580050026000417a826d06260b0415f831102c200dc424902d07ce061431287cf0ada17d41d6808521460db434283ae810b124c07084af0816004c042860c81c30d9c0704161864205640a8800704be09b4118800500260584870862482c30544190800702b20bd415f817d02c23da431241618642056417a82c1000e124410d415982a24524190800705ba093c18c400b800a004c0ac800b0a920c8411e400b82a20014009800a82b71f8c238415982a20c8441541518b6a001a0a7d08520cd05066ec87f71b9d02f60e180bc826315443668a48825b2b3c2448adc824b08cc11b411783720022086c1bd094633e207ecee51ead03ee3308a4880c70004057404fa282204a00ec00500261d22008d12900222ed200acfbd2171000600e800700c6193c1d2804f00e6049c00082f501f6005410b83d109e5)) (q (ReplayFast.packedGroup 6 0x136202ac0ad22a2001c081856f0fea2c2c02a40ad80e6040c0fc83ce814329243e7408f9e42040a035c1bd021a3752030c08f031d0136017807301ce1034030804d019a103c3f04061802600ac844404d809a01cc073840d0026001c03380d8809b0334207804d02061f84039801301ce01b40268065081a01d419080fd223611e40d780cf015901360398065081a039c009804d01ea01cc03a81b701ce10347f083b1019a103c069806100d60efc18b81f3152101ae03980e7081a0334009840f0b5e1f8401585f080c301cc20780cd01a6013403a81b700ca01b4073840d1fc20ec4009839d08a610ac01480a10c0e1074030872f0916032a030c56b1d3a0182026c07300ea06dc032806d01ce10347f083b1019a004c20781270a4e01ac026801f06a21aec0c585650182034a056c06d015903f603980e7081a0334207838100ca004c03580d301eb410c0c540d395420a8c08040cd80e600bc0668075036e034c54380f506560c8c7e98179155903d60178073019a01d40db80d3150e039c2068fe114d6087c009859504961d843c0813d01ea2b548c6814506ca3cea07ac38100e600bc0668075036e034c54380e7081a3f845358fd3037e2b6a069c02f00e6033403a80e7081a3f841d8876522360cec7f083b100e6004c2b38344819b01cc01780e7081a3f841d88455081e260400385b704b609747e980cd065a053c54340cd9a6603d46b340b3839e071c3f38170811f089c0a0406b824e02ca02cc0590c2614f4234828706662ad202cc939122a0ccc495402b8a7215242e380f8804f103c0028027015e16540154027804e0ba413180590b6200bc0a48e891c7a1832013c2e904c601640358027000a075403680ad011243ac046c149005d01ae0f680f102ce03c40028a2280b30b4c4178e51010e00140468277015d00ae084802b05ca0332015c1090ace1a4c17582e905ca01ac21a882f0fc200ac3288a4b09a60162015c5a70a061f842b3869305d60ba42da82e500d610d4015882f05a600140098613003a43bc09d84930e2e034c07e85bb0c1a054c047826506010426081856d02121b342f981310e2617d434581688213042408b802f00c611242178cb10242379a08bc02f081201cc13181908213103c6fb410380e60b2a07acdaf084a36b2034c069202103ae0da80f481bb02bc5fc40b58a0a02d206dc99d0272259a062c241022d01c61aa883f01d500962a08342800703141778025018a01d4038801300da07b4032816b10021ab48c188790302054c88182e5027e05141b48849020605941cf8cf500061cdc3ec8db700e20ddc04b8075073e004c42482e502a6137c536801301ba04b44988aad0cc6194406d80b908ea2b1a06eca6d021203742178db08213004c16485630ca213bc08484af0609037606e872d0bee201c3ce868719be0e3a0b2c0b31d6e196c0fd81dc8207124c5da91290205009606282d905ca165403a802502ca067c07583f31b761a1450e416580e2004c0f6806500da05ac0629103027e21241b481d50b2a01d443c90eb005e045c0ec402580e2004c03681ed018a440c032816b06d2075403a88010d5a21e42eb859503720094312849882c3181415840f3800a02bc236862501e63f6477985710c620594020820b186218a438786ff000a189450b85d71eca025c009904d149211d40b0404382ca11b40028097041627d43128f650c6218a42eb80430bce02bc61886ff0e1e430c0b0c07503ce058401741658bfe11b40cc80010dbe1892075c1270399028e1bf80ea814314dc050402b841200aa008c4af002100962ca80a2803700940b240198032006a021c043040d055e32883e88287075c3af41259e5e1492034c14300d102862a183fe8137026c49480a1123d04263fa851e81df103c0284093812643aa028c063005e1894039805101ce1d9c3f38075081606dc7f0846121a20022028c0510aee25f4039840b007a004c0318625005e02ec07380b781de0422028c0730816018c3128211016e0144009802f01ce0366826818a816f01cc205803d0026018c312802f01ce15cc3b3912b225212bc32886bb02b60b642f540b586b20b0a031c0b5024a1d9c09880b700c617ca05bc0010d9e1482031c11901b2055c092813104c61d9c05a8063002600bc2b7810f14921d243e78f65095e0adc1988075061502d6031811901b2004c017856f0bae025c09080af0086179c1038001010617cc3fa818d21d61ccc01185cb1d620ad405b81eb0ed630c454f4063824a046406c8767026202d4172806302b70f1c0da89ce816b098c318811901b2056c0578043040e000474882e518620c2405a415b82320364017815706ce098c8a4812502621d9c190856f081600f487a84af099a03641d7801320c218f4032816b158e0ad41ad80b90e12036a0abc2630c0618a4387810f0816462a092c11901b2004c2b781250e26098c29f41258ece15bc0928e5712fa17cc1518b090d9e05d2092c6550be5005e0da8016823301cc49841158002002c2f941138ab6066a081c1df1be6125c6ea40d38b4a08e202fc5730c760072015c41f18ea00ac67640178782273a006c017001a1f2c02f8a2102ad032600089ce80fb0ba4417403581920ba403e840f016a01cc31280e70069032680f865d00fa103c069804500e6039c20780c881a7) (ReplayFast.packedGroup 6 0xe7204ac01302450246039835a811f01cc1d7408b80e60762044c0731f69021603980e6810701cc39040818026149a03dc0731e8d01e603983aa80df01cc60a406d80260472033c0731fa5019603980aa80bf01cc057405d80e62462014c0130051015e039891a80ab01cc499405380e624da025c0731239004e0398012808f177c56740458aba092403c400b80e6002a01ec10b019100860d187a68017000c02a4005804601b40f6802f0016001400981490c060094206831708a5002e005800500260084011c1510049008609380650041002e012800b00ea07b4093883f004600142ca840f081a1f9c01788791ce20ebc15a8331008e24c40f5808f150d002e01e883f008a008c4f6804b000a1c7c830809d00163282025c0050e3e00dc8308a2317e61194826808302c2198487586af025203540454047800600140448a231541011641f805a807b00f40c48024807b07b40938163030a009201dc2f10d8900960018624803b000c2d0401b80063f5200bc5f30007007400d802f002e001413184112292076c2b790f5007a050c25d84af0006133406a401d803600bc00b8005015e098c20891490ade43d401e8149006a050c25d84af003a024402f82d902e62c2c0be401b802e180c8c582630c521c3c0878410802f009400080250076005c00d8263000a00ac0228f9d0816011c07885b3022a191c8304047a186288a022c7f5002e18b2012c017008a1fd4316856d002e0114205826322923e742d9801b0056448c3fa8005015e2c2c2fa85c7004a43ac0e783731372011c48682a5093e19fa023c02b00ea01bc0d58084808b07c401dc01700a641d200bc0050026100c00b85e901c5005e00b8a490056098c33387ce80431f9c0634017802e04cc2b683fd002e006c201812f000a02bc202802b04c6199c58582f3000a004c09191230026038401081490f9a0b7c023402199860a24022809b14a1005e1fe802b04c6199c00d80050042300c01d81ef028a01d4205816d015e146c06e80eb0662005a01dc3fd0042300c00d8005081600ec057851b01ba148201dc56d000e0014585801b005601bc01d80f314460454106818d1b6500ee002801300360ff40108c0304c612448a483f480431014201801b000a3ebc23f8a49002600ac20584bd0ada43842878b0b0b9638e41b1809f00760bd200dc01b00561b3c1318005002645240178007169218f401080090ada0014009802b071a29240ec8665009643aa010c0530b2201742ab8f0680371b3c037800500260e3403d809700360084829814c8043098c01580f304bd006e037800500360564057401b84c6292403d80210056025c544866700ea1b6c00d4021800a004c0158717108215c412f401b8056098c04b8667071a01bc03a840b000a004c5528ff30036070c0e39053012a0fd437984c7079207dc09b80210979006e03a802b04c6025c333838d08162a947f9807b00de014c0028013173a020400d805700cd006e8a4801a812f01ec3fa838d00de01d42058053000a101c83a845f21d60f2405381c703aa083c03340858db6453a033c24104c6184c015863104be0bb416a82a5022a019a03dc7f5071a01bc02982630056452403d840708be43ac83880cf035501ee13191490fea2924037807b003602141ca8458810b0ff43fa8053005641c416c808480f700ac12781250141019e2138d671b720c346d6405581ce102c0bd40478db63a5406a401d84c601cc009856f005600f420591491d6e011c03a825f00ce087487a80fb095e1984058816f003a133458587f51eca0bd40ab8081047e07440d98115012e0152023c02b04c6452401e80730ade001c05980651e96011c03d80c502e62c2a023c02b005e102c01e8073016639c40ec40438e3630aa01ac577008e080c0178073006a0e4c179804305ba25f4257865101ce17ac2194035806a0ba417782dd015a05bc15c40ad85ba0bcc1778035015a102c25a907f057a0412056c0350aee011c1f8403592fa15dc20782e900e602b401789f50cba01441a780e70cc203ec10c8b0b0aa2007417782dd06ae03dc7b289b9006902b62bb8203015a25f4205865101f102b64be816f081e18940398577005e27d402382030cba102c03a80b6815302a422584491c3902a665f84471979028e40a815a81130ab40448aa0811f19ac15087a11761018650b806080c742ac6744027804e013202ac1e701aa1c7c35789ed0f0a0a7c06f402785ca009a015c0a3000200ac0478b0a8057028c00081030ade17d41748055005608d4046402b81520014009840b005501560548103000a179c02a818d005d015605480550206001405180010ade17d42f383ad0fea004c2e58c310696018c01780e502be0b9401a40a78b92174c3a390ea814701541a58103015a02a400280af0ade01542da863122920304205806700de164c58582e9000a004c053829b135e001400980350146126c2a540c184a60152056c1030ade0154330806f1e6102a6017810300e6039c0e4817a811f15bc0814055805e061c02a80a9015a040c03981d90c06000408785fa80ab040c01e80c1015a015404785130fea3d0400440c180e6040c060802d0bcd03060568001015a044417281b4815302a4056c2e500e6040c05780550ade0ba400980ad039200f412890f501620a6c0a440ad89ee))) (q (q (ReplayFast.packedGroup 6 0x8c00784e70012000400290070d0a01c40134009800a006c0088c6f0046139c007900700121a1432b80388023006c01186c5001e0b6401280ed09ce00148038009008a426425184568013006c00e80750036007401184e7001e401c34282d90022051474a8821001200c2008c01b003a008c273800f200e1a141d3887505b202f4018800900d209ac00790070ab20b6436284e7003a092469880ed00260a6409f810700221f4a018c0311439006e00d807507f1002e00580508037007400d801505e6319400b800f051e0bbc67b401d802a007200dc0150036007600b801c8037006c0aa802305d209e200dc033002a008c007801b013a2602019c033003a0ba401a8ca102aa002c4c040358066003c652801d05d232842af82dd00fe327a00ec01d105d00ce00a8016803b007400780150fa60b94273803318de00d417886c502aa013c04c801b80ae177400d4035803a00d43e94033803a1f4c0198035894a00ea019c00704821f4c01a81e2804b34c41468c9e803b0064174800f000e103c205860f04822edc017801d004a1c1c14a803d051a34e40198d22807b329c6428033844a2e8a012c18319510076017801d051a329c6428397174500760178c6f1a720e0c6914019801603ba001c9910bba000a00ac661003a25f400e8023000200cc000805f05ca195c1cd83a1007e00740058661004621d436284e7005e0054012803d003100fe33080230002408c0d2401d8cc20074011800f00e600fc41784570fa6010c253803a807f0bcc1748023003a01cc026803f14020bbc051403f804600fc00e800107361a9c7c68657078e21648238314809b0bbc42b4047a16a34c2021c047000500fe0bf83a100f9007601780230002017c00e8035130200fc41788750736005201fc00100be00d401782e902fe2ab4368800100be195c42c833300b500d600587e080673944385882e806300c432b8a1e8063282401880230bb6003a001c00315e100c60018a1a805b000c06d4027800604d2012c003224d007600180848037000c02e400b8036002c007401b87ae006c0178447086202cc6f2401b803632bc223802e8037112c017401980060164578400f801e006c6ec400f80323514007801d004a125c2508df51bf218e44058de9000a0fcc2a7802e804b000c026801d003235146fd83f316a10076175800e80371d9c007401985e6003e682801b000e00646fd800f081637842bd80251b76007401a8d44804b341400d8007003237ec007840b1bc2090412c860f1a8a35cc01882d3004a084c64084d7065d0096682801b04b23514018860f1ae6001c00c8dfb001e102c6f082411b52084c64083dd00861d42007cd0500363764252800e8033097412d840f1b76351400c8dd8803734140128dd9094a009c00d8544804f01d401281531a0a009c0028009005a0ba46a2402d9bb2129420a8da91d821042013c003009a006c1f940198006182c00c4025881e01d420580bb1bf637840128df5231a130450a800315f6165c57e40258ae612bc87a401d80621a147bc401b803600d46ec401b9a0a0b746d480ed02a6129400183e312b6206400cc04d1bf5003e6828033000e09040078dbb22d23514127825b1ae6044c6fd400f800e09041f182590a8900160268003804a009c00e802d00060d3c41f8005003218f48304005804a003c0328067155a00bc2d8808f0e12001401f8bb10f36165400d808b01de000c3b1824d00aa0464016801d02ee2b1c05c8bed2165019e007802f003a00b400d80030ee620fc057401d801e00740464065803616c4033401d803a00b4001800f07c900b6032801b005a0312033c0af005d0196002805e80ab36b402a802f00ce02cc03240678046019c0778447086240ec70a4067850203ba032c40f004601441eb80a880b7019c007808e80ab008c6dd4053814e003c0a4404b824e0202024c003161100ae015805e807f01e402580b68073026c4e78a5501320152011c0230cc2005a005c00b005d00ae00080168047000c0178085005e002c00185f30002017c0a5802f0046000c2f9800100be029c0f4800b0056034420883fd0122329424b84a5014a32b4632815d01fd008e0018af1159e11ac0294019804a0544001840d087d003e011800f00321f9c738840d0049006600180270c49003e024800f00ca000c2848e3d00b5003e007860300320252007c0490e2e0194036803f00721c3c37180030a12180c017800f003e033c05090eb07fa1da420e89b909fe146c6638e2f08964182036c06500061424301806d001e007c27e80a080db180c00c80b0807f180c00c90c3007e00a408f807a80cb180c032806d013e1024012406d80ca04ac12a802480cb0124387812b024e180c00c806d00ee430c032406d824e1474036851a80ef000c024870f0e2e00e409581270dc6180c00c83f7139e01dc6e389b905be02b41b84077824e02d4216806d80da10740cb403980921c5c38786e30c06006401c8127074e046c055812b05ae02b404b809306e900e6301801900063f5401c8076809707ac02540738002017a030c07300c101660398058818b01cc51140c180e630ca04dc073013502de0398192816701cc1c94013802603a2058c0130b3902be0398330815b004c24d40ab80260d02053c07309b102860098452813f004c23740978026) (ReplayFast.packedGroup 3 0x49c0088013003600ac14d401b824e02240004013800620bc0448e5080230304000400385e6000c17482ef00462164041885a8007008c001400980de0182001c2ef172a0c84007800100820b748988075002a002467b80bf1b92367c0aa802d0ab203b432e8299000636f4251903b1b8d00261908b9500020104898800f00ea0a140088ef100121a34009401180020104898800f00ea0044041801382aa099a008c01505ba051c19a8083112d002600a832110963bc4016868d0d0a363a000c01b000220bc14d856d0091000617282f10036007401180011722001400d801d15f2003c27390070d0a009a000c01b003a)) (q (ReplayFast.packedGroup 2 0xdc01780030476081c0078003212a030c42780d70d0a0082005c2e500150026012801900220004011800f006e006c0068025003e00a4043801d0006054c11d8009109e12942af83ed0f5e1cf482d82d9008d007e00f804b03f90096172801a803b000c031401b8006008c728882f0027021c06240118006) (ReplayFast.packedGroup 1 0xbc0298009002a005c0008003000a004c7284005800e000434a8004800f0024000800509261ea4037806a800b0bc400280010012002c17280070482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26074 : (runProg 6 (evenMask 217) (s26074,get4 s26074 0) p26074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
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
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h24 h44 h48 h68 h86 h88 h90 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26074 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5266,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1798 100),Z6438,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2837 127),Z7606,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4230,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,(R (R Z5604 u48 48) u112 112),Z1083,Z1083⟩,⟨Z2112,Z6915,Z2112,Z2112⟩,Z3068⟩,⟨⟨(R u65 Z449 65),(R (R Z4678 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R (R Z5865 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2357,(R (R Z7091 u24 24) u88 88),Z2357,Z2357⟩,(R u63 Z3265 63)⟩,⟨⟨Z671,(R (R (R Z5025 u48 48) u102 102) u112 112),Z671,Z671⟩,⟨Z1509,Z6222,Z1509,Z1509⟩,⟨(R u113 Z2621 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,Z5310,Z934,Z934⟩,⟨Z1917,Z6512,Z1917,Z1917⟩,⟨(R Z2906 u104 104),Z7691,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z267,(R (R (R Z4300 u48 48) u86 86) u112 112),Z267,Z267⟩,⟨Z1167,(R Z5677 u102 102),Z1167,Z1167⟩,⟨(R u44 Z2147 44),(R (R Z6947 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3151 127)⟩,⟨⟨Z492,(R Z4775 u102 102),Z492,Z492⟩,⟨Z1394,Z6054,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7173,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨Z712,Z5060,Z712,Z712⟩,⟨(R u90 Z1539 90),Z6284,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2673 u36 36),(R (R Z7491 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4050,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R (R (R Z5369 u48 48) u86 86) u112 112),Z970,Z970⟩,⟨Z1935,Z6588,Z1935,Z1935⟩,⟨(R u113 Z2955 113),Z7755,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4466,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R (R Z5748 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2191 44),Z6983,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u122 Z3208 122)⟩,⟨⟨(R u79 Z543 79),(R (R Z4899 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1425,Z6112,Z1425,Z1425⟩,⟨(R u113 Z2530 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3446⟩,⟨⟨(R u15 Z741 15),Z5135,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z6352 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z4146,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨Z1023,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z6702,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u122 (R u90 Z3010 90) 122)⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4592 u102 102),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u90 Z1325 90),(R Z5814 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2295,(R Z7018 u104 104),Z2295,Z2295⟩,(R u63 Z3247 63)⟩,⟨⟨(R u68 Z608 68),(R Z4941 u86 86),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1464,Z6162,Z1464,Z1464⟩,⟨(R u49 Z2548 49),Z7295,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3508⟩,⟨⟨(R u15 Z759 15),(R Z5195 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6380 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2773,(R (R Z7537 u24 24) u88 88),Z2773,Z2773⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5281 u48 48) u102 102) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1847 100),Z6460,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2847 127),Z7644,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4246,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R Z5623 u102 102),Z1093,Z1093⟩,⟨Z2130,(R Z6925 u104 104),Z2130,Z2130⟩,(R u122 Z3099 122)⟩,⟨⟨Z459,(R (R Z4710 u48 48) u112 112),Z459,Z459⟩,⟨Z1370,Z5879,Z1370,Z1370⟩,⟨Z2367,Z7101,Z2367,Z2367⟩,(R u63 Z3271 63)⟩,⟨⟨Z690,(R (R Z5032 u48 48) u112 112),Z690,Z690⟩,⟨Z1516,Z6236,Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3978,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z948,(R Z5341 u86 86),Z948,Z948⟩,⟨(R Z1922 u102 102),Z6536,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7706,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4308 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1176 u88 88),(R (R Z5704 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2167,(R (R Z6951 u24 24) u88 88),Z2167,Z2167⟩,(R u127 Z3162 127)⟩,⟨⟨Z498,(R Z4797 u86 86),Z498,Z498⟩,⟨Z1402,Z6068,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7190,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩,⟨⟨Z716,(R (R Z5069 u48 48) u112 112),Z716,Z716⟩,⟨Z1553,Z6299,Z1553,Z1553⟩,⟨(R u100 Z2681 100),(R (R Z7499 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z4060 u86 86),Z88,Z88⟩,⟨Z985,(R (R Z5382 u86 86) u102 102),Z985,Z985⟩,⟨Z1939,Z6608,Z1939,Z1939⟩,⟨(R u122 Z2994 122),(R Z7801 u104 104),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4482,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z5793 u102 102),Z1273,Z1273⟩,⟨Z2230,Z6992,Z2230,Z2230⟩,(R u122 Z3215 122)⟩,⟨⟨(R u79 Z551 79),(R (R Z4917 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,Z6122,Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z7219,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨(R u79 Z745 79),Z5145,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),(R (R Z6358 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2733 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4164,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1048,(R Z5474 u102 102),Z1048,Z1048⟩,⟨Z2040,Z6891,Z2040,Z2040⟩,(R u63 Z3024 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4606 u48 48) u102 102) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u122 (R u90 Z1329 90) 122),(R (R Z5832 u48 48) u112 112),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2319,(R (R Z7039 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z634 15),(R Z4951 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,(R (R Z6178 u24 24) u88 88),Z1481,Z1481⟩,⟨(R u113 Z2570 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3522⟩,⟨⟨(R u15 Z764 15),(R Z5205 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1735 u36 36),(R (R Z6392 u24 24) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2781,(R (R Z7544 u24 24) u88 88),Z2781,Z2781⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R (R Z5294 u48 48) u112 112),Z887,Z887⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6482,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2855,Z7650,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),(R Z4266 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),(R (R Z5648 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2135,Z6934,Z2135,Z2135⟩,(R u122 Z3110 122)⟩,⟨⟨(R Z482 u26 26),(R (R Z4718 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1381,Z6036,Z1381,Z1381⟩,⟨Z2384,Z7114,Z2384,Z2384⟩,(R u127 Z3294 127)⟩,⟨⟨Z695,Z5041,Z695,Z695⟩,⟨(R Z1525 u26 26),Z6252,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2636 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z952,(R Z5350 u86 86),Z952,Z952⟩,⟨Z1927,Z6556,Z1927,Z1927⟩,⟨(R u49 Z2930 49),Z7733,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4422,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1181,(R Z5723 u102 102),Z1181,Z1181⟩,⟨Z2171,(R (R Z6956 u24 24) u88 88),Z2171,Z2171⟩,(R u127 Z3166 127)⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1412,Z6078,Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨Z720,(R Z5085 u86 86),Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6310,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2690 100),(R (R Z7504 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4106 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1000,(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),Z1000,Z1000⟩,⟨Z1943,(R Z6632 u104 104),Z1943,Z1943⟩,(R u122 (R u90 Z3001 90) 122)⟩,⟨⟨(R u79 Z343 79),(R Z4520 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),(R Z5799 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2238 u108 108),Z6997,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u122 Z3222 122)⟩,⟨⟨Z562,Z4924,Z562,Z562⟩,⟨(R u90 Z1434 90),Z6136,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2538 113),Z7244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3488⟩,⟨⟨(R u79 Z749 79),(R Z5162 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R (R Z6364 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u113 Z2744 113),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z4182,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1069,(R (R Z5504 u48 48) u112 112),Z1069,Z1069⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,(R u127 Z3049 127)⟩,⟨⟨(R u1 Z423 1),(R Z4620 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5847 u48 48) u112 112),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2344,(R (R Z7068 u24 24) u88 88),Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4987 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,Z6188,Z1496,Z1496⟩,⟨(R u113 Z2574 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3538⟩,⟨⟨(R u79 Z787 79),(R Z5238 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1763 u102 102),Z6408,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z7550 u24 24) u88 88) u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z905 90),(R (R Z5303 u48 48) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1894,Z6496,Z1894,Z1894⟩,⟨(R Z2883 u24 24),(R Z7669 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z261,(R Z4282 u86 86),Z261,Z261⟩,⟨Z1142,Z5660,Z1142,Z1142⟩,⟨(R u44 Z2140 44),Z6940,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3124⟩,⟨⟨Z486,Z4748,Z486,Z486⟩,⟨Z1389,Z6044,Z1389,Z1389⟩,⟨(R Z2397 u112 112),Z7133,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3317⟩,⟨⟨Z707,(R (R Z5052 u48 48) u112 112),Z707,Z707⟩,⟨(R u90 Z1532 90),(R Z6268 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2668 u36 36),(R Z7437 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4034 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z965,(R (R (R Z5359 u48 48) u86 86) u112 112),Z965,Z965⟩,⟨Z1931,Z6572,Z1931,Z1931⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7744,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4454 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1256 u26 26),(R (R Z5734 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u122 Z2181 122),Z6974,(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3197⟩,⟨⟨Z512,Z4887,Z512,Z512⟩,⟨(R u90 Z1421 90),Z6094,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2526 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨(R u15 Z726 15),Z5125,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6328,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2695,(R (R Z7509 u24 24) u88 88),Z2695,Z2695⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2001,Z6662,Z2001,Z2001⟩,(R u122 Z3005 122)⟩,⟨⟨Z353,(R (R Z4540 u48 48) u112 112),Z353,Z353⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u44 Z2246 44),(R Z7009 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3234 63)⟩,⟨⟨Z594,Z4934,Z594,Z594⟩,⟨Z1439,Z6148,Z1439,Z1439⟩,⟨(R u49 Z2542 49),Z7255,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨(R u79 Z753 79),(R (R Z5183 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6372 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2756,(R (R Z7529 u24 24) u88 88),Z2756,Z2756⟩,Z3726⟩⟩,⟨⟨⟨Z194,Z4204,Z194,Z194⟩,⟨(R Z1074 u86 86),Z5597,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2096,Z6909,Z2096,Z2096⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z440 65),Z4646,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5853 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2353,(R (R Z7085 u24 24) u88 88),Z2353,Z2353⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z658 79),(R Z5003 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,Z6200,Z1502,Z1502⟩,⟨Z2594,(R Z7355 u104 104),Z2594,Z2594⟩,Z3557⟩,⟨⟨Z811,(R Z5249 u102 102),Z811,Z811⟩,⟨(R Z1788 u36 36),Z6418,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R (R Z7562 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5267,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1799 100),Z6442,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2840 127),(R Z7636 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4234,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1084,Z5606,Z1084,Z1084⟩,⟨Z2113,Z6917,Z2113,Z2113⟩,Z3071⟩,⟨⟨(R u65 Z450 65),(R (R Z4680 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R (R Z5869 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2358,(R (R Z7092 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3266 63)⟩,⟨⟨Z683,(R Z5026 u102 102),Z683,Z683⟩,⟨Z1510,Z6226,Z1510,Z1510⟩,⟨(R u113 Z2622 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5311,Z935,Z935⟩,⟨(R Z1918 u102 102),Z6520,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2907 u88 88),Z7697,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z272,(R Z4302 u86 86),Z272,Z272⟩,⟨Z1168,(R Z5678 u102 102),Z1168,Z1168⟩,⟨(R u44 Z2149 44),(R (R Z6948 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u90 Z495 90),(R (R Z4780 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1399,Z6056,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7174 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3327⟩,⟨⟨Z713,Z5061,Z713,Z713⟩,⟨Z1542,Z6288,Z1542,Z1542⟩,⟨Z2678,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2678,Z2678⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R Z5370 u86 86),Z972,Z972⟩,⟨Z1936,Z6594,Z1936,Z1936⟩,⟨(R u113 Z2956 113),Z7757,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4468,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R (R Z5749 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2193 44),(R Z6985 u104 104),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u122 Z3209 122)⟩,⟨⟨(R u79 Z544 79),(R (R Z4900 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1426,(R (R Z6114 u24 24) u88 88),Z1426,Z1426⟩,⟨(R u113 Z2531 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨(R u79 Z742 79),Z5137,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R (R Z6354 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z4154 u102 102),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1025,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1025,Z1025⟩,⟨Z2029,Z6884,Z2029,Z2029⟩,(R u122 (R u90 Z3011 90) 122)⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4593 u102 102),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u90 Z1326 90),(R (R Z5819 u48 48) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,(R Z7020 u104 104),Z2300,Z2300⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z614 u108 108),(R (R Z4943 u86 86) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1465,Z6164,Z1465,Z1465⟩,⟨(R u49 Z2551 49),Z7305,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3510⟩,⟨⟨(R u15 Z760 15),(R Z5197 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,(R (R Z6386 u24 24) u88 88),Z1712,Z1712⟩,⟨Z2775,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2775,Z2775⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5282 u102 102),Z864,Z864⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6462,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u127 Z2849 127),(R Z7645 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4248,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1094,(R (R Z5628 u48 48) u112 112),Z1094,Z1094⟩,⟨Z2131,Z6930,Z2131,Z2131⟩,(R u122 Z3101 122)⟩,⟨⟨Z472,(R (R Z4712 u48 48) u112 112),Z472,Z472⟩,⟨Z1375,Z6030,Z1375,Z1375⟩,⟨Z2368,Z7107,Z2368,Z2368⟩,(R u63 Z3273 63)⟩,⟨⟨Z691,(R (R Z5038 u48 48) u112 112),Z691,Z691⟩,⟨Z1520,(R (R Z6238 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2633 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z949,(R (R Z5343 u86 86) u102 102),Z949,Z949⟩,⟨Z1923,Z6540,Z1923,Z1923⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7714 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4310 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1177 u88 88),(R Z5718 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u122 Z2168 122),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u90 Z499 90),Z4852,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1403,Z6070,Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z7194,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3393⟩,⟨⟨Z717,Z5072,Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6300,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2685 100),(R (R Z7501 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z995 u4 4) u24 24),(R (R Z5383 u86 86) u102 102),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1940,Z6616,Z1940,Z1940⟩,⟨(R u122 (R u90 Z2995 90) 122),Z7806,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4498 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R Z5796 u102 102),Z1280,Z1280⟩,⟨Z2235,Z6993,Z2235,Z2235⟩,Z3218⟩,⟨⟨(R u79 Z555 79),Z4919,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1431 90),Z6130,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2535 113),Z7227,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨(R u79 Z746 79),Z5146,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,(R (R Z6359 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u113 Z2738 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z181 68),(R (R Z4174 u48 48) u112 112),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1063,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1063,Z1063⟩,⟨Z2046,(R Z6894 u104 104),Z2046,Z2046⟩,(R u63 Z3025 63)⟩,⟨⟨Z406,(R (R (R Z4608 u48 48) u102 102) u112 112),Z406,Z406⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5833 u48 48) u112 112),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2326,Z7040,Z2326,Z2326⟩,(R u127 Z3252 127)⟩,⟨⟨Z643,(R (R Z4962 u48 48) u112 112),Z643,Z643⟩,⟨Z1482,(R (R Z6180 u24 24) u88 88),Z1482,Z1482⟩,⟨(R u113 Z2571 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3527⟩,⟨⟨(R u15 Z766 15),(R Z5206 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1736 u36 36),(R (R Z6394 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2790,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2790,Z2790⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z888 u26 26),Z5296,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,Z6486,Z1871,Z1871⟩,⟨Z2859,(R Z7660 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),(R Z4270 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1102 u24 24),(R (R Z5649 u48 48) u112 112),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,(R u122 Z3112 122)⟩,⟨⟨(R Z483 u26 26),(R (R Z4720 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1382,Z6040,Z1382,Z1382⟩,⟨Z2393,(R Z7121 u104 104),Z2393,Z2393⟩,(R u127 Z3295 127)⟩,⟨⟨Z703,(R (R Z5043 u48 48) u112 112),Z703,Z703⟩,⟨(R u90 Z1527 90),Z6256,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2645,Z7411,Z2645,Z2645⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R Z5352 u86 86),Z960,Z960⟩,⟨Z1928,Z6558,Z1928,Z1928⟩,⟨(R u49 Z2932 49),Z7739,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4426,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,(R Z5724 u102 102),Z1235,Z1235⟩,⟨(R u122 Z2172 122),(R (R Z6957 u24 24) u88 88),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3177⟩,⟨⟨(R u90 Z504 90),(R Z4874 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3399⟩,⟨⟨Z721,(R (R Z5098 u48 48) u112 112),Z721,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6312,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2691,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2691,Z2691⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4108 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5387 u86 86) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1944,(R Z6640 u104 104),Z1944,Z1944⟩,(R u122 Z3002 122)⟩,⟨⟨(R u79 Z344 79),Z4522,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5802 u102 102),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R Z2240 u108 108),Z6999,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3223⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u90 Z1435 90),Z6138,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2539 113),Z7245,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3489⟩,⟨⟨(R u79 Z750 79),(R Z5163 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6366 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R Z4190 u86 86),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨(R Z1070 u86 86),(R (R Z5505 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2084,Z6905,Z2084,Z2084⟩,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z426 1),Z4630,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R (R Z5848 u48 48) u112 112),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2345,(R (R Z7082 u24 24) u88 88),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z648 79),Z4989,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,Z6194,Z1497,Z1497⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z7318 u24 24) u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3540⟩,⟨⟨(R u79 Z790 79),(R (R Z5243 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,Z6412,Z1765,Z1765⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7553 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u86 86),(R (R Z5307 u48 48) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1896,Z6498,Z1896,Z1896⟩,⟨(R Z2884 u24 24),(R Z7671 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z262,(R Z4290 u86 86),Z262,Z262⟩,⟨(R Z1151 u24 24),Z5662,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2141,Z6942,Z2141,Z2141⟩,(R u63 Z3127 63)⟩,⟨⟨(R u90 Z488 90),Z4750,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1390,(R (R Z6046 u24 24) u88 88),Z1390,Z1390⟩,⟨(R (R Z2398 u102 102) u112 112),Z7146,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3318⟩,⟨⟨Z708,(R (R Z5053 u48 48) u112 112),Z708,Z708⟩,⟨(R u90 Z1533 90),Z6272,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2670 u36 36),Z7440,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4036 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R Z5360 u86 86),Z966,Z966⟩,⟨Z1932,Z6578,Z1932,Z1932⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7746,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4456 u48 48) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1259 u26 26),Z5736,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u122 Z2182 122),(R Z6975 u104 104),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R Z3200 u58 58)⟩,⟨⟨(R u15 Z518 15),(R (R Z4890 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1422 90),Z6096,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2527 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3418⟩,⟨⟨(R u15 Z728 15),Z5127,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z6336,Z1606,Z1606⟩,⟨Z2700,(R (R Z7510 u24 24) u88 88),Z2700,Z2700⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5399 u48 48) u86 86) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2024 u104 104),Z6666,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u122 (R u90 Z3006 90) 122)⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4548,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u90 Z1322 90),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2252 44),Z7010,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u68 Z599 68),Z4935,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1445,Z6154,Z1445,Z1445⟩,⟨(R u49 Z2544 49),(R Z7276 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3496⟩,⟨⟨(R u79 Z754 79),(R (R Z5187 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2767,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2767,Z2767⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,(R Z5599 u102 102),Z1075,Z1075⟩,⟨Z2107,(R Z6910 u104 104),Z2107,Z2107⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4658 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R (R Z5857 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2354,(R (R Z7087 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5008 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z6204,Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z7360,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5257,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),Z6420,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z7564 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1800 100),Z6444,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2841 127),Z7639,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4238 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1085,Z5607,Z1085,Z1085⟩,⟨Z2115,(R (R Z6918 u24 24) u88 88),Z2115,Z2115⟩,(R u44 Z3091 44)⟩,⟨⟨(R u65 Z452 65),(R (R Z4694 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R (R Z5870 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2365,(R (R Z7093 u24 24) u88 88),Z2365,Z2365⟩,(R u63 Z3268 63)⟩,⟨⟨Z688,(R Z5027 u102 102),Z688,Z688⟩,⟨Z1514,Z6228,Z1514,Z1514⟩,⟨(R u113 Z2623 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3911 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R (R Z5323 u48 48) u86 86) u112 112),Z940,Z940⟩,⟨(R Z1919 u102 102),Z6522,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7698 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z275,(R Z4304 u86 86),Z275,Z275⟩,⟨Z1171,(R Z5679 u102 102),Z1171,Z1171⟩,⟨(R u44 Z2151 44),(R (R Z6949 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3153 127)⟩,⟨⟨Z496,(R (R Z4790 u86 86) u102 102),Z496,Z496⟩,⟨Z1400,Z6058,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7177,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3378⟩,⟨⟨Z714,Z5062,Z714,Z714⟩,⟨(R u90 Z1545 90),(R (R Z6294 u24 24) u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u100 Z2679 100),(R (R Z7495 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R Z5371 u86 86),Z974,Z974⟩,⟨Z1937,Z6596,Z1937,Z1937⟩,⟨(R u113 Z2958 113),Z7764,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4470,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),(R Z5789 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2198 44),Z6986,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3212⟩,⟨⟨(R u79 Z545 79),Z4908,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1427,(R (R Z6116 u24 24) u88 88),Z1427,Z1427⟩,⟨(R u113 Z2532 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨(R u79 Z743 79),(R Z5139 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R (R Z6355 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),(R Z4156 u102 102),(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨Z1045,Z5436,Z1045,Z1045⟩,⟨Z2033,(R (R Z6887 u24 24) u88 88),Z2033,Z2033⟩,(R u122 Z3012 122)⟩,⟨⟨(R u68 Z380 68),(R Z4596 u102 102),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5821,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2317,Z7025,Z2317,Z2317⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z6172,Z1471,Z1471⟩,⟨(R u113 Z2568 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),(R (R Z5199 u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1733 u36 36),(R (R Z6388 u24 24) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2776,(R (R Z7542 u24 24) u88 88),Z2776,Z2776⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u26 26),(R Z5283 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6464,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u127 Z2850 127),Z7646,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5636,Z1095,Z1095⟩,⟨Z2133,(R (R Z6932 u24 24) u88 88),Z2133,Z2133⟩,Z3106⟩,⟨⟨(R Z480 u26 26),(R (R Z4714 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1376,Z6032,Z1376,Z1376⟩,⟨Z2380,Z7108,Z2380,Z2380⟩,(R u127 Z3291 127)⟩,⟨⟨Z692,Z5039,Z692,Z692⟩,⟨(R Z1521 u26 26),(R (R Z6240 u24 24) u88 88),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2634 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3986 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,(R Z5345 u86 86),Z950,Z950⟩,⟨Z1925,Z6546,Z1925,Z1925⟩,⟨Z2912,(R Z7715 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4354 u48 48) u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R (R (R Z5721 u48 48) u102 102) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,(R (R Z6953 u24 24) u88 88),Z2169,Z2169⟩,(R u127 Z3164 127)⟩,⟨⟨Z500,(R (R Z4855 u48 48) u112 112),Z500,Z500⟩,⟨Z1404,Z6072,Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R Z7195 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3394⟩,⟨⟨Z718,(R (R Z5079 u86 86) u102 102),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6303,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2686,(R (R Z7502 u24 24) u88 88),Z2686,Z2686⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4074,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z996 u4 4) u24 24),(R (R Z5384 u86 86) u102 102),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1941,Z6622,Z1941,Z1941⟩,⟨(R u122 Z2997 122),Z7813,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4500 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z5797 u102 102),Z1287,Z1287⟩,⟨(R Z2236 u108 108),(R Z6994 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u122 Z3220 122)⟩,⟨⟨(R u79 Z556 79),Z4920,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1432 90),Z6132,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2536 113),Z7236,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨(R u79 Z747 79),Z5147,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R (R Z6360 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2739 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),(R (R Z4176 u48 48) u112 112),(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1064,(R (R Z5484 u48 48) u112 112),Z1064,Z1064⟩,⟨(R Z2053 u36 36),Z6902,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u1 Z414 1),(R Z4612 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1331 90),(R (R Z5839 u48 48) u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2342,Z7043,Z2342,Z2342⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z645 79),Z4980,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,Z6184,Z1494,Z1494⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3531⟩,⟨⟨(R u79 Z785 79),Z5235,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1737,(R (R Z6396 u24 24) u88 88),Z1737,Z1737⟩,⟨(R Z2800 u102 102),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z889 u26 26),(R (R Z5299 u48 48) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1873,Z6488,Z1873,Z1873⟩,⟨Z2871,Z7663,Z2871,Z2871⟩⟩,⟨⟨Z244,(R (R Z4278 u86 86) u102 102),Z244,Z244⟩,⟨Z1129,(R Z5654 u102 102),Z1129,Z1129⟩,⟨(R u44 Z2137 44),Z6938,(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3115⟩,⟨⟨(R Z484 u26 26),Z4744,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1383,Z6042,Z1383,Z1383⟩,⟨(R (R Z2395 u102 102) u112 112),Z7122,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3297 127)⟩,⟨⟨Z705,(R (R Z5047 u48 48) u112 112),Z705,Z705⟩,⟨Z1529,Z6260,Z1529,Z1529⟩,⟨Z2647,Z7423,Z2647,Z2647⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R (R Z5354 u86 86) u102 102),Z961,Z961⟩,⟨Z1929,Z6562,Z1929,Z1929⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7741 u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z300,Z4440,Z300,Z300⟩,⟨Z1247,Z5725,Z1247,Z1247⟩,⟨(R u122 Z2179 122),Z6971,(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3186⟩,⟨⟨(R u90 Z505 90),(R (R Z4879 u48 48) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1414,Z6086,Z1414,Z1414⟩,⟨(R u49 Z2524 49),(R (R Z7204 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨Z722,Z5115,Z722,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6314,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2692 100),(R (R Z7506 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z5388 u86 86) u102 102),Z1005,Z1005⟩,⟨Z1977,(R Z6648 u104 104),Z1977,Z1977⟩,(R u122 Z3003 122)⟩,⟨⟨(R u79 Z346 79),Z4534,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1319 90),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2241,Z7001,Z2241,Z2241⟩,Z3227⟩,⟨⟨(R u44 Z581 44),(R Z4928 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1436 90),Z6140,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2540 113),Z7249,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3491⟩,⟨⟨(R u79 Z751 79),(R (R Z5174 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6368 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R (R Z7527 u24 24) u88 88),Z2750,Z2750⟩,Z3703⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),(R Z4192 u86 86),(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨(R Z1071 u86 86),Z5587,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2086,Z6907,Z2086,Z2086⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4634 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1335 90),(R (R Z5849 u48 48) u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2347,(R (R Z7083 u24 24) u88 88),Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z656 79),Z4991,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,Z6196,Z1499,Z1499⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7332,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3542⟩,⟨⟨(R u79 Z792 79),Z5245,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1783,Z6414,Z1783,Z1783⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7555 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5308 u48 48) u112 112),Z917,Z917⟩,⟨Z1912,Z6500,Z1912,Z1912⟩,⟨Z2886,Z7683,Z2886,Z2886⟩⟩,⟨⟨Z263,(R Z4294 u86 86),Z263,Z263⟩,⟨(R Z1153 u24 24),(R Z5673 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2143,Z6944,Z2143,Z2143⟩,(R u63 Z3128 63)⟩,⟨⟨Z489,(R (R Z4764 u48 48) u112 112),Z489,Z489⟩,⟨Z1392,(R (R Z6048 u24 24) u88 88),Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7154 u104 104),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3320⟩,⟨⟨Z709,Z5054,Z709,Z709⟩,⟨Z1536,Z6280,Z1536,Z1536⟩,⟨(R Z2671 u36 36),(R (R Z7489 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4042,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,(R Z5362 u86 86),Z967,Z967⟩,⟨Z1933,Z6580,Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R Z7750 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4460,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),(R (R Z5739 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2184 u108 108),Z6978,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3201⟩,⟨⟨(R u15 Z531 15),(R (R Z4894 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1423 90),Z6104,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩,⟨⟨(R u15 Z732 15),(R Z5129 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),Z6344,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2025 u104 104),Z6668,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u122 (R u90 Z3007 90) 122)⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4550,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨(R u44 Z2258 44),Z7012,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3240 63)⟩,⟨⟨(R u68 Z602 68),(R Z4939 u86 86),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1447,Z6156,Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3498⟩,⟨⟨(R u79 Z755 79),(R (R Z5188 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,(R (R Z7535 u24 24) u88 88),Z2768,Z2768⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4210,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,Z5601,Z1081,Z1081⟩,⟨Z2108,Z6911,Z2108,Z2108⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4660 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5858 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2355,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2355,Z2355⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z660 79),Z5010,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z6212,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z7381 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),Z6434,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),Z7582,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5279 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z6454,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z7640,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4240 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1086,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1086,Z1086⟩,⟨Z2116,Z6922,Z2116,Z2116⟩,(R Z3093 u58 58)⟩,⟨⟨Z455,(R (R Z4696 u48 48) u112 112),Z455,Z455⟩,⟨Z1369,(R (R Z5871 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2366,Z7097,Z2366,Z2366⟩,(R u63 Z3269 63)⟩,⟨⟨Z689,Z5029,Z689,Z689⟩,⟨Z1515,Z6235,Z1515,Z1515⟩,⟨(R u113 Z2624 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z5340 u86 86),Z941,Z941⟩,⟨(R Z1920 u102 102),Z6534,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7699,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z284,(R Z4306 u86 86),Z284,Z284⟩,⟨Z1174,Z5688,Z1174,Z1174⟩,⟨Z2154,(R (R Z6950 u24 24) u88 88),Z2154,Z2154⟩,(R u127 Z3154 127)⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1401,Z6062,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7188 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3380⟩,⟨⟨Z715,(R Z5064 u102 102),Z715,Z715⟩,⟨(R Z1550 u86 86),(R (R Z6296 u24 24) u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2680,(R (R Z7497 u24 24) u88 88),Z2680,Z2680⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,(R Z5372 u86 86),Z979,Z979⟩,⟨Z1938,(R Z6604 u104 104),Z1938,Z1938⟩,⟨(R u122 Z2992 122),Z7774,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4478 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),(R (R (R Z5792 u48 48) u102 102) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2229,Z6988,Z2229,Z2229⟩,(R u122 Z3214 122)⟩,⟨⟨(R u79 Z550 79),Z4910,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1429,Z6118,Z1429,Z1429⟩,⟨(R u113 Z2533 113),Z7215,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3458⟩,⟨⟨(R u79 Z744 79),(R (R Z5144 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R (R Z6356 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2732 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z4158,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨Z1046,Z5463,Z1046,Z1046⟩,⟨Z2034,Z6889,Z2034,Z2034⟩,Z3018⟩,⟨⟨(R u68 Z390 68),(R Z4602 u102 102),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u90 Z1328 90),(R (R Z5824 u48 48) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2318,Z7032,Z2318,Z2318⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z622 15),(R Z4950 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,Z6176,Z1478,Z1478⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z7308 u24 24) u88 88),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3521⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5204 u48 48) u86 86) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1734 u36 36),(R (R Z6390 u24 24) u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2778,(R (R Z7543 u24 24) u88 88),Z2778,Z2778⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z886 u26 26),(R (R Z5288 u48 48) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6478,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u127 Z2852 127),Z7648,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4262 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R (R Z5643 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2134,Z6933,Z2134,Z2134⟩,(R u122 Z3108 122)⟩,⟨⟨Z481,(R (R Z4716 u48 48) u112 112),Z481,Z481⟩,⟨Z1377,Z6034,Z1377,Z1377⟩,⟨Z2381,Z7112,Z2381,Z2381⟩,(R u127 Z3292 127)⟩,⟨⟨Z694,Z5040,Z694,Z694⟩,⟨(R Z1522 u26 26),Z6248,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2635 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z951,(R (R (R Z5348 u48 48) u86 86) u112 112),Z951,Z951⟩,⟨Z1926,Z6548,Z1926,Z1926⟩,⟨(R u49 Z2927 49),Z7728,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4356 u48 48) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5722 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u122 Z2170 122),(R (R Z6955 u24 24) u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u90 Z501 90),(R Z4869 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1411,(R Z6076 u104 104),Z1411,Z1411⟩,⟨(R u49 Z2514 49),Z7198,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3395⟩,⟨⟨Z719,(R (R (R Z5084 u48 48) u86 86) u112 112),Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6304,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2687 100),(R (R Z7503 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4080,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5385 u86 86) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,Z6624,Z1942,Z1942⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z7828 u104 104),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4518 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1315 90),(R (R (R Z5798 u48 48) u102 102) u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2237 u108 108),Z6995,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u122 Z3221 122)⟩,⟨⟨(R u79 Z557 79),(R Z4921 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),Z6134,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2537 113),(R Z7241 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R (R Z6362 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2743 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4178,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1065,(R (R Z5495 u48 48) u112 112),Z1065,Z1065⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z6903 u24 24) u88 88),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u1 Z415 1),(R Z4618 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R Z5843 u48 48) u112 112),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2343,(R (R Z7054 u24 24) u88 88),Z2343,Z2343⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z646 79),(R Z4982 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,Z6186,Z1495,Z1495⟩,⟨(R u113 Z2573 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3536⟩,⟨⟨(R u79 Z786 79),Z5236,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1752 100),Z6402,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2801 u86 86),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z904 90),Z5300,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1885,Z6494,Z1885,Z1885⟩,⟨(R Z2881 u24 24),Z7665,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,(R (R Z4280 u86 86) u102 102),Z247,Z247⟩,⟨Z1141,(R (R Z5659 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u44 Z2138 44),(R Z6939 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R Z3122 u108 108)⟩,⟨⟨(R Z485 u26 26),(R (R Z4747 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1388,Z6043,Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u112 112),Z7131,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨Z706,(R (R Z5051 u48 48) u112 112),Z706,Z706⟩,⟨Z1530,Z6264,Z1530,Z1530⟩,⟨Z2665,Z7432,Z2665,Z2665⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4030,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z964,(R Z5356 u86 86),Z964,Z964⟩,⟨Z1930,Z6564,Z1930,Z1930⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7742,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4450,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,(R (R Z5728 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2180,Z6972,Z2180,Z2180⟩,Z3192⟩,⟨⟨Z507,(R (R Z4885 u48 48) u112 112),Z507,Z507⟩,⟨(R Z1418 u26 26),Z6090,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3413⟩,⟨⟨Z723,Z5116,Z723,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6320,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2693 100),(R (R Z7508 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u68 Z1006 68),(R (R Z5389 u86 86) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1978,Z6660,Z1978,Z1978⟩,(R u122 (R u90 Z3004 90) 122)⟩,⟨⟨Z349,(R (R Z4538 u48 48) u112 112),Z349,Z349⟩,⟨(R u90 Z1320 90),(R Z5804 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2245 44),Z7007,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z586 u4 4),(R (R Z4933 u48 48) u112 112),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1438,(R Z6144 u104 104),Z1438,Z1438⟩,⟨Z2541,(R Z7250 u104 104),Z2541,Z2541⟩,Z3493⟩,⟨⟨(R u79 Z752 79),(R (R Z5179 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6370 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R (R Z7528 u24 24) u88 88),Z2753,Z2753⟩,Z3706⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4202,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R Z1072 u86 86),Z5591,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2095,Z6908,Z2095,Z2095⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4636 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5850,Z1341,Z1341⟩,⟨Z2348,(R (R Z7084 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z657 79),Z5001,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,Z6198,Z1500,Z1500⟩,⟨(R u113 Z2577 113),Z7350,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3553⟩,⟨⟨(R Z810 u112 112),Z5247,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1786 u36 36),Z6416,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7561 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R Z5309 u48 48) u112 112),Z922,Z922⟩,⟨Z1913,Z6504,Z1913,Z1913⟩,⟨Z2896,Z7688,Z2896,Z2896⟩⟩,⟨⟨Z264,(R (R (R Z4298 u48 48) u86 86) u112 112),Z264,Z264⟩,⟨(R Z1154 u24 24),(R (R (R Z5676 u48 48) u102 102) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R (R Z6946 u24 24) u88 88),Z2145,Z2145⟩,(R u63 Z3140 63)⟩,⟨⟨(R u90 Z491 90),Z4766,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1393,Z6050,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7159,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨Z711,Z5056,Z711,Z711⟩,⟨(R u90 Z1538 90),Z6283,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2672 u36 36),(R (R Z7490 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5364 u86 86) u102 102),Z969,Z969⟩,⟨Z1934,Z6586,Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R Z7752 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4464,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1262 90),(R (R Z5747 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2189,Z6980,Z2189,Z2189⟩,(R Z3203 u58 58)⟩,⟨⟨(R u79 Z539 79),(R (R Z4898 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1424 90),Z6108,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),(R (R Z7209 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨(R u15 Z735 15),(R (R Z5134 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R (R Z6350 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4142,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1018 u88 88),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2027 u104 104),Z6696,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u122 (R u90 Z3009 90) 122)⟩,⟨⟨(R Z377 u24 24),(R Z4590 u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R (R Z5813 u48 48) u102 102) u112 112),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z7014,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u68 Z605 68),(R Z4940 u86 86),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1452,Z6158,Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z7294,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u79 Z757 79),(R (R Z5189 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6378 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2769,(R (R Z7536 u24 24) u88 88),Z2769,Z2769⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4212,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1082,Z5602,Z1082,Z1082⟩,⟨Z2110,Z6913,Z2110,Z2110⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z447 65),Z4668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R (R Z5859 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2356,(R (R Z7089 u24 24) u88 88),Z2356,Z2356⟩,Z3264⟩,⟨⟨Z669,Z5011,Z669,Z669⟩,⟨Z1508,Z6220,Z1508,Z1508⟩,⟨(R u49 Z2610 49),(R (R Z7398 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5264 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1797 100),Z6436,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2834 127),Z7591,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26074 ok26074)
