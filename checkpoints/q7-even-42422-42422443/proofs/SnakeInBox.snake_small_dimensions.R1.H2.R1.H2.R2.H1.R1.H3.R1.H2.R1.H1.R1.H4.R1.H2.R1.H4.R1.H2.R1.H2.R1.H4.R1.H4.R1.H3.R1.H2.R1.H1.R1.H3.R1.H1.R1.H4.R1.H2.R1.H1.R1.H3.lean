import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s24676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 11274911784) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 1004417077119418404) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 7453331372673524531236) (lf 16040943823) (lf 16040943823))) (node (node (lf 92368171745412) (lf 123158389325868) (lf 92368171745412) (lf 92368171745412)) (node (lf 3020251173) (lf 138550143057966) (lf 3020251173) (lf 3020251173)) (node (lf 7852433429) (lf 945860937725395004) (lf 7852433429) (lf 7852433429)) (node (lf 16712130793) (lf 8117513262709334491216) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182981046450943836164) (lf 1008919579315667022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 954876376337989696) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 8560027915313891016712) (lf 68725987057741) (lf 68725987057741)) (lf 8658067553)) (node (node (lf 121506572230797) (lf 136347495497744) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704884297) (lf 860277698176778252) (lf 5704884297) (lf 5704884297)) (node (lf 827429) (lf 7674737324360576057356) (lf 827429) (lf 827429)) (lf 3350935))) (node (node (node (lf 1597579) (lf 13086818320) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 9298113868637915480104) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412361) (lf 1004413778718703654) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 9002956955159259398182) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143965709) (lf 1597512) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 116560715481146) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 1099000917913403462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8255135803)) (node (node (lf 1761431) (lf 1008892084880637968) (lf 1761431) (lf 1761431)) (node (lf 1531963) (lf 1008919572671742028) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 7674737322161552801800) (lf 139103053717661) (lf 139103053717661)) (lf 3227907)) (node (node (lf 270359) (lf 1135026961187029008) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 1004418175020449804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 6936714443421567451156) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 927848736091652124) (lf 11074084997) (lf 11074084997)) (node (lf 3825541129) (lf 16912449580) (lf 3825541129) (lf 3825541129)) (node (lf 101553901283135817486237712) (lf 945860936517435434) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13724936103172250681444) (lf 7674755362948341383224) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301723147) (lf 981891933633462330) (lf 5301723147) (lf 5301723147)) (node (lf 4362444817) (lf 16107044936) (lf 4362444817) (lf 4362444817)) (node (lf 2040033) (lf 1004423677276291154) (lf 2040033) (lf 2040033)) (lf 139105067245789)) (node (node (lf 12416458889) (lf 116553870049296) (lf 12416458889) (lf 12416458889)) (node (lf 1548349) (lf 122608834625599) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 6125057699778824273932) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 1564815) (lf 85767007830044) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 1004403881905946644) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 8117414150532183326740) (lf 136355549880550) (lf 136355549880550)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 963877533915988008) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 119852807847980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 133604958691475) (lf 1098983324385181746) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130775) (lf 7748542346939895201862) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 117660831105096) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 123159932829786) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 7453115184498247565320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 14698111115) (lf 15033171984) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 860290892048072712) (lf 138551150198940) (lf 138551150198940)) (node (lf 876579) (lf 7674611223571009454092) (lf 876579) (lf 876579)) (lf 3326245)) (node (node (lf 1351843) (lf 783718697226567720) (lf 1351843) (lf 1351843)) (node (lf 51132458688525) (lf 1099000914557960212) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 8560280123490093989908) (lf 16846250155) (lf 16846250155)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 1004423674189283364) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 8560136017098110894116) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 1008901980485582894) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206611) (lf 1044957721713770556) (lf 134705007206611) (lf 134705007206611)) (node (lf 17249018101) (lf 9003002015344788996178) (lf 17249018101) (lf 17249018101))) (node (node (lf 1243039678521843716) (lf 981901280086278228) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076653869361651925142) (lf 113254932774984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 7305676339897124077576) (lf 51132995575837) (lf 51132995575837)) (lf 8658034753)) (node (node (lf 121506840682637) (lf 123151745384464) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459212463857270788) (lf 860280996711710732) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7047274567) (lf 7748542315054057996300) (lf 7047274567) (lf 7047274567)) (lf 3178821))) (node (node (node (lf 872488965) (lf 117660831105040) (lf 872488965) (lf 872488965)) (node (lf 3825541159) (lf 95661806960684) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434513) (lf 990896932522786854) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 7674692304856976687146) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000833945388945089052676) (lf 14362894422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362461229) (lf 622656) (lf 4362461229) (lf 4362461229)) (node (lf 14430036119) (lf 1004423676739420234) (lf 14430036119) (lf 14430036119)) (lf 16980598971)) (node (node (lf 14429905047) (lf 11274616848) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 1135023662652096588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 7674755336560062316552) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178761)) (node (node (lf 1319067) (lf 85766202294300) (lf 1319067) (lf 1319067)) (node (lf 4899528713) (lf 1044957718492545036) (lf 4899528713) (lf 4899528713)) (node (lf 66527500754985) (lf 6936723450620822208532) (lf 66527500754985) (lf 66527500754985)) (lf 3490127))) (node (node (node (lf 738671712145571973) (lf 981891931620196380) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 101716168335525) (lf 123151745286188) (lf 101716168335525) (lf 101716168335525)) (node (lf 16107839694) (lf 1044940128319766570) (lf 16107839694) (lf 16107839694)) (node (lf 139104933028083) (lf 8560235107285029503032) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 13086851136) (lf 11745222791) (lf 11745222791)) (node (lf 7583834153) (lf 14362001484) (lf 7583834153) (lf 7583834153)) (node (lf 51133398278171) (lf 1044956072647655516) (lf 51133398278171) (lf 51133398278171)) (lf 141304224719069)) (node (node (lf 828750302433935496) (lf 11677319184) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064438813) (lf 1004379691844468744) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695200) (lf 7305649320498383061004) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 4362346525) (lf 954848888547278876) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694858) (lf 1004411578487455764) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136355549880488) (lf 7748524305053594992660) (lf 136355549880488) (lf 136355549880488)) (lf 3277149))) (node (node (node (lf 11208417415) (lf 1135014319756378152) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1008919572671741996) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 1004413779926663224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 8560235114981610897478) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 136352529055816) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 138553498501216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 6936642379230459625480) (lf 53332555817037) (lf 53332555817037)) (lf 2105535)) (node (node (lf 18143888187405) (lf 100060390408208) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 909832137216704520) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 7453313345080875483148) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 1351717) (lf 954855485616783400) (lf 1351717) (lf 1351717)) (node (lf 12249052440094493458444) (lf 1004396186398179364) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16913400042) (lf 6936723459416915230756) (lf 16913400042) (lf 16913400042)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 107213658325008) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 954855485616947240) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 1099000915631702052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194345) (lf 7674755351953225105444) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624254603) (lf 107214061240366) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 1080959575597350958) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 936857586962661446) (lf 14832803989) (lf 14832803989)) (lf 141303956185273)) (node (node (lf 14295474325) (lf 1080981571400237142) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023607) (lf 138546787221576) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 7674674271766769500168) (lf 139103322218715) (lf 139103322218715)) (lf 17249050865)) (node (node (lf 121508719730837) (lf 1008919572671741968) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834058006599) (lf 1004403881369075724) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 7748569336651822268428) (lf 16040927463) (lf 16040927463)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 136352529055760) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 12214255660) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192781) (lf 1098983323579875366) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846315731) (lf 8560181056392919564330) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771370446980) (lf 107214598045750) (lf 85771370446980) (lf 85771370446980)) (node (lf 3154452497) (lf 15033172032) (lf 3154452497) (lf 3154452497)) (node (lf 16711868629) (lf 1004418179583852624) (lf 16711868629) (lf 16711868629)) (lf 16846250171)) (node (node (lf 12416376969) (lf 927833887449874448) (lf 12416376969) (lf 12416376969)) (node (lf 103916399583387) (lf 1080987063388209228) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 8560280116893024223240) (lf 794719) (lf 794719)) (lf 3326217)) (node (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 5436416009) (lf 1004392886789505044) (lf 5436416009) (lf 5436416009)) (node (lf 108807751488355205487820840) (lf 9002776801278559600660) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 878297596123529256) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 116553870278700) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 1004411580500721714) (lf 1728595) (lf 1728595)) (node (lf 136355885498580) (lf 7748542341442337062972) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 9346855575561) (lf 119859854393408) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 16912449612) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1099005865245966440) (lf 121510733439179) (lf 121510733439179)) (lf 16980549821)) (node (node (lf 6107389979) (lf 954858784151683088) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 1004392885984198664) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101304993) (lf 8560027917512914272268) (lf 15101304993) (lf 15101304993)) (lf 3473695)) (node (node (lf 6510092321) (lf 7896134290838605381660) (lf 6510092321) (lf 6510092321)) (node (lf 981897982089117834) (lf 1004417076045676564) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 7748542319452104507412) (lf 7181262891) (lf 7181262891)) (lf 3440993))) (node (node (node (lf 40134925950983) (lf 10939334700) (lf 40134925950983) (lf 40134925950983)) (node (lf 90068884478223274941366282) (lf 1135023662652096556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 990896933730746424) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8117504252211544850506) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 117660831105100) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508531) (lf 8043735281518988918842) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605909) (lf 8559955857719852957704) (lf 68725718605909) (lf 68725718605909)) (lf 2056383)) (node (node (lf 51131384569877) (lf 116553870213136) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1004418174752014344) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 7305757406889440149516) (lf 1925283) (lf 1925283)) (lf 3309875)) (node (node (lf 10773348921001831055364) (lf 783718698434543656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 1004403882979688484) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 7305676355290286866468) (lf 1957999) (lf 1957999)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 1597456) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1008898681950765096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523156041) (lf 1004403883113906214) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248952529) (lf 7305739406784581795878) (lf 17248952529) (lf 17248952529))) (node (node (lf 13624369291) (lf 981891932828155950) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 116560447045686) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1004423676470984774) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 5838921751) (lf 1080987068958376032) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 1135030259721961544) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 7305757404690416893960) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 1080980466318344208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 909832137485139980) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 8117513225325939146764) (lf 16040911047) (lf 16040911047)) (lf 3162443))) (node (node (node (lf 172037) (lf 878301993364799516) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 622636) (lf 7046766629) (lf 7046766629)) (node (lf 53331750363153) (lf 860288695306485802) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 7674737348549831868472) (lf 2007157) (lf 2007157))) (node (node (lf 10470137988) (lf 1080971125167358006) (lf 10470137988) (lf 10470137988)) (node (lf 7583686673) (lf 622664) (lf 7583686673) (lf 7583686673)) (node (lf 2040023) (lf 1044957723055947856) (lf 2040023) (lf 2040023)) (lf 68727329235005)) (node (node (lf 1319061) (lf 360464) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029098) (lf 9298167939321234718810) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 7453151215494289850380) (lf 1843423) (lf 1843423)) (lf 3326221)) (node (node (lf 1826971) (lf 123155772080156) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 1004396185324437524) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 7305757411287486660628) (lf 136905372803303) (lf 136905372803303)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 107213658587176) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 138546787188780) (lf 128104447385737) (lf 128104447385737)) (node (lf 12470512453668972429395) (lf 1004418177570586674) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121147447) (lf 8560226102284798001212) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 138551552344128) (lf 5435957261) (lf 5435957261)) (node (lf 11289920813158002606098) (lf 119860995244116) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855819) (lf 6272523563778688778248) (lf 138003407855819) (lf 138003407855819)) (lf 1056879)) (node (node (lf 14698127515) (lf 12482723856) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 1004396184519131144) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 8560036924712169029644) (lf 876645) (lf 876645)) (lf 3195173)) (node (node (lf 303139) (lf 9298113862040845713436) (lf 303139) (lf 303139)) (node (lf 5436448843) (lf 1004423673115541524) (lf 5436448843) (lf 5436448843)) (node (lf 1925291) (lf 8560226080294565445652) (lf 1925291) (lf 1925291)) (lf 3162467))) (node (node (node (lf 9740205152082650513412) (lf 116561319460908) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053944579064422562) (lf 102266258800686) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 1099000916973879352) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 8560235117180634153034) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161436819) (lf 136352529055820) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 131948912115776) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 6789140484234552836104) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 86322065875085) (lf 113254932742160) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 1098983321566609416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 860261) (lf 8117414146134136815628) (lf 860261) (lf 860261)) (lf 3359035)) (node (node (lf 92370051022980) (lf 8855220874082240544808) (lf 92370051022980) (lf 92370051022980)) (node (lf 100949364644900102929432590) (lf 1004411579561197604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 6936777502612443775012) (lf 16175194347) (lf 16175194347)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 30239724199943) (lf 116559507521576) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405666967751) (lf 945860936114782244) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 7674692301558441803812) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 136350381572140) (lf 1138699) (lf 1138699)) (node (lf 4094009387) (lf 95662343979054) (lf 4094009387) (lf 4094009387)) (node (lf 14832804051) (lf 990896933999181884) (lf 14832804051) (lf 14832804051)) (node (lf 136905775456441) (lf 9002956978249003581520) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243039678521843730) (lf 1080977173353726030) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 135801968320663) (lf 963886874261880896) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 6789149491433807593480) (lf 53332555702301) (lf 53332555702301)) (lf 8658067521)) (node (node (lf 121508719730843) (lf 113254932774928) (lf 121508719730843) (lf 121508719730843)) (node (lf 6778691661) (lf 1004392886252634124) (lf 6778691661) (lf 6778691661)) (node (lf 1892455) (lf 8117459182130410602508) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 1597587) (lf 13086851088) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 9298167911833444024360) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434569) (lf 1004417077253636134) (lf 62127843434569) (lf 62127843434569)) (node (lf 7718199347) (lf 6936804527508742930474) (lf 7718199347) (lf 7718199347))) (node (node (lf 42334217707533) (lf 1597516) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 131953878499386) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 936859785985917002) (lf 14430134471) (lf 14430134471)) (lf 16980599027)) (node (node (lf 14429642899) (lf 1134992876326060048) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 963886874261880908) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 7748524298456525225992) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3260675)) (node (node (lf 270351) (lf 1080987063388209168) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 990896930777956364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 8117306064141126238228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 954870333855924252) (lf 10000375941) (lf 10000375941)) (node (lf 7046897705) (lf 4832362540) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353743) (lf 1004418177033715754) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724918087124272316500) (lf 8117477220718175928376) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 1008913531397734458) (lf 5301985295) (lf 5301985295)) (node (lf 7583834157) (lf 16912449608) (lf 7583834157) (lf 7583834157)) (node (lf 136354475983060) (lf 1044957723190165586) (lf 136354475983060) (lf 136354475983060)) (lf 16980599005)) (node (node (lf 1319049) (lf 123151745122320) (lf 1319049) (lf 1319049)) (node (lf 35738222026797) (lf 122609103093823) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555735073) (lf 6272631652368769122316) (lf 53332555735073) (lf 53332555735073)) (lf 3326229)) (node (node (lf 1826959) (lf 981870486714122268) (lf 1826959) (lf 1826959)) (node (lf 12175256455500821782538) (lf 860290892853379092) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1117024664621465768) (lf 8560136008302017871892) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 981891932425502760) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 123151745384492) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 133605361377491) (lf 1099000916571226162) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 8117477228414757322822) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 119859854393416) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 131956025983066) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 7674476113383164837896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 14698373275) (lf 16107044880) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198940) (lf 1004406080123928584) (lf 138551150198940) (lf 138551150198940)) (node (lf 13060808272824844976162) (lf 8560054939110678544396) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3162407)) (node (node (lf 1368227) (lf 11274649640) (lf 1368227) (lf 1368227)) (node (lf 6241787981) (lf 860278799299035172) (lf 6241787981) (lf 6241787981)) (node (lf 15772246187) (lf 9003001981259928535060) (lf 15772246187) (lf 15772246187)) (lf 3211625)))) (node (node (node (node (lf 9518673074317735018500) (lf 3506559) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 88859811120682653817520134) (lf 92363809095720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 1044940127917113380) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 9002857874867945439268) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 13087653934) (lf 9597722763) (lf 9597722763)) (node (lf 4094009381) (lf 1080959575597252654) (lf 4094009381) (lf 4094009381)) (node (lf 121510330785941) (lf 1098983325056270396) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114409) (lf 9003056058540317540434) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537312403) (lf 1080980471888609364) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 119852807848008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 7674611221371986198536) (lf 68725718556701) (lf 68725718556701)) (lf 8657969249)) (node (node (lf 121508719763613) (lf 131948912148496) (lf 121508719763613) (lf 121508719763613)) (node (lf 1459221259950292996) (lf 860285394758287372) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7047274535) (lf 8117477196528920117260) (lf 7047274535) (lf 7047274535)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 119859854393360) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 95662612267052) (lf 2751782921) (lf 2751782921)) (node (lf 53331750395977) (lf 1004423674323501094) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 8117414162626811232298) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017446539126980612) (lf 14631329882) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485265) (lf 14227767360) (lf 3154485265) (lf 3154485265)) (node (lf 16577650839) (lf 1044957722653294666) (lf 16577650839) (lf 16577650839)) (lf 16846315739)) (node (node (lf 10134659209) (lf 92363272028176) (lf 10134659209) (lf 10134659209)) (node (lf 103916399648939) (lf 1008923970718318668) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 8117504215927661133832) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211529)) (node (node (lf 1319063) (lf 85766739165212) (lf 1319063) (lf 1319063)) (node (lf 57729796874311) (lf 1098983321835044876) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273269289) (lf 7748380189865518874644) (lf 57731273269289) (lf 57731273269289)) (lf 3539279))) (node (node (node (lf 1105927) (lf 1080971123422527516) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 131948912050220) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429430990) (lf 1098983323848310826) (lf 131956429430990) (lf 131956429430990)) (node (lf 139104664576213) (lf 9002956965054864048184) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892706439) (lf 113262784528448) (lf 13892706439) (lf 13892706439)) (node (lf 7583637521) (lf 14630469708) (lf 7583637521) (lf 7583637521)) (node (lf 67626206978123) (lf 1044957723861254236) (lf 67626206978123) (lf 67626206978123)) (lf 17249050845)) (node (node (lf 1269787) (lf 95661806960656) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 860268901815189512) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095471648) (lf 7453223273088327909388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522845)) (node (node (lf 6509830173) (lf 981870486714155036) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 909832138022010900) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 8560181044298291658772) (lf 1925227) (lf 1925227)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 107214061027372) (lf 13355901063) (lf 13355901063)) (node (lf 32438747504683) (lf 981901273039798316) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 936853738202202168) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 9002956972751445442630) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 113262784528460) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 7305577260705321746440) (lf 68725987057755) (lf 68725987057755)) (lf 2056439)) (node (node (lf 51129505521677) (lf 954863182198259728) (lf 51129505521677) (lf 51129505521677)) (node (lf 516151) (lf 1004413776705437704) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 7674674273965792755724) (lf 1892515) (lf 1892515)) (lf 3211569)) (node (node (lf 10773096719422698307588) (lf 1008898681950535720) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 860285396368900132) (lf 1695823) (lf 1695823)) (node (lf 1966314) (lf 8560036937906308562980) (lf 1966314) (lf 1966314)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 13086588944) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 1080956277062369320) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125265038) (lf 860285396503117862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 8117504231320823922724) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476787339) (lf 107214061273134) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 8043735274921919152174) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 1004417079401119814) (lf 16443416725) (lf 16443416725)) (lf 17249018041)) (node (node (lf 954848892909928580) (lf 1008926176385433690) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 1008919572671742024) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 7748461248061741924360) (lf 123709890977949) (lf 123709890977949)) (lf 17249050849)) (node (node (lf 121508719730829) (lf 963886874261880848) (lf 121508719730829) (lf 121508719730829)) (node (lf 47834057990151) (lf 860290892316508172) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 8117504218126684389388) (lf 16577798375) (lf 16577798375)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 107212853051420) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 12482723884) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395921) (lf 1099000915765919782) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 7674755355251759988778) (lf 16846315699) (lf 16846315699))) (node (node (lf 9463480452) (lf 107214598144054) (lf 9463480452) (lf 9463480452)) (node (lf 7583686697) (lf 16107044928) (lf 7583686697) (lf 7583686697)) (node (lf 1761493) (lf 990906280049344592) (lf 1761493) (lf 1761493)) (lf 16846119099)) (node (node (lf 1237129) (lf 954855485616750608) (lf 1237129) (lf 1237129)) (node (lf 138001394393259) (lf 1135030259721961548) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 9003001974662858768392) (lf 778331) (lf 778331)) (lf 3244301)) (node (node (lf 1269911) (lf 10469507100) (lf 1269911) (lf 1269911)) (node (lf 7047028745) (lf 860278798225293332) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 6936804515414115024916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227987))) (node (node (node (lf 4764803079) (lf 878301994170105896) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 119852807815212) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 1004413779524010034) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908754132) (lf 8117477222917199183932) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 18143082815497) (lf 123158389325888) (lf 18143082815497) (lf 18143082815497)) (node (lf 32439284424723) (lf 116562057658446) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 1099005867393450088) (lf 138003542139091) (lf 138003542139091)) (lf 139104664395965)) (node (node (lf 10537361555) (lf 1008901980485435408) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 860278797419986952) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206689) (lf 9002749775282748817420) (lf 15101206689) (lf 15101206689)) (lf 3490079)) (node (node (lf 1319069) (lf 8043708243428550230044) (lf 1319069) (lf 1319069)) (node (lf 1053955576127045770) (lf 945860935041040404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958123) (lf 8117477200926966628372) (lf 1958123) (lf 1958123)) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 13086818348) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082649227) (lf 1008926169741606956) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820755) (lf 1004423675531460664) (lf 6241820755) (lf 6241820755)) (node (lf 66528440393833) (lf 8560226109981379395658) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 119859854393420) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 5100863552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 9002677715489687502856) (lf 51133398294557) (lf 51133398294557)) (lf 2023663)) (node (node (lf 51131384569869) (lf 123151745286160) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575929) (lf 990896930509520904) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 7453331359479384997900) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 10773348923200854310916) (lf 783718698971414568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435743043599) (lf 860290893927120932) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 7453250307880231714852) (lf 7584211023) (lf 7584211023)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 107214597963792) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 927833887450169384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412365) (lf 860290894061338662) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153054011731804368) (lf 8560118003799113007142) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624500363) (lf 1080971124630487086) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 12482773050) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 1044943978019749958) (lf 47834326425623) (lf 47834326425623)) (lf 8389615707)) (node (node (lf 1237139) (lf 85766202163216) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 954876376337989708) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 7674692286165279014920) (lf 139103322218709) (lf 139103322218709)) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 1135023662652096528) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575865442498) (lf 1004413776973873164) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 9002956940865608237068) (lf 16040911015) (lf 16040911015)) (lf 3244363))) (node (node (node (lf 303109) (lf 107212853215260) (lf 303109) (lf 303109)) (node (lf 31338833158153) (lf 14227767340) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843385361) (lf 860290894329774122) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329415253) (lf 7748524324844804292664) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171471) (lf 107214866481210) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 14227767368) (lf 4362444841) (lf 4362444841)) (node (lf 16711950549) (lf 1098992671106433104) (lf 16711950549) (lf 16711950549)) (lf 14020102025499227619420)) (node (node (lf 12416360585) (lf 4295327760) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029082) (lf 122605479125012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 7674512144379207122956) (lf 1827035) (lf 1827035)) (lf 3457297)) (node (node (lf 1237135) (lf 138548935098396) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 860285395295158292) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404841) (lf 7453331363877431509012) (lf 132506789404841) (lf 132506789404841)) (lf 3473751))) (node (node (node (lf 79187223900077411688054791) (lf 107213658619944) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 128105521160329) (lf 113254932774956) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470512451469814947858) (lf 990896933328093234) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986667575) (lf 9002956967253887303740) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 13086851144) (lf 5435957257) (lf 5435957257)) (node (lf 11289920815357025861650) (lf 123159530176596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675210) (lf 6789032397843495747592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007727)) (node (node (lf 12550627475) (lf 524304) (lf 12550627475) (lf 12550627475)) (node (lf 12685099164) (lf 860285394489851912) (lf 12685099164) (lf 12685099164)) (node (lf 876647) (lf 6789167508031340363788) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 319523) (lf 8265123215508996046876) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 1044940126843371540) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 9002947938064399990804) (lf 16040943819) (lf 16040943819)) (lf 3195235))) (node (node (node (lf 9740205152083120300036) (lf 117660831105068) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1053937981793255562) (lf 11677466670) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852499029) (lf 891817742196850748) (lf 7852499029) (lf 7852499029)) (node (lf 13872528070710259417144) (lf 9002956974950468698186) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7748434236364146507923) (lf 138551552344140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 136347495497792) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767885) (lf 6936714436824497684488) (lf 53332555767885) (lf 53332555767885)) (lf 1958079)) (node (node (lf 103914386186389) (lf 116553870278672) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 1099000913752653832) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8560136003903971360780) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 92370051022980) (lf 100066832859176) (lf 92370051022980) (lf 92370051022980)) (node (lf 100949364644899552838074382) (lf 909832139095752740) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 6936804524210208047140) (lf 16175194343) (lf 16175194343)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858267791) (lf 1004418176631062564) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7748479277853414228004) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 136352529055788) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 95662612414510) (lf 3020251149) (lf 3020251149)) (node (lf 16443416787) (lf 1004423675799896124) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 8560280156475442823248) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243039678052057092) (lf 1135020368882270286) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 981901273039798336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 8560036922513145774088) (lf 68725987057693) (lf 68725987057693)) (lf 8658034801)) (node (node (lf 88521223348365) (lf 116553870311440) (lf 88521223348365) (lf 88521223348365)) (node (lf 5704884229) (lf 860278797688422412) (lf 5704884229) (lf 5704884229)) (node (lf 7449944167) (lf 8560181039900245147660) (lf 7449944167) (lf 7449944167)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 113262784528400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 11677319212) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523123217) (lf 945860936248999974) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 7305757423382114566186) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 13826023502) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 138550948364346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 1004417079669555274) (lf 16577650899) (lf 16577650899)) (lf 16980599019)) (node (node (lf 12282159239) (lf 92361929850896) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487963) (lf 981901273039798348) (lf 33539064487963) (lf 33539064487963)) (node (lf 1008927827197329564) (lf 8117459179931387346952) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3285391)) (node (node (lf 221207) (lf 1135030259721961488) (lf 221207) (lf 221207)) (node (lf 5436416071) (lf 1004423672578670604) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 8560027921910960783380) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 11074117765) (lf 11074117765)) (node (lf 7046766601) (lf 5100797996) (lf 7046766601) (lf 7046766601)) (node (lf 131956429430990) (lf 990896932791222314) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936101522781798484) (lf 8117504242315940200504) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 1135014320964337722) (lf 11745222795) (lf 11745222795)) (node (lf 7583670289) (lf 13825065036) (lf 7583670289) (lf 7583670289)) (node (lf 1794139) (lf 1098993770618060882) (lf 1794139) (lf 1794139)) (lf 16980598973)) (node (node (lf 1515681) (lf 131948911886352) (lf 1515681) (lf 1515681)) (node (lf 35738222026781) (lf 122609640030271) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 6789140486433576091660) (lf 70925010313249) (lf 70925010313249)) (lf 3375389)) (node (node (lf 8191210140627507527822) (lf 1008892084880998428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094859710474) (lf 1004406080929234964) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131957033582760) (lf 9002857866071852417044) (lf 131957033582760) (lf 131957033582760)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 1008913530189774888) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 136347495530540) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 891817741928415288) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 8560226107782356140102) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570224147) (lf 123158389325896) (lf 5570224147) (lf 5570224147)) (node (lf 1089971177395601554) (lf 138553095848026) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 8117197971152999383048) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 1286173) (lf 16643981328) (lf 1286173) (lf 1286173)) (node (lf 16912982172) (lf 891817738707189768) (lf 16912982172) (lf 16912982172)) (node (lf 1925351) (lf 6936804511016068513804) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 1400995) (lf 92363272060968) (lf 1400995) (lf 1400995)) (node (lf 5436448781) (lf 1004393987374891044) (lf 5436448781) (lf 5436448781)) (node (lf 16980517099) (lf 9003056024455457079316) (lf 16980517099) (lf 16980517099)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 13086752803) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 92364077531176) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125297862) (lf 1044957720103157796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7674737337554715590692) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 878304193596047406) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 1135002771931004974) (lf 3020201997) (lf 3020201997)) (node (lf 134704470319253) (lf 909835989198389318) (lf 134704470319253) (lf 134704470319253)) (lf 16712114361)) (node (node (lf 117108525670547) (lf 1117009268907638868) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 123151745384520) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 8560054936911655288840) (lf 68725718491165) (lf 68725718491165)) (lf 8657838145)) (node (node (lf 103914386137229) (lf 954876376337989648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221260487163908) (lf 1004400582834143244) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7449927751) (lf 8560199054298754662412) (lf 7449927751) (lf 7449927751)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 123158389325840) (lf 2483101701) (lf 2483101701)) (node (lf 7046766631) (lf 1008901980485435436) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418185) (lf 1044940128051331110) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880275) (lf 8560136020396645777450) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017453136196747268) (lf 15033983072) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583686701) (lf 14362001472) (lf 7583686701) (lf 7583686701)) (node (lf 9076798001593970114710) (lf 1098989372571549770) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315707)) (node (node (lf 12416376981) (lf 92363808899088) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648923) (lf 1008926169741606988) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232471708) (lf 8560226073697495678984) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3227913)) (node (node (lf 1319055) (lf 1008892084880769052) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 1099000914021089292) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 9002758786880050085908) (lf 66528037642281) (lf 66528037642281)) (lf 3211601))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 5100863532) (lf 128104447402149) (lf 128104447402149)) (node (lf 131956429430990) (lf 860290894866645042) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135043461982863572) (lf 7674737350748855124028) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892968591) (lf 116561319460928) (lf 13892968591) (lf 13892968591)) (node (lf 7583834129) (lf 15033172044) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357961242) (lf 1098999268176199772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050813)) (node (node (lf 3959660571) (lf 95662343831568) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 1004384089891045384) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 7674584201973245181964) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3359007)) (node (node (lf 4362346513) (lf 1008892084881031196) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 1004413777510744084) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960523) (lf 9002902902068126203924) (lf 7449960523) (lf 7449960523)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 107214597963820) (lf 13356032135) (lf 13356032135)) (node (lf 32438747488267) (lf 1008922871206674476) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206032956583854226) (lf 1004417078461595704) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 8560280150977884684358) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 116553870311459) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 954863182198341686) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 7748299118475156291592) (lf 53332555816989) (lf 53332555816989)) (lf 2056431)) (node (node (lf 33537050976269) (lf 4832362512) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 936853734980976648) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 8117396131735627300876) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 10773348923201055662114) (lf 1080956277062205480) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535523139655) (lf 1004400584444756004) (lf 44535523139655) (lf 44535523139655)) (node (lf 2064618) (lf 6789167521225479897124) (lf 2064618) (lf 2064618)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 107214061027344) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 92364077596712) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 8560226089090658467876) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624270987) (lf 927848737299611694) (lf 13624270987) (lf 13624270987)) (node (lf 3154468903) (lf 12214337590) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206549) (lf 1004418178912763974) (lf 134705007206549) (lf 134705007206549)) (lf 16712016057)) (node (node (lf 1237015) (lf 1080983770423492698) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 981902372551442504) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766869) (lf 8560117987306438590472) (lf 139103053766869) (lf 139103053766869)) (lf 17249018097)) (node (node (lf 6936696433977169445004) (lf 981901273039798288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106405347334) (lf 891817738975625228) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638257863) (lf 8560226075896518934540) (lf 15638257863) (lf 15638257863)) (lf 3424585))) (node (node (node (lf 106501) (lf 878297595318222876) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 524332) (lf 3825541157) (lf 3825541157)) (node (lf 62127843418129) (lf 860285396771553322) (lf 62127843418129) (lf 62127843418129)) (node (lf 16309182643) (lf 8117504234619358806058) (lf 16309182643) (lf 16309182643))) (node (node (lf 10470137994) (lf 927848737836482614) (lf 10470137994) (lf 10470137994)) (node (lf 4362461201) (lf 16643981376) (lf 4362461201) (lf 4362461201)) (node (lf 16711950551) (lf 1004423677142073424) (lf 16711950551) (lf 16711950551)) (lf 9298289549712696230074)) (node (node (lf 1515671) (lf 1080956277062172688) (lf 1515671) (lf 1515671)) (node (lf 102816351084699) (lf 8265105228598277226574) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 6051198665889813790732) (lf 778327) (lf 778327)) (lf 3260685)) (node (node (lf 1269903) (lf 10469605404) (lf 1269903) (lf 1269903)) (node (lf 57729796874249) (lf 1004393986301149204) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 7748461254658811691028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 878304193193394216) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 123151745351724) (lf 101716168319113) (lf 101716168319113)) (node (lf 63228026216531) (lf 1004417078058942514) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105300) (lf 9002920938456868274236) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1140957193) (lf 131954482479168) (lf 1140957193) (lf 1140957193)) (node (lf 63225878470707) (lf 119860592590926) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 5460866824533992112136) (lf 138003542139083) (lf 138003542139083)) (lf 16980353213)) (node (node (lf 10537361547) (lf 1080959575597105168) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 1004393985495842824) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397716005126304) (lf 6272640659568023879692) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522847)) (node (node (lf 15100813469) (lf 8043735265026314502172) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173196812426) (lf 1004418175557320724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056427) (lf 9002920916466635718676) (lf 2056427) (lf 2056427)) (lf 3490145))) (node (node (node (lf 9740061023700435124228) (lf 13086851116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 1135030259721961516) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852433491) (lf 1044940129259290680) (lf 7852433491) (lf 7852433491)) (node (lf 70926621122665) (lf 9002947967751213940810) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 123158389325900) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 113254932742208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 6125057697579801018376) (lf 68725718605901) (lf 68725718605901)) (lf 2023647)) (node (node (lf 85837127663781805736280084) (lf 131948912050192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543137) (lf 1004423672310235144) (lf 4362543137) (lf 4362543137)) (node (lf 1089999768120737954) (lf 7674692288364302270476) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3506487)) (node (node (lf 92370051022980) (lf 783718699239850024) (lf 92370051022980) (lf 92370051022980)) (node (lf 100948774286038799349235726) (lf 1004406082002976804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960527) (lf 7674611236765148987428) (lf 7449960527) (lf 7449960527)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 107214866432016) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1080956277062467624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434573) (lf 891817740720455718) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 7674755353052736733222) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 1335360) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 12482838586) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672326) (lf 1044957722384859206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8389615675)) (node (node (lf 1237127) (lf 85766739034128) (lf 1237127) (lf 1237127)) (node (lf 16711622825) (lf 963883575726948428) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 8117414143935113560072) (lf 123709890928797) (lf 123709890928797)) (lf 3195139)) (node (node (lf 8117414155484147122316) (lf 1008923970718318608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 963883583311200390) (lf 936853735249412108) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 8560280119092047478796) (lf 16577781959) (lf 16577781959)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 107212853280796) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 16107044908) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192721) (lf 891817740988891178) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 8560181064089500958776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973575) (lf 107214866546746) (lf 1140973575) (lf 1140973575)) (node (lf 3020234769) (lf 14362001480) (lf 3020234769) (lf 3020234769)) (node (lf 1843413) (lf 1099000918584492112) (lf 1843413) (lf 1843413)) (lf 14020102025499227422780)) (node (node (lf 1220745) (lf 4832198672) (lf 1220745) (lf 1220745)) (node (lf 9224227824150619963546) (lf 122606552866852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 7748299120674179547148) (lf 1827031) (lf 1827031)) (lf 3178773)) (node (node (lf 1564823) (lf 85766739329052) (lf 1564823) (lf 1564823)) (node (lf 58829174317131) (lf 1004400583371014164) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915945) (lf 7674692292762348781588) (lf 136904835915945) (lf 136904835915945)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 927848736896958504) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 116553870311468) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12470512453668838203410) (lf 1044940128856637490) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16712130803) (lf 8560280145480326545468) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907356971112272592904) (lf 113262784528456) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 138552693194836) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 6936606350433440595976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974959)) (node (node (lf 14698111123) (lf 589840) (lf 14698111123) (lf 14698111123)) (node (lf 16912982202) (lf 860288693024784392) (lf 16912982202) (lf 16912982202)) (node (lf 942183) (lf 6936741460621285212172) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 352291) (lf 9298140883638609985564) (lf 352291) (lf 352291)) (node (lf 6241755211) (lf 1044957719029415956) (lf 6241755211) (lf 6241755211)) (node (lf 16040943787) (lf 8117513229723985657876) (lf 16040943787) (lf 16040943787)) (lf 3260771))) (node (node (node (lf 11342520455) (lf 119859854393388) (lf 11342520455) (lf 11342520455)) (node (lf 1053944578863022218) (lf 11677532206) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820693) (lf 1004411581171810364) (lf 6241820693) (lf 6241820693)) (node (lf 136905775554793) (lf 8560280153176907939914) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 954876383787122766) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 138546787188800) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 7305649318299359805448) (lf 68725987057749) (lf 68725987057749)) (lf 1827007)) (node (node (lf 121506572230805) (lf 123151745351696) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 860268902083624972) (lf 1663171) (lf 1663171)) (node (lf 958565) (lf 9002857861673805905932) (lf 958565) (lf 958565)) (lf 3522875)) (node (node (lf 11074289796) (lf 11274813480) (lf 11074289796) (lf 11074289796)) (node (lf 114912858300615) (lf 1004413778584485924) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 8560118002699601379364) (lf 16175194319) (lf 16175194319)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 88859811120685952419553314) (lf 119858042454056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717255) (lf 990896932388569124) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 8117414159328276348964) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 138551552344108) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 954858784151830574) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295916693) (lf 1044940129527726140) (lf 14295916693) (lf 14295916693)) (node (lf 141303956283625) (lf 9003002014245277368400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046450943836164) (lf 963886881576763476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1080980466318344256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 6936741458422261956616) (lf 68725718556749) (lf 68725718556749)) (lf 8658034785)) (node (node (lf 103914654638221) (lf 117653516156944) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221260487196744) (lf 1004393985764278284) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7986815079) (lf 7674755338759085572108) (lf 7986815079) (lf 7986815079)) (lf 3547567))) (node (node (node (lf 1089541) (lf 116561319460880) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 837765192095219756) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 1004418176765280294) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 7453331375972059414570) (lf 16846332147) (lf 16846332147))) (node (node (lf 80999653353768227677749252) (lf 14228676692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154485289) (lf 589888) (lf 3154485289) (lf 3154485289)) (node (lf 16577650887) (lf 1004418179181199434) (lf 16577650887) (lf 16577650887)) (lf 16980599003)) (node (node (lf 14429642887) (lf 783718697226534928) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1008922871206674508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 8560181037701221892104) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3457287)) (node (node (lf 86441664369572614215221262) (lf 10469343260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028807) (lf 1044940126306500620) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755017) (lf 9002749779680795328532) (lf 66527500755017) (lf 66527500755017)) (lf 3457359))) (node (node (node (lf 11074183301) (lf 981870486713819164) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 116553870213164) (lf 57728185999369) (lf 57728185999369)) (node (lf 15034097870) (lf 1004423674591936554) (lf 15034097870) (lf 15034097870)) (node (lf 13724936103172250566740) (lf 8560226100085774745656) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706443) (lf 13086818368) (lf 13892706443) (lf 13892706443)) (node (lf 4362412049) (lf 14227767372) (lf 4362412049) (lf 4362412049)) (node (lf 51133398278219) (lf 1099000918718709842) (lf 51133398278219) (lf 51133398278219)) (lf 17249050869)) (node (node (lf 1515657) (lf 138546786959376) (lf 1515657) (lf 1515657)) (node (lf 68723839311931) (lf 860264503768612872) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600452128) (lf 6936714439023520940044) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391773)) (node (node (lf 2214830097) (lf 1134992876326420508) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691929477130) (lf 891817739512496148) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136355080093864) (lf 7674737328758622568468) (lf 136355080093864) (lf 136355080093864)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 1080971124227833896) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962452104) (lf 138546787221548) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8929206034056162730178) (lf 1004411580903374904) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 8117513257211776352326) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 131954482479176) (lf 3422773267) (lf 3422773267)) (node (lf 1089973376418857106) (lf 131956428636256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817045) (lf 8559919828922833928200) (lf 53332555817045) (lf 53332555817045)) (lf 2105567)) (node (node (lf 51129237069837) (lf 16912449552) (lf 51129237069837) (lf 51129237069837)) (node (lf 532543) (lf 1004411577682149384) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 7305739392490930634764) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 1466531) (lf 92364077367336) (lf 1466531) (lf 1466531)) (node (lf 6241755149) (lf 860280998322323492) (lf 6241755149) (lf 6241755149)) (node (lf 16913400042) (lf 6789149506826970382372) (lf 16913400042) (lf 16913400042)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 107212852920336) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 927833887450071080) (lf 96218610196615) (lf 96218610196615)) (node (lf 8191291231262545068174) (lf 1098983323445657636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584161873) (lf 8560181053094384680996) (lf 7584161873) (lf 7584161873))) (node (node (lf 11476770955) (lf 107214061174830) (lf 11476770955) (lf 11476770955)) (node (lf 4094009357) (lf 1080959575597318190) (lf 4094009357) (lf 4094009357)) (node (lf 16443482325) (lf 1004413780866187334) (lf 16443482325) (lf 16443482325)) (lf 17249018089)) (node (node (lf 10537312389) (lf 1135023667417153620) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 131948912148552) (lf 35737953558569) (lf 35737953558569)) (node (lf 105180088500219139439820828) (lf 7305739390291907379208) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 17249050873)) (node (node (lf 121506572181645) (lf 963883575726948368) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221260487196676) (lf 860288693293219852) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 6912794663) (lf 9002920912068589207564) (lf 6912794663) (lf 6912794663)) (lf 3293509))) (node (node (node (lf 73733) (lf 131954482479120) (lf 73733) (lf 73733)) (node (lf 31338833174537) (lf 1080959575597105196) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388905489) (lf 1044957720237375526) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 7674737340853250474026) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771370446980) (lf 16107724912) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362461225) (lf 14630469696) (lf 4362461225) (lf 4362461225)) (node (lf 15101255893) (lf 1099000918181838922) (lf 15101255893) (lf 15101255893)) (lf 16846250203)) (node (node (lf 1237141) (lf 92364077334544) (lf 1237141) (lf 1237141)) (node (lf 138001394393267) (lf 1135026961187029068) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 9002956938666584981512) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 1564833) (lf 95667980976156) (lf 1564833) (lf 1564833)) (node (lf 7047094345) (lf 860277698713649172) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487820872) (lf 6936741465019331723284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244369))) (node (node (node (lf 1543577607) (lf 107213658357800) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335497) (lf 113254932742188) (lf 101716168335497) (lf 101716168335497)) (node (lf 16107962577) (lf 891817741525762098) (lf 16107962577) (lf 16107962577)) (node (lf 138555110105330) (lf 8560181066288524214332) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 927837190347636870) (lf 117660831105088) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11216124835161132335144) (lf 16107044940) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 104576584825608357357895706) (lf 1099000919389798492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980549853)) (node (node (lf 6107144219) (lf 95662612267024) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 860277697908342792) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305041) (lf 7748371178268217606156) (lf 15101305041) (lf 15101305041)) (lf 3440927)) (node (node (lf 6509830161) (lf 1134992876326453276) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212802) (lf 936853735786283028) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266891) (lf 7674755343157132083220) (lf 8255266891) (lf 8255266891)) (lf 3408225))) (node (node (node (lf 1122313) (lf 13086752812) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 1080980466318344236) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 1004418177973239864) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 7748569370736682729546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 116561319460940) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 1135007169977516086) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398294605) (lf 8117233999950018412552) (lf 51133398294605) (lf 51133398294605)) (lf 2056415)) (node (node (lf 51129237020685) (lf 5100797968) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1004417075240370184) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 8560117989505461846028) (lf 1925315) (lf 1925315)) (lf 3277107)) (node (node (lf 88255274378863047984037892) (lf 95668786282536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028331806791) (lf 860288694903832612) (lf 61028331806791) (lf 61028331806791)) (node (lf 2064624) (lf 6936741473815424745508) (lf 2064624) (lf 2064624)) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 1335312) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 927833887450136616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712209) (lf 860288695038050342) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 9003056033251550101540) (lf 16175145169) (lf 16175145169))) (node (node (lf 11476885643) (lf 954870335063883822) (lf 11476885643) (lf 11476885643)) (node (lf 7449468971) (lf 12214403126) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 990900782491205702) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445854497302812360888)) (node (node (lf 5838659603) (lf 1135026965952036954) (lf 5838659603) (lf 5838659603)) (node (lf 1405189058262908968) (lf 1080987063388209224) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 121510733455517) (lf 9002839845076273135624) (lf 121510733455517) (lf 121510733455517)) (lf 17248952545)) (node (node (lf 8117288054694580748428) (lf 1008922871206674448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504451858438) (lf 1004411577950584844) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257831) (lf 9002947933666353479692) (lf 15638257831) (lf 15638257831)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 589868) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192777) (lf 1004400584847409194) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 8560226092389193351210) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771370446980) (lf 954870335600754742) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834159) (lf 16912449600) (lf 7583834159) (lf 7583834159)) (node (lf 1843415) (lf 1044949475577888848) (lf 1843415) (lf 1843415)) (lf 2072701)) (node (node (lf 10805747849) (lf 95660598984720) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109995) (lf 9298167936022699835476) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 6936642381429482881036) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 1564827) (lf 119857237147676) (lf 1564827) (lf 1564827)) (node (lf 12101532530700077023240) (lf 860280997248581652) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751488355205353373736) (lf 9002839851673342902292) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408215))) (node (node (node (lf 4764917767) (lf 107213658521640) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160357) (lf 131948912115756) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033618214931) (lf 945860937054306354) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 8117504244514963456060) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 136352529055808) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 131955220676686) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733373595) (lf 6051162634893771505672) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345000124)) (node (node (lf 12550643867) (lf 12214255632) (lf 12550643867) (lf 12550643867)) (node (lf 11658900736126696652828) (lf 860280996443275272) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 843877) (lf 6936723446222775697420) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 1843361) (lf 8265096193911231774748) (lf 1843361) (lf 1843361)) (node (lf 8634058124478159274122) (lf 990896931314827284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925323) (lf 8117504222524730900500) (lf 1925323) (lf 1925323)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 113262784528428) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199679471754) (lf 100067235512366) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5704933397) (lf 1098983324787834936) (lf 5704933397) (lf 5704933397)) (node (lf 66528306077753) (lf 8117513259410799607882) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 131954482479180) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 116553870278720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 6272631650169745866760) (lf 51133398229021) (lf 51133398229021)) (lf 2023615)) (node (node (lf 85837127663781805736280076) (lf 5100863504) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8657575993) (lf 1044940126038065160) (lf 8657575993) (lf 8657575993)) (node (lf 7852597349) (lf 7748479264659274694668) (lf 7852597349) (lf 7852597349)) (lf 3277113)) (node (node (lf 11275640994) (lf 7822203205952626606120) (lf 11275640994) (lf 11275640994)) (node (lf 100949364644900102929465358) (lf 891817740586237988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 8560054952304818077732) (lf 7449731119) (lf 7449731119)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 13086752784) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 44535523155985) (lf 1004411579695415334) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679251) (lf 8117504232420335550502) (lf 7852679251) (lf 7852679251))) (node (node (lf 42334217674763) (lf 1597504) (lf 42334217674763) (lf 42334217674763)) (node (lf 855780147877691534) (lf 12482871354) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 1098987173548294214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8255266907)) (node (node (lf 1499287) (lf 954848888546885648) (lf 1499287) (lf 1499287)) (node (lf 136351858475176) (lf 981897974504865868) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 8560136001704948105224) (lf 139103322218653) (lf 139103322218653)) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 1008926169741606928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177349128326) (lf 945860934504169484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 9003001976861882023948) (lf 16577781927) (lf 16577781927)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 107212853313564) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 16643981356) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553901350691461298487368) (lf 936853737262678058) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 112434676557187077582389332) (lf 9002902921859335503928) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301739535) (lf 927848738104918074) (lf 5301739535) (lf 5301739535)) (node (lf 7583670313) (lf 15033172040) (lf 7583670313) (lf 7583670313)) (node (lf 2040021) (lf 990907379560972370) (lf 2040021) (lf 2040021)) (lf 16980599029)) (node (node (lf 1515669) (lf 5100634128) (lf 1515669) (lf 1515669)) (node (lf 9224227823600260169882) (lf 122606687084582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 9002677717688710758412) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 1826967) (lf 954848888547180572) (lf 1826967) (lf 1826967)) (node (lf 58829979623499) (lf 860288693830090772) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803241) (lf 7748479269057321205780) (lf 136905372803241) (lf 136905372803241)) (lf 3539287))) (node (node (node (lf 10134560903) (lf 954870334661230632) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 117653516156972) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361361107) (lf 1044957721042681906) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130791) (lf 7674755370644922777670) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 116561319460936) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 131955757547606) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 7305541231908302716936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138689183988937637950)) (node (node (lf 12550627467) (lf 622608) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 1004403881100640264) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 7305676342096147333132) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 417827) (lf 9298167905236374257692) (lf 417827) (lf 417827)) (node (lf 5167996941) (lf 1098983322371915796) (lf 5167996941) (lf 5167996941)) (node (lf 16846250187) (lf 9002956945263654748180) (lf 16846250187) (lf 16846250187)) (lf 3342691))) (node (node (node (lf 11342520453) (lf 123156241842220) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 116559910174766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 1004413780195098684) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130805) (lf 9003002010946742485066) (lf 16712130805) (lf 16712130805))) (node (node (lf 1243008891726479364) (lf 963883583041880142) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 131948912148544) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 7674584199774221926408) (lf 53332555767837) (lf 53332555767837)) (lf 9445859000902036996286)) (node (node (lf 103914386186381) (lf 131948912115728) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 1004384090159480844) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 7453376395475658784780) (lf 7852564517) (lf 7852564517)) (lf 3277117)) (node (node (lf 1368103) (lf 11274879016) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 936853736860024868) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 7305757420083579682852) (lf 16175194287) (lf 16175194287)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p24676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fec3d6476b8ff61daa3a9c7f90ea51c663fc87188f631fe43d846df900e1b7a3eec80b0dbd1f6e40486de8fb3200c36f45638fba158a3aac7db0ac51d4e3ec85628ea31f7c2b141a78ea6069a3a7c751034d1d363aa81a68e4f1d3c0d347238e9a069a02dc72700b5002e391800a8e431c84005471d8e3a002a38cc71900150c9e1b4832686530da419444cd8a66133224ec5350939127e29a849e894314d425043f58a6e0fd21fdc53707f50fe629b83f88a9314c42a445478a62151a7a7c53b1ead3d060e88f4e9d6314ec7584f3783c63cda796c1e51e813be61b68f2c9de70df47794eed8c6a3be2775c37d1dd53ba61be8eec9d6714ec7744ea386e23aca74ec36d1d450a8628c8e9c83eb011c0fa41f786e20a820f0c1e103ed105629f841484ef079413b427b83ca09ea13cc1e504f1136e29d84da87af0df41eb43d186fa0f421e7c37d079d103e29f840e881b14fc20644138a7e104a183c36f060d0c2e1b7830a88cf0dfc233433f86da0cfa19cc36d0671086e0f1821a842f078c10b421d83c6087213ec1e504f93a660498e9885c3079c17042e583ce0b92237c37f08dd11a61bf8468842b078c10a43a186f60e82256c53d09590c261b7830885d3079c17442e383ce0b8a173c1e705cd09fe0f2827e873f0dec1cf439b86f60e6a1cec37b07390f4e1be83d287ab0df41ea446d86fe11b2271c53b09c5137e29d84de89bb14ec26e44e18a7613822aac5390aa90e8e1bd83a29ea30c6c7a84f3586fe3cd278dc1e51e353b760f38edc9d870dbc7614f6b8bfe186a7b4c03907193d9e7a181069ecb038c7a24f638eea1ef63eb87bc8ee71fd43b94f618c863d7e1c6878f0fdd38860708f449b5736ac7104f5d8e821fba7adc59f0b2e1a5a7acc5e50ae93d5e0b08eb0874701b42d083a29eab032406280249ea715a400e82189ea30dbc331811f06113d3e298870d0a913d3615e82bf12e93d2e35385190dad11ae1bf846a9b5711d42408daa8f6f010405c417583920d140a6817483431c1c29a8f4908a61f043e188050ffe1f343db85490342127a3a5c7870e953d260a886a108a613322a6c5310a993d1e29e8539098533be2cb85c699cb17ec2fc8574860b0dbc08f83048fe71fd43f94cd59e8e33940b8817319a93396677816d19c9170e2cb85c29e8f33a466e816f1a393a266f184771d113d1601c81051e873c0c1c6446b8c6a11aa710cdad08ee388272dcbe108ee331a6e2cdc508ee396a235c0f908d53d061be85e30ae90cee1b6833a835306a40d981489e7f06c40df81489e7b3cc479dc1d30366066279ccf331e6f018410d4f358a7614f42334f338b3e166c37f42d983be0b62798c1d302913cbe1bf80ef08d53cb6354833a9dc31c447704f2b86fe11aa794c58900a616d403c8f278fca1cbe3e5872e9e4b047c1854f2386f616541cf4f2183c6165c10b433d86da0cf278fc36d0d520cf278ec15703353c6e2f1809b04f93c6628f844e854b0dc41524f178af216d278ac2a11e27181c30185749e230ecc2bc838c9e1f036406d8cda83fb07840fe478f8f961e3a75dc0e3006e11e475d8f0d9d6a04123a0c7cb0e8107f602281fc9e171b443274f098da63c1e24786549e0b0f9c0b78ec11db63c0e3c887438f021d0a35ac5650ace1ad274dc5a11d353c062cb8eee9dff3bbc38786fe9dfb0dec29f853d07453bee04482708edb1fe43b641fb83c2011c0fd42b385660b244a54ef981f211ba17ac36b05e91cae395878a9def00bc1c54ef5808a02e2779c09107a13bc63e787478ffe1d1a777c6a50d4615d20fcc4ed14c102e60f081f8816b02d400780b88433078c10c4eed81220f4a74dc1e31d35104629f80cd08213bae04883d49dd31aac22f84de9dcf175c2f54ee58f0a1f563eb87d49dc70db43588ee18bf21bfa76fc53b06da1acc37f4edd8c6a03e4172419f8c4a15d432f8650833b06740d4819e9db7120407081069db315ec0f84ed7844a07bc76ac0771da71d64395c7fb0e553b4602980789d9f1aa437f4ecd847e07ba765c71b0f113b2611c828103dd3b1e0c8852a9d8b0cc40e24ec38cda04a418447998f321fe43c44ec18afa00e4240838e9d7f185430886fe9d7b038c0834ebb8afe07ca75cc1cb034e15243a688050f993ade0838eb58eba1cfe3f4873e9d6717fc1524eb18d4e137a757c5c11d5b1a0434786fe9d570df42f1809b07a53a8e358833883eb078412481f48ec73a8c3b144118c121042151c37105453aa629f860908293a5e0f38e969d4f14fc20847938ff21e6238dc71b0f253a963c98ea38ff21f823d0c7eb0f411d9e3fc87668fc704840e2476f800216241ca471f8e3e1f8a392c7250edd1d963fd8764853f0dc414f47698eca1fec3b44ea18ff21d8a74fc1e103f91cee0778487022504763e987eb0e75046e08e811b00493a76353815909bd3a6e036821a9d33078c14c82769d2f03b431582e49c870f9c1ef8e429d2b078c00e856904392c5e0d681b5033507be0ec81ee911f078c2b382df0439108e21188d5103e0ae444744239d2a226c15a882e883b2c5c20e8423161a10f44bb4423886e108c5904b17962e2cc44c58439161d2c5e4c88b17086625fa4c8c42b085e10644c8441d885a10c420e8b129d2b0adc16688149d271ba43738e9180ca01a40e24e8f8086044a746c1d106f1) (q (ReplayFast.packedGroup 6 0x1f2c3af87410e5e1e3c03d83b3028e2d4a03dc36d06de0e341c58aa7152e2a74169807b1862120409f8bb280f70c340fd821f0c721a344b287090cb2051c09f867916a62ecc3fb807b01fe11f43a481cd01423e22806c18f1d1d402e3678654a01318a4803c6cf0ca540160cb835aa00326cc4d88347137530a60478276984b041475a87ca983b0eb42c48053072d16de01b8ffa85ef07ec10f81bd0df607040d78581007607c43af87590e821c7c8008bb302920bdc03e810508e2120423e8477186230a46128629200a19c426084b90d16119c61684d10b6e183478b8c1d073a113c7534f17874e162478b45b78b6e16c41d3858307423072802d001176600ec0fd821f0b0207c43af874120070bdc0828481186211dc612862908e21942800c1fb03d23ffe09e825c958329f415b8ac09ffb07ec10f836d06de0b8c1708edd1f7a18ac06f8c25176630c423c80370afe3fee78681f09fef190c502c7df0eb907ee0fd836f06e228127b1c2d90ee21d040824ec986da0dbc1708c17802202e2504cff5063d281654a89fb055e29da4f7c6d106b90bde1b6836f01be03841708c1283f727bc18681fb17c63fdc338813f0d2a051c25c8bb3185a2d4c01b857b047e200c502865b02320bdc7b184a093df305c7fb89ef097e3fec26084b9186207ec5f1836d06de120423a847b17663ef409e8c1316a60bbc178823b13fa28147648a089ff7280c1878aaa93df305c0fd8be31fee1a2c616823d13dd3fe623e84771d933b247a049ef93fa0dc44f782b5125107ee7fb81bd035e3fe40fd80b900821a340a44ff99fee30c40fd8bb309023fe434a8c2d028e12fc5a983b315753fe60fd81bd035e02e402081489fef0dbc4b2831f182e0c4418989fc9feb1ba437b813f0d2d3fce346831e9fe30dbc1b8806104293fbe1b4869d0fb13fb67b881ee88cb159c1cf84648c6707940f181f688cb1194256462f8c6618ba7f0c54f088d1eee01b81ea8f6b02840e381768f4f02fc3dd87b50f4e1f341fc86d91fc13fae016823b0afe3fa603c8ed303e13f9e028802f00f21cac1c44fe582c61acc26f4fe389d20eec20d8e709d271b9474982a49fc3073c21c854c85ef196c08c82f69fbf1d843a84ef19de2091411b8dfc9de3345411c8cf88a933bc42a440f7825212b2079c0f701e607124eec5010a0613a44ee49d98a02140c27d89d89fbb003400b80b69fb70db40ab81c49fb3055c19e4fd78d5a1ac42ba4fd58c1203342094fd3811e3f462ec827a9e3f0d6478f4fcf883610cc21589789f9b055c77c4fcb8c5619423bac1190cb6069c3ba82f4815f00f40574fc980a2082a7e3c11103313f162248fb78c123eda7e1ced708913f062f0827c9f7f1e9c3e94fbd81da0b827ddcf5505493ee61bf837d09b93ede06682a48f57104478d8ed68ef31d343d54327808602ba08ac3690ef21c8c193811505a20c22266c14f09993ece10681f7053e1bcc7d94fb5841a0a947d9c1bb06153b5e0668ed69f6302ac39c87909f5f1c7c3c54f8183aa3e027c9c36d1f253eb603584a90b3a0e827d5c56d0ca13ea60208e9e956b1ee43e84a3f8f861f3a4b2c965147e2ad27d3cf7107193ce63898f389f4b074c0ca4fa39a360ea47264fa19e9a1ed43e6854c9f3f0484256421384260b740124f9d82a605540124f9b82b607123d2c7c30f493c7e0ab8f1e821b054c08681989f3309340fd4f978cca1bfa7cac3bb0bee0fda7c9c6ad067618be31786fe9f23011c74f4f8f8b6a3e3638f87589f171ac419e4f89829a0d140bb4f878e463e163e685469f07011c0a44f818e2e15527bfc5d904f13df61468d608fc714f43f14a3f858228fa3cbc7970fa53dee12981489ef3043c08580249eef145c2614f75853e0a94301827c9ee707c47b8c7610f213dbe0dd8148899f1a841dd84ce9edb075c2aa4f578d66138a7a6c3910cb604642504ebb823e0c223a2c7c10e891e0e75d87829e93165c10c4f3983aa147c2aa4f2982b21382792c5f307ed3c562d083a09e23074c08881969e0b058c35984e09e031e143ea854c9de33bc40bb4efb9dca152a770c1771de2152a76dc391076d3b662ff82a29daf18241514ec98fa21ee424f4ebb8fd21af202fc05d00be071275cc1a70fb93a362be8f60901717fc0fb48098a623ae20d0c6570341201e1b78f24900b0dc478a4803875a3ca23ffc1e31e711ff60168ed68ff70aec7a647f98a663d223fac02f1e211a963528ee085670b2c15947f183c63c023f6c1d91d751fae01c8f048faf174477d47cb83b23b623e2c0391db51e1e2bd8ec885af077c16b41eb83b207aa138c1dd04e1152e298854a85ef0dac17b420b83b6082a103c1db040d08260ed820885e70dac17941f183b207c20f6c1d903d907ce0ec81f285b7077c16d436786ce3a321bcc36706f1133e29984ce87ef14dc1fb474d8f0e1d323bec7870ef9069e3eb81a68e931f5c3a447a98fae1ea23c0c7d70f891d863c087608e731e0439c47318f021cc239bc7cb0e6d016e3f5805a8f4f1fac3d347978fd61e5a3dcc7f50f711e563fa87948fd31ffc3fe47c38ffe1f0a3cfc7ff0f3d1f6640287d88e47201439147c1900a1f023dac8050f691e8e40287a28ef320143bc47df8fd21fb23e4c7e90f911dfe3f4877e8eef1fa43bb47af8fe21eba3cdc7f10f351cce3f887328f5b) (ReplayFast.packedGroup 6 0x165c10e8017001a3c8410f825104a609348018bef16ba31942c0803b07522afc0f7875f0e5e1e3c55d838d016230d463b848108f62efc0c78c70986b0dbc1b88f2104a2094c5ae824d17de00ec10f900318ca0ea42cb821d0096160455f81ef0ebe1cbc03b80db18d62dde3458ac18c2e170255fc28104ee30e210bc36f06e23c8412882530eb5085603d8215042d2af6123802f20292aee6328b8f00a640ea504c939144a0ad451a42159412085254bc5650bd9085610a82491d3e06f40d78f82842b0dbc1b88215001a02e213bc36d06de0dc413c8ffd04ed28261258ff0842f085c2bc85811815085e10b807a93c30dc4401c9e1056a27921c2c5650bcd0c3e30685b285ef175c77442f18d9e193210bd00306de408c10b8c0b17ee2fac1d382f7141219c45608bef098212e425f8aa7152e2ae455d8abd157e0bbc18782f1070a3fe44018baf027a2d3a560c68d1413400c5fb8c0b074e408c5f5836d06de0dc45048baf0926194432a85670ada1b4410e8bf3002e40c413f8be6941303847a2847108ee19443148c0285ef400c5fb8c0b074e408c5f58c0f1412259433b8bef027e0bda504d02317d6303c8018bf718160e9c7fa82f7987a2eba10bd0030dd21bdc10b82f71936327c01d8a090d2e30d45b2823f03e21d7c3c787f5090204fc5e34a09a006408c62789650cee319461a813f16ca2f1c1d98c3c85ef408c1b783711582334462e82f71412087c10a8ff1063e012c5bb8c751fd70ea47f54a09807607c43af87410e5e1e3c50483a916ee04f45ed8481196f03840824a09871a12045ed813d1da22dda17bcac119a2408c62e862100761ba437b86710d2e30d45bb80530752282410f81f10ebe1d74397878f0fbe01dc1c6864101b60354238847b09021adc65b8ba719922f6c0c782f6941333445048bdb187b12047104ac1874e2b0461a8c3d0ce2406c11f8ff2a03700ec81481f09fe70dbc26084b9097e04fc5538a97157e2af455d8b4b0cb604647fc4c3d874e00ec1b7831f043e07c43af872f0f1e0e347688b79090240ba560c3a70b1200ec37486f70d2e25945608c3d18f7014c81b4c3d96f219dc5ae4ac180763fc410f81f10eb21c7c2d9860d06e22b045534b5b8d2e193e33b8964842f40ac01b863920062d6c7f98c9b0c9e01bc11f83b303e21d7c3c787f516a611c423e8c3d192e40fc10b464f806e400c1b7837116ca406c7f88061186a087c10e8c6503e215942b3875d0eb21dfc38f8c7b0bce193c30686710b6131ee35b86d10d9e31ec81a8c969fe718e45ad80e1006e0dbc1b88ff3074e0ea45bb8ff100c230d410f821d18ea07c42b3875f0eba1d043c7877f205a1adc36886cf190e332481ac17106e60a2c1ab502d8de206dc3298471091e12141c781071992137c28684f715c93fce31c8b5b06de40d481c902d043e08f47f88ff316b940e601b836f06e22ddc7f88061043e08740f885670ebe1e3c1c6847108fa194c3678cc8a06b03840299039206a31d47a2847d199240fe346903d8d9e3c1a81ac03704763fa2815c63916b640ac81a83a9207240f45a98c48a07b0db481889ef190d40ee06a8076a0730ea4029803b206f08fc7f4503580de18e45ad803b2006326c5e3823f076607c43af878f0fea11c45a98c3d027e085e801836f06e240c463d86d10ca6099c2b38216a0630db41918a9ca057400c81b9031178e2d9461a902b18ca1b4481a8c7aa06f2f6c5bb8c35205631d43688c87206b0a2c819c373146940c6816821f047a3fc45ae902f827e2d2a816c3a7203600ec0ec86f1036e0dbc1b881f10eae1d7c3ac871b0f1e1c7c1c6838b1e2e11c433886550ca21b3c2b3861d0ada18a410e875309be012c00b8061072a0f541de8b68a0570dbc1b88061043a159c810c4930ca530d61278ff096b7408c8018c612042317461a821f047e3fc45ad4c35986a00ec81581ee986b0db45a98c35050e27bc626502b874e1d7c3ac878f0e3e0e3478b84710ce2194432a86290d9e315c2398c5a94130dbc50450298eb21c7c78b50279f4e07c2812d01903e1408e1b6836f06e20b8c170856700320872810c36d06de313c4d88c9ea03f153c227501d8e3e16ca80dd00306de0dc42c18589043a01845b25019805e0eb40298ed2a02f178c04d827ea02b1e443988078a02717441e25011859a0ae4542500f8e321d5c0f8500592de253c15b898a9f9f0fb44c14f8f8af63e3c3e54ed39da601e2589c0e1184925f67e789911626107c4be500386de0dc4800c5a100da08727fec565002e08727fbc5d71dd530c6043875f0e6e02b2616c3fd1d5530a62688eea9837128c609c06307412f8e30e845c97671b441b042e982ca1adc1b040f986da0dbc07c863505d12e161b6837118512d4e1b683711efd19e60828f5d0c8501ee33c807a8eb706f40d7814880f70db43ad835d0eb601ec5f181fd170a2ecc1b681af036e306c0ca816d200126c631582e28eb701ec5f181fd170a2ecc3fb8c1b02da06bc0db81950eb626ca3fbc1fd06da06bc0db86d520091d6e03d8be303fa0db40d781b718361d6c0ca89b10686269a3adc36d068a0d3c519467980f63e445f142f78a9e14b2169c7330eb507ee7fb81f080f70bdc0fd807b04b62d4c016821f0b0207c43af87410d2a04fc8018bb280f70bdc7fe8c1303f6087c616857b0076))) (q (ReplayFast.packedGroup 6 0x2dce3148b658d16194237ec48108ee03845a58581007601ec0ed86fb0382064c64b81f10eae2a3466286fd028e2de40288719011232b42688c291de614942b6854f08ce128c20946fd80f60dbc1b88c7705da1bf25a7c07b17ae2a345ef822108ea2f4c2c0803b00f607c45b287570ab6160c2c78793178e128c1cd83a107d6006423484c509a22f2c04483c881ff01ec113858b01fe2d3c5eb8b65151a2f7a5b2c581007601ec0ed862108ea07c45e987570ea6172c2e88c2917952d3e03d858b044e160401d847b08e62f7c5e98629169e2efc17681f10eae3a8414a8206969f1a3478540ff80f6089c2c0803b01c207c43af8741169e059407f4b4f86da0d6a5a5cb85176e11f42408c45151a312a174c36d0ebe1d743a087df020e0ba43224b4786e22bc65558a7f055228ea577c581007601ec1138f7315dd080e1368202953f175c77385ed0c2e1b5454f8bce95df16043fa8b4f1695080e2c0803b03b60804101900e8fef03ac3fb4a8d86da064c369835e8fef188c22e426f8e7603e43fb8b93007616046268bc313621d5c5c28c3b04de11dc23e84811902320c8048c8a84df01ec0ed836d06de0dc454c8aa114fe0b5413747f78e7606bc0db87f7032a0a1c578475186462e24070836f06e205c41a6834517461b3c5778a8d05aa081603d81db06da0dc410282030ea21c642e5808304fd2bc61b68a33146a0d144d34287850e2d4c5c447f78e7603e43fb4a9f87c62f5a54ec5d70bd929e615c820893632d9403d47f786da1fdc53c8bbb15420c8c4d84a798b0200ec1b68aa115560d0c1a281f30ebe1d0408447f78fee2eec2408c6108ee315c314847d200e316a3fbc7f7136211dc240847d14f12a4e3af874101fd2a061a38a3494f32e146258c412012311232ac68d0ca929de34a85c093632e145db47f786460db454f838115391cee07c8beb17021cec5f9807b06da0dc45c28be70fdf0c8c14a8a788e7703e45f587f717de2e041b6873b175e06341ad473b97021cec0708a770fde27bc6078621136127be1b689ee94ef0db43a08a7713de303a53bc36d0f8a05941ad49b18afa00e41b686450d6e0d840b28193020e301c39f878d071a0e3c1f183dd0bde2ffc5fd86170122175c60583d3074e26c2535c743020926c61fe8bf68e7726c4601847106da1cec603819306be1b4c6078481175e03bc74749b188ee04fc5d7473b88fa2ebc021818d0e7526be07080391ec51fde5f5807b05da0dbc1b88a9514ee0ad44ab46fd852a29da07ccb730fee03e45c0426b87fa3f8207cc0f906da0dbc1b882e11f7a0b8c00f856d0c5609fc5f389af06ba300c5d7847706da1bf41b8835b03260a8460384971fee2fec2638af1152609ac53549af86da15b41b8827f17ce300c5d7847700f62fcc14a836d06e229fc53c8a7b092e0d1c1a28a810a4226ba3fbc9b116e62ddc5b680f900f62d4c0fe8b9f171211d43fb8b8f1d92087c12a8257168e2e9c02887f50b160a543c48c8d9d4208223fbc36d191a1fdc1ae4c8d96a62e2403d837117260a541b98a7a96ef303c0fe8baa96e716046468b7716da32345be80f9173e00ec64b8b72993f05940844c9b802e02ca64bc22100f532361b6836f05c231d6008801f016531c636a85ec96ef26c45d54b7396e607c24d8c36d06de26c25b9c47901c63c325b6c36d06de3ef2137c20504de1d4a5b2c22103e12d8633b8642969f00ec03d82270f961d743ef86430cee051c5df4abf8022007c0584abb898e0f1a214c3b50b12014c2d9807708520e523bfc58907560d5e30785b284ef0aac1608a8a842f16242d9421581c60412089c1f11ee20e2a03dc07b06de0dc410a8f21049a094c55d8abf042e044c01d802f169d044e1b783710b2e087400c8017001a3c84129824d200609dc5fb8b4f181e0ea40898bf306e60d5c058818f15e60dbc1b88e9503c61bc40db8c0707ba2fec7fb85d709be18a42ba435786e62d3c638896c82272d3c089818d032231c45c08c0707ce257a089c493022509de2c0836f06e23c8410f81f10b2e087400b800d06ae0a34145828104ee2e2461d818d016d0d5e3af872f06de0dc42cb821d00963c8410f900306ae01e41d483b1193e2ddc64843578eba1dfc1b783710b2e087400c800d1e42094c8018b6516f22db45b0837309261a2c089865502ca1adc1ab4b6d8ebe1e3c5b6838d071611c4089818d03222d1c1f38b7296db0e945bb8b6c98d7153c0cc4abf86de0dc4790825104a62afc3ad4b699da21cac1c64abf95760dbc1b88597043a005c025800d1e42087c129824d20062afc5b4847b180e2dcc7f58c9696d315f45b4802f18d60e3462787910ec202cc0f88c7181aa2e02635c02f0afa0ea41d88bf7192e32440f8875f0f1e0e3c1ee8c6b19192da62be8b4f16ca2dcc01d81f10ebe1e3c1c6838f074a0f745b68b6918d7175c5aec6170bd52afe1b783710b2e087400c804b001a3c8410f8253049a400c55f8b5d031e12440894c4f805e313a5aec57d16ba2fdc5a78b81005e0ea406a8c4f871a1cac03b4b5d8afa00ec0f8875f0e5e1e3c1c68b5d16ca0e945b6854f0c2e113a55fc57d08e22afc0898191189e00ec0f8875f0e5e2d745a38b61051a40ca5aecb5d00f1313e5a78b8117e6035461ac37312b52d7603a83a901aa2e5255fc471031e044a55dc36f06e2) (q (ReplayFast.packedGroup 6 0x1e4462f8743196d11fe29e853b0e7a330c1bf8eed01de11a479a8bbb18be2f7406f80190ace18746698efd193a270c665847f172a32ac4c3853f0afa0f747a283911635270e29c853b0902148c29286b702ca15f43228f5d0f891cf639a8ba90a7214ec4e18cd30c3e1cf466585230a4a1adc0b2818f0afa11d45ee8039163a04224e1c8470e7a332a423c5390a762eb239ecb951956131c2398b95195614ec1ee8b248e6b2e54655853b0e6a263c66583e10e7a2eec66184c708e62c9239ec73d090a330a39ec98f0926332c5ca8cab098e02740dc8f1108e200d404389870a7a14ec29f8bdd02de038c42389d30202270c39e83910e323274025839c931f1b3c2478bd68fd71b3c29c853b092a148a39accd30e6a332c3f5898f01de330c23a8b9519563e44606857f00662eac5fdc3df071d2eae019857f01de330c30f85390a761e443c687610fbe07cc32282910d6e2eac644498f89221fae5c08bdd17f61fac4c74b81813a14e40d881b90a7614945c0819497f72e541ef8caa8fd714e429d816502da14a436a8c888e6b334c5ca8cab010e0f8401a87eb18062f740b780ad0e6a1cfc5fd4c03806a1fac669857d08f62e343c887611f2207cc60647eb99a61fac7c88c02980f159c17247eb8fd62f72601c28d18191fae23f816f172a32ac1f087eb1d82317c3c88ba50e863af46614bfb806205bc23f810897d70e3c7b8820297b714f429d853f07a20f3c00f856d08dd29ae535879097af14e429d852297a714ec29f809b0bc60f5a369c6d30a4d2f2e3698528978f1adc294498f88e21244241848f17ba330c66980391d82038c4c74bc38db2152a5dbcf9103fa065a5d2c53d0a762eba5cfc53d0a7614fc1cd839d0aca005c1eb4b9980763fb41c74b8d87ce0e3a595c105163b3d74322499d83fa30324c7cf030201261e29c853f130e111c65c49878a7214f429f8b1d133a261c20d898e963b14f429f8b2b084e10cc58e4b2b8a7214f429f8b35083e2caa5bec7330e592dde14a82088fcf2ea45be85790fce2dfc01c8bbf071a1e443a181050a7a14ec06f80e301c22e845c6863508dd1f9e5d48bc7173e2f0c0778ba1176e2df42bc8b990e621e443f3838d16ee11cc338900b17492eb63678522973f2f1c0778ba117522edc5be8579175a2f0c23a8b9e81df14f429d80ee978f2ea45db8b7d0af211c45e18b9f973e0e325e1c02f027a2d225dfc471090211dc5d68ba1177718a479a40ef81de11a25dbc21f047209145c187b716912ebe1bf8eec975706442934a798b6629e403b4b9f8f221cc45cc4b87970e2e5a5ccc53d0a7e04f45a48ed100f22e5c0288b8787462e1a5cac53b0a7e2e2e2eb83ce970314e429d86d50a452df629e853f07660e9c5a48b9716f3018c1ce4b778af214f429f8f17172e0e8c5c3858b0b6a0ecc1ce806316912dce359816306792d3e0368f1496971c447674b4786320c2a577cfaf0b652aee190827c953f01641044a8d8d2a171a53fc597041527be04383e115751d3e2af845c80b7016c3a7439788b6001c1cb476588a213943b249b18daa1d423f7c6a709b51d9626d84c707c22c923a8c5d90bd91c762ec85ea8dfb175c1e946558bc60f521e4cf8d03dd0ba60a2813503890b5e29181590a590b56291852d050f0564271427f800e01e2137c589075a014c1ca420b85f2086a103c58b1f9108163b2871c81ef19b407b4203807607ca100c22103dd03fe39d80f901fe11c401d85810402080c1028b8b16fa2e4c14380e103e61d5c3af87610eda1d0408381710ea22e8c16d84890c462e7a102c2050b0200ec238820b178626c407087570ebe1ec43a0878f020e0e3c2388485091e32041038c82841708142c0803b08e226c43af8741196e01ec1b6837105a908162c0803b177631344d8875f0e8209bc0b8827e8407160401d8471040a082c4d8875f0e8231345dd8471020a04245dd80e318ae05c4101420b88e201ec1b6837104162f0c16acb850fde2eda105c5810076038478689b0840b160401d8b8b16fa2e4c1438bab01c207cc31087570ebe1d743b687410fbe0b6c3e2834d0c89080607f84710e7603e44f7820517162df41008baa840b27bc238820b0ebe1d0401d836d040a327c1ad427f891e316a137c471020e038c2428c568417160401d89b0840f13dc3fb42018c420384100807a840b2e142c0803b17762edc5ef862115de2f6c102828103e508163af875d0f1e1f7c1c78645153e1adc2f78bcb0c2e0f645e742038906316a100c221006e15fc17481f081ff09bc39d80f900f600ec2c080ff17162df40708203171208045c782ed044607c43ab8ea10eda0b642ae861d0c46082c5cf804b00b22e541b6837109460e847958565003e09fa100c20108fa12045d18bab0da61952100c0f91716080c5c480e10b0200ec03d836d06de0dc454c8aa114fe0b5410081f10eae1d84102420381c2081c03d836d06de0dc454c8aa1040629fa103c0e10b0200ec23b847d09022e7c5d18bab0c52081c5c7826d8d1a3c22103c07b05da088c0f887571d421db43c982d905ae157c2ae8207041609b40258059172a128c1ce846707d6131426883c9173103fe5a380ff177611f42408c5b151a318207fcb47169603fc37e847d08f611cc5ed8bdf16e62f4a37ecb47169603fc5a7847709021bf46668cc9197e) (ReplayFast.packedGroup 6 0x14fc58440c180122e0423f8bc9009a2f341ef80350af214fc29e83a3176a02a4238838f0f161c7c1168735169a0144627844b01ae2f42026c53d0a7e0ecc1ce80631699002623f853d0a7e17440048bd9179a2f842bb803508f62e343c88731009a2f241d18735176a2d3402883b3046601e2026cbe117b211ec2bb8035171a1e243c983e1010e02740d881b9032e01341e385cf0b9a15842af83c30a7a14ec1d383f301a22c5423d8577006a2e343c4839301821c62068cbe117b211ec1f0853b08a2125c59240c1822e11ec2bb8035171a1e343e487df167614f4297853b17aa0dfc7768bbd01ce030432b86428183127c3df87b90e9a1f6c0b585450a1d0136054847b0aee00d45c6878d0fbe1e2438d8b3b0a7a14bc29d84c709962f541bf8eed177a077c310804d0ce619d43a985cd07821f743de80c1093a127c1d380570729030629c853d0a7e2cd427689d0815314f429f858b0b122ed41d18bc8809b188431f86b70d720d945e2400988ae174423f89b50af200d41f38009009a329c65784730c3e0e3c3c4804f0ea607647c88bfc809f14f429f858b0b1230841d18c8e809b0f9c01a847f0af226d429e853f009e331c026847b07661fd43c88731048a3b4464a83a31fce309a027c3e7006a11cc4f78799071d01364da8c408013115c2e8847f136a156c0048ca7198e021c2e685cf188226d406a83e708f6013401a8579071e1e4439c80d307661e2c38f8b450a5e02a40b38f91180a08fc58d8c4f0ce619d40278eb8809b0ecc2bc804d01a2313c11f82470466301463781f5184d00262af855b08ae17441f3803508fe15e42978473071e1e243c887b10e7223b45a18caf027a2dac1d980c10fee116422e8009000e03940748b1f0bea068c61081a701a6081c0688c4f047e091c5fe81f518d1081e3bc83f681a70f9c01a816b01a602a20d3c0d712ed068e1d987891d420f9c01a8233040e08243d98abd01861dd2060c3b307ce00d42bc8473071e1e2438d853d0a7e03041378c8f074630841198fe681830ecc5a183e70a5e297c2fa84c90d3e0f9c01a857908e60e3c3c687df0f221ce43c487b10e36157c275863f0ce619d43ec87dd0f9a1ea406083fb034e126c1cb40c1834603044ea854c834f1ea40d3854307ed297e29c8b0c872f157c2ad839693ab0f9c01a84ed084e02a2476c4570ba20f9c01a847f0af211cc1c787890f62157c263845d000e23b47c88c1113aa04f45bd49d58f221cc401a89d491db157c22b847307ce00d423f8579071e1e243d884c708ba001c3c687df11da04f452f8642963715e41d9823f0b69297e2bc838f0f221cc433b813f16be27561d9823f00f123b609e845707ce11fc263853b11da0ecc58548ed9f222d423d9c16b01a62df4054479b8a7a14fc61983a31941115e2e88457195211fc667803507be15dc238838f0f161c7c3cd8677027e31ca225c5390a7e16cc306844a8f3711fc3cd87650aee16d409e824516e91e6e1d989d488af00d466780ef1982187c23f85771952021c3cd847507be14f429d853f16462c9458d838f08ae0f0447687888e7b1b9c37a873c8f3707647c88c088ecb14f429f858b0b1230ac1d18c988ba311fc2e887b3181e1d943cd49d5827a2dd2476c79313aa0f123cdc3df006a11fc2bc8bbb1982021c29e853b0a7e1e6c5918b25163623b41c7845508ae0f043c489d58e321d4c025839318051e6e1ef8bbb19821e6c29e853b14c2114c52f479b9f2230241448291188e2f1c6424765981e1bbc3b289d5177600d42bc83e1010e14e429d813d16e20ecc1c587910e7230a4622879b015927561f0809d13a91d962398764988b0f840438bbb098e13cc6148579006a02b439c879107160ecc620c13d16e130a67c8828d1809303e5dd809d194e32a41f3847313ab14e40d881b90a762c9459384eb09da2ca44e486d103351ece5dd809d036206e429d8bd9179a065c5ea84c70f6611cc4ea47b3979a2f645dd8bd5098e0f8437787650a7214ec3cdc4ff1659174604e847f036206e4238849317b22f340cb83e1010e1e6c2bc8035171a1e243c88739015a05cc2e88bc48f37124c5e68c290f122f6404e81b10372065c62086d108e20d8c2428bd50f362ef4195828517711e6e26387f70f661e6c4f78559181e3a7c0138b8c985330a4620c28f178930a604e81b10372065c5e685d117b1303e1468bb0981b131c3fb45d18da21ec43c9847106c612145ea84c713de1fdc2e88bbd06562ee2601c5831dfa32625eec62b17af03b41734bc78da21d42101c58104052eb629d853f1de52c7e29d853f163d2eae29c853b0d9e14a25becb7d00ed2ea602c858f07292c7629c853f088d274e2348f350032159c77e49c382ca2f1a393c7b90e4d26d624380ee933b018c77e473d827e1a5c7a347358a7a14fc5bc447f8e7a11fc238873517522e546558493091e2f74665803907ba26d41c78581133926d623f873d090a330c5ca8cab091e332c263849317ba00e407184bf08e21e243c887b10e861174080861d02e23c2c644473d88fe1cf466584910e7a332c23f848317ba1cf46658b95195614fc66180e3136a0f647f08cb8936b00e4669847f08e229ac760473d89ca11fc5ca8cab0a7214ec1ee873d0222261e56689b509da2b2a39eccd308e214f429d8bdd092e00e4760837f1dda)))) (q (q (ReplayFast.packedGroup 6 0x4fc1338a0282d302a42878477009a132411f80bd005a3092054c0a907561e6a054c53d0a760dfc77680a902d2120402684c9047e00b458941698b4a26d4187416786b21b5a077c5a50012123418785390a7a14ec29f847101de143c0b383a308e6151464c41678b4a0c3c23880ef0a1e002424685390a7611cc2a28c2a817b038c07080bd0a1e18d4054405b9d6a157a026c73509361cd40b38c7d0c1e1b9c20b85a50df2186c60f805b009a159403c855d17f215ec0b482390516123422e8c8f041607cc187420b83b214f429d853f077e143c56b8adf15c607b41e084551fbd059e39a860f0dce105c2d286f90c36016c02685650a76082c004830f091a0efc0b3845d0a1e326464784c715c5082e39a8c1f0aba2fe437384170b4a1be430d81f3806e183c03c85390a7e2b5c57384210b0905a602685670b4a15ec00480bd006e0a440b68a9303e502f629e853b01be038c237850e815f0634193405b8f361b9c37a85a5028e2d6c24a404d933a307c026855d17f1013602d80a90416125411e857b174a143c4ce85a5007607c43af878f009a123400480ad172a323a026c03b0af6267429c853b0a7e01347798c8f07b2111c649404d80b602a45d2850f071e0e2c23b813d009902b623b8bfa80b7267460f806100de169c03c86f9038606fc29786f503be0b440a384950612086c10e821f04962fe4151857b17a6323c2c3879b015e038401b81f10eae1d7c3b687370756143c311875305b20b6c2d482ef091a0a340438719077a02b4055814d02d202f402d45a9811e1db40ef875305b6172c55d40af983e092c5fc857b043e0b440ef80790b4a0024187848d077e023c28786230b52063405745a9811e1bbc0dc8c7d06760a2c0f687570ea6172c13e4587892a1b9c37a85a50c722d6a2c2c57b047212247c681f084172674105455d84961eda054c53d0a7e02a2179c7270941084e03784ca83f708fc0f840798b12162c109807908e2035e24084770f362eec2874079842616242c585570a7a14fc17980790746388460a8ba51eca143a03cc2130072155c03c85890b1607ec3cd868d05e60e343c887610f121db42ae8583183e16147108c510c560b944b280190b52086c0f8824901ad161617582f918a2038416c42f38b12162c179807883f716242c5807903f60bce1d98147099107ee109803903f6035c2c4858b00f2161c2c285570aba160c29e853f1ec219d42d482f30736307a179c039071a1e343ef8645061a169c29e852f0a7e0e8c12485ab0fb61dcc7108c5105e60be44fd45ab849214ec34d8a068b4f14f429f8b4107462cfa0fdc5570aba07ea109c0790b4a084a0fdc1fb1ec20e342d48f7283f7155c2ae85a70b5607ea2b0ca0503e1082e60f824f00c2082a2afc037020915160c78524815331441d18c1480f302a426580788a1f14f429f8c270746325203cc50f0b16162424a80a90992091c03c85570b4a0f1c18780d71d2e00b417581f10eba1ddc18b85a7009d143e2c58589092a1b9c37a85a516b61e6a265c0fd1e7d02a603c8ba50b121cd464a813d015211dc26580e30aae14e429f81050e7e1e341c6844701cd132e265803701ad132e2d28039078d01e62c585890b0606fc37a830900f202a42658c1f0a1e00dc01580d716ce150e1258f368997160c265450f80f202a40df86f5061216242c585830dce169479f8735183e314479b821f0496035c58984711e8e1a5c5dd8477192901e60df86f50612162c2c484950aae160c2d280fd078e035c11e813d099200b40f8875f0e5e132c60f8079076a126a03cc0790096099c10d44cb8a7a14fc1cd44c98a7a14fc5b383a316a9126e58e8c92892b14f429f8c6707463062246c53d0a7e2e1a245c05100f20824750872888b315b42f643f38076409a109c13f061d035e29e853f01ad013e18783c7001211fc29d83bf009e30145c18ff70fd62ff4604857907ba11cc1c387890f6230345f68bdd0426116437781b91fa60cf436883f288b33a5c17c86f903860a92109c30f1d2e18ac5ee81e700120f1c5c1804308fe1be437781bf03721bd45f8830b08b22fd419e85d9011e09ec1098fb504860dcc42b44598da24082027c4590ce20c3c004847f0a761f9c7fb8239007615ec0f8875f0eb21e3c38f838b0b6a013c3f583dd0ec912160288fe888b30c3c29c853d0926130a1dfc48d01dd0c3e1e3800908fe2dfc5d8804d08b215ec026803b077e1e2c38f87910ec20c3c3c38bb8877f14ec7fb8bcd07160e341ee8471108e2f621dec53b0a7e0efc1de8ad488b32c745f0845908fe0f1c5d8857b03b202a45e884850eaa1c7c244c57b04720d5a187c57b0152176411c830f0bd5121637c86e70b96186c2f5445d8a7614fc04883d688b314f429d861f0c422f545d78bbc88af063c29c853b092214921fdc0090fcd0fce0c6836487c30b9419f43c7801207f43f343ab890a2eea1cbc4891775030602887fc809b01341d38bc880132e5400480c109221fac39e4393806615ec146823903dd081e1f68ba883eb0ecc77b41a78b1601441198208834715ec766416b8af607ba074c57901d1059e0c885390a76125436941178bb209f2074c38b01cf0ecc1d383af19261cd45b740e5891603ba06bc58b0b12034e5f283a317f103461d3838c81832f340608b1d08fe2f441ed83ed0756) (q (ReplayFast.packedGroup 6 0x1d3e047829e8e6f074439b469b8d3624e23a6c52101691ce67a08ee506cd1cde3868f0106cd1cae79380768e4f1c9c15c82b712751c9e51482cd126d1c960c980b48abf08342af467b8cb219ea35cc02f0d711c660318f228ddf0b0415e8a128da71b4c49d82c912491b4e16582cd13c91ae603b872b1ded1a7e04780b28d370b3451a467581e20b92339ca41150228ca321c03d016518fe1d38d7087ff0ffc774463980c60e7a31acaef071517461638a4a8b9f01443c487910f163a84398871f14f1173615c85b28b6b15dc5b0410189ce0402056c039015916ae21287a68b533fc43ff443b8b2210ea0f9c58103e507ee2bd81fa8b4f00d45fd404f8af2013a2c3c36d1695161601a8b8c8ac7032474940c381863e52267c151099d14be2c0852e834700b40d1455f823e2d1a0eec1dd0fad0d9e38683668a8703f41e342a18a760a82069c0d3185d14be01d838a89af0a2c1408e2c89930a2c1408e28898f0d7424dc36502ae0cfa0fac57903e91256778823504863402249c4d107a912362c885930dfd1196047808b054511762a58fbf07f111560ac84de889701ac1ce41ab836606ac0cb41238032048c232443b8ba615d221bc599073d10b603381c4885326442148989084a2c82214c4390842260a1fac3f5087210dc215898a87eb0fd44d1842d13110fd621d842f16610f5e1208ef0878302fc21383f4877f0b141668a42875711ec2408de0864f0c9c1d883aa877b0e9c1d78e0c87570ecc1d48e64864f0c9c69683a71a410c9e1d783a51a4d0b6e12c87b6852318bc173421383c60dec2d08eee8417026426b83d483e700ec5f541e9811e09f2080c7f9147e151a06bc1c91f11013e1d38f68806300dc75b81f0805701342d28579074e07a410580d70056013c11e810117ea2e0c004803102da02f40718f668203091c02683a70af2034c2d283c7017a00e40718100809f00ac10581e9009a0e9c2bc80d30b4a013c1e380bd0072038c1098101871a1e443a1855d16c60a445a4404f8056082c0f4804d0af216940f98009009e2e0c080803b204907ce02683a70af202f401c80e3071a1e443a1876103e20b6a027c5a5074500ae0f485a5064e00ac0278101074600ac193820b03d201341d38579017a00e4071838d0f221d0c3b081f103e50e8e09e830e809f01341d385a5009e084e017804d074e15e405e8b68820301341d385790b4a2d245a880090062084a015c327041607a402683a70af2034c03c85a5078e157405e803901c60e343c8878b0e861cc438f8ed10b6a2d243388f09005605bc08043278486035a0f9c1010a7214ec0b28bcb170605bc60440d78416169406b813f061e038c0f942ef8af23d1216dcb8305222fd206bc0d701a60b6c5f8855d048a2d7a16dc23901af07a402683a70af2169406b803b05b62e4400480bd071a1e443b0839285b7035c01d804d074e15e42d2813f061e084e05e902681af07a402683a70af2034c2d280d717060f1c2ae80bd00722da45a440d781a6035c5f882130aba2d7a148c16d020d084e2d282130011035e02683a70af216940048031017a0e343c887310522051c06b429181a609240f0420b83d201341d385790756034c2d28ba1001200c405e838d0f221cc43b0820b072630142ae8ed116e1082e1d5820b04723012105c55d048a2dc20f4c04d075607a410580bd00720a441d38579071a1e2c38f80790a7214fc12185b30efe18342228cb0852301340f4820b007202f41d58c6f0522051c5b84291874e15e41c6878b0e3e1e4439887890e3601e41228429089632c2105c5790b4a0f1c18789b5027e3014637803b047a07c480c8c4083d301341d385a5009e01341d381fd041607a44c78c0883d314ec7fb81e917f9082e0fe8239007201341d38579017a0e343c5871f0f221d843a187890f6201e42da86710a763fdc071810703e205945fe8bab1812082c2638be31e15082e604817117e9035e7688b5081a701342d280d7061e26d461380d304160e9c027420b88ea30ca069c5a501ae0c3c1e38be50af6013409f8c19047a0e9c069902683e715e405e804d074e3d1206bc0bd009a0e9c2bc80d683d314ec26383dd161503be263874f13dd035e7a2853d0a76038c0708c27175e3052069c03900760f1c5f240bd81a602f402680d708e22eec01b857b08ee0e9c63d8b7081af11c40698bbb017a15ec02685390a7a11dc0a38c6f047a035a069c0bd006e15ec0ec847101fa013403c85390a7a14ec29f8481074e396c619837f1dda11a479a8c6301be007c00c85670c3a15b41eb8caf01a60b64175821b043e035e077901a81a71dc4392878f0ac60ef41c540bd817a034c2408c1081a711c407e853d0a76034c2408e5b1866092460b846881a711c407e81bf0a7a1bd429d84811cb630cc1bf8eed1e6a3cfc18485670a8502f623b84711776301461380bd0aba132a05ec471177611f4660868d201500ae5ba802b1da101362bc804c81531b541b2404d815211c402640a98b4a02a406983c701ae013602684c90766169405480d3078e02f47a241698a7a14ec4e940ef8ce2130a069c53d0a7e034a054c16901de1e6c054850f009a1324016823f0af6169439e830f017a11e47fd4169809a1324016857b03f611c402684c90ebe1e3c3fa40ef809a132411f85a502d20c3c07781e90926) (ReplayFast.packedGroup 6 0x522537cb471bb100de01b8a9303e128f66e4847d1ccd1a6e34d8a3c9333159c2e047e793321f9c16682c114dd26664cc8970877f1e1c49e83bf14ad26664cc82c312811f9e52387e7160d2b0e553835115851e5e3cb8ab3058a256a3cbc2c30f2d21c643888730049305e2b38ae280cf0e840338ea6981f018c0404c0d8bbe0f3a604c5d50bd1300e2dc8eee97f716ec777402b805611fa5fac5bf02131c5430d41038b0211dc07185b6800704240018102968f0e9c6e34a4f949e2d1c1d28e3c8343139c0d04beb8c2621ea091c665024507ee01681fa94671a9c51949918cda26423d9c5a10f650ffe2ed83fe97c70d647e64be1880610da2c8c6110b212456488891508a6242a5eec063086d2f661d283af1c9d101e2cc84070c710866030821897a70f746c34bcb9c0a11d470541138b0200ec0894bc79a9a0f646a54bc59d1611dc6f246478afa00e42408f5f0c8d2ef61d98cda9777337c1d38ce6977302248094bb59ee2080a525c3df1c0128fe7a786fc942f36ac1128a168f5328fc52587a89753080c2c0803b1f4d2e862be8f64971b038c2be84751e892c4e11b8b12970f36dc23a8db4848f038c23b8f448467080c7b8852e845f11d47464223845e088c6808cf5046233e2111c233047a088c6824233970e3452117c233048e08bc11d8dea84672e346f382331bf92e3611f82251c3508662cd8218970f089c6814b81805e3a325bec48108ee392a5b4cb6919da11d46794b69890211dc6974a198c3e191250bcdab0466385c2408da48837285c20d8a1896c33e7c2614a07940e34341d78d0a940f0ec45034b5b96b6347c1d78d1a96b70ecc1d88e5892930a6c4a44b55805a3b540f84b4b807212047464b47875e293a5a2c4751bb904762c0811c96870ea46c24b419a0e0ec4714479f8a960fa43cf87ce94fb2a9c15a8a7c967f117c2964b3b87be390256bc1cf15ad2cd6412841b10452b5e0508ad696630ad444f4b2d9ad603546884b25859a0ae421a8a84926f073c49b4b2384ce097c03e821c81bb03742a54b218752345a4abc95b12ca0c444ab4b1f92fa10a44bb42f38cb60e4408c82f288bb1c0422e4a9191220ad446348e595220ad457f442191ca108446e842b11d52c6e1d382168ee30f741f38d8c876f1dc41db4b158e120de2589c02d1daa07aa47ac59907351086210841b11b5239647a89010832239227cc50d09f22cb2585c5db07a52be61d48e6c95df023404581c48ecb1bec37c829b053a1d9256ac6fb0df22b543d28ec495c7019c1cf4a8f811a2a3a4a4c5dd04f5180e43d860315c617fc57782c112912bbe2ff8a7a95c7180c15582a912b513262648e03050637d256fc50109d62b2a404c4ed029e202256bc5031dc12b562ee827895a7005c0648f748b2316442e24a2d945a24fa55ec6cf0bd9118e23186368c07180c5044a2b852a28aa55dcfa904c9182e2b3856d0c151b7e29b84cf0d421b7a183c2b510d504961848307024a086254fc2211b5925164a289468f87087413246df8f861b7a43dc5d30bd502de00a8021016d21b61bf837b10f603dc43648839d3e0972440c883110a15d243fc87f110215d2301c5ff0c0617aa547c181016d12561d48e0e87af0f5c24a4a7195120aa45384a8995060aac4b6494b9296250a4b9c97305562a2206bc0a501ad2a060ac819694f3033c0e24a7195060b044a64a6989f613f453347a5812609ea061c4cf0f4a030a52fcac708322b4a52dc48309c5292e11c82211a0929265258a4914d210645314a4988562922527ce47074e38e2525ca55149e106c5264a498842296a51fc245045608dc6f5497392e6254e1548952946714647944a2d948a0ad4515494b94920ad451649378e0e1532401c019019d0a9e4018a2f126e0aec153894a926f24ec1578936945f200c4928927055224aa401c803057a0b1c1588a289007200c16082ab13e1281e1d98e369407140c0508d92893f046424f49ef8e9e3dd24f6c9ed1a8a0a046ad49ed851a0a146f649d599c60ecc6ca49d3877a38524a2c50506a61ce233dc3110cf50d9e3868efb06cd1c2e385854c8e4f09dc393894493a333fc1d98e14824f049c10e47658eca07121c7c03b071d26d6029872b042d0cd619a81c4934729c42808a5c933b0a540ee4945928a28bc15a8a4a932304a4185498f99b2357c1d68d629313051c12f497f81b624f2476c3b312791ffe01d81f08da732343ab411d80761b4a06ec11d01b91ff62c78a9e8ff7074c05a47f79c5e0ea4685432d81ea0cb23b5c76b0eb207ba369cfed0a5d0b4e16981ee8ba31bbc36989ed0ba225123f3c2c3058a25c23ebc03d0fae00f434f829e855b090c1148dea84ef09dc16182c5055a252a3edc241045233d23c3c78705860b144b647d9812202ca377c6ef0ff60b0c162892a8faf031405947bf8f7e0b0c1568a828f4f1e9c16182ad057e27c23e4c3ad1a911efe54782a915f11ef60b1833e8f6701b410c47a999ea08b4680474f818a1d3a3b1c58b034e1d8c2d947758eea33fa3b2c1b50eca0a7a3d3c7a7126a0a9c4aa47a785560af44fc479980d612a41d0432d865a0b9a3cbc2c112c51e1e4bf82c115f109de13b897505522552377c6ef0ff624d21d5c3ab1bc91da63b482088ef302340bf80b68eeb0ea470647718f2e15323b2c331012e3dd23aac33104f9))) (q (q (ReplayFast.packedGroup 6 0x233434c87010a961f343e787a30fd20f041fb858d0bea18341be837f0d760e041c184750c7a18ec3a98e6f0fc2185c2d78e7887d3280c272881f039e182446588c9083e02fc1dd879d07d2028c437479d8f3a1e843d187d317860fda501c5410c12232c223881f1192107c010801506fa3f8c4688cfd107602c450148d591aa207c162886e9a5b0ea446348518a2633f2304c60910a1349e1c885ab1e9921461bd837d019a105240ac851058e0abc40a485190220ad44284d2386f60df42fe84149a2b21d4160882296cb17f42064a3d914e082441e8381107d08261048cfd16ca04f425b8a3d1a0a236a51ec38106f60dfc47988eb11e2114c1c88a3c96cb082468a88eb11b62d9468bc4b711e12d9667e88f30ae60dec1bf84530722399c691847b076639ac5b28e689a2b33f410483811a09342e25b88fe9a0b0df41bf88dd11c613bc1dd8e7708a612dc4704cfd82b23ee267ac50709de245a183c30710260aa440a430785820c1a673c8970572242a545c4e911dd241e0668ea8916f22dc07b890685ff074c7ed4013802617445ee873505fe15942ce85a10f6a161c54b42ff8e6a004c31c8fb71d36341476b85d918060334545827d02520dc417f814706110bfe0a182fe9503074c5404c9f8a162732601cb4f1f6e2de2545c00f181d287667a8a1c945f1b2c36186fe8f6738241168de8802728bc1598a2f00c6020402087b300260ab235aca8b150a0ac44b7401399fa1c642ca8bdd00261cd41bd85c719ce300c75f8c9f1fae1ad267eca2f00c60204020807b045208840a38bee8d6b1ad467e49f58c6211b24f9ca0b056a27ca497c9f5125d34162ce866d18250d263628a96839705342818349014a072a67fcddb08ee3a0a673c59d0cc2304a156c1470037006c1568ce692ab33fc110895499ff356411c8d409443140427d8a2099fb12e460944d989b2125a5eec5fd17b928362e985d50dfd27d650682b513e929e65778a7899eb183416582cd125d334e2ff8cd299db28d449c82c713c5333e14c8f9b022d0cd678985750bb20a8a17fc2ff06692c2e7db8b0b199d262e16482c713150b2e4b782cb1419333e75581f6879b031c1e64ae78c9215d24b1cae70866258a472c8e513152bfe1f2803507150e4e7c68392950f3d7c322495192a20ac4157897092a32a1c163895092eb176466740ab810e02aa4aac22d1aa10ace159897512a90b2e1658afe95170b1c157894e92eb0ac4157897492ab25541638a8a99cf006c6f3822d1bf9338e3018cdf8bda334e388861a803708e400d4ccf822e09e404982a4879b0f347534bb5822614bc15f8bb487e716041f94a958bb207a2189c3131529300e3878c02999b3d0c0014ccb8d620cfa662c5df09aa0f52661c3fd189d330626a8c0c997f086c79080650545081614a82049833198c60c434d897e194a0bbc14d069a05da65cc4b7182527e61b681af036e0d6c4fc835c8da7001c3694cb78c2e179a2c2c47b0b0932d629e8f968cf3187c071867895af10cc56b4b878ace194a5becb7d170d04962b2856d05ce049216cc0eb05b132b61f283df1c21328e3798219061532662eb83d496eb16f42ba4b3b87ca0f7c6514b2986e62a9a593cb271ad60f646b44b2787ca2cea509c663061108262218f80840b081410440f9942603e2512c371144927264e48b290a0a2c9a58fc53d0a7e05822b0cb1d0a7214fc65a8561163d1da67d88ef68da70a5404245618a7e32d407383a5076211fc64c871916e915662bf85611431021604285578da615642ab82718ed209c2369c1ef0da61d5c2ad876704e11b4e36981ee8c0f05640ea85130331133627984cc8a930dc430386fe8397072c2a441618b2a0e6a0aec16102b931ce01e8c72895b12b42094cab82c61acc19d4ca98b2a304a63dc62906fa31ea0aec15d0049327e38a85bf0dfe004c6444783836a102427143798f060de2601c5fd18061bfa64ec40d081e1bcc256c1bb0959325e0da84e2991b1a9c2714c8b82c63d5a644c6ab0d5e15d2642c5d701320f52641c5930cca15d2640c429163d16de06f85b698fb17542eb84da98f7175c2ba4c778902000a311c03d0c4531ce048802498c7022c0488ea68c47024405842d98c460b62100c58104010d9e014807683a307441b34b1f963e25f45868427161131861b786630dfd195604d8654989f01b46274c5f8b7215d262dc6610d2d315e748821c989b028405189a6892b31341d98494989f16841cf4c4d9a020e9c67e4c4b896e19ba619c3331f811ed62ff8ea3186607da3a2c4cf0e8a1ed2620c63d12c90f4e7558c4107a518c6318862d0dfd311e33286ff0c6212b2622c47b0902368a620c0c505450b3e14682ce9867031413e476b9e461654571806d1d450b3e3b582ce985f095c0f046278b2e086a312c6270c4a1bfa615c25119dd30a6354833e984b3bac35885e30679308632f865d0ae9307e38a8f590cba192434b4c198636201a2afc6630abd2c8622185fd0e2e186a509c09d032927e636a8196926b065c04e80fe856f0adc4fc8935056a284a4f8c59d0dfd24ae24685c0924f2c8471f42b792560b3415b8926925727c415c892a978b2d3c152860911e92d1e087810b06e23d540e281551ef12c1e31980251eaa018415243ab978a12041d5401b844208d470d40138026006c0404a93823e) (ReplayFast.packedGroup 6 0x2132164ce431ad90ae61be837f1cee0f7c6cc42a181ee130a14bc4270ae619420d0c56f0bd505d637586d682a313ec277891282971aec40087d50fdd03762728cfd19e9035e06b850d0a12243a06bc8fb0a1623ba061c7a101860dfc1508837114614542f9889f068a030c298814b07ee22b456b88188187068439c80c301ae03740a8842711de13cc1bd837f11b612dc47884530722153c733415181ba0fac06b80c30342109c477883f0a3e082422440dd81ae06844758609083e224c47b82b91045035e06180d70892182421380dd0702339c41340dd91ce224415c882081af037439c80c30342107c213889f068a054406b838111b9035e27b83bb099e1f1c3a5817501fa153c06b415189ee054447e8745104d03760e580dd113d072e21388a681bb068406e851f070234143048891056a208206ec3811079035e1be837f1cee11dc6e940c383421c4c7b681a11e721ce428a84e50be2030c41f80d71126227c1a282971a2d035e68a80dc81870b2427281a10e721a8429983690a2a109c1bd837d06fe030c30480dd0e12035c48184b70776133c48889150f02195c7308e6f07de1f7206bc0c301ba0dc42f884e503423ce439c8539084e15cc2ff86d505e228bc06b880f058220ca06bc321004215bc13e851501ba15cc2b481c9068a12dc23c866f0f0a2c5418683151f66213c160881081870b2427281a11e721ce4061889b106a107c44a84cf0f8e1d2c44f80d710d5030e16484e503423ce439c83690a2a030c42581cb083e21042fb85f30dbd030e2f884e503421ce428a889f068a108c20f84b7052e23fc061841911c10a5e38481510d4214cc1b486570ff21f1c3c0877d0fba0a5c19445f1859213940d08f390e721a8429983690a2a109c48588ef1086196420f88fd099e1f1c3c0874b0be2225c2fb87dd0be71c2444f45f181ba035c43c42c989ca1ce428a842706f60df438282c90cb21d242f885f3081a23f232cc515084e0dec1bf86588e9323bc1b486df11fa182444b82b9104d0b2628a870509ca068479c87390d4214cc1b4837b06fa0dfc164883f03961d243ee86df0f0221043fc8c9d10891d261bd837d0be217cc206884085930b2444f44cd8ffe3642164c5150c1a139439c81510d42109c2b981c9068a1b5417884790ef61e141948b1504d20b341648423061a0c444088fb3103511e61a286a106fe1d243c08175099a03f423c8dc48e73109c48488e3070223ca0d0c1a110fa20ac155875311310686409889f084e207c7a087cd0f820684267879d0c120c1a0d0c427103e14541bd837f11de068447880f711660c4439c834310e9207e2738a8a8f3b145421388fd03421e741888739068621da409c89f0ae615bc2b4887f058220b224fc453093d196632b8659116d20361be837f09c60b5c26d4809890236240c78dd08fff11d46cb47d39a4a0e9c698451591d2109c486838111f1109e44f84270ae615bc2b48881084e0b044184427896622a421384bd0ae615bc2b4887f097a109c3e9882c884f109c28a84390856208a28ac8190a2a1f4e155888b0ea70b0406e45159026109c3d084bd0a2a21f443a87d310ee1824598886a884f1e8421988db104224dc3e687a30a2a238c35b8a9101ba109c1638858884f208430480dd084e237447380bf0ea510ce410843311b51fce29084968a2b14540bb47ef9e82227a3e9c37b06fa0fac1dd8391088e397a3d0c56f0bd91e761bd837f116a03dc47f41cb86f60dfc32b865903951e56166889e8ea70eec79245a78b02169a3a3c1b90dfd1b662c087fe8d3b00ec33dc4750ab119862c08b988c771c044044085806602122fac2c70562037444845af86e6227a2c6c86107222172213c4270a82152e3048446884f073c38684270a9a1f443f987950a96109c010801506f60354160887301660ea46c0454b88ba152c18385ff17ea334c2d2858d058221da2c6c2c1110a21cc33d8edb10d9152e1608886884f105c213843308ba23aa298c37d06fe323222ec37b06fa2d9220fc37b06fa17f4221840c87ef14440bb43f18a6214d429b8d0b12010fa642a8c8b10c50f061be837f117a322c471438382ca14a2143c6091669072e41c80f7108905de1be837f0fdd05366cf80d51a65037606e85ff11a9037606e88d3118e23241c084bd1199037640f86091196232420f837d06fe073c50184e507d2234464588bb029a2364380869d0a961f3c3a387e901ba235c0bb883b0a2e233431e86ba82ef02840bb40dd81ba182446581cb07e2150440f88c9083e235400e801506f60a1c2df88c7088e215c04080731a410a1e46a87150c121504223861a8397280c272881f0c12232c464841f039e053446c87010a961f341bf837d07d2234464588bb017e14dc22e8fef0396233c1c888c68397072c25c88d683970dec1bf86590cae22c407b88ce829b0dfc1be83e911a2322c45d83690a76280c272881f039e182446588c9083e235405f853706e21c4415086a710761bfc0a6828711ae1c1c0e5886e850f318433088b1119e04647c340dd9406139440f81cf0c12232c464841f017e037436c83f70f463e1206ec81f0c12232c464841f1406139405f81cf050e152c06e87cd0f4634b41e042878c12232c40f80bf1192107c0e78a0309ca0fa446888d5101a0df41bf80a1107628cc28b828711b2)) (q (ReplayFast.packedGroup 6 0x1dfa0f6c57f047a16d450281ec800300040038104866b16644f84015802a0cd2250c01515cd127e00a8fba893b00545ba4479802a31ca22ec0151911114e00a8c8282bb00540ae443b802a2c1a219c0151f39109e00a8bfa884b005460f4423802a3082210c015168d107e00a8c5e8833005421d43f9802a3de21fbc0151e250fc600a8fd687df00547ac43e9802a33921e6c01510090f0600a87f08777005477f419f802a067a1dbc0151ddd046e00a811a804b0054012437f802a15d21bec37d05023df21becdf5050a35321bdceb106bd0dde376861a86eb06dc3a3436983fa27e2100c03b04010bd63b282f483d700ec0f543298afa1612192c08f18650c8630083cc860f005414982b71ea90bd62ee8ad485e315ac2e242cb913a0adc15a8816857305640e98fc6856f22240f181e5101615c42f542b380b2155a150cd47050a37ba14bc281051a3572143c59704a63cda121c4a3169d082633f86890dfd072e30986190c4906960d681b50a3e0d640cc41a18cbe168a08cc0150d5a1ac462f40f79aea395c0b78dbc81870acc15b40b789c61374353852c80470b2c4c58a1c80430ea41d38d1e802b227c00a82cd103100762be838c802b227c05b80c306f6228401080150b7e0c9c011801d0ad2130418e854b0f85030e4508023004222e441784b90982244448c8d27034a108a05bc8af004213040a388a1002a030c1bd85bf149e152c1834015816e046444f81cb1042005400e808101ee0684223411982320b1c44f40f7818600841bd83270d2a03dc68741198046214c4088859004212e40d0886110ca227c69381cb10b902de01180210972130425f820910ce214c430885f10ca046432d853506d62164061837d06fe204469381cf016e217469180bb036a216c27d85470fa21f343e787b90ee61c8c3f4849f05ea218c64584e30a62215434c8869064a1c0435e4209804212fc00e80230ad2086c1218209004200541bf868d0d2a04fc05c8a168487237c0398826841308242fa8820841308ac061837b075238620e5c60910290696304890281ef0e94688402381ee22840d280211832072c7a985ff097e198c18d8f5103fe030c2b9802306fe0b9c1048b7d114d0696010831b027a069460c81cb1ea617fc25f86631ea207fc1bd80c30ae6008c1738209124e11d44534209804215cc345802b0b0e194a0e5c021113e157c18340f791ce0824010831b06f60dfc07b81cb018600841bd837f097e04f4485891516fa38ec34583a71c91072e0108f510ae6008c1be837f039508260108f5106360dec1bf80f70ae6008c1be84bf11ce069448a81cb99160b9a0d2c0c306f60dfc71d83a91a250456260844e8187227c0e588a101860c1c30483f106ee0dd418680210b5e0df41bf82c710ba12e426084bf084a02fc2c6886110ca217c2d58d270a9a214c3e686630f460fe436e86db094212740d28453022a0fa20e5c0211142030c183860906ee0dd44088825097213041218241105220b41c88287076d030e06181a189820082061c3070c120ddc1ba88a10042030c20e81a10f2a240c25c855f0395068630488a1083a0084412882d105e12e42af870b1052068440d40c3860e18240618020839722e448c8fa11221068655a8f4c82ef1c542df869681bb1bb436b40d7876638c2061c5ff088e2fd205bc4390865008645180c306fa0dfc0d080b7082e117401084c5191622fc20c83c08043072c05b8573084e008432680d702ee0df41bf852b01ba0f941048e7b052e363a104c37d06fe11d4404417787b20a82010c1a1016e105c22e80210841052e1f281768043008405b81cb084e15cc1be837f01ba0f940a58d8905e205de23a8d8e829711e401040dd87b202da010c0dd016e105c010801506fa0f940a58f39016205461ec8d8a829702dc0d0841708ba108206ec1cb09ca13ec277832102ee244a05bc1cb084e08240a8820901ba072c0618515084e15cc1be837f016e193415085231916203446188c50d321c1c31e814a852f11dc0c78dd4816f072c06e8573084e194415080b707020a5a05bc37d06fe0ae473d84811ba202dc6c486d5051e394215cc37d08ea11dc6ea80b71b1e1b541478e5485430df41bf8e7708ea39fa14bc023003a008400a8870816f063c05b420981ba072c213857306420a5c3288208852f0df41bf82970a9e11d473b429786fa0dfc23a8e6e84130df473a854f1cfd03760e580c30a2a109c2b98021002a0df41bf82a10642082464583f710a21934462863d01620372104c2a10642068420f81cb0a2a109c2b982970c9a0ae431e80dd00420054194820901610ca61bf852b0a9e063c67f40dd8652153c1ef80dc8573245c1dd8904852f030c0d082a1083e0ae40e584270ae60a5c28f847907de0bc41dd884906d221f223cc51f016d0fbe0d0841f0a3e21040e584270ae60bc443b8369814a153c06e42b991820eec45f429783420c840e584270042005410480b105720a5c3688368852f06843548717052e1b5a190c1a10396109c272850914790546272815102ee035a150c1cb01860a84262838107810a8619082a10f410da623a832987be367a150c1a11a4606d41bd8609084e15cc01180210ade0dfc19486a904f60cfc15082e486531824061881d16622232190c8a5077622aa06ec37f0999035e06b850701ba) (ReplayFast.packedGroup 6 0x40c66640e580161a2c23f8579027a0c3c58e863c81a731a45d68b90813f01841298f4880e304f400540478ace1712005c07101a6011c04f8b4900160fcc238841c8017011c11a800a813f011c005823501a6027c038804702260fcc1ef820517b62daa038c0d300160c340dc85610a7214f4038848f09863cfc34580fd001210745a4407181a606e42b085390a7e01c4248873d163e2d9c223859881a7002c18681b90ac206fc0d880d309220522069c0d3013e002c023823b005a0c3437385390a7a1bd426186710d2e2c7c2da857f03e21d743ef8777062e0bac023857f00160c3479f81b90ac214e429d85230a4a1adc08586410c3a0b941c840d3813e002c023823b005a1b643af872f01a63b4417740d38016011c11d83f30a7614e40dc8561020a148c35b80d309021b643af872f0b0200b40dc856103b63b4428780e502d22f22082c00b008e08ec23883f28207059429340d38c3e13ca04fc07101fa06e42b085f10d9e1a2c783407180160c3479f404780160c340df81b1044a027c338804716a22ec41e3807108fe2c7c3458bf9182215c423a83a91701027e02381b90ac214e437a809f08fe2c7c0698bb101ca12445b040d380160c34265409f80160c340df81b1029201c602385a501fa002422b8b828017041c023800b17062d440e180710ce21a54346847f001230441d9857109022e02038cf47008e002c5a881c300e211fc58f8bf9075204fc5d881b90ac2123c2418c11171a3012038c13f0ca62ec2005c1c30326034c0fd813f0016034c7a38471051a2ea2005c02d03b206e42b085390a7a0ecc1d484c308fe11c42478483163e16d464a8bc901c61fb408181050ade01c439f809f001507ee0c9810703f60ecc1d4847f163e2e5a0fdc1070386064c09f8b7f177e08ba069c02d0ce21a54069419383f6041c5a48397032611163c88761051a080a0fdc1c3027e2d320c9c5a7172a2daa083c0470372158429c853b03f62d442c0803b08ae2d341cb841d091e120c5bd8b7101c6064c3af875d0e821f7c2428106832707ec0dc856108ae2d3420e848316e2038c2478b7b0c3e0e5c0238b51007616041018b2b037215840238b510a7214ec35b852903260a2c5b1441d8372158422b8b4d072e011c5a885390a7614940b2819316c610743af828b040510763a08002872f06e42b0848108ee2dec1cb8b7083f710740e18047088a11fc2a38b1d180200ec1d9823f1da607ea22bc1b908ae1582329c1b90ac215e41d98247180a0e5c5d28c1101722fb2222c5390a7e194c2228c008ca71a5409f8b1f0372158429c853d0ca60ea42618bc90906325411b81028ca7160409f8b1d17a218f60dc8561048e32c41cb8ba5197a02e462a46098a7214fc222c617088910765d68047083a2dac5fe83b10b02182423f80790a8e08fc0fd811316aa1d6421a901c8c1310745d68b6b008e2ff40dc856107622c7c64780530e4a036c589828b18fd107620b86f90dce14e429f86090c361072304cb1f082e011c1ec860916a22d9c2c0803b0b320fb41c581130c531e443c587610f5a080c310cbb5057a1102304c04701b60f6458f853f0c123f3c5fc460987620f6411b81128b9f1d6438f8216890b270c50c43c78372158460280e517610bbe3cd858103b508be11b83f2838706c40df81c3044b03f40a441c3808e2fc45af81b90ac214e429e8bc10922070c26141db805a089424241c3837215845e080e518de00b433881c30d162c7c63c8c670c3e0ea411741c3805a034e23f8079047e0ecc7c740b98afa30f2044cbd1197a2e846584047808e02240dc856109223cfa023c0d301121be40e186f503b6150c0238f9901720a947a381770e4d08165bd847516e1076e0448f3e81a7034c2d7847e81a702242d285431e7d02260f08089063a3d1a044c1e104ae11fc2bc824901a6087c1e3803900f211c42e781c30df20a940dc85610a7a14fc2418b7101c6076c1d38b67073a2e7c025801716d63f440448b5883b7038c177408983b6022410245f78d2a30aa2fac9ff154e0b1c4ae45f3974a30da2e7c22d0b9d17c60dc85610fd60c3a2f1c25114fd173e1d985cf0fe916d65bd83a9194116be0dc8561091e14d2077c7930f6203ba070c0e10add16ae5d78c948b330e941d48b6e8b1b04ec13045858072041c78183888ae3187c3108571180915d629e853b18a62ebc6534573871e3dc436c4571974a2fb22b7cec1007229aa2b5c6d90b023dc41c7454d98a631541f68c508a6b1a2c7a343918c3a187c3108f3518b10d064ca84fd134106e629a8539159a14ec29a856b0a9a0e4427281b1037204440cc83410a7214fc2b78c810e6d15be29a8aa8872314d429d83910ad72b2c2738ac687230c3429a81bf0a7206c429f811102922c7439a8c81192614f429f8ac9158a0e4455c456989da273c27589ca89db13b42828b2e8aaf13bc568454d8a6a14e429d898685872b3c51c82c31551152e2b685ea8a6b2e541ee85348a8f0144029804c8a6b2c741f18ca48a67003464d446d88da18a435186d68a630db429c87130d520cd226cc4d509b1145628081d08a17038c23b845a89e7160401d8475150d13be56f8acd09ea2b82216c1b7035e24d2035c06b0859133e219819684f7026c2f1827a899b032c01244c5858224b215cc517057108f602980db0e56))))) (q (q (q (ReplayFast.packedGroup 6 0xcc16980aa85230a5415940ab806602aa0adc94d12da0abc496413781ca0b9205fc14f017e091a08cc36d023200c2095c15f02b6009202fc043025604dc0838291016205e402f42ed869e2ada175c1ad1edd0ba61b7811f00550b6624d833885a30f2c3578c9708290a46165810700860fe405842478a6e0dac179406980d2019401540d18aee1204068423b8c3e142a118c4810f8a3c0c00e422f845e11cc23d8dde845f2d146f14227812e00aa112c3c1181101ae4fd8965062227f2000c00100d508560008334839700040e5420980020822102c001199d07ee0008a7883e7000450641f1800227d20edc00105fd07660008a2e838b000475641c380020ba20dfc0010a9106e60008c46836300041484193800224aa0b4c0010841041e0008aee820b000431841038002189207ec00118ad03ce0008c6081d3000424640e78002161a072c0010c5d03860008fda81a7000407940bd80023e4a02fc00100bd02e600086a4811300047994079800216a2038c0010775015e0008ebe80ab0004771404d80023aba018c0010dfd00ae00081c480170004035839e801327742b440078bb209e413d8f0480030004015800700e22ec2003c00b0002001c16d8008805714fc0058001000e002438c803107ca00d42c0807117920e94222838a800f00040058007005604f45bf402b800200c4005853f175a00ac38c804d179a2f241ec83a507da015408986290a5d01560008057001501360dc85610a7614e42388544805711c400081b90ac214e429d8545061d001e0158bad009a01c42c080010062002c29f830f179a1c641ec800717910136000800b009a15e42be847f00aa015e0728bb080ab002c0dc8561031e03940dc856117563042026c00100160e8c018800b0a7e1c6402a83a50099015629f800b0e322eb401e800100621be402a8287013e0bac02b816917f22ff45d883c7070e0fb43c4876d0f260b645dc8bed17d203b4047843a80af002c1298ef480ab14fc005871900ae0154026c04d17f1015e0268be480ab2eb4081803102d22ff41c38ecb040d0136072800a805700040058b7f00562e0c16d854280570004018800b0a7614fc2c08b8b07f62e6c38c83d9172e001e2b981f3071e0e941f6878b0f5a1882000c02b00020ee400380e68003001c29f800b00021c640708031005632bc65083d907da2c22015c5af0001001e018800700560f645ca804d0ae900ae2be80e1007212041c6878b0f5a1e443b087890f261c6c29f800b00021c64044821f0062105c29d8057009a31445c5857500aa1534103802b182a07942ec859706fe18745a586710b86040c3068bed08820af410140578e3614fc00580010e32022407080310a7a14ec1688baf192a2e2c2ba8207184e01842f18c6f046a0b6c60240558062105c29e853b0aea2ee42a683ed0b55013607080b8800f15f4003402b8be6310a000cb950001001e07082468003022410f800b01fa1edc000847f011208b459e8031082e00e423f80d301d21e2c3d6878d0fbe1e243c9871b0af201e404480e1009a00ac05e83ed18220e542b88005000e015c02a8b4b0c8a0f0c2c285ad0c7610fa000c031082e00e423f80d301d21e443a187890e3601e404480e1044e013405e83ed00020e5207ec089043e041407e8bfc820b1edc00540fd88fe00c420b803901a603a43c5871f00f2038424440d388fe15e403c8089043e038401c803107ca0f64069838d0f161c7c5ca8b9b1dea12240b440e78a7614fc5c58cae81a700c41ec83e50112002c05e8231028e034a044c0e1007200c420b81b90ac214e429d80fd011211fc2bc80e915fe0e341ec8bbf08e212042918bad0d9e32ba044c0fd0112038401c810507123b0423880e70a6a3042082c105001503f608380fc820b05a412c810482d300c41ec853b0a7e2e2c5fe4107806214e429f897c820b00c429c853f083503f607080fd020e039c08241078f161c7c070803108fe01e42bc8356820b02242d78c1081fb038408280e701f9040e16d800a81fb041408180fd0f120384044871b0062002c29d853f17162ff41f6820717ca094c50d41058f161c7c08180fd0afa00c43bf847e82071cd400540fd8afa1e2c38f808901c200c45fc80e708fe01e41ab40e78016096450a40e1807200c4005853d0a7614fc1d283af01ce2de423f85af1942120476080e10f2231443a18baf042a3252044c031001614f429f86d90ebe1e3c04483a5075e2de423f80e70b5e3b0465040e78a7e14f40058b7900620e9429d83d91716323a044c53f0a7606e42b08b8b00620fcc089847109020f644238cae806301c407e808900622f42044c08901fa002c16d8c01028e08d4636403183721584073848301fa32c407184710072002c04482db180216bc65e85590d6e00c207ec6090111039e044860901f90226044847f163a039a07ec07117a2002c0a385af197a12042be803918da06fc37a8f470ce219e46588ba518aa0c241c889af050e0bb461140e584b23bd2018c5810372158429c853b070600c2044c00b0372158429c853d01ca2c74261813d08e2123c241808881cb002c072813d01fa11440828477163a022207ec00b01ca04f425f86710a7a14ec07e84670c3a040c082cb1d17a1040e5a58b1d197903f60dc85610a7214ec6638bd50afa191c01c84810d6e) (q (ReplayFast.packedGroup 6 0x1de01682a102820dc4165829b00ee03ac0ef848519f6185c14bc02d0762380a0efc5d9083503ae03b802d1c1203ac1d38dfe81d700b470480eb0542050414d82990bb20dc416585a1169e17b400a83b70bd6186465a40eb80ee00b404dc3af1c0501de01682a10bb2026c5ae802d058a33ec15085d901360b2c2cb837f02820dc403b8c4f169e1eac22986ad00ae0efa03bc02d1c06351c01480d5054205046ff8fd500a603ac03b87290e361e4c0ef855b1d563804228808707b60f120efcdff052e0e52075c02d1bfe014c6a3802901aa0a842ec82cb0b2e0dfc0a0829b06e2087c15f82411bf60dac07281051bf2381475581df01d63804228808707b611043d7872086d71a4430a85c2858b026c01682a10596050414d8371090a0efa04dc02d0542050414d82991a8e17641b882cb1c12026c67d824501aa00a414385ed0bd6183430c81cb1c1615dc4da8dff0b42084c5a78cb500290a1e14385ea813700b470482a102820a6c14c8d470bb200d41b58e0305760e2c6ff85890786105404d8655058a25dc05283e7123a381c28b8abd09262f2c4bd43c3806a0efc30683fb1d56292a1c5c0350af230b46278e0114960fac043838b0f121e4c1e2855b07f618341df42c5858a028c1fd436b8af2183c06c83e515fe1e2c38f87ad08820fac1b58217189e37fa1b5c3eb043e004c14bceab08a100b60a082cb052e17641e185ff005a2a541b5861507963a8c19dc1b506750af623f82bb85760af44b643cb8c2a2a542ff85d90596165c1bf80bd02ae02d21b5c297005a0f0c0a0836b079602d434f80431d4606d47db83c1088d072e0e585ec87a3393c1d98d1887970a5c016836b0786186454a81410bfe17641b882cb0bda039c2cf837f01ca2f8c05a43c183aa31aa1c6caf7058225ea145c1d30fc500b60a083c30bfe0a5c2ec828d05160b2c01687b51d463edc6ab8273036a08841e086150c2e0ce405e837f0b26165476f83d1071a24c41608a0e87830a2c146802d1aae08840a083c31d4606d47db82970bb21ed42ff82931af615ec1b58619017a0f0422382cb0bda0fbc298863e8783162c30685b30ec61f8466e8ea10ffa35c431c859d07950dae1e18141052e1764143ccd30bd900b60a083c30bfe0a5c2ec828d05160dc4165836b0c2a165c1bf8103020a35f46bb85ed0d6e0f0402b8667050e337401682370cf5121630a85d90b2e0dfc072828704a63d442e3436b85160a346bd823902820f0c2ff82970bb20dc4165849b0d6e1c4466981cb1afa0dac10883ef020a1a746bb436b87861c440a085ff051a0a2c1b882cb090a33741b583ad1ae22d3c2d08213196a0fba1b5c23908fd072e38881cb0d7e0daa24dc751052d12361d98cdc890b08e4146828b002635c41d3847f898a282a20dc5e906e20a6c2cb83ed8b820f1e211807087871c7414b43bb8fce12bc22743a38d8e040a14bc2810516050476b829705ee389c1d1880b189e38941dd84d70c2e13241d283ed12f20b0457a43bb8c1a00ec17b8e27047216241d383fb07b20f747148fe11c550e8e145828102823b5c22484c90746135c1df83b1074a341c38c8e2487470ebc1df433d85f604da19dc0bd06fe164c18bc0e70bd9096e165833c82830c5c14183a304b63f4c0a083c7078633da18bc3a304b63f4c0a083c70775096e12d814107460a8419d841b054d096e0a083170f4e096c3df83a3091a0a0c23f8fd319ee0ea42428df0891b050418b87a704b61efc1d18cfb075237fc242c59514ed11fe1d1871d0541115e2b28ce288a338041f68dfe888b0d5457e443f89520e721fdc5790c690a861508283051e350a0a0ca7107460c5c1fd809d1fa61cec0a08421050637dc1d98cf68843108470441418c860504098810687f70e8c1fd83c7087e0a3c1d98cd6887f0e8c210c3b319f50fee704828f1aa10f1e0a3831680a301442c58245005e15e41fd42a992de0aa44a743a387460a041458317054e1c9c12d8251078e106e3088fd10bb225d404b83388747106c140828b1fa638b453883b30746341a20dc28b051a35ec18b8a710766106a20eca970c71106e0a38cdc87f71d8c2d982ab0e550f2e0738a9685f30be480043838c220ce218bc383062d0e466ff84a7169d0cee2cb82cb1fa2176400b809704f20dfc44786ad06750e366b98d7107da35d218bc391062e0a9c1c6826707770f0c67d438d87220c5c6f782851a8e00f45f9838c87230c5c14083bb07220f1e68383c38e4e29c430b83b109910e461dd831705020a5c3938a710c22185c2648391074a38921ddc317054e099c1d1c281052e00f461d838c867b0fc419e43978baa01321c7c08904390c5e13b828f05060a2c1c18d43062e0dcc301838f0c2e37d454483a51be20e441d88cf6872300f438c8c6301650e3e153828305160e0c5f3828f1a86099c01e838d828604cc1c4c10701650e1e38a86a9084600c402b85fb08490e0e2ec82791fa2025c5a982cb054e09dc301875106721c44354825f017a0dae044837e86af050c099802a86730b2c2dd8615017a0dfa18bc31705160a0c1478ded1fa6351219ac43300550c5e6fd8281051a388c7e98d64861f25a44c0831112d90bfe5188a350622259202dc05b0f750bce0ae84de85df0b041628ab285a706dc0d781968567117426d42af8de21382055c28d01b2) (ReplayFast.packedGroup 6 0x7474f801106e209241188296869f12346bd4297803a09247db82571d3e0104006823d0f0e00845ad8437073e11340fb89750a620e1211ec01d1d3e003c11e824d052e0cf64058ea30bb2045c0da8382852f08f400e8e9f049a0cf403bc0411f220bac03b423d803a3a7c020833d051e0a0c19d8265047a0d3c14b8ed7189e263a14bce9f008217fc1328211001e3e4416585d9022e0dfc14b82ef8c320bba1a7c23d0bfe0cf400e8e9f00820994108800f1f220b2c561871107de0d3c1b5c2eb1db10d3e08b82ef835202f211ec33d003a3a7c020828f06761e1c1778c3504790cf600e824906e23a7c008833d046317fc4058ea30bb225d40da85ed0e2208c4073433d803a3a7c00682550492095c147828306761e1c19e8fb7086e263c14e8076867b0074124871d03ed0cee0fe801c867307545a083b1050a35d20a0c39702810c5e66d83a91acd0b165c9828518750afe6bd82851c590aee6b882851c490aa6099810685432f6472c83a71c990a6e25381f281af0a6c06b8d0885370e9c1d48d0c850f17b4351837e84ff108c34b424f825e04e4015402180420f4211ecbbd1add08ee0f981d90bd90146141828f1aaa358c0288cd884630cf477c41a5834a35d20efc0990df90756683828519b9069606c80d51a3505061e385e881a30344141828f1ab503be0ff807b01ca0c040f9837e81c30aa416082ab150903466b282851c4502de294852d08ba296a027c0b70a4901364bb82c115e500b600c843a803b013c0168141003a3edc3a787d7009a034422380b3016a185c4058ea3001a010c1308a95057a069424a8a97073d01360a0801d009e0b2c02680e10bfe18544058ea30bb20cec54a40e1803a050438e887b03ed013600e802d04c208ec15e401d809e0504165804d01c2007401e86430d3e022c2328ed910f5038630b81df1f850076027804d005a050407085ff08ca03bc67d8e09084202cc05a8043003a0752112c1b5035a066200ec02d009e01340a0802f016a05942ff84650166010c6d0861906e20b2c2ec8a950396055c70583c10902007411884470f1237e41f5871b066e09bc1c8803081df013c0a0802d06e202d40778495169e313c76b80cd049e2a52077c04f009a050407080b50bfe1194059804301de075676b8ed9036a06b47f0819881df013c02680b50c3205042ff82cb152a055c05e8ac301ce167c1f740e1809e01340a0887b08ca03462f7844f089202cc05a81d50a3e3b5c06680431e76038454a404d809e050402680ef0bfe0342077c04d009e050443d80d188ca190a056c6eb0dc21a5a026c141009e03bc2cb804d0c2a02d405680cd05322b8c17b80d109910136077859702820dc443d8225009903be0168141047603bc67d8e031c1200bc2bc8245047a37fc62787ab1dae09d414340ef805a013c11d80ef028217fc30d871708ca334c10b80b308ae003413f8fd51902132414bc5d9050d09fe1b883a1189e1eac066824f82ae0a2a11dc9d1075e0ec46804217842e11144de421786a20d3c4e340ef809e00b42f780b51e720efc1fa89d081c706240c0802a81a300b406882831be633dc6f883d901b63f3a068ccfb1c02114406d83d9130502b62ff82cb1db2005454a81570179026e0738edf0a4501de43d82a4809f00b415085d9009e2d740168077051e353404d8cd701b60ec44ae409b805a01dc1478d4d009e0a842ec814106e20b2c04d85ff090a0a944ba8fb7036a1c6419c8d49074a0af204dc2cb03be3edc1df8719074a3522027c077051e00b46a8804f19ae0ecc0168077051e35440278cd701363504028c3bf0c1a014204dc02d00ee0a3c6a8857905960504150809b009e335c12285d906e20a6c1df860d0c32072c6a980d11a9202b410b40d1805e2d3c24c82431a9e187c23a87f50f121e443d8873104fe116a056c7e5015a1e3c08287f508ea353a056c02f0fc21f9438d878f183a1fd4068849908e211d469a8f2f1a9d013e04d802d00ee0a3c6a882a10bb205041b8804f074e35240318c0317c204f425184a71a6a353c23b80ad1f6e25d418b8448815b354416581471a8a0eec0e586191aa6316c327404f813600b403b828f1aa20a842ec8141052615e40278fb71a8225541df858b0c1a1ed42d987e11d421ff46a48639088e14c42f6404f805a01dc1478d51013615e415085d902820dc416580ad1a920efc30682bb042e1f843f2871b0f1e072c6a9804f07d61dbc068813d1a69013e0168077051e0b2c0a083710542176404d80ad077e072c6a9860d1aa215e46a482bb042e1f943c7813d1fc234d4622804e815b026c0168077051e354415085d902820dc416580131806093c6a283730f0e18640e58d5318b619dc57d409b805a0a842ec8287028101de01682a10bb2026c5ae80ad005a026c0a080771f6e380c071829719f5038e38c83a51bfd02b604d814100ee00b415085d9077e3a8c3da81b507060af204dc14100ee3edc01682a10bb20dc470482bf013602b467d83ad1bfe2fac2f682a512ea1aa42f58ae30c320852056c2bf005a38241d38dff00c6050403b8fb7073a1264016809b054230b47008e091a8e17642bc813d0946368470280e308ee02b43c487b101de08ec7038abd1c15026e15f802d0136382215fc02d00ee37a4704858b0f6605047db8d4707860a82075c7171901))) (q (ReplayFast.packedGroup 6 0x1c443628fa9016a02cc0c3818d011610b4174802b007e04c412f41d5801a04a401e801d0ef2006c17c81d4855300f405a80b3030e0aa20eac643152e022c0a1814705d22c8a094c27702520b2c006801b003a1b1417c828d065e180c1bb81d514e10dde03183178e22035c0184129803629c413b800d0036007417c8377062e186c374832f06fa0ebc094431784ee003400d801d0df617e45ee81d502820c5a1bbc00d05f2007400d828d065e0754006828d04ee186454b8c13094e0d260f985ec865f05042ec83178f4a0d5a146cb53050b0a3414082850e750a365f3828d17110be67d4800c857707cc2f442318d661ef20eac129074e02ee05d8281051a357a0bfc3bd13a60e94707400d8036003415340d7842a0e8433283ee804f3b0c5a7400d859609dc00d801d01ae009c7c883691d3e00340078fd102fe1c443628a71062e085419783ef074217f465a41c7820a3caa0bfc01b003a009c74f800f1fa200440068f9106d2035c165827706ba29c418b80e1152e17b41f883a10ada0b64172866d03e61c5c30c8339140e10ac14289d4804f035c00d826104ce29c40bf8027038d05fe00d8a7104ce098406b82cb003a0d7454b81d50ea20fc417c82d8825308c4140828d1ac5035e13b801b003a07f4130826703fe01ec06b87110d8a009c15d8089030e05fc07e40d783fa09840ff807b04ce006c7e98277003a0d941ae818702fe29c406b8c4f05f22d3c800833f02520adc202802a867325cc160895280f301e409b432f86620d241cf41d58ea2075215dcfdd04ee006c00e81fd04c2099c0ff807b06ca1c443628027071d0ade3708376851f00041d04277803609da0e3c01b04c2400424a828d0435009e013801c81af006c24a82811fa6035a03cc30105f60992013c6c50d9a009a01fc08901f9009e0ff807b05fa180c018401b803a009c147832f0036202c2ae85ff005a020401e8079007e3b640d681b500263b5c15e82bb038e0d9203cc711056e1b1403c428f804e0a3c197c0270ddd0a3e15e801b1dae202c6278027051e3bd418bc0d7050a086a147c01b051e202a0eac1d5051a0a1411880bb075a33da15bc5ff05260adc1b8830f8bca1c443628309858a00c2123c6eb065e0c22016c0170059086e5dd83b3168507c629685290906322a00dc027003a1d4436686c50ba2078414982b70bb20dc42ff8031058a03ac18f81f1003601e41eb41f193fa0b0449440eb8bfe0a4c15b83710e2a108c01840bf8112086a05dcd49050a37c2013c797004e202c1088ed9018a06ec0da85ff05260adc1b880bb00fe10ec05f871107de0414072813d01f502ee0758797004e202c76c801d06ba0d6c36a81f1017508be23e822e840b08bc2408e8883e306b40da8bb683ab263c14082310f92335a0e3cfe1032d053e06c80db19ae0a0466c40eb8f2e009c40582111db206d42ff8293056e0dc405f8711185203941f740bf8f2e009c4058ed900ca03140d681b51dae17fc14982b7003a02fc7d4807f01660d941fc81971fc2186c075837c817f1e5c013880b1db201940628293056e00741b283f905d609243cb8027101602ee147838481471ab41bf40278f2e17641b8801d0282009c05187b51d320d5a051c797004e09cc2ff8293056e0dc403f811b028e050c21d8e9f040a097a016c00d0059013665a866906fd009e0ea87970bfe0a4c15b8371003a1d443888f910bb2050436286d50da200c4162842303fa3a7c0078011004e045c1ac80a30492084414c8015020a32d47588497169e1954754804d01760b044df8aed160a2c045818af7038e02fa05dc957062d01360268b7c814700743cb87110da21b543628cd30bfe087c1b882931f6e3a8c58584470176138425e84b703e2028c12382c1137e2bb45828b0116062bdc0e3814e848f247c4b8897b12d626544c689930392053e0a7824681472da41d583b3071501365b483ab0766013418780a306710c5e48f897b130a029418b438b8716162c6d5438b96d2122c6d5412382461184261433386660d721c2c95d05822a9a0eac01d04c20a6413387970bfe07521a0c34109ce13ac4cd4383820a125a1b5c45d08c50ce619c833d88ee12046cd433b820a034e0698f2a867334fc23a8d3c866308541cf42ef85de33c41d48dca85df0ecc1d38cea858b19ac333837e82bb11740ae84e0857f177c01842bb86fa0aec140828d075e358a15dc3bd04610a5e6c083a71b290a3e76b8c4f092a0a0406b428392ea07da11ec5d906fd08c66fb82851aa107561b882a3038605061988097022d034636286cd006101de3428693006101467d183b1074a346200ec01d03c201dc19d801d05963a7c006800f00823f4402880d1058a075411883a90672050415d423180ee29c2068c33b00ee007474f800f1fa2014412b80d1008200341658283051e0dcc5c48cd9154e0ec41d48d611abe050630b859517c205042e0405180ee007474f800f1fa2010419d805103aa0afc1d98a7080a301dc00e8e9f001e3f44020833b05060a3c66c8d63076601441248b2901a101de00e8e9f001e08f4126833d047a007474f824d046201da11ec01d1d3e0104118823d1f220dac00e8e9f001e01041188265042208f42ff8f910596176408b837f05de338a11ec231003a3a7c02082650422003411e878700420e7c38e8ed68463) (q (ReplayFast.packedGroup 6 0x114e006893c81d72e1407581e888a30254015444d87461afc10a839e889726a4050893a888b3f645b98c0c887f192c1bf4107820e02c20adc15b087d11060828466887f27cc49643bd8bfe0ef2033c06702c110f679680bd1e350c2e627830a88773eb420a42af8cba3cb211bc2af046e1f6a21acf0f165910c6074837e861726441cd844b0b3a0c2a213c2c500a910867c5837e8837165c65f43978062085433741259e92006409242e3886a10c44b0415182a20b8c1cb433d87b20f9419e8d38879f1b1c35f830885c70f9c5e942c98316060c015422f8ba23a8c1534205845e081215fc6a901d1050672182c907ba35a207ac2bf079d03c607a80f102820b8a1fdc70f0d2d0afe2ed82be87eb176c2ef807687df39d41ef8d9687c30e946e543db8c0607621e4c57b07910f5e07980be87a32b3c4af843d159900e601c827a879b140c4e343cb8782179a1e3c70f04fd0a361468a4286130dbc18443c59cae364c0b68dd687873b5c78d8906878315942e240399faa3aaa01ac03500710ace22f82b283ab1b1c0ea428981120dfa055c3db0155046638a8118802b0b2c00a4085851202120b4c1d302d10efe28184ec877b18cc24f43bb801a27821d5c2cb07990b4630082d086d33e441b44201801a08021cfc5e505960dfa044c1ff011100be017876882970f640a542cf80660b3a163ca4713d20b1c4a04339862a0ce44eb42b58d6a24ba158c951142224cc15a89f682b7056c15882c715050e5e0a88e7107be364a0a8c3e302a10a6e500829b1551007638a81e70c2200721cac33913be141c4eb4379803e057c1f043558e2a1a5a1a9c50516210ce6284850d166d07260e4870306f10cbe22e8636864b041415943158a8227644e484fd09fe273a0a8c3e502a10c4e69583b31d090be638883ef076e32d2176c5fb0596109215ecabb04bd01360268030811f0dbc388808e8533290414c8a34855f08dc67c822b1bcd08de1108237046a340a155c27914d90aa6269852285370c544b2429986a6269a146ca5906a626aa095c4330255022603d8088850b290c39b8a5485030854147427994d2268a13ac3c70b8d094638a8f6a843306dc157420d93660d444dd41d789b23fda0dfc1030c9906f61f383e5196500e601c8d34831b19a42d14187995a2f1a0a7c5ff043105061b6802a825704ac1b041238bc209e2075c5e100610386000843f005501ae0358965062a0c4a05dc5930cdd02be1aa82ec811f17941db8308801b00343cb40278b76184430b82cb06fe32042eb8ea6803b039420f401b858a3aea006c01d015e3e44013808f001a185c07082bd01763b5c3b5801a81c302bc7c88027011e003430b85bf01c2202c1be825104a608344f6814f12ad0386057813f003a05040578f91004e0dc409e824f05320972057c02706e2003430886150596007405780bb1db2202c0dd80c90b2e33bc31380ef031a284a057c027001a02bc76c880b035a06ec1288f7a815f003416580270b7617641bf80af0c2a0dc43088105003a16fc30b80eb01c2075c4d8855481d726c416040e18986114c5b040bb8bb202ec362833281770dc430a80eb01d2171a057c3710c22185430b876b019a1eac05d8bc4804f023c1538a71015e3e44146801d1f2200342dd808f0c22185430b82cb01c2006c09e813f04ba4004077802681c305042ec87a5049d02be047800d015e2d4c1428c2f05b61d6a057c00d054e0b2c00e80af0ada185430b80e103ae31c42aa40e18c2a18442b685bf0bda109c36a8280815f048c00682a70b7629c404786150c2e0b2c1bf80e10bae07cc0c3801b015e129c65441878596003415385bb06fe175c07083ef0b7e023c30b801d185e0b6c59382ab06c9048e00682a70b76184430a82cb003a0cbc0a085d91fa23dfc3d2837f001e005c02a81c30cce087444140af811e003430b837d07b20ec41f28ce0811f003430a801d030e023c2c985970245023e00e800d030e02bc04785c682470e7c0df40af803a0034308818708ca02bc3928615059616fc2dd81bd053606d40d681bb019a09d40a48253007a0a0c4058123087509d62dd85bf06e2184430a825106320a0c405827500aa114c1c184c285370dc476c8015064a0a0665a82c1098506f639286171f0202d20c3c09d001a0a9c0c3807b03fe06f40fe8277827a0e5a0dec1bd035e03fc61782db0291061e00e818704ee02bc097810684ef0074154800d0c2e185400e87251fa60a9c0c38555067216ec2df8a710c220b2c13b829b04ae0e54140429b85f207f412e42778f32052418c82770206041424b84c3094e32d402a86c506b909de13b829b06fd061e0c380b4873f0c94405418d8e2a16e4341807102320d72047c5ff06e211940578695031a0e7c0478ed8812f025c3aa439f81920bac195c03d010106361b8818d03ed0be60d48a9305f1048e13a832b06fe048c07d4383896619bc160c10307050aae0e98a9312ae0b041558a7a872f04fc12e4395885603821c8cb3f0a510e2e1f8833e86ef023412742f98b2e03f2140c77505021fda13bc37f0cde02e402a835c83ab07cc2f5408f864a023c4a481c4831b0c940e240a38d5a1ac424e405586da00c402a80a281770fc465a401b81760e941be400d80360034153412986ae022c059400d803a0034094803d0ef209dc00d872503aa) (ReplayFast.packedGroup 6 0x343078a56813302641ab41cd809a085205fc603054e119405f81171dae0bf205fc00d0c0624941dd82a70c3602fc22182fc817f186c05a815708ca02cc0218643124a27940e689e7013a105c4f584470e1a3b5c0668fb70bb2072c05f828b13d20afc1dc84d885fb180c30d819f8876111a05fc0b502ae14cc7db80cd05160afc14c81d71dbe02fc17e83031e6105ce01882091f56067a080cab1153605cc55781011559114e12b845280330b2c008801918ea133a0f4c4a70501025e0f48097032d13fe1028af089c3081427041fb807e07ec09a80bc89fb0dc4393443b801a12f421d41ef8de61bec0ea80dc806700cc61881ee887728ec218ca39070228da039c939146e01cc4f143a3837610ea16ec00d149906fe36781be83c71c4435f85e50c220e8c218415f80fe01840ff807b03c60b74012849b02be0d5a27dc3710e2200c407383b704221ed201ac03b006909c62c7827089f3007c7e844a98c06127c1534499881a104c0dd845088df0d7c2958c8b1d5608c2229c24d04b202f20f7c03303dd00ae087810b03ca0094219802a857f03244834255820a0134237421786fe0afc0f4407980f207820e4c217135629640e48a4280f31c740fe825504ae3e4403c849916b60cde0d2845280f33a7c00882490bb21ed42ff825504ae0dc430c84a9066e01e401844a9849217fc15285ec8933092412b8cd31d4612a4057421da002126410e40cf8a222e2a040c0110032020202ec05d019d06360c682f889ef31f400444f5969e1052279c50309ad074652281d114c509c614a805904e10f2e34584f2878307f407f42f18b920f0417885910796108c0ec434997c60d2210ac215074113ce4cc865088fb1dc423e44f18d921b041ba43ab89e20b92155c1ff00f62a4c0d480fc84f30aac18a827914c50a6606483aa815f02bc14c44f18c1604da276c021146d0dee7f2837a89af29cc2768a628897135c22544ef949a294c27a8a58889726e457084f715990b860dd80fb0935083605a8189071102be057820c837b06f45d183e3173904de170813685370a6c2258515128d09e613c850714e913a60068a08830b02d4021818487b70f6c10244dd8a9619420a9c153092d11de23b90048197032c20a4477964a23920e7c1cf08ed006e00d82368723022410e41cf8aae13bc2748ae482e7073c558400982e600244e689df09ea276a197c52907220cba242c4851a39006e077801a890b03546bc447f88fe2b6c5748507159911fe23f8ac709fa2b4223fc4fb0a022b721dfc48508fe2ba42788ae082e70efc0b944459d5611120c6c60503190e0e2ee84dc847b079411e42758dc60e0a0f3c59104e901e6371807881af1b8c06b41cb83c6072a077c1e701dd0ad61b682b4890b121456d42a5854a0a0c0da8ef8878b10cc0cd40f781ee0f120a9c19902a6056423744ed89ee26b2273c60305061c9a271c00d0d3513860068a3a89bb0a743d24451990a114464c44db86322a4a26cc4fb0f3d0fde18383f705450e1e3718386839f073c4ad438f871e09820b9c4f902e510860e086fb1d4d0c960d684208433159c10c832489af261c2748503136d1316753840f0c0a0e820b8c4650546089405840f782e203da1a0c34109890f861d783e089a7126c20942e186da0b82266c5191fed0a7e14f9000899739f41d38e6281932f1406480cd073905ce59984f7167105c60b881731a75132635f86c7032513164cb89a509e2267a257cd3b07be373a1d5ced70caa241a0dcc977161e0b34579412783fe01ec2b381270371032e065821c853f3b5c62783ab182e0a7a254c1b5035a065224fc3070545127604a86fc8937031c266449980ca104a24ac413018e326206ec6e501b905d63718174892728fc5c5418d873206320a5c3e507b2052c6c4448d99aa122c1d98de102da3672245cd1d07663972242cadd09d62b6223fc4e709fa2b92213c6e3084d11f66ce83df1cf911d674084751d0d11de2778ae8886b056426e433986722722213c6eb0de601321e8cd3707be36ea1c3c6eb0de61bdc02640f181e20b92171c3d105c6258a182c3f91e6106160c2838884c706240c081fa8447098c3ad40bd817a09940f08222856b17941c342b188ba138a0adc15b056a12fc1c082b0817b184405e80718b7216fc38a82cb084e1a04038422384460c12213c371054d0e3654b828e845f0e3452840bd817a08bc131cf910446098c182422f85d602f4132822e884306d40e082808623005c08b4305801a278a14dc943014226b2146c315193e2cca05ec617017909764b28aab06222a62049c121037100ae049824e80170004015800b018e009205ec28d04ba16ec05e8f911d3e0044006860305360bfc21a8938853706a4165811f0536023c798836485370b2c18288070cce1b8c37982c505ce109c7c541a5834a036406d8cdc851b07f405e425d83c202f211bc2c5100d02f612e823705960a3421081b505d611dc14d806b060a201c33386e30de6164c5eb839f084e02f416283650bae06440a84477886a0034492442184ba08ba146c25d18ea0a3402183bd054d0a3612e82eb045d089e0498226817b02f4210427b846209ec6454217842e0a32231c1610742005c0658c991d4d11860068a2c88b7123c0df445785da039a1a4ccab0a4501c60388348884f0b2c2ec842712e9)))) (q (q (ReplayFast.packedGroup 6 0x7c00b818f0c22185c640802718c6134c22c8317001a06f4531893f08722932004c18f0b76184430b8615059601941438127001215b422c819500e60f5407b8c8104323a9c5b28387064903de30b844b003503be4d384d709e607e2039c6150b7600242b6812708b2065422980650c22185c165845f1fca03bc0ef4009824e019405a8453059616ec143818f0c2e0dfc11e839f0bae009c00d837d001201cc4d38f05090e0d8407b412788a60b2c2dd828700ca063c093823d073e052c013c027038206b20a5c0b50c2e006c1be8278824f18540c785bf0986019405a82cb0b760a1c30886170ada11643328cb509f601a60de846080cb063c2df85bb0c22185c30a82cb050e114c0a584c300ca10b417c804d196a06b42eb801b1e52073a032c18f0b7e052c26184530b76184430b8615059604fc13b83f900d201b41078065024e009c1cf847f0035052e08881d3059616ec143814b08a610b402b85bf0c2202ec165827509b601fc03e8389099d02ee255813309b602ea0d6c057059616ec1bf85d70c2e18540138c81036a06b40f48b648297114c308861502220872077c48708ba052c26f80ef036a0e1c2098b4f04ed087621682c08433184430b80d107aa10820efcbb3092d0656165843f0791063e30b86151ed9046609782c081df11741ba8eb280e716ec165837f073e13da034cec301de264200dc01b0d2a30ac70f818f028e34ac00680730b8e114c70986d90b021d5c3ae87670fbe01a422c85ed047a175c71a899d1ce101a600d86951966184430a82cb0d6e01a41cf8e870c3a041423a864480e700342dd80728037046465981950c2a07cc30882cb00360b2c2cb823682330654722800d0c220b2c17f85bf02320c4414182a6832b3914006868105fe065416582c50bb206867d984e8832b164c34085c6831f08a41158e45028e34aa0afc6ab043204140ef84de8297159c75981df056504be08880b481e3034c07880430165017e069805e81fb401480888e481e3022c1bb40e1831e124455f900c81a713f4066c07b03fe04f409f80bc814704fc03d81ff1ffd026e089814b07e5006600c8fca80d3078c26440558df61b943798611057500e638b8f6a805700ac55b8a4106862a92015c6b70ce60d2c1a88a9a8033055c1b682cb098212e425f8019027e042c087824f060e126c01c8191069211142358c8b0a461c3c78f82b50056019460c83aa8073130416580190216055c1b6824f021e126c2238307097e04fc097813d03a6061458b83590072306403483f9012a054423040398bde1c5405e837b01f90066260815706da0064223803903860c7401fc0cd054d00e60e9836d02ae12e425f80190982113c22387150bfa00e41ab80cd018e10043218fa5032e026c32f836d06b2026c37582d5038e11ac0ab82cb09f20e2a01cc0190982113c05e84c10032111c22785fd03a60db40ab84b9097e00e41758415059600fc1558ed90e2a0abc02a403f8e2a16e432f8f5b08ae2e1a01ccb4f080a0d5c0e180bc803312fc25c84c103a6034c01c8019007e2f8c291827b01923f5201fc0d3043a3f5401f87150e4d00fe25f84c10032074c069821d01c2148c35984b90072322c1688fd50146055c1b680f1007e306418d811f152603cc0af8ca281e30b2c31580e504fe102c0e1403f86da12fc260801903a6034c10e80e10a461acc7ea8157007e12e401c8c8b014603c433a82e5081601dc0d08f3101023ea459140e182ae0d6428c8f1f032a3094070421d803212fc25c84c102ae0db40e9821d0a461c3c3548280843b034c25c815703a60db41478567169e306426084bf00721acc3c180f08033074c26084b9097e034c01c815706da065c0cc80191fca0d64117821d169e0a3c60c8c06843b14cc0e9801909720b2c7ea82511dd611e42b283f50bb62a4c10e83c284a32d942f7422f9fca08bc128865501c109462638ccb0dda3bac206422f86da0e3201cc15706da11ac5f1822f003211a479586b304623ca42b3828f007108be235836d0552148c268833f0822038414780010aca1e9426240e1881a0e0c20740d3897e12e426081d301c211ac11780d3069108be2358157032e00642998469073a1acc11880391e51034e05180e101a606ec25c84bf08d62f8c260815706da074c154833f044e0bd403b8f3100ba094427140d3897212fc2358be306da074c22c80d281c3028c0ab836d03a608bc1ab836d02ae0384193829d870a28da117c0a3097e12e40ab836d03a606ec14e81970a660e241ce803d05d60c9c3468205045d0a7614e8359098212fc291849d19150a760dd84bf0982055c1b681d303320654222820d04c6322c01e852305d61aa478f829d00ed028e1b686810596180c0e28119014617421e1c0bd0e4d0dee5c38f5a85331b8c17d813682c70dc42f282cb0c2613ec21380c90c323b5c7db8299057e0f0c1088163087a0d641cf86d50c5a0dea131c53304c602d210ecb4f1faa087220dc463092a2e2a1e4c2870dae17b2143c5d5050d072600681c881d31854165805701d2108c2e343118c4e0c4420d41a7801a0f2424440c18b1608043ac871f0eae3a842c08221001a0ecc0d385cd01810d9e200835680a7014c1d4836689b3094c1d6c061065508fe2bd823f03460eb42e743bb880a0d5a1dcc00d206501e603c8fd08607) (q (ReplayFast.packedGroup 6 0xff466081cc80a33794006860d047e068c0288dcd0ebe1e3c2d086131bca0b2c5ef87f508e2330c6278b4f1baa101422182f907be0f7469f8de30a5a0604145406987620ebc679805b1bc9019e2bd85a5082e02ac6ea8ee70bae338a032c1f71455016e03280671bb62f7c034805b07ca0f8c1ec8d3f1bc637542eb8ff709aa03a4178405b801a016c03480671bb6004c6e68fd5074a027c54f811c810700f469f405b80ce376c38c8dcd074a016c6ea83d9001a08ca02dc0671bb61c646e683a5010608d402d4083801a04741f282f71a7d01a60338ddb043e094c6d682010eae1c6c75080690e3237341d280590b1e081c5bb8dd51d5636c2034c2531b5a08043ab8ea10ece003410f82cb17be3edc00480831a7e3f4c6d882950ffa07746e68dd5080e16542eb80688107019c6ed80d907ca257a039c40901c6188a034c3ed0bcd019e03382591b4e094c6d682010eae3a8410f8617022a2b042ca8dcd0ffa0a4c39340678c2e04542e4406585b6369a02dc1471b6d015e01e87d880a303046d6404987c60f746ed8dd5008b0ff417b40358e3a36c2015c02b0a1a14044e2402b879a2c6200fca9708b217b411e85d7053e3b5c0654017815e2d6a00ac25f01122c8a008c603000e146c38880090c36111c005c16309d1001e00487110016005c301861b097a111c0b180150bca0b2c18c801f0d8a1b44015849700223b740038a8104620d6a008c147027e098424b8e9f06d2004412a401f802a002400584bd006a04fc0ce801e806b005c00487110016180c30d84bd088e00540b182b90056051c0068a39134e28dc2468503129500ae7c8858c803f051c09f800d134e03bc2468a3680370b2c0c640178c0607fc03d80150e22005c1cf813f0581005e10884e8802b179416580170c26005437584fb09d100562f2871100120b2c00d8015087e022455d40158036179438882cb002e184c00486d71f22005455d401b802e184c388800904ce097c0ff808900f60e7c09e82c0802f17940048ce2802b07fc03d86d50d8a0b04144400b8016033405a852103fa10b2005c603025e02d4290853318ea17943888009059604641bf800b01a21b1436881fd0b3e1fcc12a8f2908f20982005c7fb0e2202d42908119025e14cc2f2800905960664112815708662a5401e80451db2002c1e786bf071d002e29084b302a50026004800300161d34004800b0006027422980e101fe1c942df85bb0c22185c30a82cb047602d414385ed08b206240c085170bb23e2c0f480bb09320e24131803d050630ac0a4400b803e000c04e800908a6038407f85bf0b76184430b86150596002c0c481810036005400b808b08ca318c14382e906ae07ea00fc003013a002422980e101fe184430a823b18ea12940e3401b85960be400d40158012000c0058189013a114c07080ff0b7e16ec3088615059611641bf823b01660a1c2eb803d05aa136c625400b816a000e22980030146002400184530c22185400580ed047604dc18082768017184430a8009000612442dd86170596002c1bf823d073e08ec14385d7003e00d400a84a5096e0b5200ac067027a00ac00a403583220d8a00fce9d04623b1a005c5bf0012000c248800b003710ec261401580a20cda005c2cb0b7616fc00480030c221854082866505f212440df801f096e12442938b610242042c087813902fa002a001c0090b76184430a8003002a15b400d820b087a13a476b83d2803f19941b5401b8c2a006c30880150006039416586170b76009c00685bf003e023c27482ff054a30ac593401f88b200562dd8003073e185c11e8611001a005412d802b127213a40d2825303ed00560da801509d1000e16585bb001226c436a800306fe0a1c00f803519960d7201ac6150b7e00244d886d50c22006c0018617059616ec1bf82870bae007c013823b001a01240c581e9081a0d7401a8b2703420bfa01acc2b05f60a640e181f7006901260548008806b0de4401401f865a060c16c83628007184430a801b00121b5430b856d020a039400181b50416060c753835f03e212f4237400380121b54308801b0c2a039408285bf08b626c416586170b76114c013800d003e000c049879901f600d4024800b0316154405b4035859618e4753807f05c1000e2dd8067081a087c2dd82cb05620e2c1af8165030e000c28e82030ebe1d0401a833d14be026a01ac3ef18ee12ba001c1870a46320423882030ebe1d0400184ae803f26c407286d50716007c20d835f0a263dda00fc0e5020604143328cb506d6303466284ad001e007c063879900160b242a8832e804f003451c401b8012114c00685bf0c2e40f401a80ff00f60db41b8821f00d20f9459d8bcf17fe32ec80b8481187e1b4c02d40098012003c00b8083031e16ec30b82cb004e006c02b837f047a0e7c2eb832102ba3c8c2ab85d70b960034277800d043e0f747198e5f075209c469482531c39015e01382cb0b760a1c0048453002e020c0c785bf0c22185c30a821f08b20194791805700e601ec5a98bff192230fc01d800d052101ce22c82cb05f2041426184930232054202bc6170c22002416585bb050e009c22c80650c2a15b4184801b031e16fc03482f902be015c26182750222112a034c37108c1019600f8017001e0b2c63184d3062e0dc40344027859616ec1438009001e) (ReplayFast.packedGroup 6 0x29741ed839908cd014e54b8a67183613ac2828a61086a269a017c3b1005e0e946748009002636e2028c03b05b9012601d800d149a008c38b8f6d008300ec30b84431b86118402883a719d236e431c8c4f0aca2a5c29887b4804701046de803b08ee008c0dc83b1005e0e9467482531b723edc38c404180760104024844f0892008c07e89071f6e084465c4049809233a2028c3b30752370c6dc859502c212d456040498076112407e8ed70bb206e41d98dc300a232da020c03b008233a422483fd1b720ea40dc40419b8200ec00682cb004603f410f8fc50422092c6d0807b18f602da01dc05319d200ec0208dc107ce0f741f18d371b7636f47fb86230c0e113a020c03b0082015c0248dbc80af370c0178302808300ec0298ce905b63b9c6d0806f07a100ee02c803b00a633a416585e50e22180c0208dc10476015c2c9800903cd015e02c803b0c061794388805319d201046e0823b0c3601141e8820b00ae2c84067405780b20d9c223404580b200f410680570146067a020c3e707ba34dc02b8dba8077014c674803b1b820f9c1ee83e31a6e36ec6de803d0d3e175c02283ff02e232dc6dc8dc3074e019a01dc05900a633a401d8da1008201cc547812880e72a741e8403b807601bc69b83d107ca175c65b8dbc80df01640298ce9001a00f426c869f1b5236bc1108201052a1d5c3b38ea103ba1ff46dd8db905ee1024047403b9b8600ec306860f203e36f201dcdc3012636e401d8d3707a20f941358dbc807701640298ce900de370c11c803b010a36f401783d9034e36ec2c182f70f3201ca042c0590a9e3f8416b83ba80df370c00684710906123c6df80030c3e07b40a38db280a7014c120822b048a36cc6d485f71b85014e02981fd1a6e0f441f283e70bae36f46e08b5d0bd609ac7f08dc30c1a36e41f5809080a700346d081eb0ebe1cbc0378d3707a203541f283e700a636f46e0826b1b7101be006806f1b7a0ec44bf406f801a36840f587570e3601bc6e083dd1b76175c17b804516ba0fac6dc826f1b8501be20b806f001a153c02486190c2e02fc6e1826707660c34142407b9b42000c23d856a80d7128c135854f009e02b41fd82d480b3016404e80d3078101665a980c70b4a01ec0ff836f06e2032402c806b04c2056c18f406b828e016603580c9018e01ec11685a503fe097c0658c39171e2fbc009829500b101ae06480c700f608b42d281ff06e20c34060825f0196004c0618067074e01ac1c98bf680b3021402c8c64819303247d480cb818e169403d81ff044503260638371028e03245ab83b300cd032603d8295001a2892063c0c70196032464340cb81920db437d807b03fe25d406381af036e0dc4624800d052a28a45138323068a31744d38b6d01f1031e06380c986e213f400482a6818f01ec0ff8371018e3e4409f825f054d031e063807b06da0da460582010ebe1e3c0648cd10652332436a835c81930da403d81ff06e20a9c12f80c706da0d6c04e826d05a5031e006807b174e2e146248295144901ae306807b0b1615e41b785b10ce201aa060c0d301fd013e2a7848f009e130c5a7868d022a02f46098567200d013e247854f04d6128c7f08403094e0304027840505161bc436782d4818313c416b40bb87d2082205bcdc11b7e11cc33040a781aa029a055c4811b8902a6069818481471bcc1d1409f824a3c8204dc6f701ad022616583f681071c4422640698012186a033ca7d12b9019616581d30789016e25380c880a317642f585d903ca00243088b5303ce03a42cb86a90506048a01ac00d058d00be1d78dc2800b16042bc8e148007000c2e8821f000a376c0018048800b00146d3800d00d200bc08e400583fa00147d48cf3001a34fc06a81e104ae23b46f2400583c201440028003049a00d46d68603001a09a4032405180b6000c02840059bca3ea46798db70482003400181fd1a7e035402883b30af20012028c3df0bd6175c6ea40498876113a017c00307ca0f641f185ef1a7e37546f184cd0169001635c8005005d000e001821f009233cc1158245048236b46f28db70b2e2a32001c04919e6000c69f800d00a2249406d8ddb0c2e186405f405180123794006804919e6019c6d380511bb60ed44bf40519bca00340248cf303461d7c3c7805103e9019e001805b83fa34fa001c04919e6000c6f2800d01aa23b2001c09d0006185c6ed800d01b22492024c04901363732024c04901063ea46d3805b1bca2f7c0338d3f007a02241d78c0f1bb6051c0a1813304be003462782430cc21014051820481133ea40898da680cf020c7d48da700b6379404480671bb50226041801317ba3ea46d382cb17be00343308471011216845a78c4f04860be42218405040a0b5c1ab408980b63ea44c4408380b637947d482391b4d012604d80491b9a087c0318bdd181e0224041404980b637947d48da70af62f7c04d8dcd00c62f740448d3f007a01246f1809f075e376c7f0814302661014051c0e3020d02261658088813f2f7403182cb013e34fc044c3e51bb61864044409f9f52369c01d805b1bca018c3068bdf007a01246f187cb0eb21c7c2d9858307420484106409b9f52369c02d8de50c1a024e01d857b001a08e40b58f8d163502462bc824504de3a9458d408f81220b2c01e86230236038a044cbdf07ce0f7c6f18dd50bae))) (q (q (ReplayFast.packedGroup 6 0xb8c1df8071010204044ad84b918820532040c34715460b344ac407192ce2bac1668ab680d31bac04d4065801a252a02bc28d0671013e05784ec809b28845118507143d011e0a080268087251449d403b884a17942b38047078d00de0048260806b105c217842b01921c5c4b040239eda130a00ec71700d10066253808e802b05fc01b8a6e800f001c01d86cf0da2074c00a8019003a010c0968022803b3cec11281db152a01c200cc01503a600ec36886cf000e0064088810d1e76089479e81db007a2a5425440198076007400c8be2803b005401d86d10d9e001c54a801d044a01c200ec0f1002b074c01d86d10d9e001c58b819b1e3a055408b8070800f00ec36786d1000e3e440fe819c800f001c165803b0d9e1b1c35f86d1033a005437981110181005601d86d10d9e067435f86c705960054324804f0081005601d86bf0d8e00c402a86d10d9e0b2c1bf84190b36015a003c06500761b4435f86c70d9e0b2c0268649006a007418e8007010a0054085810f0111013601d86d10d9e013418c811f01520212026c03b0da21b3c02680850102002402040859e7a3cec112802e8103044426e404d80ca00ec36886bf0d8e1b3c1658081010a0134027c0b9009d021635f86c70199020678f803b0da21b3c1658081041e02141128ed903de0a8a042c12d02d102064f78ad3037605a4112406580761b4436386cf05963f4c54a85d917c618ac11e80b70422015e026825e808304fc020404d84c204c409d8225005e098201dc03b09d1010609e82668077010402c803b009a015c03d810b021e0ef4107808100c9015e02680590bfe01040fe84650012190c133404d809a015a040c17b0216043c1838076809b074c01d82cb02ae3c7c1ac8273009a06642b183f880af1c74301805680f7074c0cb81ab036a00bc0d4405783a600ec020805905960a0c151820f036a06ec0628169060a065c03f8022809b1aa40b3403b80b200ec27180458e2217fc034403b80b210ec01d8f18808304fc022804d0daa06ac02b81d3032e01040da80ba80af01341ac8045027e016438880110daa179402b860300f5015e16586f3070e074c5408197012e02440da8ed909fd01362718045027e067436586c30a42020402c843b0bca03241658613009901162718081027e0164165843b0e221794008804500ae1b14301804d809a130a02bc059002231d43888175044a03747a5846d01ce03ac04f8ed915e1011602c8533001217943888085059610ec28c86c31dd6180c0348057009a0c240228447057e031a042c08b010a0164040824904ae10ec0088613088e006c261408b810a1c440648058810b0164124871d1e3e139a040c31d00b101c62e88ed9054d01061ac804080b3003467640418bb2030c13e402b80562c3401583530056270201ac2cb006a010432480478d7e0162020c0350e2a19fc01fc0550bd900d603886130e2a022c0598043015a00fc020854f096a154c25d8047040a00d2020c03f015a01c404580b30086184c30b853303fa033c04080410e2a111c05f8013011a009c2fa8381006900fe0568071010a00fc223408580e2022c05980430c2631d438a854f096a12ec04284e0815b01c406781fd0c2e184c299831d010102360eb84b109e9022e03886130c2e14cc0fe80cf0102022c0468050810302b404040cf8196190a040c71504ce020405e40cd8a660e42038c0710c060422038c61100e1032e045808d00e5029e10f83ad0025028605080268133003401480a6812b025404c401786ca005a024c3a108120122049caab15420d1c56e407d81260542017c2cb00fe01f401740c98c0601a2041c0310d4e020a063c39104c102ee30182a30e4d016602c80ba8037016400d409980b20262061c059044d030602c8172817301640f140b780b2085a051c0590429027e02c83da813b0164187409380b21142048c0590881023e02c8396810b01640e3408380b203d2040c05907ad01ee02c80d0809b0164026407780b2093a039c05906ad01be02c831680d70164198405b80b2072a02bc0590475000602c800080ab01640f9405380b20762028c0590385013e02c8192809301643f1403180b200c2023c0590675007602c86630636007402383fb03aa016400e831b0cc6011c1fd82cb01720bb41e7404780b20b2c00e8c190cc6165c02485bf0172079a00ec01d1ea218ac1a6401d8636198c028831b0cc600740bb8048803b012402c8f511832013c34780470636198c165801d17ae107c1f482eb013e07142f082a2803b01642b6801c808f0164129808105ce06c40a7804680a30d54024404f9ea20b7c60c82cb009e166c2e9837e809f0c6c7a882df009e014407987150bdd01461a680ac809f016460c82cb0b2e01541f881c4809317442af87268083016403b403b82c6111a017c05903a60cd2011c0590711004e00982ad043e1edc009c21f03c21ea2003c0590d0e19f42de81f309420aea001c0031b7a180c01d800d127e036406d8d3719d200f463a869f093e1182001c0070076003452682c30c2e01046e183a71b72013c001826b088e185c20b84e5001a0744230830d0cee0afc02d8a65096201aa003c0590046370401d800d0596180c0248051005e36f430b8dc314c6111c1d983a719d236e41fe801300c6014c18b800701061bac35183b70d4e) (ReplayFast.packedGroup 5 0x9940078f91169e129c00880150c3200fa00ac059000e00542d087990012004400d8f31015d006e5ad829c802b16843cc85fd00220b2c003801f1e620052007c0590012003a00cc24706b900461658007003217f400880bd00da084c0374011803217f438882cb000e018c02c8009002201a4037803b00a6084c00d84c30886008a00cc7110596001c62780bd0e32018c02c80cf007604f4008806900d610dc1858b790d861afc04184a3008e081412e400396fa0ee40558002802f00a403d4013812a1bf2007c267000f13a4007800700261d4476b40138026138a007c017001a138c0078059002228ea00bc00d0861003e0a384e306ca016400b82491d3e003c03c880b0032138c0578365016a0164004830d001a019c03289a7069e0284021401980b2005c12484e306ca3a7c0078079101602bc0048027003a019a00bc4e3015e0d9402c8009006e005c5908c4f00420a7200bc4e3002e184c30c801900621a6402c80af06ca02d420b8009061a00ac1a78025004d00ae01581c880331bac00b802f09c60d94309861900b2002422c800d0d0a0064027402f8632016200bc4e300b2051c0048017053900b603180a2803b2c845ad84b70059004e0a3804b053a004c17e8711033e001454b839a80270bf4388819f003a320415b80270966001462784a300260b5416b849d00a1004e0098135028a0adc189804d008200dc22a81fd00f9007638b80390c36019c25b88f5003900b67f0848b00420e741f38fdd069d00966268025014a0a6a012c91b1242145449140018002012200ac09d06c900160028fd50e4e17f45b285d719bd001602c821f05960c9c271860d003a0a4c02285ff007200b402b813d149e00d42148fa9002a00140bf807f059e0dcc150812b00e60c1c2db8381004d00762718059043e0c9c006860300be00740b28a49026600bc00a805d004a02540bf8005007a0f7c019405f89c6180c30d8711064e04f401a800d00be10a400a89a702da0d94150405f80b21c5c064403d9ce60e9c72f4015802a0a5a01ac3e114dd005600a8026804b3ea41934015864e00540fe814700c10056193803d019602c40b2805f014e0b2c19580250876037c01a81fd002900d601a82e2802b001400a4061864e018412f805880af051c193404b80120162020c315072a015a014c05900523e4402040298052042c0878009009500a6014807680970c1c3934029800e01c421d8009036a06cc017817902f604440ac8165043e043c0be82cb0866012c0148341089e0692014cd791a3a00a424280750e5a1ccc04c8087190a394a038c15902ae05e40be8009022210ec1e5813d0126)) (q (ReplayFast.packedGroup 3 0x12001c29d0002000c00386171fc2004c0678001004e11f400483a709960f7c6c1400988fa0f9c1ee83a71afd001e0008007053a0164004801104ce07f410d800d1fc2005c4d3800f02de3e441774011800201640048326801f1f4c1d98af88007012c0024001800e000462780bd0002004420e4001801e0164004801500060adc5a78b210b421e64121806300220b2c067802700fe050c259800105e601f2000c2d705aa050c0004003801e00545a784a70c3201542fe801b0b421e64121813d0022001c02d8019000600342598a3a80330064199829e803700c4253802c802b016400480070579003e00380590012) (ReplayFast.packedGroup 0 0x138c00180050002002c02c40018006000454e890709d10016025829d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24676 : (runProg 6 (evenMask 217) (s24676,get4 s24676 0) p24676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h72 h76 h86 h88 h90 h96 h100 h102 h108 h114 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s24676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R (R (R Z5226 u26 26) u90 90) u102 102),Z922,Z922⟩,⟨Z2007,Z6208,Z2007,Z2007⟩,⟨(R u127 Z2846 127),Z7240,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4300 u86 86),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1077 24),(R (R Z5430 u26 26) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u34 Z2156 34),Z6510,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u108 Z3105 108),Z7819,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z481 u12 12),Z4636,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1382,(R Z5725 u96 96),Z1382,Z1382⟩,⟨Z2362,Z6761,Z2362,Z2362⟩,(R u63 Z3267 63)⟩,⟨⟨Z706,(R (R Z4866 u72 72) u100 100),Z706,Z706⟩,⟨(R u34 Z1723 34),Z6034,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7002,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u72 72) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z971 24),Z5297,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2035,Z6264,Z2035,Z2035⟩,⟨(R u49 Z2921 49),Z7387,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z262,(R (R (R Z4384 u26 26) u90 90) u100 100),Z262,Z262⟩,⟨(R Z1177 u88 88),(R (R Z5525 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),Z6600,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4764 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,(R Z5792 u102 102),Z1447,Z1447⟩,⟨Z2393,Z6849,Z2393,Z2393⟩,Z3321⟩,⟨⟨(R u15 Z727 15),(R Z4897 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),Z6080,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z7042,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4160,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z987 24),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2053,Z6326,Z2053,Z2053⟩,⟨(R Z2987 u26 26),Z7660,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),Z4496,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1196 24),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6660,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3209⟩,⟨⟨(R u76 Z608 76),(R (R Z4792 u72 72) u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1500,Z5918,Z1500,Z1500⟩,⟨Z2454,Z6901,Z2454,Z2454⟩,Z3418⟩,⟨⟨(R u79 Z754 79),(R (R Z5148 u100 100) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z6124,Z1885,Z1885⟩,⟨(R (R Z2694 u100 100) u114 114),Z7124,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4232,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1019 u88 88),(R (R Z5385 u86 86) u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2119,Z6446,Z2119,Z2119⟩,⟨(R u127 Z3050 127),Z7770,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4568 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R (R Z5577 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,Z6723,Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5986,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2520 49),Z6939,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5193 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1933,Z6168,Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z7167,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R Z5231 u26 26) u90 90),Z940,Z940⟩,⟨Z2016,Z6220,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z7245,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4314 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1082,(R Z5460 u96 96),Z1082,Z1082⟩,⟨Z2168,Z6524,Z2168,Z2168⟩,⟨(R u108 Z3109 108),Z7839,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4656,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1390,(R (R Z5753 u100 100) u102 102),Z1390,Z1390⟩,⟨Z2366,Z6784,Z2366,Z2366⟩,(R u63 Z3271 63)⟩,⟨⟨Z712,(R (R Z4872 u72 72) u102 102),Z712,Z712⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6042,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2597 49),Z7010,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4028 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z975 24),(R (R Z5316 u86 86) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2040,Z6278,Z2040,Z2040⟩,⟨(R u113 Z2946 113),Z7437,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z269,(R (R Z4400 u26 26) u90 90),Z269,Z269⟩,⟨(R u24 Z1184 24),(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 Z2224 108),Z6616,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R Z5801 u102 102),Z1471,Z1471⟩,⟨(R Z2398 u102 102),Z6856,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3351⟩,⟨⟨(R u79 Z742 79),(R (R Z5077 u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u34 Z1822 34),Z6092,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2656,Z7057,Z2656,Z2656⟩,Z3686⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4172,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z998,(R (R Z5369 u86 86) u96 96),Z998,Z998⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6338,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2992,Z7675,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4520 u96 96) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1200 24),(R (R (R Z5553 u26 26) u90 90) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2302,Z6690,Z2302,Z2302⟩,Z3215⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1508,Z5956,Z1508,Z1508⟩,⟨(R Z2477 u44 44),Z6908,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3456⟩,⟨⟨(R u15 Z761 15),(R Z5158 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1897 u33 33),Z6136,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2699 u100 100) u114 114),Z7139,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4252,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R Z5393 u86 86),Z1023,Z1023⟩,⟨Z2131,Z6464,Z2131,Z2131⟩,⟨(R u127 Z3061 127),Z7784,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4584 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1287,(R (R Z5583 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2350,Z6737,Z2350,Z2350⟩,(R u127 Z3252 127)⟩,⟨⟨Z682,(R (R Z4828 u72 72) u100 100),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5998,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6974,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3519⟩,⟨⟨Z864,(R Z5201 u86 86),Z864,Z864⟩,⟨(R Z1948 u54 54),Z6176,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2801 u86 86) u114 114) 118),Z7177,(R u118 (R (R Z2801 u86 86) u114 114) 118),(R u118 (R (R Z2801 u86 86) u114 114) 118)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3984 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z5261 u96 96),Z950,Z950⟩,⟨Z2027,Z6232,Z2027,Z2027⟩,⟨(R u118 Z2886 118),Z7265,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4332 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R Z5478 u102 102),Z1093,Z1093⟩,⟨(R u108 Z2175 108),Z6574,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3115⟩,⟨⟨(R u76 Z498 76),Z4684,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1401,(R (R Z5760 u100 100) u102 102),Z1401,Z1401⟩,⟨Z2377,Z6822,Z2377,Z2377⟩,(R u127 Z3292 127)⟩,⟨⟨Z716,(R Z4879 u72 72),Z716,Z716⟩,⟨Z1770,Z6056,Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z7016,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4044 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R (R Z5327 u26 26) u86 86) u90 90),Z979,Z979⟩,⟨Z2044,Z6290,Z2044,Z2044⟩,⟨(R u113 Z2955 113),Z7458,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4428 u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1188 24),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2271 108),Z6632,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u76 Z599 76),(R Z4776 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1481,(R Z5811 u102 102),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6878,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z746 79),(R (R Z5103 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 Z1831 34),Z6104,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2669,Z7081,Z2669,Z2669⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z5375 u86 86) u100 100),Z1005,Z1005⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u114 114),Z7706,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z354,(R Z4536 u96 96),Z354,Z354⟩,⟨Z1235,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1235,Z1235⟩,⟨Z2326,Z6706,Z2326,Z2326⟩,(R u118 Z3221 118)⟩,⟨⟨(R u15 Z634 15),(R Z4806 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1515,Z5964,Z1515,Z1515⟩,⟨(R u108 Z2493 108),Z6914,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3464⟩,⟨⟨(R u15 Z768 15),Z5166,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),Z6144,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z7146,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3760⟩⟩,⟨⟨⟨Z151,(R (R Z4274 u86 86) u100 100),Z151,Z151⟩,⟨Z1046,(R Z5402 u86 86),Z1046,Z1046⟩,⟨Z2136,Z6478,Z2136,Z2136⟩,⟨Z3071,Z7799,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4600 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5688,Z1345,Z1345⟩,⟨Z2354,Z6745,Z2354,Z2354⟩,(R u127 Z3256 127)⟩,⟨⟨Z690,(R (R Z4852 u72 72) u96 96),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6008,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6983,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3560⟩,⟨⟨(R Z888 u26 26),(R Z5211 u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,Z6188,Z1989,Z1989⟩,⟨Z2806,Z7193,Z2806,Z2806⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R Z5273 u100 100),Z966,Z966⟩,⟨Z2031,Z6248,Z2031,Z2031⟩,⟨(R u118 Z2899 118),Z7334,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4352,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,(R (R Z5514 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,Z3124⟩,⟨⟨(R u15 Z531 15),Z4712,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1428 76),(R Z5785 u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2384,Z6830,Z2384,Z2384⟩,Z3317⟩,⟨⟨Z720,(R Z4886 u72 72),Z720,Z720⟩,⟨Z1808,Z6070,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z7023,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4140,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z983 24),(R (R (R (R Z5331 u26 26) u86 86) u90 90) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2048,Z6302,Z2048,Z2048⟩,⟨Z2965,Z7653,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4460,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1192 24),(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6644,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3196⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R (R Z4785 u26 26) u72 72) u86 86) u90 90),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1495,Z5865,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6893,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3380⟩,⟨⟨(R u79 Z750 79),(R (R Z5111 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨Z2678,Z7119,Z2678,Z2678⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4216 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1012,(R (R Z5381 u86 86) u100 100),Z1012,Z1012⟩,⟨(R Z2104 u33 33),Z6428,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3025 63),Z7715,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4552 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1259 u26 26),(R (R Z5567 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2338,Z6716,Z2338,Z2338⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z5972,Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z6929,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5177,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1925 34),Z6156,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7155,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3765⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4288 u86 86),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1071 u86 86),(R (R Z5419 u26 26) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,Z6492,Z2146,Z2146⟩,⟨(R Z3094 u44 44),Z7805,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4616 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5714 u96 96) u100 100),Z1369,Z1369⟩,⟨Z2358,Z6752,Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨Z702,(R (R Z4860 u72 72) u100 100),Z702,Z702⟩,⟨Z1629,Z6026,Z1629,Z1629⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6988,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3589⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z5219,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z2002,Z6200,Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z7216,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R (R Z5228 u26 26) u90 90),Z934,Z934⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨(R u127 Z2847 127),Z7241,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,(R Z4306 u86 86),Z194,Z194⟩,⟨(R u24 Z1078 24),(R (R Z5454 u96 96) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2163 108),Z6518,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3106,Z7822,Z3106,Z3106⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4640,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1387,(R Z5732 u96 96),Z1387,Z1387⟩,⟨Z2363,Z6767,Z2363,Z2363⟩,(R u63 Z3268 63)⟩,⟨⟨Z707,(R (R Z4868 u72 72) u102 102),Z707,Z707⟩,⟨(R u34 Z1729 34),Z6036,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2594,Z7005,Z2594,Z2594⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u72 72) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z5309,Z972,Z972⟩,⟨Z2036,Z6268,Z2036,Z2036⟩,⟨(R u49 Z2932 49),Z7423,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z263,(R (R (R Z4388 u26 26) u90 90) u102 102),Z263,Z263⟩,⟨(R Z1179 u88 88),(R (R Z5529 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),Z6602,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z551 79),(R Z4767 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R Z5796 u102 102),Z1452,Z1452⟩,⟨(R Z2395 u102 102),Z6850,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3323⟩,⟨⟨(R u15 Z728 15),(R Z4898 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z6086,Z1817,Z1817⟩,⟨Z2645,Z7049,Z2645,Z2645⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z988 24),(R (R (R Z5363 u86 86) u96 96) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2064,Z6328,Z2064,Z2064⟩,⟨(R Z2989 u26 26),Z7663,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4500,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1197 24),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6664,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u118 Z3211 118)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4795 u72 72) u86 86),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1502,Z5922,Z1502,Z1502⟩,⟨Z2469,Z6902,Z2469,Z2469⟩,Z3420⟩,⟨⟨(R u79 Z755 79),(R Z5152 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u33 33),Z6126,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2695 u114 114),Z7125,(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1020,(R (R Z5386 u86 86) u102 102),Z1020,Z1020⟩,⟨Z2121,Z6448,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7772,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4572 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R (R Z5578 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6724,Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5988,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6943,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1935 34),Z6170,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2745 113),Z7169,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3885,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z941,(R (R Z5258 u96 96) u100 100),Z941,Z941⟩,⟨Z2019,Z6222,Z2019,Z2019⟩,⟨Z2855,Z7247,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4316 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1087 24),(R Z5461 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2169,Z6530,Z2169,Z2169⟩,⟨(R u108 Z3111 108),Z7841,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u76 Z486 76),Z4664,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1392,(R (R Z5756 u100 100) u102 102),Z1392,Z1392⟩,⟨Z2367,Z6786,Z2367,Z2367⟩,(R u63 Z3272 63)⟩,⟨⟨Z713,(R (R Z4873 u72 72) u102 102),Z713,Z713⟩,⟨(R u34 (R Z1735 u33 33) 34),Z6050,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2598 49),Z7012,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4032 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z976 24),(R (R Z5318 u86 86) u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2041,Z6280,Z2041,Z2041⟩,⟨(R u113 Z2947 113),Z7440,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z270,(R (R Z4404 u26 26) u90 90),Z270,Z270⟩,⟨(R u24 Z1185 24),(R (R (R Z5535 u26 26) u90 90) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2225 108),Z6620,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z4773 u72 72) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1478,(R Z5803 u102 102),Z1478,Z1478⟩,⟨(R Z2399 u102 102),Z6865,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3352⟩,⟨⟨(R u79 Z743 79),(R (R Z5078 u86 86) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1824,Z6098,Z1824,Z1824⟩,⟨Z2657,Z7062,Z2657,Z2657⟩,Z3688⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨Z999,(R (R Z5370 u86 86) u96 96),Z999,Z999⟩,⟨(R (R Z2080 u72 72) u102 102),Z6346,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2997,Z7677,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z344 79),(R Z4524 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2303,Z6692,Z2303,Z2303⟩,(R u118 Z3217 118)⟩,⟨⟨Z618,(R (R Z4802 u72 72) u96 96),Z618,Z618⟩,⟨Z1509,Z5958,Z1509,Z1509⟩,⟨Z2478,Z6909,Z2478,Z2478⟩,Z3458⟩,⟨⟨(R u15 Z762 15),(R Z5160 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,Z6138,Z1911,Z1911⟩,⟨Z2700,Z7142,Z2700,Z2700⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4256 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,(R Z5398 u86 86),Z1025,Z1025⟩,⟨Z2133,Z6466,Z2133,Z2133⟩,⟨(R u127 Z3062 127),Z7786,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4592 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5585 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2351,Z6739,Z2351,Z2351⟩,(R u127 Z3253 127)⟩,⟨⟨Z686,(R Z4831 u72 72),Z686,Z686⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6000,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6975,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3546⟩,⟨⟨(R Z885 u26 26),(R Z5204 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,Z6182,Z1977,Z1977⟩,⟨(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),Z7185,(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u72 72) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R Z5265 u96 96),Z960,Z960⟩,⟨Z2028,Z6242,Z2028,Z2028⟩,⟨(R u118 Z2888 118),Z7274,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4336 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z5489,Z1129,Z1129⟩,⟨(R u108 Z2178 108),Z6576,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R Z510 u90 90),Z4696,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1403,(R Z5764 u100 100),Z1403,Z1403⟩,⟨Z2378,Z6823,Z2378,Z2378⟩,(R u127 Z3293 127)⟩,⟨⟨Z717,(R Z4883 u72 72),Z717,Z717⟩,⟨Z1783,Z6058,Z1783,Z1783⟩,⟨(R u113 Z2622 113),Z7018,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4128 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R (R (R Z5328 u26 26) u86 86) u90 90),Z980,Z980⟩,⟨Z2045,Z6292,Z2045,Z2045⟩,⟨(R u113 Z2956 113),Z7461,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4436 u102 102),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1189 24),(R (R (R Z5539 u26 26) u90 90) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6638,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4777 u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1482,(R Z5813 u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6880,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3375⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5104 u26 26) u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1834 34),Z6106,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2670,Z7107,Z2670,Z2670⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4204,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R (R Z5377 u86 86) u100 100),Z1006,Z1006⟩,⟨Z2084,Z6420,Z2084,Z2084⟩,⟨(R (R Z3016 u90 90) u114 114),Z7708,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z364,(R Z4540 u96 96),Z364,Z364⟩,⟨Z1247,(R (R Z5559 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2327,Z6708,Z2327,Z2327⟩,Z3222⟩,⟨⟨(R u79 Z645 79),(R Z4809 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5966,Z1516,Z1516⟩,⟨(R u108 Z2498 108),Z6916,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3465⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5167,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1920 u102 102),Z6146,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7148,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3761⟩⟩,⟨⟨⟨Z160,(R (R Z4276 u86 86) u100 100),Z160,Z160⟩,⟨Z1063,(R Z5408 u86 86),Z1063,Z1063⟩,⟨(R u34 Z2141 34),Z6480,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3073,Z7800,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z447 65),(R Z4604 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1363,Z1363⟩,⟨Z2355,Z6747,Z2355,Z2355⟩,(R u127 Z3257 127)⟩,⟨⟨Z691,(R (R Z4855 u72 72) u96 96),Z691,Z691⟩,⟨(R u24 Z1617 24),Z6014,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2537 113),Z6984,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3575⟩,⟨⟨(R Z889 u26 26),(R Z5212 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1990,Z6190,Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z7194,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z5277 u102 102),Z967,Z967⟩,⟨Z2032,Z6250,Z2032,Z2032⟩,⟨(R Z2910 u88 88),Z7340,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4360,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R (R (R Z5521 u26 26) u90 90) u96 96),Z1168,Z1168⟩,⟨Z2204,Z6590,Z2204,Z2204⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4757 u72 72) u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1430 76),(R Z5789 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2386,Z6832,Z2386,Z2386⟩,Z3318⟩,⟨⟨Z721,(R Z4888 u72 72),Z721,Z721⟩,⟨(R Z1812 u100 100),Z6072,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z7026,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4148 u96 96),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z984,(R (R (R Z5333 u26 26) u86 86) u90 90),Z984,Z984⟩,⟨Z2049,Z6306,Z2049,Z2049⟩,⟨Z2971,Z7654,Z2971,Z2971⟩⟩,⟨⟨Z300,(R Z4472 u96 96),Z300,Z300⟩,⟨(R u24 Z1193 24),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u108 Z2280 108),Z6650,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3198 u54 54)⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4788 u72 72) u86 86) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1496,Z5882,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6894,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3395⟩,⟨⟨(R u79 Z751 79),(R (R Z5114 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z6118,Z1873,Z1873⟩,⟨Z2680,Z7120,Z2680,Z2680⟩,Z3721⟩⟩,⟨⟨⟨Z113,(R Z4220 u102 102),Z113,Z113⟩,⟨Z1016,(R (R Z5382 u86 86) u102 102),Z1016,Z1016⟩,⟨(R Z2107 u33 33),Z6434,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3037 63),Z7722,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4556 u100 100) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1260 u26 26),(R (R Z5568 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2342,Z6719,Z2342,Z2342⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5978,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2514 49),Z6934,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5183,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1928,Z6158,Z1928,Z1928⟩,⟨(R u113 Z2738 113),Z7157,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3767⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4292 u86 86),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1072 u86 86),(R (R (R Z5420 u26 26) u90 90) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u34 Z2153 34),Z6498,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z3096 u44 44),Z7807,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z455,(R Z4620 u102 102),Z455,Z455⟩,⟨Z1371,(R (R Z5715 u96 96) u100 100),Z1371,Z1371⟩,⟨Z2359,Z6753,Z2359,Z2359⟩,(R u127 Z3261 127)⟩,⟨⟨Z703,(R (R Z4861 u72 72) u100 100),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6028,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6989,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3595⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5222 u26 26) u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2003,Z6202,Z2003,Z2003⟩,⟨(R u127 Z2837 127),Z7227,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,(R (R Z5229 u26 26) u90 90),Z935,Z935⟩,⟨Z2010,Z6212,Z2010,Z2010⟩,⟨(R u127 Z2849 127),Z7242,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4308 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1079 24),(R (R Z5455 u96 96) u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2165 108),Z6520,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),Z7827,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4648,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1388,(R Z5733 u96 96),Z1388,Z1388⟩,⟨Z2364,Z6776,Z2364,Z2364⟩,(R u63 Z3269 63)⟩,⟨⟨Z708,(R (R Z4869 u72 72) u102 102),Z708,Z708⟩,⟨(R u34 Z1730 34),Z6038,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2595 49),Z7006,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4020 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R (R (R Z5313 u26 26) u86 86) u90 90),Z973,Z973⟩,⟨Z2037,Z6270,Z2037,Z2037⟩,⟨(R u113 Z2940 113),Z7435,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z267,(R (R Z4392 u26 26) u90 90),Z267,Z267⟩,⟨(R Z1180 u88 88),(R (R Z5531 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2218 108),Z6604,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4768 u72 72) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1453,(R Z5797 u102 102),Z1453,Z1453⟩,⟨(R Z2396 u102 102),Z6852,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3324⟩,⟨⟨(R u15 Z731 15),(R Z4900 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u34 Z1819 34),Z6088,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2647,Z7050,Z2647,Z2647⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z989 24),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6334,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),Z7669,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4512,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),(R (R (R Z5551 u26 26) u90 90) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2295,Z6670,Z2295,Z2295⟩,(R u118 Z3212 118)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4796 u72 72) u86 86),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1503,Z5930,Z1503,Z1503⟩,⟨Z2470,Z6905,Z2470,Z2470⟩,Z3451⟩,⟨⟨(R u79 Z757 79),(R Z5153 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u33 33),Z6128,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R (R Z2696 u100 100) u114 114),Z7127,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4240,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),(R (R Z5388 u86 86) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,Z6458,Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z7779,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4576 u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1285 u90 90),(R (R Z5580 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6727,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨Z671,(R (R (R Z4824 u26 26) u72 72) u90 90),Z671,Z671⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5994,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6971,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5197 u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u34 Z1937 34),Z6172,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2781 118),Z7171,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3930 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z948,(R (R Z5259 u96 96) u102 102),Z948,Z948⟩,⟨Z2024,Z6224,Z2024,Z2024⟩,⟨Z2859,Z7258,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z4324,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1088 24),(R Z5463 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2172,Z6570,Z2172,Z2172⟩,(R u108 Z3113 108)⟩,⟨⟨Z492,Z4668,Z492,Z492⟩,⟨Z1394,(R (R Z5757 u100 100) u102 102),Z1394,Z1394⟩,⟨Z2368,Z6790,Z2368,Z2368⟩,(R u63 Z3274 63)⟩,⟨⟨Z714,(R Z4876 u72 72),Z714,Z714⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6052,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2606 49),Z7013,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4036 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z977 24),(R Z5323 u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2042,Z6282,Z2042,Z2042⟩,⟨(R u113 Z2952 113),Z7441,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z272,(R (R Z4408 u26 26) u90 90),Z272,Z272⟩,⟨(R u24 Z1186 24),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2241,Z6626,Z2241,Z2241⟩,(R u127 Z3163 127)⟩,⟨⟨(R u76 Z594 76),(R (R Z4774 u72 72) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1479,(R Z5807 u102 102),Z1479,Z1479⟩,⟨(R Z2400 u102 102),Z6866,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3353⟩,⟨⟨(R u79 Z744 79),(R Z5084 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,Z6100,Z1828,Z1828⟩,⟨Z2665,Z7067,Z2665,Z2665⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4188,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,(R (R (R Z5373 u86 86) u100 100) u102 102),Z1000,Z1000⟩,⟨(R (R Z2081 u72 72) u100 100),Z6406,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z3012 u114 114),Z7698,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4528 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z5555 u26 26) u90 90) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2318,Z6698,Z2318,Z2318⟩,(R u118 Z3218 118)⟩,⟨⟨(R u15 Z621 15),(R (R Z4803 u72 72) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5960,Z1510,Z1510⟩,⟨(R Z2479 u44 44),Z6910,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3460⟩,⟨⟨(R u15 Z766 15),(R Z5161 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z6140,Z1913,Z1913⟩,⟨(R u49 Z2712 49),Z7144,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4264 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R Z5399 u86 86),Z1037,Z1037⟩,⟨Z2134,Z6468,Z2134,Z2134⟩,⟨(R u127 Z3063 127),Z7791,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4593 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5601 u96 96),Z1343,Z1343⟩,⟨Z2352,Z6742,Z2352,Z2352⟩,(R u127 Z3254 127)⟩,⟨⟨Z688,(R (R (R Z4849 u72 72) u96 96) u100 100),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6002,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6978,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3553⟩,⟨⟨(R Z886 u26 26),(R Z5205 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1978,Z6184,Z1978,Z1978⟩,⟨(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),Z7190,(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R (R Z5268 u100 100) u102 102),Z964,Z964⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨(R u118 Z2896 118),Z7275,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4340,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1130 24),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2181,Z6580,Z2181,Z2181⟩,(R u108 Z3117 108)⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨Z1412,(R Z5774 u100 100),Z1412,Z1412⟩,⟨Z2380,Z6826,Z2380,Z2380⟩,(R u127 Z3295 127)⟩,⟨⟨Z718,(R Z4884 u72 72),Z718,Z718⟩,⟨(R Z1788 u33 33),Z6066,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2623 113),Z7019,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4132,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u24 Z981 24),(R (R (R (R Z5329 u26 26) u86 86) u90 90) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2046,Z6298,Z2046,Z2046⟩,⟨(R u113 Z2958 113),Z7470,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4440,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 Z2274 108),Z6640,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3175⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4781 u72 72),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1490,Z5824,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6884,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3376⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1837,Z6108,Z1837,Z1837⟩,⟨Z2671,Z7112,Z2671,Z2671⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4208,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1010,(R (R Z5378 u86 86) u100 100),Z1010,Z1010⟩,⟨Z2095,Z6424,Z2095,Z2095⟩,⟨(R (R Z3017 u90 90) u114 114),Z7711,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4544 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1248,(R (R Z5561 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2329,Z6713,Z2329,Z2329⟩,(R u118 Z3223 118)⟩,⟨⟨(R u79 Z646 79),(R Z4810 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,Z5968,Z1520,Z1520⟩,⟨Z2504,Z6917,Z2504,Z2504⟩,Z3467⟩,⟨⟨(R u79 Z788 79),Z5173,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1922 u102 102),Z6148,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7151,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4280 u86 86) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1064,(R Z5414 u86 86),Z1064,Z1064⟩,⟨(R u34 Z2144 34),Z6482,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3082,Z7802,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),(R Z4608 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5709 u96 96) u100 100),Z1364,Z1364⟩,⟨Z2356,Z6748,Z2356,Z2356⟩,(R u127 Z3258 127)⟩,⟨⟨Z694,(R (R Z4856 u72 72) u96 96),Z694,Z694⟩,⟨(R u24 Z1623 24),Z6016,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6985,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3578⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5213 u102 102),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1999,Z6192,Z1999,Z1999⟩,⟨(R u63 Z2820 63),Z7195,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4004 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5282 u102 102),Z969,Z969⟩,⟨Z2033,Z6258,Z2033,Z2033⟩,⟨Z2912,Z7370,Z2912,Z2912⟩⟩,⟨⟨Z247,(R (R (R Z4378 u26 26) u90 90) u96 96),Z247,Z247⟩,⟨Z1171,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1171,Z1171⟩,⟨(R Z2210 u44 44),Z6592,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4758 u72 72) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5790 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2387,Z6835,Z2387,Z2387⟩,Z3319⟩,⟨⟨Z722,(R Z4890 u72 72),Z722,Z722⟩,⟨(R Z1813 u100 100),Z6074,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z7031,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4152 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,(R (R (R Z5337 u26 26) u86 86) u90 90),Z985,Z985⟩,⟨Z2050,Z6314,Z2050,Z2050⟩,⟨Z2977,Z7657,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z305 15),(R Z4476 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1194 24),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6652,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R Z3201 u54 54)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z4789 u72 72) u86 86) u100 100),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1497,Z5886,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6895,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3412⟩,⟨⟨(R u79 Z752 79),(R (R Z5138 u96 96) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1874,Z6120,Z1874,Z1874⟩,⟨Z2682,Z7121,Z2682,Z2682⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4224,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1017 u88 88),(R (R Z5383 u86 86) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2108 u33 33),Z6438,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3045 127),Z7727,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z375,(R Z4560 u100 100),Z375,Z375⟩,⟨Z1273,(R (R Z5571 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2343,Z6720,Z2343,Z2343⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5982,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6935,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5186,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1929 34),Z6160,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2739 113),Z7159,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4296 u86 86),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1074 u86 86),(R (R (R Z5421 u26 26) u90 90) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z2154 34),Z6500,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3099,Z7812,Z3099,Z3099⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨Z1376,(R (R Z5716 u96 96) u100 100),Z1376,Z1376⟩,⟨Z2360,Z6755,Z2360,Z2360⟩,(R u127 Z3262 127)⟩,⟨⟨Z704,(R (R Z4864 u72 72) u100 100),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6030,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6991,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3596⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z5224 u26 26) u90 90) u96 96),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2004,Z6204,Z2004,Z2004⟩,⟨(R u127 Z2840 127),Z7235,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z939,(R (R Z5230 u26 26) u90 90),Z939,Z939⟩,⟨Z2015,Z6218,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z7244,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4312 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,(R Z5457 u96 96),Z1081,Z1081⟩,⟨(R u108 Z2166 108),Z6522,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3108,Z7829,Z3108,Z3108⟩⟩,⟨⟨(R Z484 u26 26),Z4652,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1389,(R Z5735 u96 96),Z1389,Z1389⟩,⟨Z2365,Z6782,Z2365,Z2365⟩,(R u63 Z3270 63)⟩,⟨⟨Z711,(R (R Z4870 u72 72) u102 102),Z711,Z711⟩,⟨(R u34 (R Z1733 u33 33) 34),Z6040,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2596 49),Z7009,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R Z4024 u72 72),Z35,Z35⟩,⟨Z974,(R Z5315 u86 86),Z974,Z974⟩,⟨Z2039,Z6272,Z2039,Z2039⟩,⟨(R u113 Z2943 113),Z7436,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z268,(R (R Z4396 u26 26) u90 90),Z268,Z268⟩,⟨(R u24 Z1183 24),(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2223 108),Z6608,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z556 79),(R Z4769 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z5798 u102 102),Z1470,Z1470⟩,⟨Z2397,Z6853,Z2397,Z2397⟩,Z3345⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u34 Z1821 34),Z6090,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2655,Z7052,Z2655,Z2655⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4169,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R (R Z5366 u86 86) u96 96),Z990,Z990⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6336,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2991 u26 26),Z7670,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4516 u96 96) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1199 24),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2300,Z6672,Z2300,Z2300⟩,(R u118 Z3214 118)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4798 u72 72) u86 86),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1504,Z5954,Z1504,Z1504⟩,⟨(R Z2476 u44 44),Z6906,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3452⟩,⟨⟨(R u15 Z760 15),(R Z5156 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u33 33),Z6134,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R (R Z2697 u100 100) u114 114),Z7138,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4244,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1022 u88 88),(R (R Z5389 u86 86) u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2130,Z6460,Z2130,Z2130⟩,⟨(R u127 Z3057 127),Z7783,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4580 u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1286 u90 90),(R (R Z5581 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2349,Z6728,Z2349,Z2349⟩,(R u127 Z3251 127)⟩,⟨⟨Z680,(R (R (R Z4825 u26 26) u72 72) u90 90),Z680,Z680⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5996,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z6973,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5199 u86 86) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u34 Z1942 34),Z6174,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z7176,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3980 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z949,(R Z5260 u96 96),Z949,Z949⟩,⟨Z2025,Z6230,Z2025,Z2025⟩,⟨(R u24 Z2878 24),Z7262,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4328 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1090 24),(R Z5470 u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2174 108),Z6572,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u76 Z496 76),Z4672,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1399,(R (R Z5758 u100 100) u102 102),Z1399,Z1399⟩,⟨Z2370,Z6820,Z2370,Z2370⟩,(R u127 Z3291 127)⟩,⟨⟨Z715,(R Z4877 u72 72),Z715,Z715⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6054,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2610 49),Z7015,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4040 u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z978,(R Z5324 u86 86),Z978,Z978⟩,⟨Z2043,Z6284,Z2043,Z2043⟩,⟨(R u113 Z2953 113),Z7454,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4412 u26 26) u90 90),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1187 24),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 Z2269 108),Z6628,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4775 u72 72) u102 102),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1480,(R Z5810 u102 102),Z1480,Z1480⟩,⟨Z2401,Z6873,Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u79 Z745 79),(R (R Z5088 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u34 Z1830 34),Z6102,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2668,Z7071,Z2668,Z2668⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4192 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1004,(R (R Z5374 u86 86) u100 100),Z1004,Z1004⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6414,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R (R Z3013 u90 90) u114 114),Z7702,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4532 u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u24 Z1204 24),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2319,Z6700,Z2319,Z2319⟩,(R u118 Z3220 118)⟩,⟨⟨(R u15 Z622 15),(R (R Z4804 u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,Z5962,Z1514,Z1514⟩,⟨(R u108 Z2491 108),Z6911,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3463⟩,⟨⟨(R u15 Z767 15),(R Z5164 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),Z6142,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2717 49),Z7145,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z4272 u86 86) u96 96),Z141,Z141⟩,⟨Z1038,(R Z5400 u86 86),Z1038,Z1038⟩,⟨Z2135,Z6472,Z2135,Z2135⟩,⟨Z3068,Z7797,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),(R Z4596 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R Z5607 u96 96),Z1344,Z1344⟩,⟨Z2353,Z6744,Z2353,Z2353⟩,(R u127 Z3255 127)⟩,⟨⟨Z689,(R (R (R Z4850 u72 72) u96 96) u102 102),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6004,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6979,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3559⟩,⟨⟨Z887,(R (R Z5208 u26 26) u90 90),Z887,Z887⟩,⟨Z1983,Z6186,Z1983,Z1983⟩,⟨(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),Z7191,(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z965,(R Z5269 u100 100),Z965,Z965⟩,⟨Z2030,Z6246,Z2030,Z2030⟩,⟨(R u118 Z2897 118),Z7291,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4344,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1133 24),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2187 u98 98),Z6586,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3119⟩,⟨⟨(R u15 Z525 15),Z4708,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5783 u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2381,Z6828,Z2381,Z2381⟩,(R u127 Z3298 127)⟩,⟨⟨Z719,(R Z4885 u72 72),Z719,Z719⟩,⟨(R Z1789 u33 33),Z6068,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2624 113),Z7021,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4136 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z982 24),(R (R (R (R Z5330 u26 26) u86 86) u90 90) u100 100),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2047,Z6300,Z2047,Z2047⟩,⟨Z2961,Z7471,Z2961,Z2961⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4444,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),(R (R (R Z5541 u26 26) u90 90) u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6642,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3177⟩,⟨⟨(R u76 Z602 76),(R (R Z4784 u72 72) u86 86),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1491,Z5849,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6890,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3378⟩,⟨⟨(R u79 Z749 79),(R (R Z5110 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1843 u44 44),Z6110,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2673,Z7117,Z2673,Z2673⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4212 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1011,(R (R Z5379 u86 86) u100 100),Z1011,Z1011⟩,⟨Z2096,Z6426,Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z7714,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z366,(R Z4548 u96 96),Z366,Z366⟩,⟨(R Z1256 u26 26),(R (R Z5563 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2330,Z6714,Z2330,Z2330⟩,Z3226⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1526 u26 26),Z5970,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2509 49),Z6921,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3488⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5174,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1923,Z6154,Z1923,Z1923⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7154,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4284 u86 86),Z164,Z164⟩,⟨(R Z1070 u86 86),(R (R Z5418 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u34 Z2145 34),Z6490,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3086,Z7804,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z4612 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R (R Z5710 u96 96) u100 100),Z1366,Z1366⟩,⟨Z2357,Z6749,Z2357,Z2357⟩,(R u127 Z3259 127)⟩,⟨⟨Z695,(R (R (R Z4859 u72 72) u100 100) u102 102),Z695,Z695⟩,⟨(R u24 Z1624 24),Z6018,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2543 49),Z6986,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3585⟩,⟨⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z5215,(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z2001,Z6198,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z7199,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4008 u72 72) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5294,Z970,Z970⟩,⟨Z2034,Z6260,Z2034,Z2034⟩,⟨(R u49 Z2920 49),Z7379,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z257,(R (R (R Z4380 u26 26) u90 90) u96 96),Z257,Z257⟩,⟨(R Z1176 u88 88),(R (R (R Z5523 u26 26) u90 90) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),Z6598,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4761 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5791 u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2390,Z6836,Z2390,Z2390⟩,Z3320⟩,⟨⟨Z723,(R Z4894 u72 72),Z723,Z723⟩,⟨(R Z1814 u100 100),Z6078,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z7033,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4156 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R (R Z5338 u26 26) u86 86) u90 90),Z986,Z986⟩,⟨Z2051,Z6322,Z2051,Z2051⟩,⟨Z2986,Z7659,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z309 15),Z4484,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1195 24),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6658,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u118 Z3208 118)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1499,Z5890,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6900,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3417⟩,⟨⟨(R u79 Z753 79),(R Z5141 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1879,Z6122,Z1879,Z1879⟩,⟨Z2691,Z7122,Z2691,Z2691⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4228,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1018 u88 88),(R (R Z5384 u86 86) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2115,Z6440,Z2115,Z2115⟩,⟨(R u127 Z3049 127),Z7769,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R Z4564 u100 100),Z406,Z406⟩,⟨Z1274,(R (R Z5574 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2344,Z6722,Z2344,Z2344⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5984,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6937,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5189,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1931 34),Z6166,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2743 113),Z7162,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4298 u86 86),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1075,(R (R Z5424 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2155,Z6504,Z2155,Z2155⟩,⟨(R u108 Z3100 108),Z7814,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4628,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1381,(R (R Z5722 u96 96) u102 102),Z1381,Z1381⟩,⟨Z2361,Z6757,Z2361,Z2361⟩,(R u127 Z3263 127)⟩,⟨⟨Z705,(R (R Z4865 u72 72) u100 100),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z7001,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3602⟩,⟨⟨Z917,(R (R (R Z5225 u26 26) u90 90) u100 100),Z917,Z917⟩,⟨Z2006,Z6206,Z2006,Z2006⟩,⟨(R u127 Z2841 127),Z7239,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24676 ok24676)
