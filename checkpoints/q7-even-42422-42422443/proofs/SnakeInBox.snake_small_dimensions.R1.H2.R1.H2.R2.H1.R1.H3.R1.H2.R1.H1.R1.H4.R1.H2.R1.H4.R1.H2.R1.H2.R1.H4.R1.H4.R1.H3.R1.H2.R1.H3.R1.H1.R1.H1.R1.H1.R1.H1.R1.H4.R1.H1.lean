import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 108862657576996) (lf 57349)) (node (lf 2214830097) (lf 119859854393428) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 136353267253326) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 1004421476105519154) (lf 7315693605) (lf 7315693605))) (node (node (lf 4899151881) (lf 3178841) (lf 7969822200036403380274) (lf 4899151881)) (node (lf 8633913991695749628042) (lf 13422362648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644899552838074382) (lf 1080966172667019322) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 118760074444888) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784712) (lf 107212048072720) (lf 990910671452045372) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 98966515908636) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 1117010363385823316) (lf 48934106505241) (lf 48934106505241)) (node (lf 13872528070710259417176) (lf 6789068428839538032652) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3959660571) (lf 15033983072) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 131953073193006) (lf 516155) (lf 516155)) (node (lf 105181121517887267174711324) (lf 860288693830090772) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1958111) (lf 7748461254658811691028) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3309875) (lf 765703200144965670) (lf 1204363)) (node (lf 417827) (lf 1080983770423492698) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 101162049855544) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3490145) (lf 12348522552) (lf 13624254603)) (node (lf 1966254) (lf 963869282075574296) (lf 1966254) (lf 1966254)) (node (lf 102158438020455122562727954) (lf 1080976068271767616) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723048) (lf 7748299118475156291592) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161191059) (lf 13086916632) (lf 129755526299716) (lf 14161191059)) (node (lf 31339772813337) (lf 7379508363183486566428) (lf 31339772813337) (lf 31339772813337)) (node (lf 136904298930391) (lf 860277697908342792) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255332443) (lf 97865930522636) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537050976269) (lf 1080962877555081268) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 1004403882979688484) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 108861583835156) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 8117450189224807006246) (lf 4630814725)) (node (lf 127005875364007) (lf 85771570872336) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 900818886352961588) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 1004418178778546244) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 3457393) (lf 8707773031077955321912) (lf 112709673787531)) (node (lf 133603213631667) (lf 131948912050200) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076869) (lf 918844280784126024) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980582643) (lf 93467615510536) (lf 16980582643) (lf 16980582643))) (node (node (lf 83418980840616371656237060) (lf 107212853379100) (lf 120959835799626) (lf 83418980840616371656237060)) (node (lf 66524816023577) (lf 900805693018800156) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139035) (lf 9127583752) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227553852) (lf 107761535320076) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 720662262378037388) (lf 1135009371618508858) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342661) (lf 138550948364346) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 972882533879054372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 91270471270436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 909820588183748650) (lf 9597689991)) (node (lf 7046733833) (lf 1008885487811330064) (lf 7046733833) (lf 7046733833)) (node (lf 130306960629963) (lf 8265123228703135580212) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788193594314358860) (lf 14093639762) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301985295) (lf 3359103) (lf 990899676335603772) (lf 5301985295)) (node (lf 31339638464533) (lf 119852807913496) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 8265069198701746569292) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 8117450172732132589576) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 1335360) (lf 8117540285406610391122) (lf 14429642887)) (node (lf 855786745484361882) (lf 1134992876326518812) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718605909) (lf 1004400582834143244) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 6789140490831622602772) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 927853686511222860) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 123158724870216) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 1004421475300212774) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 828752498369429540) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 90119) (lf 3457321) (lf 8707773020082839044132) (lf 90119)) (node (lf 4362346521) (lf 131954482479188) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745161) (lf 15033172052) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 1004410481391730744) (lf 15906676901) (lf 15906676901))) (node (node (lf 900799099506311300) (lf 3391835) (lf 97863514685490) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 14362001432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 8265042167208377647162) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 6051162634893771505672) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 1080971122617221136) (lf 7453376426261984362564) (lf 9731940489)) (node (lf 135802102669463) (lf 109961632350236) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 1135026961187029076) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872528070709319761976) (lf 6125057699778824273932) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10537361547) (lf 16644333688) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 109963242962996) (lf 1564855) (lf 1564855)) (node (lf 139103053766861) (lf 1004411578487455764) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3522871) (lf 7231952430489609371686) (lf 1597587)) (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 122609103093820) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3195235) (lf 101162049568824) (lf 13624369291)) (node (lf 1966224) (lf 900819985864507416) (lf 1966224) (lf 1966224)) (node (lf 133605092909203) (lf 119852807913536) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 6789140484234552836104) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161240211) (lf 123156241842200) (lf 8117540277710028996676) (lf 14161240211)) (node (lf 66524816023607) (lf 7527109337371195686940) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354476007638) (lf 860285394489851912) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 101164465455116) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 927848737836482614) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 1004410480049553444) (lf 778319) (lf 778319)) (node (lf 1157563659344281824) (lf 120956211920916) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 120957419880486) (lf 13221568645)) (node (lf 1035927981531652258) (lf 9664364560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710789) (lf 900818887158333492) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1062972120760156228) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479126669) (lf 3252619) (lf 129754720993336) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 963880277192015896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200349672429731908) (lf 9150503904843137646664) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980582581) (lf 101164197019656) (lf 16980582581) (lf 16980582581))) (node (node (lf 85771907383428) (lf 1008895937198424092) (lf 8117540281008563880010) (lf 85771907383428)) (node (lf 136351858475188) (lf 9150485866255372320796) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003407790235) (lf 1004418174752014344) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599005) (lf 8707745985290935238668) (lf 16980599005) (lf 16980599005))) (node (node (lf 990878240020267148) (lf 123156241842240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 688192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564909216) (lf 105014367158308) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375377) (lf 765702100633337892) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 107763548586026) (lf 11208351879)) (node (lf 1333122668064702472) (lf 900805692213133336) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 121509793800333) (lf 1008906378532094006) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 14967046232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3473791) (lf 13556596796) (lf 13892722831)) (node (lf 12416622771) (lf 138546787287064) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571222) (lf 1117004865827668044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 891787499989942280) (lf 16712130791) (lf 16712130791))) (node (node (lf 31338296188949) (lf 13423370312) (lf 990910672257384536) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767885) (lf 1004411577950584844) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105595) (lf 7748371182666264117268) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 1008918479804039244) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 113263388508236) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 11409285162) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 972867685371576356) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 11006705700) (lf 1138821)) (node (lf 6510092321) (lf 981902379597906006) (lf 6510092321) (lf 6510092321)) (node (lf 119310502125705) (lf 119861129461846) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 12819300408) (lf 1892455) (lf 1892455))) (node (node (lf 109960827576452) (lf 3539291) (lf 118759201898546) (lf 109960827576452)) (node (lf 16040452267) (lf 16643981336) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 9298239979323086733370) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 7969624018563054534664) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 107214463729688) (lf 111063828348996) (lf 1204243)) (node (lf 7010591510958326464662) (lf 117658213859356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 8265123247394833252438) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018073) (lf 90169349013516) (lf 17249018073) (lf 17249018073))) (node (node (lf 14698111123) (lf 918841538044854318) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 117659824472116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890863261) (lf 1004418175557320724) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034801) (lf 81370840268820) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 882796790993616934) (lf 1409359877)) (node (lf 125356406513826) (lf 1135039058432458864) (lf 125356406513826) (lf 125356406513826)) (node (lf 113813212455051) (lf 6863008549512073887796) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121032777) (lf 122610042732604) (lf 8121032777) (lf 8121032777))) (node (node (lf 42333143965709) (lf 3211625) (lf 107764488110136) (lf 42333143965709)) (node (lf 63225610002451) (lf 102258876825624) (lf 63225610002451) (lf 63225610002451)) (node (lf 1089990970752647314) (lf 1117010363385823296) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056435) (lf 8117306057544056471560) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 10940022812) (lf 8707854102468317904964) (lf 29139004497941)) (node (lf 4362543157) (lf 9150422815860589019164) (lf 4362543157) (lf 4362543157)) (node (lf 51133398278219) (lf 105012487749640) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8707691942095406694412) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 1116999922186387510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55531042086981) (lf 112162668904506) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827023) (lf 1004413778584485924) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 945837292588253204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 8117540261217354580006) (lf 11074183301)) (node (lf 3825524773) (lf 138548129792016) (lf 3825524773) (lf 3825524773)) (node (lf 59928551710733) (lf 8043699249423435006004) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1004418178912763974) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095555379338) (lf 3473785) (lf 972878681561825336) (lf 918820095555379338)) (node (lf 33538930286643) (lf 927853678659469336) (lf 33538930286643) (lf 33538930286643)) (node (lf 103366625961301253300994070) (lf 1117002666804412488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135043461781422260) (lf 9127297032) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 98966516703364) (lf 1134996726765027356) (lf 14093713490) (lf 98966516703364)) (node (lf 1531963) (lf 9298077833243826683932) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1004423672310235144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 8707773006888699510796) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 918844288233209928) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 16107044928) (lf 47834057990151) (lf 47834057990151)) (node (lf 876647) (lf 1004403883113906214) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 7969795170742057713700) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 120957688315946) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 981870486713761816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 990904631520952460) (lf 918834385179476022) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167116) (lf 852063) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892706439) (lf 107212047581200) (lf 1062960569982206012) (lf 13892706439)) (node (lf 12416622757) (lf 1135024762163740696) (lf 12416622757) (lf 12416622757)) (node (lf 53332287348821) (lf 8855446073854818779212) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 9127657480) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846089) (lf 13826023502) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064504349) (lf 9298275991627431346204) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555702301) (lf 1004421473555382284) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 91269397528596) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 113262784577614) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 123158993305676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 122607492366386) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 7305793448880598712356) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 8117540260117842952228) (lf 1138823)) (node (lf 123156108116112) (lf 1117010368419266646) (lf 123156108116112) (lf 123156108116112)) (node (lf 110514207752328) (lf 138552827412566) (lf 110514207752328) (lf 110514207752328)) (node (lf 6912794663) (lf 972882535221231672) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3375457) (lf 8117513246216660074546) (lf 5033517067)) (node (lf 131403384971431) (lf 98960341893144) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618214931) (lf 1117002666804314176) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 6789068426640514777096) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 109964249595928) (lf 8707773037675025088580) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 136349911810076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048137830297584173128) (lf 122608834625599) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315055288) (lf 91268860657676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8043618171440365453450) (lf 1008913530592428078) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 136351522422836) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1008927827197264028) (lf 860280998322323492) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8657969217) (lf 7969876226739257507860) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 91266444918822) (lf 2483134469)) (node (lf 1368103) (lf 918813493921251344) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 819754093865517108) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255283307) (lf 1004413780731969604) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887797112474236461066) (lf 3342701) (lf 882806689014251576) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 5637668888) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 1117024657037197376) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 7969741112153366380552) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 900827138327379996) (lf 972886378143219782) (lf 83417800140907063963435012)) (node (lf 8120639541) (lf 1008892084880932892) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 891817738707189768) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 972854491232043020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 963877535123947578) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 119859250413626) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695200) (lf 14966620196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 8707836061681529323540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3244363) (lf 828755793951522858) (lf 1105927)) (node (lf 7046897703) (lf 1116971880478670864) (lf 7046897703) (lf 7046897703)) (node (lf 59929625468941) (lf 981883680853753908) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630988) (lf 1062972120894373958) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3154255887) (lf 3219847) (lf 909834881834975292) (lf 3154255887)) (node (lf 33538661834773) (lf 1117004865827602456) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415315) (lf 8265123239698251857992) (lf 135804250415315) (lf 135804250415315)) (node (lf 138555109966004) (lf 7305793433487435923464) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 5838921751) (lf 12215148598) (lf 129756868477016) (lf 5838921751)) (node (lf 102816351084699) (lf 963856087936303132) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 1004384090159480844) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056887) (lf 129751768203276) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 1008916280780783688) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 113263120072776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 12819152934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 101166076067876) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677795335) (lf 3408215) (lf 8117540263416377835562) (lf 1677795335)) (node (lf 837765199679471754) (lf 12080021528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097415308) (lf 1008906378532257846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135037413930598604) (lf 972892974609006674) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 852028) (lf 9346855575561)) (node (lf 1499191) (lf 1117015860944044056) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8265123242996786741326) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150697582724241866934) (lf 8117540244724680163336) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252196339615170568) (lf 14362894422) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311925) (lf 112161863598126) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 1062972117002059788) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 7969795161945964691476) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 1080977173353726030) (lf 1826959) (lf 1826959)) (node (lf 57729259987013) (lf 13825114190) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1004413779524010034) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 7969876235535350530084) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 7969885242734605287460) (lf 90117)) (node (lf 4362346525) (lf 123156241842260) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 138552290541646) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 105015306682418) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 3211609) (lf 828760194950823986) (lf 110510650499207)) (node (lf 1433647) (lf 13690830872) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 1116994970222854202) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 120959097700444) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971768328) (lf 963877532305375248) (lf 118754235842620) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882073) (lf 1135024762163740756) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710259286072) (lf 7231790286609372577804) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 6107144219) (lf 16107462768) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 123709890977997) (lf 1004403881905946644) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958079) (lf 7969822183543728963604) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3359031) (lf 93469628776486) (lf 1335435)) (node (lf 1351843) (lf 1135026963804553306) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 131956428636256) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 107764957872188) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3514795) (lf 945857082320977976) (lf 11476787339)) (node (lf 16107552912) (lf 1008905279020367896) (lf 16107552912) (lf 16107552912)) (node (lf 102158438020456222074355730) (lf 1117004865827602496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200706664) (lf 7969660047360073564168) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013723795) (lf 117658683621400) (lf 8117513256112264724548) (lf 12013723795)) (node (lf 66524279136309) (lf 810733700471226396) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 1004392885984198664) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255332411) (lf 828739301277106188) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 878304194132918326) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 12214501430) (lf 680003) (lf 680003)) (node (lf 794719) (lf 105014366797860) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 111060607123476) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 882796793409601574) (lf 9463472261)) (node (lf 127005338427527) (lf 102264245534736) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 918833285130879028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1004421477313478724) (lf 16846266603) (lf 16846266603))) (node (node (lf 112710479093899) (lf 3482023) (lf 118759604551736) (lf 112710479093899)) (node (lf 133603213598867) (lf 136347495432216) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076821) (lf 7896125307828606435400) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712097973) (lf 97865662087176) (lf 16712097973) (lf 16712097973))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 13556842570) (lf 99516339626131)) (node (lf 8120639513) (lf 8043681221830785957916) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 14966390792) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227422780) (lf 7748515293456293724172) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117288054694580748428) (lf 112163272884288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878649893058) (lf 13422362688) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1013431976714764448) (lf 1004421475165995044) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244301) (lf 7969741127546529169444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 11408998442) (lf 10134560903)) (node (lf 7046897673) (lf 10469212184) (lf 7046897673) (lf 7046897673)) (node (lf 121509793849485) (lf 7527109351664846848054) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091627) (lf 14966997074) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 3383707) (lf 107759119401020) (lf 9731956875)) (node (lf 33538661720085) (lf 123151745450008) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 963882476215369804) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 882780300735184904) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 548928) (lf 8707836095766389784658) (lf 14429905047)) (node (lf 1126004372998078634) (lf 8043744272225569259548) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 51133398294557) (lf 1004403881369075724) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 738671706776043540) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 112163272949836) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 131954818023496) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 1004423674323501094) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 8707691955289546227748) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3522857) (lf 115459727441956) (lf 155655)) (node (lf 6509830169) (lf 136350381572180) (lf 6509830169) (lf 6509830169)) (node (lf 12101460469257547055112) (lf 16107044948) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1876165) (lf 1004411580903374904) (lf 1876165) (lf 1876165))) (node (node (lf 900799099506311300) (lf 3440987) (lf 107764085456946) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 14630469656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 9298077849736501100602) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 6124949611188743929864) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 107212852920344) (lf 108864805060676) (lf 10805715085)) (node (lf 100617327796375) (lf 112160655638556) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1117015860944044116) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130777) (lf 6789140486433576091660) (lf 16712130777) (lf 16712130777))) (node (node (lf 12550643867) (lf 16644595832) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 112162266251316) (lf 1564847) (lf 1564847)) (node (lf 121510733389981) (lf 9932890132) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067569) (lf 9932603412) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 101166210285606) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1117015863829921888) (lf 1351717) (lf 1351717)) (node (lf 99740291233316286277107722) (lf 138554572243056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642313) (lf 778300) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 3228003) (lf 1062950674377441336) (lf 13624500363)) (node (lf 1466419) (lf 918834384642424856) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113218) (lf 123151745450048) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 738665109706276872) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 123158389325848) (lf 972885278631592004) (lf 14161436819)) (node (lf 3825655833) (lf 837755298235498524) (lf 3825655833) (lf 3825655833)) (node (lf 136354006221000) (lf 1004400582565707784) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599003) (lf 7969822179145682452492) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 107214598209590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 891817740586237988) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 9932963860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 11140923430) (lf 10000375941)) (node (lf 1035923583015338118) (lf 123154966773776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 7896107282434980642868) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1004413780866187334) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3375481) (lf 7969939296925250109496) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 1008916274136809496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12544200349672429731860) (lf 963880277192114248) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711983285) (lf 7969822176946659196936) (lf 16711983285) (lf 16711983285))) (node (node (lf 98966516703378) (lf 1008913529384468508) (lf 8707854105766852788298) (lf 98966516703378)) (node (lf 136351858475188) (lf 918820091528314908) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675210) (lf 972882532000006152) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 111060070252556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489035404) (lf 131952334995520) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026932878448541828) (lf 14362001472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 90166933577764) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 93469494558756) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 7969876238833885413418) (lf 13355835527)) (node (lf 1400875) (lf 918820090991050776) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1116992771199598646) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 14764728412) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222795) (lf 3506559) (lf 945866977925742652) (lf 11745222795)) (node (lf 99517816152213) (lf 981902372551442456) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 8265105227498765598796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 111059801817096) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759285257) (lf 13691543628) (lf 8707854113463434182744) (lf 31337759285257)) (node (lf 35738222026805) (lf 9298167905236374257692) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 9396019212) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 7969732111551181389844) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 1080976073842098252) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 13690896460) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892515) (lf 14966669354) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 990882084149493796) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 129753378816036) (lf 1204357)) (node (lf 10805813393) (lf 1008923975214694486) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 123159664394326) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986815079) (lf 12348809272) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3244381) (lf 120958225186866) (lf 1138699)) (node (lf 11745419407) (lf 16912449560) (lf 11745419407) (lf 11745419407)) (node (lf 63227757764691) (lf 9298276008120105762874) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 107214597963800) (lf 7748542345840383574084) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 119857237147676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 9150593984532266614870) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018041) (lf 738667311682322444) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627467) (lf 107214061338670) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 119858847760436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139103322218653) (lf 1004423673115541524) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 1062930883168141332) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 909818389160493094) (lf 2483101701)) (node (lf 125355399856260) (lf 9663873040) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221707) (lf 819754092523339828) (lf 120410282221707) (lf 120410282221707)) (node (lf 108807751488355205487820872) (lf 122610311200828) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 7748515317645549535288) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 981886979388424216) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 1008926169741606976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990867) (lf 8707601867903835865096) (lf 1990867) (lf 1990867))) (node (node (lf 46731190542357) (lf 878301993364799516) (lf 1062957271447568452) (lf 46731190542357)) (node (lf 35737953542169) (lf 918820090991345692) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357961290) (lf 122604673794056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250203) (lf 882782497342455820) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 102265520652346) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128261) (lf 113262180548666) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450695256) (lf 11006369828) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 8707809040083765051412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 972868785957175334) (lf 13221666949)) (node (lf 2617548809) (lf 819734301314039824) (lf 2617548809) (lf 2617548809)) (node (lf 59929625468997) (lf 8265060178308352278580) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 1004421477447696454) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918820095354028164) (lf 3506553) (lf 8707836081472738623544) (lf 918820095354028164)) (node (lf 31339638579237) (lf 112155823800344) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 1135017065582329928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138555110080692) (lf 972852292208787464) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 129756465823826) (lf 1237015)) (node (lf 33539064487979) (lf 927827290783072284) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 105012488110088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484317) (lf 118756651761676) (lf 16980484317) (lf 16980484317))) (node (node (lf 778273) (lf 109962102210632) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 16643981376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942183) (lf 1004410480183771174) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 828752495416639524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 11409358890) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1008892084880637976) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135039063399416036) (lf 1826920) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892968591) (lf 878287698908119056) (lf 14093533244) (lf 13892968591)) (node (lf 12416622741) (lf 1008926169741606936) (lf 12416622741) (lf 12416622741)) (node (lf 48934106603593) (lf 9150593979034708475980) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 129751499767816) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 1335380) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860085) (lf 98967723868206) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 1004423672578670604) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 7748380189865518874644) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 963883583041880142) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 131955086458956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 7453367401470543560740) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 972867686445547556) (lf 1204359)) (node (lf 303139) (lf 1008926174237950042) (lf 303139) (lf 303139)) (node (lf 972888033719779464) (lf 123159932829786) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911047) (lf 1004421476508172344) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3408225) (lf 8117540267814424346674) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 900818886352863256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 112155823800384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 666607515668217864) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 112161125400600) (lf 118760409858116) (lf 10134659219)) (node (lf 1515577) (lf 138548935098396) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1004379691844468744) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056315) (lf 747674510937079820) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 138550545711156) (lf 1597507) (lf 1597507)) (node (lf 1135030266232520860) (lf 860285396368900132) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 8117450179329202356244) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 1062940778772791334) (lf 4630618117)) (node (lf 3691372583) (lf 927820693310210064) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478226456770) (lf 9150404814656219037748) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 13154902084) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474035109892) (lf 3285391) (lf 8707746009480191049784) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 117653516058648) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995625029) (lf 1135039055815114816) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 8117315064743311228936) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371656237074) (lf 918841536836894748) (lf 990900776652734534) (lf 83418980840616371656237074)) (node (lf 66524279119897) (lf 1080949679992602652) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139091) (lf 1004411577682149384) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 76972793757708) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682645) (lf 981891933633462330) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 123157785346106) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450662432) (lf 945860936114782244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3482023) (lf 990873288862040084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 101166478721066) (lf 2617319431)) (node (lf 7046750217) (lf 7527172381168909221904) (lf 7046750217) (lf 7046750217)) (node (lf 121509793849541) (lf 1008905279020630068) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429734148749317144652) (lf 13556768842) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5301739535) (lf 3391869) (lf 13153894460) (lf 5301739535)) (node (lf 29140480991253) (lf 981897974504865816) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 9298140907827865796680) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 13087719478) (lf 14764802140) (lf 12282159251)) (node (lf 138001260109995) (lf 981870486714220572) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 860277698176778252) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 8117540246923703418892) (lf 1056879) (lf 1056879))) (node (node (lf 778255) (lf 1080973872671359048) (lf 778255) (lf 778255)) (node (lf 98531217821735768159698950) (lf 13422461000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 11140849702) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 7748461263454904713252) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677860873) (lf 3424599) (lf 828760191998033970) (lf 1677860873)) (node (lf 1053944579064422562) (lf 12214255640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366860) (lf 1004421478253002834) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 18143082815497) (lf 878304191582781456) (lf 15838576700) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 1135030259721961496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 981902372551442516) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 972852293282758664) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210760) (lf 14631067738) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 11677630510) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718491165) (lf 860277698713649172) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 828743699323617300) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 117658683621460) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 117661569302606) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 11946156082) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8117450188125295378468) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 891802893152731172) (lf 155653)) (node (lf 6509830173) (lf 123158389325908) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 14362001492) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 122607895019576) (lf 1941733) (lf 1941733))) (node (node (lf 110510650499205) (lf 3277145) (lf 11945869362) (lf 110510650499205)) (node (lf 25841409253391) (lf 13825064984) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 900822185693216826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 129755190755432) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 981891930814890000) (lf 1062968266563715132) (lf 9731956877)) (node (lf 101717107859607) (lf 102265050841116) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1008926169741606996) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543862660726840) (lf 81373255860236) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6107389979) (lf 16107044931) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 102266661453876) (lf 516143) (lf 516143)) (node (lf 139103322218715) (lf 122605479100436) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 8117396136133673811988) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3424567) (lf 97867675353126) (lf 1597579)) (node (lf 1368227) (lf 1135026965952036954) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918146) (lf 136354475212896) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1108016365720617126) (lf 122608700391484) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624270987) (lf 3539297) (lf 972878680487854136) (lf 13624270987)) (node (lf 16107552912) (lf 1116991671687872536) (lf 16107552912) (lf 16107552912)) (node (lf 133605361377491) (lf 1135019264605519936) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194349) (lf 8117233999950018412552) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 117660831105048) (lf 945863680867319876) (lf 14161207443)) (node (lf 4362543159) (lf 8855247889082935050268) (lf 4362543159) (lf 4362543159)) (node (lf 136904298930377) (lf 1004393985495842824) (lf 136904298930377) (lf 136904298930377)) (node (lf 8255135803) (lf 7231952416195958210572) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 107214598045750) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 778331) (lf 122606552842276) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 115458653700116) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 7969885243834116915238) (lf 10000343173)) (node (lf 127005875298439) (lf 9664200720) (lf 127005875298439) (lf 127005875298439)) (node (lf 1679437) (lf 98961684168756) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1004423676336767044) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 3506545) (lf 120958627840056) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 918844280247222296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 8265060189303468556360) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980533429) (lf 828737102253850632) (lf 16980533429) (lf 16980533429))) (node (node (lf 99516339626117) (lf 981874339434151964) (lf 129755928952906) (lf 99516339626117)) (node (lf 136901614297269) (lf 8265042150715703230492) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 945860934235734024) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 7969876222341210996748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 10939433024) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 918844288368394372) (lf 13690830912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397716005191840) (lf 990896932388569124) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293453) (lf 8117315080136474017828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 93465468174378) (lf 11208302727)) (node (lf 1333122668064718884) (lf 837755296490422296) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 130305886871693) (lf 900819985864589366) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 14497079384) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956871) (lf 3408255) (lf 1062957271447273532) (lf 9731956871)) (node (lf 101716973740197) (lf 131948912214040) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 981896874993287244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 108860778528776) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 1597504) (lf 990907373722501202) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 8265105201110486532124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398229021) (lf 122604942229516) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 7231862348601457147924) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 963882483530252364) (lf 1564833) (lf 1564833)) (node (lf 118210990497927) (lf 136352864600136) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 91266445205542) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 882795691481989156) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 118758262374436) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 136352529055828) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125765) (lf 16643981396) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876133) (lf 909832140437930040) (lf 1876133) (lf 1876133))) (node (node (lf 109960357789828) (lf 3473755) (lf 8117450195821876772914) (lf 109960357789828)) (node (lf 11745452199) (lf 15033171992) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 1135009369000935482) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 630578718649188360) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 1335320) (lf 7969885260326791331908) (lf 10805715081)) (node (lf 135801968418983) (lf 113260167282716) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972287513) (lf 1135030259721961556) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130745) (lf 7231862344203410636812) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698127515) (lf 16912769148) (lf 14698127515) (lf 14698127515)) (node (lf 35738222010401) (lf 113261777895476) (lf 35738222010401) (lf 35738222010401)) (node (lf 139103053766813) (lf 14966489108) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 945837291111677972) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3375425) (lf 7969822193439333613606) (lf 1089541)) (node (lf 10773348927598900822020) (lf 1117015865977405536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416455883) (lf 138555109113976) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098345) (lf 1826876) (lf 8121098345) (lf 8121098345))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7305793459875714990136) (lf 7453250302387237781643)) (node (lf 63225610018867) (lf 1008906378532012056) (lf 63225610018867) (lf 63225610018867)) (node (lf 981902380672499858) (lf 136347495596096) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 90169080578056) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 131954482479128) (lf 8707836088069808390212) (lf 1220629)) (node (lf 8120639543) (lf 8264979100320919928860) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454570696) (lf 860288693024784392) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980598971) (lf 8117396131735627300876) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 981891933365026870) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 12482773050) (lf 1613893) (lf 1613893)) (node (lf 1827035) (lf 1004411579561197604) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 129753513033766) (lf 11074117765)) (node (lf 1035927981061849222) (lf 131951059927056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625469003) (lf 918833285667848244) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 13288333382) (lf 16846250187) (lf 16846250187))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 8117513249515194957880) (lf 7526974222789667537028)) (node (lf 8929061901273685835922) (lf 1117002666804314136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 981894675970031688) (lf 1761367) (lf 1761367)) (node (lf 16980418741) (lf 8117396129536604045320) (lf 16980418741) (lf 16980418741))) (node (node (lf 98966046916740) (lf 1080953531236483100) (lf 118761349382226) (lf 98966046916740)) (node (lf 16644513974) (lf 8043699236229295472668) (lf 16644513974) (lf 16644513974)) (node (lf 8191345281055680184474) (lf 1004421473286946824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050861) (lf 7969903243938975268876) (lf 17249050861) (lf 17249050861))) (node (node (lf 270363) (lf 136352529055808) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 14630469696) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1062954526426628132) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 801730897652367396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 8117450191423830261802) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 927827290380009496) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130306960629901) (lf 7527172402059630149686) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 14967079004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706443) (lf 3539327) (lf 972888576092618812) (lf 13892706443)) (node (lf 12148170917) (lf 1008923970718318616) (lf 12148170917) (lf 12148170917)) (node (lf 9076798001593970114710) (lf 9150548943038434689100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 118756383326216) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945329673) (lf 13691805772) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026781) (lf 9150666010240467468316) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 14966423564) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 8117306064141126238228) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 1117004870861127756) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 117661435084876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990891) (lf 105014769811498) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 90166933291044) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 7969939285930133831716) (lf 1335429)) (node (lf 15100813469) (lf 1008923977362178134) (lf 15100813469) (lf 15100813469)) (node (lf 118760746303684) (lf 131955757547606) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274567) (lf 14966784056) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3277149) (lf 11946229810) (lf 2885787659)) (node (lf 16040452263) (lf 819754091852234776) (lf 16040452263) (lf 16040452263)) (node (lf 47834460741651) (lf 918844280247222336) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 630578721601978376) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 107214866432024) (lf 7969903274725300846660) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 9298167939321234718810) (lf 66526963769369) (lf 66526963769369)) (node (lf 16711884985) (lf 8707601870102859120652) (lf 16711884985) (lf 16711884985))) (node (node (lf 14698111115) (lf 963877534318641198) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 123157382692916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053652125) (lf 105013293416468) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034753) (lf 107762072190996) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 11140562982) (lf 4630585349)) (node (lf 1026919682161262724) (lf 819734300642705424) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206375243915) (lf 7379517383576880857140) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925227) (lf 12818645052) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 7969876246530466807864) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 109955995140120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076883) (lf 1117015860944044096) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990835) (lf 747672308961034248) (lf 1990835) (lf 1990835))) (node (node (lf 46732801155093) (lf 837759151358033948) (lf 118760544075846) (lf 46732801155093)) (node (lf 66524816023605) (lf 85767544635420) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 882810539452432392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 909804095509331980) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 918841538850160698) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943860034904130) (lf 12482936890) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517664) (lf 12819136548) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 8117540251321749930004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 990883184466690086) (lf 13221798021)) (node (lf 7046750245) (lf 9150404794865009737744) (lf 7046750245) (lf 7046750245)) (node (lf 51132458639373) (lf 927840484922605620) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1004423676470984774) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379332) (lf 3539321) (lf 990893080071340088) (lf 918820095555379332)) (node (lf 31339638579221) (lf 963882476215304216) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 8265105225299742343240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355684057268) (lf 990866690986704904) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 3691192343) (lf 11678277678) (lf 120960775323736) (lf 3691192343)) (node (lf 33539064422427) (lf 8043708243428550230044) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 74773770788872) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 120955675049996) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 221207) (lf 109964249694280) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 16912449600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843843) (lf 1004411579695415334) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 7231952429390097743908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3424597) (lf 129753781469226) (lf 1122313)) (node (lf 129205167055019) (lf 1134992876326060056) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097464460) (lf 9150503894947532996662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080994218402152652) (lf 15838576735) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 14496235580) (lf 7600842263877932630150)) (node (lf 12148056213) (lf 1135026961187029016) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882133) (lf 9150666036628746534988) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 8117513223126915891208) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054144109948558278664) (lf 1597524) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860061) (lf 11677466670) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556749) (lf 105012756545548) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 747678908983590932) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 981897981551394894) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 1004410480989077554) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 107763145932836) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 990882084955062308) (lf 1335431)) (node (lf 319523) (lf 1008926176385433690) (lf 319523) (lf 319523)) (node (lf 118760746303624) (lf 131956025983066) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911015) (lf 1004423675531460664) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3440993) (lf 882806686598266936) (lf 10403029131)) (node (lf 16174669969) (lf 918833285130780696) (lf 16174669969) (lf 16174669969)) (node (lf 102157552558725185994768402) (lf 981896874993221696) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657386792662171752) (lf 7231790284410349322248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403094675) (lf 112163272884248) (lf 120959433146436) (lf 10403094675)) (node (lf 35737953558581) (lf 6715425576528734748700) (lf 35737953558581) (lf 35737953558581)) (node (lf 103972048106303450790821912) (lf 860268901815189512) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389615707) (lf 93467883945996) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 98966985769012) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 12214337590) (lf 565315) (lf 565315)) (node (lf 1135028616763637916) (lf 1004400584444756004) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050873) (lf 882786897804951572) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 107763280150566) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1008885487810838544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 837768491032854580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 13154115652) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474236461060) (lf 3375473) (lf 108863999754296) (lf 9887797112474236461060)) (node (lf 133602945179827) (lf 119852807749656) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 1135043453861691456) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 8707610875103090622472) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 927848736091652124) (lf 115462277578826) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 1116978477548437532) (lf 4362543129) (lf 4362543129)) (node (lf 138003542139083) (lf 909832137216704520) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 1062926485121630220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 1008913531397734458) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 131953878499386) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474265) (lf 945846088077295652) (lf 141302345474265) (lf 141302345474265)) (node (lf 3383707) (lf 6789149506826970382372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 7969822195638356869162) (lf 4764803079)) (node (lf 3825508361) (lf 900799095949033488) (lf 3825508361) (lf 3825508361)) (node (lf 130305886871749) (lf 1080962874132299828) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314408012) (lf 14966931530) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5301723147) (lf 3416479) (lf 945863679390810172) (lf 5301723147)) (node (lf 33538930286629) (lf 1008919572671741976) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 9150593976835685220424) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147507) (lf 7748515291257270468616) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642899) (lf 12483584058) (lf 129757136912476) (lf 14429642899)) (node (lf 138001260109979) (lf 1008892084881096732) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555816989) (lf 1004392886252634124) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 8707854071681992327180) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 1117002669690388552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 117661166649416) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 14966636582) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 7969822192339821985828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 7231952437086679138354) (lf 40133852274697)) (node (lf 1053937981793255562) (lf 12482723864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339945998) (lf 918836583665762362) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 115461539561554) (lf 1957999) (lf 1957999))) (node (node (lf 1224988445433233416) (lf 918841536031588368) (lf 972892974139195452) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 1117024657037197336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 1008923970718318676) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440295513) (lf 990866691792273416) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84628054252200188107194376) (lf 14631329882) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810909) (lf 117659421818926) (lf 68723570810909) (lf 68723570810909)) (node (lf 105180088500219139439820828) (lf 1004392886789505044) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023647) (lf 7231952420594004721684) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 117660831105108) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 123159127523406) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 14966734898) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 882795693897973796) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 111061680865316) (lf 286725)) (node (lf 2214797329) (lf 131952334995540) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 14630469716) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 882810542673657912) (lf 15906676933) (lf 15906676933))) (node (node (lf 79174032212100) (lf 3359067) (lf 972875381952970802) (lf 79174032212100)) (node (lf 61026049810471) (lf 688152) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 8043681238323460374586) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956873) (lf 1008913528579162128) (lf 129749620686908) (lf 9731956873)) (node (lf 135802102669479) (lf 10469507100) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1080983764853276756) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 7969660049559096819724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 16107724912) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 12080119860) (lf 1564859) (lf 1564859)) (node (lf 123709890977949) (lf 1004410478975811604) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 828743702276407316) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3473719) (lf 828753594928267302) (lf 1335443)) (node (lf 1400995) (lf 1080987066810892384) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 138553498501216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 122608834625596) (lf 7584161895) (lf 7584161895))) (node (node (lf 11476885643) (lf 3162467) (lf 990893079265771576) (lf 11476885643)) (node (lf 16107552912) (lf 100059853537304) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 117653516222528) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248952557) (lf 666607518621007880) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 119859854393368) (lf 8707809066472044118084) (lf 12013756563)) (node (lf 35737953558553) (lf 819740899725983772) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687688) (lf 860280996443275272) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980599027) (lf 7453313345080875483148) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 918841538581725238) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 778327) (lf 882810541331480612) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 118757188632596) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 118758396592166) (lf 11074084997)) (node (lf 819750800901554310) (lf 109960827043856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 1116991671687970868) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 107764958167108) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3539313) (lf 12348883000) (lf 112709673787525)) (node (lf 8929061901273753084066) (lf 109956800512024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995510293) (lf 8855355999663247949896) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582629) (lf 7231952413996934955016) (lf 16980582629) (lf 16980582629))) (node (node (lf 810733704834072708) (lf 981891931620196380) (lf 8117513259410799607882) (lf 810733704834072708)) (node (lf 12416630964) (lf 8855337961075482624028) (lf 12416630964) (lf 12416630964)) (node (lf 138003407855771) (lf 945830694914506760) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599021) (lf 8117450174931155845132) (lf 16980599021) (lf 16980599021))) (node (node (lf 990879889489084556) (lf 119857706909760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 13825065024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564941984) (lf 1004423674189283364) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 8707610890496253411364) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 1062942977796046890) (lf 13355786375)) (node (lf 1333122668064718856) (lf 85766202163224) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306960629957) (lf 918834384642506806) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 14496292952) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745239183) (lf 3441023) (lf 13288128572) (lf 11745239183)) (node (lf 101716973740181) (lf 136347495596056) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1008918473160163404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 7969885227341442498568) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759301653) (lf 13423108168) (lf 8707854110164899299410) (lf 31337759301653)) (node (lf 1126004372998013082) (lf 8265123215508996046876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718605853) (lf 1004410478438940684) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 90169885884436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 981896882039767116) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 138551887888456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 1062972118746890278) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 11006345252) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 120957285662756) (lf 1106053)) (node (lf 6509830161) (lf 138551552344148) (lf 6509830161) (lf 6509830161)) (node (lf 110514274869385) (lf 16912449620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1004413779926663224) (lf 15369543845) (lf 15369543845))) (node (node (lf 109960827576454) (lf 3490139) (lf 111062620389426) (lf 109960827576454)) (node (lf 11745452175) (lf 16107044888) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 76974940848136) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 1597464) (lf 891820485338775620) (lf 720655664502898824)) (node (lf 135801968320663) (lf 10469670940) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 1117024657037197396) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775325369) (lf 7453223273088327909388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 12550627475) (lf 12550627475)) (node (lf 70922862567481) (lf 12080283700) (lf 70922862567481) (lf 70922862567481)) (node (lf 139103322218701) (lf 945837291984273428) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067521) (lf 972858889278554132) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3408193) (lf 8707691956389057855526) (lf 872488965)) (node (lf 98967120789636) (lf 1117024662070427760) (lf 98967120789636) (lf 98967120789636)) (node (lf 129206509478091) (lf 7527172397661583638574) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161865) (lf 122609640030268) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155085) (lf 3342691) (lf 7453367412465659838520) (lf 1155085)) (node (lf 63225878454323) (lf 1116992771199516696) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089988771729391762) (lf 1008923970718318656) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023667) (lf 7969732104954111623176) (lf 2023667) (lf 2023667))) (node (node (lf 29139004465171) (lf 136352529055768) (lf 990899677141106756) (lf 29139004465171)) (node (lf 66524279136281) (lf 8855274910680699322396) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354476007624) (lf 1004403881100640264) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846315739) (lf 828739304229896204) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 1008913531129298998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 109963645616186) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 909832139095752740) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 8117513229723985657876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 945847188192903206) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 136349106503696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 7896125296833490157620) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 14966898758) (lf 16846250155) (lf 16846250155))) (node (node (lf 918813498284261508) (lf 3449251) (lf 8117540271112959230008) (lf 918813498284261508)) (node (lf 1482805) (lf 1135017065582231576) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 1008916274136907848) (lf 48934106587207) (lf 48934106587207)) (node (lf 138555110080740) (lf 828737105206640648) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 810733704834072708) (lf 1080971123422527516) (lf 120960372670546) (lf 810733704834072708)) (node (lf 16644513972) (lf 8265060165114212745244) (lf 16644513972) (lf 16644513972)) (node (lf 9224371956933029675162) (lf 990896930509520904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050845) (lf 8117477196528920117260) (lf 17249050845) (lf 17249050845))) (node (node (lf 270359) (lf 138549404860480) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 15033172032) (lf 47834058006599) (lf 47834058006599)) (node (lf 942181) (lf 1004400584578973734) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 97867541135396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 111062083518506) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 85767544340504) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097464516) (lf 9150485880549023481910) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590605) (lf 1564776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222791) (lf 117660831105059) (lf 111057654333500) (lf 11745222791)) (node (lf 12148170901) (lf 1117010363385823256) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 8265123241897275113548) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 120955406614536) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846101) (lf 13825761358) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311931) (lf 9298239962830412316700) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057741) (lf 1004418175020449804) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105567) (lf 738671709728833556) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 1135019269370642508) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 119860458373196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 1004403883919212594) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 1062939679261163556) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 8117513238520078680100) (lf 1597573)) (node (lf 15100813457) (lf 1080981571400237142) (lf 15100813457) (lf 15100813457)) (node (lf 972888033719779464) (lf 136353804124246) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274535) (lf 1004418177973239864) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3318163) (lf 129754318340146) (lf 5033271307)) (node (lf 96218744414351) (lf 837768490630152216) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026200147) (lf 109956800512064) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 6051198663690790535176) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 13086752792) (lf 8117477227315245695044) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 131951865233436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 9150666047623862812768) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956054201) (lf 6789149493632830849036) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698373275) (lf 981891932828155950) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 131953475846196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135030266232520908) (lf 1004393987374891044) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8657969249) (lf 7748515297854340235284) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 972868784883204134) (lf 1409392645)) (node (lf 1026919682161262724) (lf 79169132363792) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509461643) (lf 7527091336166825705524) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449976939) (lf 1004411581708681284) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797105876965343236) (lf 3309933) (lf 8117450199120411656248) (lf 9887797105876965343236)) (node (lf 92487031319405306755432466) (lf 112155286831128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369477) (lf 1135030259721961536) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 91268592222216) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 89620667170844) (lf 13288407110) (lf 46732801187861)) (node (lf 3825639449) (lf 981870486714056732) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 1004410478170505224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 9395732492) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 107214866645050) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 117660227125306) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106390194929471084095537184) (lf 11006631972) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 972858890352525332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 1062940778773151782) (lf 7231862348606289805445)) (node (lf 3825524745) (lf 79170474868752) (lf 3825524745) (lf 3825524745)) (node (lf 59928551661581) (lf 963869282075836468) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 108864469794886) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3187075) (lf 1062950674377801784) (lf 1171471)) (node (lf 33538661834789) (lf 1008918473160097816) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 9150548940839411433544) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554707312820) (lf 74773770502152) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 5838675991) (lf 13087653934) (lf 14496366680) (lf 5838675991)) (node (lf 32439015923739) (lf 8265069172313467502620) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 1062954524547579912) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 9396092940) (lf 1056891) (lf 1056891))) (node (node (lf 516123) (lf 963880284506996808) (lf 516123) (lf 516123)) (node (lf 98531217785703672605851654) (lf 112163608428616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843811) (lf 1004413778718703654) (lf 843811) (lf 843811)) (node (lf 3293461) (lf 7305739405685070168100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1140924423) (lf 3359063) (lf 8117513241818613563434) (lf 1140924423)) (node (lf 129204361715851) (lf 11677319192) (lf 129204361715851) (lf 129204361715851)) (node (lf 8707854107422429315212) (lf 981884780365381686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399416012) (lf 15839518828) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1187857) (lf 878297594512916496) (lf 14764703804) (lf 1187857)) (node (lf 828761849185206420) (lf 1080987063388209176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106603545) (lf 981897974504915022) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 945830695518486536) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252200188107210772) (lf 14362632278) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738221977629) (lf 109962840309806) (lf 35738221977629) (lf 35738221977629)) (node (lf 51132995575837) (lf 122604942589964) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056415) (lf 97866467393556) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 1008919579315667022) (lf 1564815) (lf 1564815)) (node (lf 48933166964805) (lf 138552156323916) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 1004411580500721714) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7748515306650433257508) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 1062939679261524004) (lf 1597575)) (node (lf 352291) (lf 1080983768276009050) (lf 352291) (lf 352291)) (node (lf 118760746287240) (lf 136354072559706) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577781959) (lf 105015709335608) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3473761) (lf 909828284765143096) (lf 11476770955)) (node (lf 1425552) (lf 98961684070424) (lf 1425552) (lf 1425552)) (node (lf 102158438002440724053245970) (lf 1008918473160097856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723052) (lf 81372987424776) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013707411) (lf 113262784528408) (lf 13154189380) (lf 12013707411)) (node (lf 3825655861) (lf 810733699129049116) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 1004384089891045384) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615675) (lf 7231925394598193938444) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 107214463828020) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 109963377180726) (lf 581699) (lf 581699)) (node (lf 1135030266232406172) (lf 860288694903832612) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050865) (lf 8707745989688981749780) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 7969876236634862157862) (lf 4630683653)) (node (lf 100617059360903) (lf 1116971880478343184) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 7379535397975390371892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 14966882372) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3441009) (lf 111063023042616) (lf 86321394720907)) (node (lf 133603213615283) (lf 123151745286168) (lf 133603213615283) (lf 133603213615283)) (node (lf 46734814781461) (lf 7600977402648716738632) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 765686707470549000) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 89620667334684) (lf 118760812511306) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 7600959364060951412764) (lf 8120705081) (lf 8120705081)) (node (lf 121510733373595) (lf 12818907144) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553884) (lf 7453367388276404027404) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506572181645) (lf 1080971125435793466) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 136351925076026) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 1004418176631062564) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178765) (lf 747687702123823140) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 828755796904312874) (lf 4765048839)) (node (lf 7046897701) (lf 981863889644453904) (lf 7046897701) (lf 7046897701)) (node (lf 112713566560397) (lf 8265105214304626065460) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590604) (lf 111063493050442) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5301723143) (lf 3539325) (lf 972885277557686332) (lf 5301723143)) (node (lf 33538930286613) (lf 117653516222488) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 9298167929425630068808) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7969876220142187741192) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159239) (lf 13087752250) (lf 15838576744) (lf 12282159239)) (node (lf 138001260044443) (lf 1080949679992766492) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294605) (lf 1004393985764278284) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007735) (lf 6125057704176870785044) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1117002671837872200) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 119860189937736) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 1004418176765280294) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 8117396144929766834212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899086345) (lf 3539287) (lf 101167015591986) (lf 4899086345)) (node (lf 1053944578863022218) (lf 524312) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339913230) (lf 1008908577555349562) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 115455701016658) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971784716) (lf 927848735286345744) (lf 115455700910140) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1080981565829988436) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 1062924286098735112) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 123156980039726) (lf 532543) (lf 532543)) (node (lf 105181121531399715726917660) (lf 1004393986301149204) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023615) (lf 101165002326036) (lf 2023615) (lf 2023615))) (node (node (lf 2214830105) (lf 119857706909780) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964745) (lf 131955220676686) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 1004418177570586674) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8707745998485074772004) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p33826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8142b685b69d370d0c196833f154d3a4e1a1833f122d3a1e74d8e93034a069c7434e939d4a06847494e9b9d363a340d18ed4a4db0194935c045010d48b6307922ca4d30e7401f813d245e0eea257c6bf095d2abe6358aae977f2efc58c52678b5e1bcc1f184ea895f04ac25752658f3e474c92585f6a4c7273419e892ea4c3168c3cd85b723ba0e5a5dfcbd306da2efa048c04b012146a602791a886cb0e1c1b2525f808e019404348139056204a1e5c45b079531ae19e832b18d5497602a83ca955f2abc1928ac2a4b704842585259802e007c0435257a496493a92ac01b010d494e2d785ab0a514946166802b04e6064c1b3524f80ca0932926c5ad0b5e12aa925c6210c3a1e1215ac2210569492660b8491183d491e1d58121095d405e39683649edb405c7b484bb1ed9405e26384bf202d491631e821f2375474e3cf91d2a4870eac2574aa995520c9455a52418c1208ca91fc0450119463e18b815f011920568c78814a47b0364145523b842616548864367870e0d9a91cc3870e5a0d9a886c18b038d3d7632880ab04fd3d463c48742954b2a947a4405b843a016c11e4f4f8d2a1a442fb451d899e14721dbc39d076d3d2610f809504e117263d385c899bb337489584012219337620383fb2271335628b8cd4988f140c27e850119b930ee61d8c471e8e11247ae4c479876311c2238f489e7f101c2fd83ba988f113461dcf511e9e114c79f4aa590de1efa191c323154a311c61983411875311e193832f188d2a961918aa5152a0ca454c52378ee61da438c5131889e112c8985235807648c2919c21f013209c2918c5ff0779210e44b8842846b183c02a82348faf225c3eb422f809a08ba917c8450fb320ac3ec522d80aa08ca915c2150eee1da42c885c6a45317942f38738a44f17742ef87388f77188c3dd5225826e06aa911c7790eea1dcc120831903e20a6a910c7790eea090c14d521f8a0e16da244c5ab01d2122290ec78f0729486e2d187970b71484611182f524214866300863d043e02548dc826f10de1fda90bc0d50f3a1e1290ac3a70b6216bc1f95213813209ba40ec8d7103948460288234a41f03a4087520d825612ca17dc38305f5482e27884fd15a547661bf91d8a41300d41dc5207874e01ac07983f28497089403882950495481617f87baa40713c427e8ae8a403446c22b8f52a3ff028421e51fd831a062421e44a7894e33da8fdc5af0cf600ac0c381faa3f320b48fbc8e3102947d60f281f7021d06a62d185b9035247ce44d87e791ba1f9a06ac7290e4e17da068c0d1002203528f8c225049547be050843e8f7708943dd5145a28a44848f49110a28b451422584491eb145168a284571e9547b676d8ef308923baa8f5c72b0b1a1d528f4c45108923d028f3c68304760a2a8c2c5b101e646128f2c0a10881478e8f1912108aa3d628f1c45308b23d028f0d04d08ae3c628aecf5522ba115c88e51df8b4608448ec85b923bb20d4450c8a31141476e0268232a3b308441cc51d78096464401551d5870e1cd48e9c6870f0947462d683870e6e1e120e5c6af0bee1ba436a41c98392077c0e551bb8bb246ec32f51cf822a04fa8e6c33d0656319a8e5c61900be0f628e4c109010d471e3968784a38b22d43fd51c382ee470643b88e30fb546fe3d6883aa37b17648ddc8b311ae229a8dcc21b007208b28dbc63b0cb546d60218109019d46ce31e865aa363032c0d981b903f546be41f88b5919222d28d6c6f702c60c528d5c62f0cb5215642a88d7107546a623483ca8ffb1bdc0b184e88fab04fc3fe88bb0fa91fbe0ee888911ba1fba8d3c85511ae1efa8d2c04f078d468e0ab86e102f64686383919f8fc6228c469519d8706055437182fd0e0e208c47188ca82a31cac2a7414b82a2004c0a54091813e032a047c091001e023a8cbc5ab0b9119861d491968cbb19842e6865ca33746440a351998c76113432f51978ca202ac21f51958e6a0d8a8c9c09f051a09f28c8c11d023607ea8c2c69709110f161d283c4a2f308a41779178900b16c424447b98f722012427c897109d20368c2880ca31f238c45e518d91ae2152423c3a507951eb63d6884690b70e9442d486f91ae2032003c007000618f413747b18f6221ba8c5c61507ad22c623383ca8f5f1ebc45848498f5e21228c4c3a507911ed63da8810a30f197c42a918591ae22ca42dc60b0795207e111822e8f6b1ed442d4233844608ca401c8d71005203e40f88c9101d08de1118236a307227c3e6c8c30f9919ee0ae8161005519de33d85dd0ced46060af815b005545fe395818d0a9d1ef606c81008f7701c4126439786fe0e5a36cc6830f2e169406c820f0b72226444f87bd0f76221c3e688c10a6e03fc228869e8da71b642ef86d2864745fc8c0833b06462a9a8c0d17f18d60c84561517f866a0c741998aaea2fb142428384f115dd2ee68be836b17722eec2ab8bb4a2fb2f245e68557179d45ee8bd84b5098242ca8bdd0b50976432a8bcc11f0d6a0b22860c1e103d2071a85dc189031a1102857d0bb2182115c85750bb88a2112c85d50d988ae43628bbc1e303d6071a773c3f9080e100c7735171a2e245dc16882dd1f9d45de84282d31fcd45d624889e4a2e70ccc19a892ea2e341fc7ec82d7214145be027916e829f012c0a74faf896e13047d7516f88be0f2a8b6c2110729) (ReplayFast.packedGroup 6 0x4b6e10192d98f320e5a96bc5870b8d4b5634686a8a5a71f3c41a52bf8b264afa968c79b072d4b3e0238236a3e747cc0d652cd8f360e5c965d1dd0b714b2646086a0a58f028406952c5906e231a961c2170b8d4b0695a85baa57f08542e352bd8fc620d295dc4910a694ae634086a0a56f16e495ac8a111894ace42f87c8a4fb1a1414547d182021f44350527b8e3a14d293cc44b1fe949d606481c2a4cb108c2994813842a465a3fac8130fe9498e23c8473085a166a92bc06100c607ea928c0ff0d3e1f463e888c6a47b1a2c24552358086032c918c019010d487e34586a8a43b0f74275521381b60402904c047103d478e3c691df8ae616da8e9c12b0d7e0b2a8d8c6e505f9468e1129264a33b08a49285193809646c236cc5590db1463e370927a8e03141c380518b8712463a8b6c22524ad06a610281a8a2bb140c8d151318f26487a79fc32f23393a6e1bf91de9d27478c8ae4aaf8b5a49f2476c5a524f123ae1c5927491d3114489848e788ae48d2471c0351e7d237639491d291b73a4c93143cb87520f2a46cc3852479235e74d8aae919f0dfc90e48c9873a48c2461c39d2411228e31f9212912f0e7c8c5488f844e464a1ccc37f07310a261c2828884db087c1364271843e09c2137c21f04dd1ef610687bc8b73168c2dc43d3873e0f4a1ecc39f07b10bf61c182fc847b087411e428b870a0a2a214c3a1085108b610d822c856f088415b483986fe45b21cac37f07290e4e1bf839287230dfc1c843b9873a0ee21dac39d07690ef61ce83bc893f0e8c24f43d5873e0f521ebc39f07ad0f6e1cf83da89370e8c24d44a38746128a24ec3a3093914de2d2853688fb16a423e45338b4a14ca3f8c8390fe120de41c8836905320e4414480b9072202a3e8c8390fa1077645181dc8fd3228c3f448679146219a415c8a3111d1f3e45187ce8fc7228c3f1400d90560032400c82b10011f1e41587c68f67225c3d947c5912e1f12460c8c31181219646188649033230c40c48099186202243ac8cf10e921ee467887a90a7233c42948bb91ba236a444c8dd111121ce46e88729157238c45547b791c61eda443c8e3110d21de471887690bf238c42f482391c6208a44ac8bb1129221645d8884912723244494859919221623e1c8c90f85220e46c8882914f235c45347ab91ae1eaa434c8d710d11d9e474876691cb23b43b348e191ca1d9a457c8eb0ecd22b64738766915723843b345d991561762454c8a90bb1229e45385d88feb22bc2ec47f3915a17620eec7f303b91fc63fa81dc8fdb1fc40ee47b78fda0772006c7b700191ece3d9800c8f571eac00652b18e3e1d0a957c47908814ab602988468a6b169429a44d38b4e134a268c5a709a113562d384d4890316a4240447f8b5211fa213c3a1084d10ae1d0842a884b0e8421244a1874612822dbc5a30b6d16ce2d185b28b6b168c2da4faf898a3eba458c3a5116105462d68150a51308449445277870e49da1e4c3a5079117262d585c8a49f089492751a9874a46a292ec3a524b9405e1c39016a477032491d525b8756496a902c623240908be111822ea467083c90d51d98f364762910c63f246503be0779220a3fb0ea48fe51ff875247fa906c6bf241947961d491e4a55718048dc51ef875247ba8e5c39f239546961d291a4a32b0e1c8ca517f8b1a45fa14dc38b053508c61118230891b16c42464279844e09e213ec22704f909ee113827aa2df0ea48b743c7874a0f1a2a5c5ad0a950f0e1d283c288870ea4221443d875210f221dc3a90875121e2d88486890b16c4242448b8b62122a189c38906250c5e1c4831686330e2418c44ab875612aa1b4c38706d10d8e1c3836286c30e1c1b0424d844a0932124c2250491093e112824e84ff089c13f42c584520b12164c229059112ce1d584b2895b0eac2564247844a091a1f8c3a707e113b62d784ec89d716bc27544e98b5e13a2188c38906210c561c48314859b08a416642c784520b1a165c22905950a06113828087e70e9c1f943ef874e0fba1f5c3a707d50fb61d383ec887f0ea421f444187521102258c3ab096113962d784e489cf16bc27345c58b5617122a9c5ad0aa5153e2d6854e8a9b16b42a645518b5a154285dc3a92175170e2d585c28b8316ac2e045c78b56171a948c3a725214aa630491daa49b0eac9264f5d844e3d72908c60d242108d611182348ffb16bc3fe51ad871246b2953c05310b54a9603491f0a547119c33c52a182ee4a7e44e87df919e1f7a125c62304954a7601f83baa53704fc94cd22f07754a5e2f386d0900f233c403487d914621f2412c8cf10494a560c581c09163181c45852938cc619a42fb4151832a0542948c0710c460fca947c0ef01d600aa1ddc39d07754a3600b85e104654a2e2f4801f23e14a262d1879b0b6d4a1e93886a8a50b0db49414aa9a50a0cf45545285956a0cac63244af875612ba941c56d24c14a061118047249e176c119527f84060db40c081aaa4fb065407181faa4f71e4c2d392790922221c44488e311ba226443c921f039e134a3f5c8390fd549861089260a4f3061439284910a6949de3968362a4eb09d41b14f6d9eda3fdc7b284bd1ff516ee2d185ba879301241e452738a1e141c27a8aec9f6f44ac7db84c722d149c634486870bed1c062d18793243e1c04937c89d119b233c4664ed58b46)) (q (ReplayFast.packedGroup 6 0x18f404c8daf087e11ec44b87ad109220ec45488c30d5a356c6dd40998c7a0e7411083870712112404c83b91076229c3d582b30562318a6adc3890716114c22b8dc51ab614e405084b10882006c2f2824e9c470b5c7115475870e0e2ca39c65101560a02a35cdd907120e2ca3594718bb60922a35d46b1bb151be3d8884c946f1e6c2ac8e9a83bb16a407081dc946b28d41948a36a8db1ab4453546b87120e2c423800f048d51a61c4838b28cf188c038824ea8cb19148f254638c0e211aa30c0190199517e1c5829ea8bb019c046545ba6be06aaa2cc61507a5515e29c91e4a8ab019c1f8442b813218fc2155453812e02ea646c36d06f632328d4c60b235151461ba8baca89f11ac423544d8d661b3aa25c049078d51260278846a88f1f0c05b544588d60f1a138c003000a09c440782b6a88718341195441870e0e2ca19543f85424aa4354543d870e0e2c995543b812a02eaa1cc3531e9318f47a447c38f861feaa1bc3890e2a0d220a7c1bf029d50d63a986d2a867027c13c54318c0e119c1e1542f8802185402e83d88793182c1e4524789ae491aa16c6ad0232127aa15c045285304840a654278c16509620983c8986b0e2461a8a9b064e3102a11c013046d5086359925aa83f0e241a3541d87120e2ca0dc065048d5066341869ea7f7140c9fd541787021c7c45544a9895213b2a0ac4910846157c8a346b98d7a1ae2a09c7a72585504610b85c8a68303849a053b7841e036c9db85baa81f032410981c6a81b0f3420c540b832e1cdc2a748e58f1a2392a04c0e301ca00aaa03c7a50b8950169698398a8071bd418c5401884645022e2c2150b894ffe10b9196a6bb083c9ae53fd841e16ea17ec6e502b20bf29fdc1570dc2134a9fcc60307754fde8c0802b05760c528ebc09f044e475a9fac5670ac63432564c4ef0a22145427d84e5159147ce10281830aba47cc2db53f3865e055437182fca7e318b486b4cd58a06143c67e4c47988e2be456584ff15d9311e6238cd51a254f5e6128be10a2e2a32566d3d715ce141456653e7913a16ea66bd3e719ad3c1e0d281a71e0d4fbe9f78c210aba2c6a9f7c55b0ae62c4a9f6c62d25714f9e28993e6a7d7058c276531f84164c7a53ac55b14e94fa6105817a99af4fa466b851515914fa627d84fd15994f9e28884f915dd4f963708702a7c705540ab8ba4a7c3061c0e0514b987623a488b845722954f7e094812503f54f7632b8c2ca7b72a4c32b8a8ea7b3071c886818904fd3346289850919a14f5e2888507158d4f56543856d14c54f4e3168fb6a7a31e4c1058515263d4f3e1c3818b03f54dce078868b26e54f360c58366a6af01f49ab53cb8ad6142493053c98d2e03cc245533b85d64cea9e3c05302994f1604f93c38c8e09f2968c21125a14f060c59016a77f1ad436a52258306158c912535191564d429ded18301fd49463cb820f24a14eee02180caa77301f40bd53b788fa4ed6432889ea767055c0ee53b18c1219ca9d7c11f05894c0e0b184ea902f1d0445d881691cb4c0c2db4829905223929d6c3ab075215329d5c18b03894ea60ec8100a74f10cc0ca8550a74b10b49d25321a642218a959d2b302014e963b4876d0aa207ac40247ed8fbe1fb29d1c04b01954e860f58550a73f00ec9cec3b9273702dc9ccc7c710894e5e3d7883ca72307248bb81c72722043a9cac21526594e4e033923ea72301140419358a71f03a434583dd09154e369898398a71746440a6533f870e4cfa9c4c04524ae00aa9c3d257010d4e1602483c4a7071f7c4188398a7031e7c336936ca53f08142848133253e3b529bfc66d0d514df6022814ca6f706342c381c6a6f317742f686d4a6ef183411853759da23f9c13090f8a6e70f8424553719de23ab412a8eb6a6df147c255536d8eaa1dd4354536b84ba403a9b4c88911354d9e10a859126594d962488532a6c7081c03d8100a6c30e5c0d6935f8fd220d29aec0db01fd4d6e98d83baa4a31a0406d9250a57f1e8495f51fb90ee22642dd51e7818a47ea40ac68323ce205434f5359830e0624015535782aa05ea9aac6b3248d4d4e0fd830b053521864448860a6a322f434f534f8c5e01fc3e8534d831648e294fd29f02f91b660c287250db14d2e3b587730ea94d2632f93478f8e22e29a2c6ef0f094d0e21193418d0a11f299fc73106ca1ae635c8784a67b1a14144533b80a208da3fcc7af0ff14ce641a9337914216ea99ac03b01754cce0c0836d03594bbe1bd92eea6631dec14d532f8f1a16e2996c7a70b8d4cae323827aa653182c8c453278f1e4c961cb87458e8a4c8e45d882ea64321ec26a47c18f5e1f02966c21125994b06960869ea63f16ec94f817aa5f71e6497d531d8f42163c961531b9002211298cd1830b754c5e39284230a6d4c561ca9313a57a05ea988d181062d4c3e070847ea61b080c2b992cca6171cdc2a95309826605da983c6e5260b056426a530391364c0645d8742a5ff036c23f84010d414bf602580cc85871cc40c782c306d14bee96d92f9a58a1a7a97bc1850a6d4bd603291f0a5e7181c1e152f182ae05ea977c78f072d4bb63048230a5d706342a852e980fe0402973c62307e14b960f5810ea5c7098477951c58c024aac8e2865ea5c308542c885c6a5bf065c39b8550a5bb0f74243475b826606aa351c77b09d51a76351875b0d39) (q (ReplayFast.packedGroup 6 0x2d84a3dc55b16b551e639b819706cd2ac61bd837515614c963c7871d2649210e31d85ff10854b9e03892e6a8ef168c2b5913114eb49bc3814a7194e229d453954718f461c628e3c79f238d51b69ef9242a5cb077c972546b8f4a4b0aa32c35104fd517e3bd86a8a8af14942e454378e56152aa0fc53119c94fae3238678a77f191c33a47d585c606843ea822ca6c3191421f51ab8bca47c28c3c65108813a1604b8451016d3a0e2978e5f0f461e12740c597031a167a73ec5970b3e06342a94e5f8a5e1bac2934429812e18ec2144e5783423f9a71dc2ff049910a622884289c470bfc1644e0388ae0ee26f9c0a901560d9a6f6c6f727d537661f583f300ce107a6e6c0410459371604b863b08a2461c2144daf82320b5c15b8daf0459370617793be9b7700840694db58d6614e492d4daf903a1fda6d5c09904aa391a6cdc20326c1366608c86ad094107760ee88ae9b2b1d4c6bdc6050dad35d66da8099055e09546ba42af855e36d26adc60508ca355e3228678855f02641c58255055e0a7a6a9c36f170d353e38a86d49a971c543694d45906e235269fc46328ad34f63ca870311aa34e641b83989a6b1e541cc4d3186f62f02696c453119134a62ee8d278bda1b3a3dcc7b9108934860b5840724d134760098021019d318e00c80ce987b004c01080cc90870ef48d7865a855f026412981091aa50ab62ef85ed0cf10a9e232946483ef0e2c1534099813239bc1578dd904c250741568d28813302640fb8c6308d61e0c3b886a9187907de71d82af1cde098468e82af1cde17f46ec81f7045a0b5c69e41f7855e39bc2fe8099088a3764a3487ff108607dc1dc4d1d9bb2507415780331a7d32160b7813c84e30d4c1384c639bb250748fa945e989722dc3e285d8855f0abc6da4c3fa87220443e2943a855f0abc6ec4c3d87160a8261ac6b3248530c635985f6813337641578098952f0cbc1a08b9c855f0e241c59471055d225e2f28678855f0e241c582470503003c1194099a8d6026414085fd0bf6369a140ce470c06372204cce6f1bb251ac1578099112e0a0412f8261283a34b2140cdd928d651a41c38389071650741238249055a00642f28281152e098469c8d291a4e1c5417983f91a96106c68e8d31098a0d4c6424a979bb25074a3582611a69225e6ec946b055e0e2412f8261283a0d34696447b8c0a1b3c2f6867087b3176c2f28674858b055c9f282b1a33e05da157c0991b4e0abc15842b38c0a1d4c36742b18712235c1a68d9e855f51a46d58dc907120e2c157941d1a42091c12482ad0032006c2f285e71b360e1c1c582811b32088402e83f90c2a0e74158883b0f5a0f5c1ec847b099a10fc9218daf1b7618fca3642b1873a238c17987151af613146e042af9b92367c13182b2849f14e4255409981320abc1278da7056251a46d58dc907f2225ca0e82c50e2a34846bd8dc1083605b454d489781320abc1279469283a36ac6d38dc907f2367c20c8c3485630e2419183491b3d0abe44b8a970132093ca3482b11cae0984a3482ae85630ac41fc83fb18c50ac61588c3118c6097ca0e941f1a5930c608a826104ba387c6189269098a131c7408e830e2a50d2618c38902da0d2438a8e80952f02641279469112e0ac461f807518620fec1308d95187a50dc70f8a97287a37b261ec1f30efe13ac20d8e811896133c9aa8e7c952f2a5c71a4c31a8d2098472b4a97870e0e241a98c3d18620c9c54b4c3fa8d2318c61f82ae98c750746a94c3f912e0ac4a34838707120e2c1fc825f18c6091c124941d1a5a00642f294370502106c6938353187d225e7238261112d1b462f686d0849f0b3c1278d451b4e388c6f94d459a8a0b3c1278d9b1a9e367c1628d7b05b2368a162c60528d236aca0e8d2100ba00d46e483f90c2a07cc3bf943709d6370416287531b8a13041dd883b0f5a0f6426793551b75353e1688da29a8b0b3c15882d718c50b161c4838b058a1b5a69ed41d1a61318ea0e8e3504c234c2158c24f1c060984a0e8d28855b0e1c1c4838b18c6091a04cc38707120e2c04c8e6f055a0ac4631c01b059a0b162f3824885630e241c58246855b0e241c58d9b048e01941308d28849f0e1c1c4838b058e0b142f3801b049d07de1fc8407055d0266a34838707120e2c11082b11c8e395c6e48e85073a50746a983fb013235d422b88c31076211440092ab055a091c12480190bca184414088a70c7a37b204cd4691cae0fec02e804107120e2c0fb8e5f04920e1c1c585e50c2202646f6809f050107dea34878303ee0e241c582490bca122c8f745d9812a02da158c2b11ab6176444bd41d1a6917662ec941d1aad17662ec8d3d28ea225c31e8dcc912f176469e8c630d5a225a69ed41d1a79225e020946907120e2c1238249283a225c00c85e51a7235143d6844107f220ec29c83b908a6353a631c5d9073a51dc11088a91092225ea3483890716091c124941d00b200642f28d391a7a10fc1fc847b112d1766020839d28ee0884224863b18c60ab43f985d9108622d48d583b8a8ef51a41c4838b0c22185412780651a71318e224804128d208b43ff884307720fe4157d41d1a710ab61c38389055e0ab46314dcda83a349a6adc2b10567507469042b1844251a41c383890716098412382491b4e36ac6e68059003217942f38611073a00d420382811b32) (ReplayFast.packedGroup 6 0x9541308e551bb9472625d8447283d39666b694af1c7d39566a1810924d9394e0328e458086472271cc607009e51126fcc04f231137ae2d685b108be47fa6f3c3fd07f2390a6c9c0bb1ad9361e3d691ca987f0134a2148b7804200440a440bb9b1a02ec71c465f8ace15cc6824147a72e0ee205dc0bb028e39da1e8c5af0b62185c30a8de6828f36346c383d1187e051a1b8c8450f8e17620a3c5ad0b6210f401080111ce6051c22c84571cda527c71f41478072051c3ff87c52876066c1b88e2c828f18f401c85fd015e079c0f792ab059e051c32f873b2932394a0a3c8b70f8a50ec0cd8146987f361c31e80391ce617f42228c3f033650ec3df87c70f8a21bc45c87ff1e92197c95583731c5930fe1e88d871c5a1114a52877703de0d9c01c8e7306e230fc7148dfc86e318f42fe85ab0b5a069c1b8865f293a39b21b8c8b3117221bc4008f4906e24aaa6c3c3d1294a37aa05dc3d1290e111401c8e730bfa02ec4228e551b0d02ee2d683d10b621914221802101260044a438445298a00e473987c7100202eca6582cf0336051c6c94d878b5a0f442d88645088600840498011290e1174a628e731b0e39146fc87c50ffe532c167814c9bf3111401c80bb034e38923fdcdbf1c82352430794248d57532441e43d1a99a36341e893af1cee39cc2fc8e591cba025c31d84510ff61aac6dc47fb8b5616b43ff87fb0f8a4e72355ce731cee397431d84511bf202bc3558472a9a7011492a814c9bf317e42d585ad0b32165c0cd873b1bf222e432f46ab9cee4aac1678e730bf2396410d8e5d08a218ec04b83a1292a182c0a5819b0b2a02ec6fc86d70f7e22e4355865b0c4e229aa48c40711854ebe9088d8ca73b22d405d865f0336527272cc0391c7348446dc4de79cb24a446f347c38dc622aa1e8d4cd1b1a0f443e18db89beb191c13f47c380a249021e8c3d1295639cc2d585ad0bfa00e43a985970b3611140cd8df9108a395471c8df51c4a025c16b80bb0f86532a72ac3b9080e0fe42018e4f1a864c647344df980721f1c40080bb2996025c12f82551bf136b630b86151b2e4a446d643d187a239546dc4e4b8d6a0bbc6ca43d19ce60f4472582e70d6a36529ccc2110f360e648ee92889c9707d43be831722f10f4601c85fd0436047c5798229295602bc0fc85af03de16b42d892911c9602b412f82612732382470b8e0f1c1634bc1ce844b07f2025c0228065077200ac41d897d12e20f444bc539985ce1ddc0f782ff06ce4eba725c5b10b5e4a4414693c30126006412382ff053e03dc12f80390bfa38247078e0b08960fe49ce4d89a7320ee26bfc5af0b62185c30a8d7f252236226ebc5ab0b5e149a3d5c5af0b62185c30a8dd72522392a24cd4931cc50f4624c83d10f554c662d785b1292138de06d820f263204026e9c5af0b62185c30a8dd3252238da729c1c7028d37862d785b11bc24a4472954d1808a4cee032808c9cab182499d4de38b5e16c430b86151bc64a4472a54cf8c8e19caa66ce5d1cda4934a6685311cc5533605781e703de16b4a6681c7162553362d68c070b5616b4a664d939b26069c6c254cd8ada306aa65c5fd237136662988d98a9931ebc3194e298d6a047c17782ca9bf338a416b8dd71c1e37e4a63c2ff22f137363018dcca98b1184a4354bfa98a16ac2d794bf1a0153162d585af19a952568d485ab03ce07bc2d692a72929530e178823087af017c30c83d6a9831ab424f544f809e181ca2754bf89fa342aa5ec7930b6e49bc3834cd58a2a3352a5dc157041613f43c694b9a54216daa5bc34322b952d60339214a96718ec2268531084952b62d785b12959225e2ed8896a96316ac2d6875308da165aa57c46b254d52b6033840f07d952ae23394a98c0e4ab2a53c44b077908de02a8236a6370ef498d8dcc9a1316ac2d68b611a12157468654a58b5a16c4a51c0ab0ca2110aa50c6b50595527e22d80dea93b1cec2cd54998b5616b42cb40df8b5a16c421e843b0022177442340dd81ba037c3d5520d919a1c1a57ad3230e8129be2d585ad14dd2bce2d785ad24192b8622a83bc957b047c0a64a7194e22af4579857315e92af62ae856715f529be5708ae30aba29ba559c5ad29322af4559836f15e952662d5949915f61584571549b951652662ad8a92a67b038499e5491882252026bbcd770731522e3cb923325934ad43504d77a59220ca6afd3230e8535661d694911ab235dc2d785b12422357412a82611abe346c0329291008a520e20a808c9ab3356401f8d77290617eca488d71098a0eec42287d9293216ac0f381ef0b5a522ca4d82cf0d9204fc6b281c10b3606946b9549b807e520c2fd83bb0c0a21144008d6504623574a4bc2e31b99522e6ac803f290617ec6b884c50776211440087d92916358ca4b82cf05e237346ae54979aca525c6ac5491a92235daa4cc5af0b5a044408b81151ade358435f84b2a92f181436986d50ea61acc35a8d731ade35840d2811705b204faa49c5af0b5a524a926c6b3249952560e08598a9270484256520d87564832a48d48b1ac6523e2d585af0e2a14a2a46c2f90569522e12f82631aba346ca44c047248135a66b492911abd521e2d685b1290b191421d54838b5e16c41fa840707f2346c6b4948180ce0fb2a3fc6e102ae1e541a0839910621f7c43d88cd02f613542008706a8fb)))) (q (q (ReplayFast.packedGroup 6 0x17441e684148c2702ec9d78d671b52377472982611a6d08d66428aef275e183430b8235100634dc13194c31c1108d690893af0eee07d42d585af03ce07bc3be9427046a0374176831506ca14a43648613038a34641318d331aa22acc0d2832b164d34662d585ad1c0a38740d2947d16b92bbe6428d191a4202eca478aef1ac5348664286171a4236e46ee82611ca6350a690cdb90bfa098401e924d1a42509c7208e251ace045c3ea4d219a92045c6a74d1984be098c6d494271a4532162e885fb07f2321468c8d3b04be34846d28d5d017600dc0d08617022e0b7c94d413fa45e04fa690c2630ba20fe42fd93af0c2e00fc08b83bb1076211440e87d91ad235bc90492cf059e37c46908d609adf34cc68d82df1a4135a608b86ad05aa49a419582b49a77523c69d4d4f9a661f5468d4d3b9a3232142e883f90bf6358c05d80370c2e045c1dd88450fb234ec6d0860d1c0a068409f82cf046134ee6428d63017600dc2fd86171a32045c3ea8e049a43068409f4d19990a17441fc85fb249a35bc05d80370c2e0eec42288011a32348470b4d2590ee232a690c0bb0bf6493443f8dbf292e38ba68cc0bb006e17441fc85fb0c2e0eec42287d904be098c6df8d4924124b3c1678e2f1bfe06848e74c858ba20eb46ee83cd1bae394c20c4c5598aa36741718df098ab0b6c16c8da495df377461f8da104c2394c6974a7180020eea453c5af1809213e1718e308c2f49344278617098a12fc73d948f04be385a30bc6171c7d213e427924d1b7e183443f85a11c2e098c6a4487f8c1a530a427c6170ba212fc25c8da91c86200c1e685ab0b5e106429348218c1a0bc46a748038c1a168230bc60b0c2e509473484b90ff7493473146178c2e1f4e6a182611b711eae42787fe8c2f17441e6805523121074926822b075a04b42d585af03ce07bc06e8529046a1b2430981c50c2e38741318d508c2f16ac2d684bd14e21fec0b58e168c2716ac0f381ef0b5a46a40e0859a8bab490435445d388ce1aa22e8c5b10b5e37749488e4e8b43011c119449f822e12e46424221903a088445382b70c6a519211bc2f1241105a602181090115016630886170c2a01642e88d3b296a08dc9d78803093e174c0b4449f8c22185c30a85d11a7652d411b849f0b4236b224fd4b5093d08de30b86150ba234ec02c82cf0c22375411b9209100508de16d82e102d208dc6d645d180b20b3c30880750ba213bc2ea840904c2200c9d7823502da184c90a841b158d184e007881e8ba70b5c71341698b5e16c40b445d18c2a185c6f0948f0c2a185c1318dac8b43016430a93af10060b7471344a18826012499d40dd85e208d202cc6150c2e01646f0948f01b9127e6ea823780ca38ea02cc6150c2e016492685a080b317542d585af093e016462d84fd18ad016624f80590c16175425085d1046e200a2e8c6170c2a098469d44a181ba185430b85d30c2252b46ea924f00ca38ec17c82351bee200c08c82b510421f5c25080bb1b1a35a4953926d0192052a250c03d0279127e02c85d501ba185430b85cb0ba6184417882f305d2200c6bf803d022e127c09e87d3103a098469d94ad1baa37dca46924e893f00f40b68d3b295a01246ea8e2700ca1f5404381091ad10f463c0876f0d5101666e984030baa037430a86170b96174c2e885ab0b5a184c6f1849f01764ebc6c680591ad2200c17983d10082316c62c87ab08a6189c2ad883f116a196224fc5cb0ba616ac08b803f24d20eeca5f883b108a21a43ec849f094204fc27e8c5b0d924fd2309c5ab0b5a184c08b803f24d20eeca5f883b108a21a43ec849f027e13f40cd8c5b0d92166a309c0bb1b1a35a417985d7837e052a2eac6150c2e49342ea85a1096e374a2eac6150c2e49342d084b9096a02ec6f191a91ad1037630b86151b5a03746e841699bee4a446e740dd81ba185430b8de11b5a05bc3be876f0e321bfc2d58af90b5e2bbc2788ae681bb185c30a8dad0b9616ac2d78d2515e6037469d81690b42149c6d88117097e34822d0c5af0b62377c9488e5082d3382c6c640dd9a4a18547058d7f0c2e36b4a138dd315e6185498c8e51273a396408b8d1909de184c2e585d30baa175c2d08dd707ea0eec934883b108a05a40b388690fb2128424f813f09aa060c43f87f101ba31541768dc698ab16c462a52cf8c1a0bb4967539d897e509c6e94e599cb200f44014e59a75e00fc9168dd29a4b185c30a8dad1c1635fc69286151c9d349630b85cb0c2216bc2d685b125220fac90a93191b9e34941fa840d003604540b58dd324d212fc2568dde9a7716bc2d88d3b25223492705c6170c2a36b40968dd1a75e371e12f88029b63374c2068e4e8f57172c2d685b10772111422491ff0f5536b62d785b11c164a446e84d698b5e16c46b44d9785ce2af26acc25504c23492401c5af0b6236b202ccd8d275e02ec73985ad292635646df8d5d054e52bca588db11b52371c2fd844709760ed441d880310d236646ce8e2922f24e7417f8d970c2e01643bb81ef278a0d9a11ec09f04f901668bc82ff1b2e0be4114828300b608f469180590212496472c539d9b1a45e471480bb275e35743bb81f503de1df418b8367272f191c4474e5980961ddc0f7811f1c5200ac04f83669cab395416982dd1be1395670282d71bdd35666c680bb1cb2363405d8e731ab2) (ReplayFast.packedGroup 6 0x507e2a8854b0322490a965c79b259620e29fad2bd18894ef61e793a58dc213529cec7970b753b9e0aa81769967157c6594cdd99ba3b9a9c8cead1fea101c808537b80820ef29abd19102c948be607856f17d5467e284851518191fb63f68176a15f049c0fd4f31a33e05ea793c797245d18668578f311e4a112479343db8c320f6a9a1c197031e12c2999c5150f2605ec8cf8702a637058c18b53198a421c6298bc50b0e114c560f084eaa60707848cb4f3f8a2e3cfa0e7c889105d06c69ef84b082e704c40b941af835e07340d8417d8e12234c3f1817982fa073c0bc41d583aa06aa97fc7951e29474e3cb91f295830d0c560500980da093278ac2092629345e8e983189a1f3ffc78a844b20111476248851c95cb2b9457e8d0f0a12345a94ec07123e1485638a834ea34301b490a4af78dc646847204ae5a53a2bdc2838ae49dcf3bec7738ede99a301bc26f83f0959b334456652ef919a1c0a96bc7890e054a7628a8c22a5370044939c019011949a60328063063149763c9820b0a2a16ea917c513263d23268d788c8a42b0c1412651fb88a211f28e7c831104a0bf28e3cbe506822f0a8e1c32914f5463e1e784d4a2ff04d40bb517da38613528b6d28923ba20e205ec135161d02e638a852e800702f400180b89fe7144c53f4f35a4de16ea34dc69b0e0e233445f4bc19e6a0de41b58bc09e6b2eb41b98bd49e1f3cd42248f329e1b3c3c7f984511e193c3e22b84491e1d44c62258f3c9fa32fdc5d88f7986de2f12772c21303813a6e03383ee9cf7232c3814e59814e09f20d4c137035136be3568dae9ca34934a3642c58a060b126d4c5131b51160625d8580909f155c4274e4389fe51fa6e7c7891b9d210e22488429c83081c9ab4e3389f6463a6b1d41d22d935466b18d50924b08144924af9a4e62be2690c20f1a412bce3018af28a3b13ec28e4e318076529a1e8c5fb07a138be1c391c695c300ec5704cd18a2a3342713c0e1268538960c293169c3b168c89849c18c062702254c6ef0951385e10a92d69c17080c9774e01842a4dea475c73511d5239e1ce88e691c70e7447148a3843e228a41cc79b107137fe074923c939f16b48bf49c180820ee249ac9cf126a27041b68950926b0dbc1bd8934939f26cc4e78375126d37de00a801724e137ae2fd94909bcf013c22f92c69bc7025431e826e9bc314e42204ddf84264e426eec0450c16103c8c44dd580ce104491f4dd38dee4c0a6e8c6b505d21b526e7c50728ed0bee37182fa9b8f161c9ca4dbf8b724ed423f4db1831a153a6d6c2150b8536a6040832b27d1366603783ec99a719242214afb8c360fba574c06b03f52b3e5678cdf1a1a143457d4acf95d2334c2848ace95d314142898ae88903038434284809aff35fc7bc82d71ed535fe17182d91fa1070e0a681c29ae7084c07281fa9ae335c46b98d630802447a6b9cd511db535c66b88d511db135c66b1910a9adf0fe48004d699d823a3c77992191d59358e20383fb226d354677883f91dc9353e04c825504a2387a689c5b101d207ea622c20902ed2c7e11283a70c460352492c55d0b6d248e49189250bed185e27d86168b03111c2988d990b02224c4364ab9963e344c62281311571344e09b813315312c7e5338b1f026a2cd257cd17d15f245f427b8d129a931a0406d883510661f3c43388c125fe040269dc68f0bed34de2c1842d274a171c0ef81e30aa21dd44024d2181b24ef49194d198f363a6a67fc0db0d0211fa642c0a90a7e1102579c04126352bbe04f827e9597084c064920e956712e42628ab2909f13c447693690b691f4e10193328c2f1e4c9f246138c1e497228ec793041647ec9fd43d187f24a7211ac2351cd2493473187d3109e174411a851d0c26133c565876f0b5616bc3be8d8d0c2e2bbc2338cfd07a233fc3cb862d1a021c6418d8e9b194d2bbe6c686170fa6184c2d781e703de35cc0e18b59034238ca565d4951cd9184e2e887d30ff612d426785550b5e079c0f7861316b2070c427c12d1b25184e25a84cf0b5616bc309855d19f91f4e28e924d190a17448d487d28fab182ca2447d39bd639b43e98e630a6239723e9ce630c2716bc2d684cf096a33ea28ec51d046a17441e684151b1a3774a6893af0fa5147630982350ba2379c1e687d5109e105428e8aca95930ba4164451d95e6185c2fd803f0776210444285d1079a2b2428e8e6295932bcc2d5877d15912b2e2e882350faa2bbc30986171bce17ec68c9269059e34849048aca9a430b6c6fe4d19822234646904acb8ba208d442786130c2e379c2fd803f077620ec4348d9d022a493469b484f8faa2bbc30b86130bf608d42e88de7109e380408a9269059e0b6c9048dc2909f1f5457786130c2e08d42e88de70bf62bcc9678e7b1b86045c427926895932b245654d3785b636fc26794c09a43045c08a8dfe9a3316bc2d684ac8fab377457782350ba20f342d785ad0faa1acc259801300ca520a3eac2351a3239ec08b8aef0c2608d42e883cd082a3774032803f0c2e17ec11a8e53011a35c40238dc30faa38c268cc617046a17446f383cd082a16ac2d78d1895df185c11a85d11bce0f342d585af08362bbc6428d19999613f46674c85846a39a2577c2350ba20f3420d86171bce2b1a309c6131567493472046138c26174411a8e43099e185c6f385af1996)) (q (ReplayFast.packedGroup 6 0x32da8b9d1732a8d55961b68bb09a8b1e546a28398aac71e0c3c084ada7be12b2aa7d54f162d558600a802301a5557e9ce862b2591545631586a0a38f1dd43b69514856304cc1584929841224a20d8c7830f0206c24d8d1c71501208e41189b0aabb49849ebc94d0aba287a566cacd27ad32de3cc8398904732dc1a08822aab74ce48ec5559a3ee0a2aaabc2bf233d55563cb92c0aaa703242ca92e5281d55461088a2b8f3616ec8ee92d0942717d42558a2b1426280c4a48a1b09ea158c248916095c72b8c58a4d019a0213f4573554f86da2ef2571c36d17752b7e56f8ae2aa9b03040639180a33f49dc8cf9016aa6707840f8810ea2971e6434f511986da29f285fc41929c2107a647ca8102662f6a20bc3a7074a105a539d1730412080c5394b2d991e0dbc1bd8b2c991f323c1b68b6a9917322c1664c938d8a3d3a5b8c4ef2a6526c64d8892e96632dc41b7837b16612dc65b8836d19253cd622590be8993112426446178f2613ec79a86169877141c2b588e491d330ec8a588e908b2115488c51df8b1e11e26a2cd450e09390628b8e409e63055c79893e48eb715e43ad498b8f1214548ef4827867614544c548199032209aa99c917133d51862af94f2919722ac465507b9ef641ec16d8fd2a62b22ec39f4a59991600aa265c1350995295609584b094a70ae4a998364947f4c548cb43db80be0f6a51aca3f146a0d041978a52947f296451f832714a92c9e0079460963b2c9c58e554b8a56504265bc8230652244a4e6c99f218526c64e683271361322e3c18781024642ba63fc52f21852d463ca839496732ce463f8375196d2ca66458b5106de2ca2645d49106da322aaa4c61b07e553861ee85289053169c41454d781d2121a039c0e500e544d677691350802455a8b9c211040a082c5334cd79dda446c2039156997700841654c818c360faa59dccbb16760dd46404c47a9ae2b5a4cfccd7188d245e63594e09223245c8b98b990682244248bc99f139a0cec48b5547957e07fc59c5545a27e446c8a691c922a9550e324843ea27718ac77e913b07f644baaa0c09d013607eaa9fc06b07dd54f6325827caa77029c0fd55398366034a56fc4fb15bd54de2fa84b0aa6b0ae480b953383d20c52a98c00f0032034aa97c16329da0c62a96c7890a2a15bc2db552b8a1216d2a94c5932825549e1a09526aa2f545c3ed55278a1e5442439c49110e52c9e0988135164d232e46592d69cf7104c23749a58dc64bba411c917065e269217dc2fb104639eaa92c77b02c6548c6f683a71e9e08941148318aa471a4434a877b075653b47a7822506315486103807d02e9547e6ec84148a0b14242828a80a9fb0af4a7e551d92d2259c2fb54b98f1a52e20bac3cf02ae143498788630fbe214c43d8175081612fc26853b5879e16ec9da930eaa3700741f75519823e053aa8bc1830f6d54562c98754a9e716a4712872529e507560ff81d50729544e5e38bc508462f32158c2090f2a0ac2a88c13304120dec2bc88cf03ab20c441a87df0fd20752158c1550dc60ac2a87c333173154360f084e892f30eac1d38ded12f1542ea858b0106da2e12a85c37706d62c12a7ec3150626057c8f84e5986c639641b2519f832609f24c5c78d026215cca7e47098e122a448cf8c248e131c244c58c08aa1314846e955078a4a4ffaa5cc20b0a1204d42b594b8aa0b1904339550383160ae41b25501844a08a418954ff8c9608f2937d26f0e0953f60ff85b7113a226c3ef87e703ab07540bb48738a1e4fec265887310f153ce44488e0a263190433a4d3b8d2634ea878cb1706f630aa872c16329e637b27d9d0f1226243927cfcfb3096e3e7aa7dc017004a034aa7cc591258553de3c1878123220522a7ac37d160d13fe27f8bdd17ca13d45ed450b8a162f94548850d1819142e28585170a1e2f6a285ca810a162a1aa79c6bf063153c60258148a9df13a4272816107dd31ae1d583a709c92a5e54b8c6aa9db08a41d586bf0bed262e384919f150d243e486890f0bed26264c4898b0bed26064bf89810bed53ae0db80d2a9d30af418a52a18a12082c09992a11da913fea7484ff09e63032a74cc050a16305aa73c5131811539605e8a7929c72a1c09b8a62a9c319ec27547098a1e141c54647058e121d6438254df831a12c2a6ec36f2561536e2b4856b17ed520e275948309c953668ab911b07f244d2a6bccc50a2e33ca430ce2510c2389aa5ac1e909d936a60aa8da8a643082c0aa94b482b303840ac9320a9ab055c78a5321879e1b9499054cda18e42f41fc90b0866b53341a0833514f1533653f833b170d53261bd8b1482fb04cc0be48298e3e20a20d7c133035d53162c692ea85630ac438154c38f2616eaa60c0b1161103d6010801b01e952fe28f85c8a96b4a842da54b1857246b2a53d073080e41a2a52c1630631317697a929d083130e60588f5496bf05642694b2598722d7c5924c39826204cc62e4b5f826a2d7a05ecc39017a2c0261cc13102662e3a58ecb1d026630e2414c3830dca20a417e4f2782aa3c9aa4fc78d0ad616da990d32108fd527624884d2a93335bc808549782ae4ef4a4ad1c102f552462b9837b22d9523628f8dd28d371e4434d548382ba12c2a3fc0210312070a6b7cd6f1fe951f60aa931ea77b145c0ab93bca8ef0ae480b54658572405ca22c1e90631) (q (ReplayFast.packedGroup 6 0x155416294110d9a1b143648adf8d121a1c38495b9273226023f7caf90fde340468547ef99aa2b7a162d5252ad2155430e868d018e468c343831b00ea1dec27786cd0d8a1b241748ebd2b4e561c8cf81532a524c742c295af0d1a1a2cadc82c50fdd56be3448687121e56bcadcc96512c25612a92c6a50c39539e54394e717b5187630e80c70d920ba43bd834d24d2023400a801722e53af636486c50d9a0d340b1952523463af2adbca87181213f460255b5974608ec5bd55b389e2142454453d78bee243c4c084fd12ed187630e869705414b1e23192c68c3b55cc3b6861d27fe0bc436493d6aac7099c4038830a1e7285c51084911411284e324843a8c3b0a8406380830c3a085c98e8a13238e5644ab485850a3e1494178841307ea0bcc167877b0d22039c21d9563069a5194084914521e656c65e29565161556be97f89888c3b1b2430e559780463d3a30ec61d054143ce7f38f8b21b643cc25f8c5ca07740ec7f78255220d187630e834caa5f54bc3fe510bab2e442c1fe911eab2f100c1fb9136aaeb005400e808c9427284caba80c70cde1dec364834d0d8a0ba4934808d002a005cacb546d80ce2bea9ebc709208f4034823825522ad284e0639489142541461ee8dd294271d4c5094ffba20640dc12a8fe8942755cc06380831ff61db49ff86410caa1dd433e877b0d9a1b143648675069a569c0f481e103e2058ca07946d14e6153c15086972a9210541d28f4f142613ec9eb905122d155567ae8470a7af55549eb5051a0a2095480c4ffb8eda3fec3a992c32b0156b681a95ad1fcd22c602488b0a9db0114a7b54b58eea1dec93b836729da52d2ad6c25521f156ae0bd94e9a57a0e42945c61b09063a6a8d1c0652b2941563ba877b09da07a42a75041912620fa7a5c4471e9537ce2b285711a09136e0548545033106c63c1878109b606c42a281fa99171ffc3e280b294b31dd452c8df31915361e6c3883a9ff73fec10b876d0ea6171a7fdc0c701061dec364834d2b0e1874aca4fc5a0623f9412a90e29d6741047fd8255225d37de08480c68c3b1b3436295250a51031e75980c71f8a54cc34690550c3a1b343628df70466277282ac77b0d1a53a418b86cd23453f167e286c906993f160638eb30d1a54cc75e82252516561275ec3451d793aee172831898f7085c9074c6998d20c9419f8c7a8feb3aec7e2826104a6415230ec61d049118fe31f87f511454ade3cb92b70d3d561e1749586a297452c65b4d39836213b2463c799041234e446355a9857249daac3c34d294a14a277fcbc31a322f8275ec77b2b4d3ace75e8eb283ab04cc0ea4eb39d6655cc4ee4ebd84464a348b94eb3aae6561a649cc9320ae407c1298efe9927324c75982551d79324e1308c9295c72b8c5e755a7869a0ba418c55a581ce043a65ad14b25b131a665a832d18d1568e040817a9c870824721514ba58a452aad0d54f17a1567e5e48b0f06da2ed20a8c15126c13aee75d8eb104aa3bf2a36c7830f0251b2ac3c2f126e14d6e78982531e353a5630391309d173a2c12a8e94a03b3c4c12d8f089f8b407412d8fc498bb3734301804126b5031e06395870eea1db4acf959d18b9324e7e3825b203d3176346868b0d12107c62e8419074e1b34364958523b60074aa484d719262772acfc6a52b0d56768d48754ab37270442288011b9956662ff85fb203d44ce2fe86010c0644caacbcf4f0541565630e91f0ab27404c2249006ab23187414a91f09b77004c6dd558dab1a3b5c75582551d695636ac68fed04b63efaac6c25304c240e2a7dc62d1a89031e06394fb2b1a561aac7cacd2185563634486870eea1db43aa86cd0d8a11a4ac4958b9ae25472ac4c68b074e2bec00e9584ab0f561c36691daab0f55cc9b85173a2e60a82a7dd4fb053a1b3436291db26e2468e3c187750f021dec94591a2ab0b1b343629270ab073bb4130900caaef3bb48068253208d53ee150829529f60314366823326e127764ee9576ab031b24297557faafe098c12b904aaaff431c12d902aa9f753ecab09172aafb325419e8ac493bb55f44ee8eacaafb095c12e8fc0aaef40ac7ec82531d914f4e863902b04b63b22649c77b1ba20d346f6816304960c624eec2511d6d276e8588ec9080e431a4e9d02d21a2096c76540c78d92513c35295770cde277408580c92af6324c6b8829508da031c98e92a9020a53dc56689d30d8a3d3c1d589db13a9324e34b83a715f6007464949dd8d4a0a824edcfb71eda098412a8eb893a727744ed93d313a555ee3649577263a14baabcccc11992141c66255778d4a55d632086cd0ce955ce14a82a099eb18c43178cf4a6e34dc4ab8d57104b609847e05571a022094c82554a7a94e3b02aabced121f2101c86d44fb95f213ea13dc64b04f6555c2fb4a0b8c0217e480d4299853254f24fdcf6b02d63f7227dca0b140613ec4fd4a5984522962ab7c03b2691295635f8a54a69318f404a9349016d55b61948d18937b0db44de51738d9a324a5dbcbb7178529ce5399172aad70d0456b55698eea1db43aa51c38f2e4b223f7c37f161a2c145898b0b14c62bfc2d480e1030a389410487ee99cb15746724bb796120db45d74a97952e470c54842c584062efc88c836d0f2a0d045da8bb702660b12643c1830302321aab3cbf50a2a2a0a960c79704164b02aa3c2090682) (ReplayFast.packedGroup 6 0x81c03d94b6a30f02ac8c355c980e2571e31183eeab8b1bcc27555c38d761adc3c255c18dde1e1435d84ecab7f181c1e34a5b958a01ec52d55bd8d621abc3c255bb8e3a158439f52e9841a4ba293ec143028a4a3a70dc0e124f9386670d8e1903f5556e3cd955aa38304cc27b81772382134aaadc2112ab556e637486e70bed07661cc81d910621f7c9dc55af879a1352a02c20d2809569e34b8f5d0911566637085030e0d565e1ee921d03e2122a8d3ce85234e10a2ac7c20d00f65016a028100ab131b8469e53a582ae140c9d253b9840e4ee2ac2d2bd196d55ee3ac8398a7fb1e5c9fe51e587ba4f22708c7630d4117561a091d8855f1e7c345937f01d217546ff82af00ce384434588050f3e1aa433190bb247e3b92565c0230881175608482af9c2203a434588051bfe16c43cf8213021e2b2c06291e50baa16c434582af2af547963bf861f2b0a42ec8f281fb2ade273aac2c79f0c8a1aa2708c68b0f3e3844354557b8f3e23743c2872b23c938466ff83df07ba4dcc1d3868b01d220142d8879f042619b433186692af617dc06a95850f0a0e24360834d11ae3842ac3c389069a235c6a78d9eab0b42ec3bf86b70de207ec4e7816500421102abdc68b1bfe19b407488050cc60f740118441139e17d40139242aae71e7c354556f89c601bc1f8555f8dd613aaa92c7a50a4a1702a91c6450885546e1f58c812a2b187c3c2550788ea11c4a7ec607231153ee3079188a9db089414d54c59eba0a6a998d331063152d62c88daca73b18b4854406b80d60fb29a9c20d072d4ce63c89514a0bf1a149a0905f051544bea0280fea24b44bc25e91249a4f18146938672976b1acc255436b97922e3c1b58bb4a63717aca8d496792ce25a4015530f8bb61794339408b81160184033848aa5ff0fac1f8806b1009354e5c28d5317354be6033808aa53b0cfca7d528d8c9a10ea79fc6311e7d471e3218672a3871dd43b486a8a2e71e44aaf4d1782c6374c3fe84a91a2d43963ca821123b2144499c505f90ce206a11ac2351ce540be3d2919682831e6497c839282770504002813a96df3a04772859e955b0cf41928aac96730dbc5b74b2d965a2ce259bc56d0aae2cda7f1d0b10806431a719c5571c653f0e30195989bef1bdc8724d398d0a4c3a632c7a52a0d2dc639594c4902b1bdc98d44a98c464a72162c15d09510ac61c2881483630e2c9a940c7858a319436481b1018e1dec94d957505620124046806500ce462c46b9385263a2dc486142b1818e06c46fb82b11a724a6c23c84730b1231d46694d3998ca1db49ff80c703624a6c6fb82c518ca1b241588c752a86451457c958e98eb1a5c34582a098cb31943b680c7258616140d8931d0562471c086810702120b1469c432d98ea0cb46514c75864a0cfc63a4d398d924e143bd929b2aea1874a76852b1f86011c119928d011a177c33d80671a713f0e364852b0ef60bdc3668fc32a6a0afc46b92ff0d0e1a2434695892a7a52d27e1c52b0f061e040cc81fb09be058c46b89ed18df53345eb432d865a319a632c1b12b012b7e8e1939c94b32964196833f18c90ac63b682b127fe0ac416281b1018e1a94ab986c929121dec56f88d72636267c13d4adfa9121b245668d0a94b331bc1928c98856306c4abd427b84f6097c12c8fc284f7406c1289052836306c41d282c50d921dec13d88d72a0256143bd88d72a020e948b9427b836248b406382c50d921db415893ff010656443848d0a83630b1406386c90362235c46d82b101061dec366827b263646b43fe81632b2a0af4a91427b8ef6540420a86cd0c36376434b94fd1a7506c6063808520be06c41628df713da031c15880830e7603dcac88ebd082a1b341d3861b14b2089c148827a94b329642fc8ade9d7b3f8c817825521ad0ac606382c50d92020c3bd95910562235c46d950106260af43668ebd24e20a82a7bd14515f353dc57c8ca2a9ef0cfc1a18ab694b342e42ff8a58a057431c81582551fb10ac606380850562417e366823295bf3ca482d956f21612966797905f2ade42e24f6d0c913873ca422b90b08563031c0418109021a5644083841303620b1436480850ef61b14158931d08f211cc2ca852929ee0ea498d8a5905ed0ac636281b1018e104c36680830212564427782c50d9201d43ba876d25fe0ac4a9487550aaa2b7a158c9ed0c32270c15849ed8d160ea4aa180232b09270e3bd95012a6a0c4cac289ed0752186449d956513854bfe15092ff0c3225b44b58f4ea5ff1a5c1d495972a8545263c985b693db1a2434382290ef627b415e8619075249c2158cbf516162a0c5e28ba105622faa4f6d50106260c5c15e81530bee24744f692ff138540b68948f5b089645221b8c371077106c635280c72912190416286c901061dec36686c50ea619d498e81b12ae60424083810d05421a5434b8ebd205a342ca9283a5081e3d3c11484fb05ee13ac86094ecaa4b1a5c063808501060b1420a8471074e29647a782f7004653b46699055831a503a0d8d31d018e1b2436686c5082610442948109020e043415084710d2e0ea40d88f4f20aa008c669502d8ef65404a9783132a920af420a83a50bed3af63bd88d711b6540418982bd1e9d342e7ee902d04aa4342680d04b04a2404266ac4551e512be619e8ad88c3b004c00d808c858b187418d95252ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c940c28e250a6e22340e8886508f946ae14991f0911f103c1e44103851a46ac44740fd81fa07440814e118f2220c441988cd11823844383564183d20d92b1dc78f0306159c6cd53698ab2108c29b52b3841a036c9598cfe8b731bc418b8319057a0d3a29bc5b926d214daaf5c25704b61c1a9adc26126b554ee2ed85e70dad0ac607082b08b1b06345b8858d23d607140e384652bd5028e13c80a32a7558de37687188b77144c2dd55c78d061e5c96493fcab4f14ec2554f3f84763cfaa9bc69328a94f7652a8dec923b104c9c2491b923a246c01553838c5a099a9abc49127f549e60bc927384124e0a92dc2f3069d0ad608c82b4a2c749e48035153a23e115c8af50cb8c8a1102633c2092b110c8655b8c670642310a7dcd35703f53cd62f885e30cf13c567948f35216137662f085f30d9d2a5e238952308f11bfe10a85ab1b5a465cb16876b0ee2458c37f8f15036a432c0b18215257e40bc8cb94111b5a16448b1876b0dfe58b46ec8f15037e16ac3b881b5219607c47dc878702a6454c3b48a9705de0d928a9c34d0cee235c4f690c31946326c2878ab6952f0d3433b80752c8a2a5c890cbf706de2ec278ad62d042a465c3b591630dfe1dc42d59121021258ea54bcbc517ea2fac5418a970a1e3c52890cc6b09d213ac03395c7025254dc9ac50cb89d2432c2fa925aa19731ac27481fb024250226ecd385108e103c2ef94829917115c80946ff9b5a1644a0892bf0cee1bfa57ec039191608b237fd2731b5a164410a902f22c6590437f8afd15f2103c041810921860e9c10a91970ed640bc1a7834d219607c407380e90952376418c85eb05ce381a865c215205e0d348cb8769069e540c10a85ab232e1dc41d3876d282240bc95f82a129da4d640fd83050536569c6ec8ced8bb6179c3674cb9a16a432c25f8f8295fb103c8ac810924011bfe10a8dad0b22504481792bf19d24f7437f4ac1867e2b02573cafd067a32e237fc5ab042a58b46d691970ee21644b209273081e33b4b2180e9095a40bc67483a70106458cb1b82250f764d640fd8109060a27b48a9912122be12dc37f8ae7067a32b2b1bd62d1b5a16446769187042a465c3b69411020e58dab22c8d713d9590e6ec85e5087533b66d6859124e608548178ce92c82103c6765641a4e636b42c884150c165812b1ed159227e11447a953dda7ba58f4602963f8a062a1a9eed3dd185158f627a850f151133b6084914499d333a4b1e8ced09ee2b62b1ec4f50a1e2b52674cad319c6140c67455c7820e07ea939c1091b5a16448b18215232e1db4b1695c7230e58f4939843cac7b5044074848b25ce58de14d82a0ab8f50446d68591257e19dc9c28215232e1db48178489228a52049c2963ca9db089ca765163842a465c3b68dad0b225044b16902f257e003c0088013018a021402480452c6e039c33b95c722c64f2421e91452c7b13fca6c8bd6ab8f08548cb876b2b8e13acb1dc1e90381571e10a91970eda36b42c8962d2c764614ae38e9b0536179494a827eac7711048c385ed053612c4b1cc7fd0f7558dea0882a0a2c70fb41f884890bca1102896cdd309522052893c38b0f4e1a343c250af8712056c8578e478dda0c52703d359038136ae02a83c78c1e0f1a6d3ce071b56369a703d1271c8e381a893c2f107160a7c904822f23e9391e04c82591c8d3ee68c8937c9f3f3e7c7dc912d097e458a7cfcf9f098a12e48934a3d8412083451e41598d0a0562b1ad347287553ee02a94faabdb38e4354539b803257b2461d39b118523962b9820511c947769fe91dd196d58ce0c682150b0e0712a8bc6eb09c91d5e3ac87570922134c29a888910f105dea8b8176ac630e2c34a8784ac5f1a54152562d8b0e36b2af1c7a10b0a17020c8c1950321237e02195e28e83237c3a05041a08215f2b15c7ad07a558a63d1879f0d9d589e10b85c2a6471d0c9918b50ac4b1034b0a46718c0a19c2b11c84722892bb65b2813315d958860cb873706c9237e46f961f906e0e5ab0ec1e50b8d4876375852324395816b028414ac3718143545619883214bab0bc1e10381585630583c2abfb0ea430295fcac2756f435986af03e613a2acbc76d0ed6565ab02d605108d06460c8802aac23139c27281f10ef6122a57bc32f15ed543681786eb2a191d163a2839495972b2c2fb560f8162366a9d0c485090e1dec0f884eca6171214243877527411cce0cb930a8e5f1cbc39985f6ac1b1a2c402560b81d2122ab04c0532311581e14684a8ac0b012420e5603912a15f2b00c7a50b8157fe32186450a9557f632285f6abf700ec213885507712af6352878485d70bac55e55f98b5216942d385a31a220f7467c55f78f424ffaa2ec04728b957d63d085c0abe71a2caf8c7a30d5157be00d814899b316942d1858b0b223362af6c011010d57ae050804b019d57a605080ce884f16a42d28426abcf18740a455e580ce05a2af1c0a1005557863d683d4abbf169c2d1816d0972146caeb88691101026e04d80a1100910962d485a50c761092a2cc5a90b4e5162aeec8850a35109e04b8426abb7011c04655d9834615f2aebc5a50b4e045c24e55d58f4e1702ae9c05d07a95746029860708ba211aae7c6ad09450ad635682b4a0bf038482f463f843e18fa965c2112595573636086c71a75572e1c486ed0f092bde28b8af6a96f) (ReplayFast.packedGroup 6 0x52dc27983a5074e0ea41d58a01143a265c50889050ad2168c2d980d92b8e1a0c1078d211132227c95b91f711561f34228845705121c8c0809109005e444a0e8c965145e13cc3b081d11402287451089050ad216cc10893b7113e4adc3e6935ca50b4a144b24a11874e0eac37086e314215186b4c89f50b5228bc1c094b7074e0eac4b2946113c627a44f589e113ce38cc10885570e4a279470e87c39bda22643e189a6a8c32594b4c89f5145e1d844be81d1a8c215640e85461870252dc481946114091d863b0868114522884108818526d127d6a5b89f113ee27d47198557135255b44b2535d88a24d72a5bc5f30bc217bc2f48988a2e7504c8b9545b87563e92a0ac025002e4afc98e80caa76b0ea41d59414a1cb0cfc87252ef92ca208c68c49258f26249219dc33b25dd4c560ff820711e5244e2f985e10bde17a41d383ab0dc21b8c4918ded12254966105952c9f2f1a149da4903874e0eac37086e31205249e1d483ab124d31ae316959893530e9c1d589a91bda27ca47cc3a7075623e24c7c3a70756263c6f68994945b0e9c1d586e10dc652da0eec68503b928662799114942b17544b24a11942237b44d6489ba62a226a506c4b92245277e25a8f9693b30decb1d49bd937a252a15bc6ad056d275e33e848493ab0f3c69c49918f321a82497c6810d0627dc246899889e724bcb4484f3125d246606d80d9132113ce4eb89d5123213cc49049d589ee14044ea49d7ad6628342779258925f275c277968f18d624bc50a96a513b214544ef4a15874a0e9c20a8918925f13bcb47892f0a26145c516492f89de5a3c4958511125d275ea2d8a1513fa13bc2f985e10bde17a4491850f0a1a28644eb925998ca4962a2dc9fd0be617842f785e928b55ade4a5859513d15ad62f985e10bde17a44c056b38a0613d449056b1891a264a506ca0d09ee24bab44d6b1140a5a2449056b189e213dc495545b8a12248a9a9d45b26a531ae2778c6b0ed60e9c1d59303a606139ab57c203030606aab56c71d0f1e1d0ab55c1ef0f094886179814c901f1bb418942b782320d4c15b880f24415aa60c58360ad4f0b746e656958b4e16942515115ad4e0fd420b801f002e0232816c017088a5a527a6d02d1e9a44542278f44ad4f0094014801f002e259cb52c3a5074e10527a6c44708aa3d3220bc3a5074e337420b496985720c4c18887732c81105e20b896893c31a0c3408991932212344f056a3a37e0eeab50c209067a32da0b3c5f30bc217bc2f483a70756054c0b384ed12455a7e2ac8860ad3b5a6c01283a50b2a032454b569b8b123a82b4cc3a70752535ab45c3a707525a2ab4bc5851d415a5601280ce8fa31e4406d86810c5a1f42b49c30704995a462f985e10bde17a4487535b8cea451298fc5f30bc21b5280ec4fd263d249e4938733122926be9ad901c920726bc6f68a1491f323e46f6890291e349744785259a4b2105a964d2c90b6528beb488a2d0f2e28bab48c7910f2628a2a5bc9331bda250aa1bc7910c5a52da750c3a9075650da49cc9411d4224e2b47c6eb18d55a3633c86a8a2e74d9c01283a5002e0ea40658470a2cb14448b94ef58a4a1efa246c697074e0ea4079848c9dc307a40f081c49dbb459425f8fba9d43242c1fa801f074a005c479808900fa3a8474e8ee1097e3a9274ec4bd09763a72750c3a507563a8477a84c71db94eb60c693ac944b15d42af8a24ad171a2c242501785de405ab44c51509fa5a2450686eb13f95a2627784fd18d627f2b43c2b91c8d3c364d58ded13f9061e0c381430389343e7868d0ead0b0d14a5856838c0a19d2b40c72b096159fe3c285432c991d463a8874b0f0959f62308804acf70ae41a756798c3e1bdca2a4b5b8ab215c42b48b5aacef149c38c56758152110ab39c61f0dd65152205c53b0e710ebe1d7840aace31a2ca36566f842e40ba618c3a707c630c4b2c566d8c82190c3c2482786fa209aa97c6f72a5d36fe06d8dbe839f073c299566b8d661b5ab31d0f721b6115479b4c918f3a1c6259dc5390b352ce68c28494965f2cec59c8b2f06f6324259cc36d1671559eab38bf08da31774368549582ba16bc9ef9663232d4c163728157292a4c12b34d4a502561ff2b33c7a5102540567fc9015097e3daa899c6b309613ffe3bd876d0e3110de07684369f8744cc7e18fff0bf23ff2b32c6c10d8e17dab31c76b09d159861c580eb015207eab2fc60d05ea1b5ab2ed1531ead596e3768318acb31bac2745657812e02dab2ac03f0771594e07480e3087d1efe3d0858f0b8110de21b88048b9b00ec04a80b70f7e1f1c437884504de17341dc413f807e1154263813f077159462818157292a4e92b24cc65010d58363459548a98703a4b0652998f4a14849ff4a47841e530a09dd299027528ce523807f010228ca523ca4700f62a02a52c6f7294958e629c8a54a85f0f74b0548a985e20bb48d647f38e1a1b3a24ad639252100be02e8615074600bc2fc821f012a18f445487f310921ecc24a942ea117115cb24908aa9835304523564f8c9a14f422046518156194413e564dab8612c2aeed5dd1099592e29e928cac934254b2484450c2609847e756499d861114024885aac8f1accb22c53909614b4e96980fcac8717742f686d6a87350e416b886f0fee4aaa9a2c2352b7922362d7934490cb1ae416641d18846)) (q (ReplayFast.packedGroup 6 0x5241ca813307362884484856300fa3a921cdc3a5074e18ac89d84bb1f39040601794b7137e040447d42899bb20364144410180fa04021cac029002e052449c43818b264f0410a818b1b820712144cdd9257e0a220e8cdd901b24afc0e8828981a624ec4f18029003e009400b891b029204cca2d41d181a6278c8ba81ab81a600bc1d483ab136a1ccc4f340d381a625d401785f30bc20e941d483ab222244f41d883b3097e3e8c36a8dc105ea423c8038daf21d1034e2f985e10356034cb4b86ce81a7034c211897c81a7074406941ab92ea0a242aa83951d4206aa144c289005e0eac1d4873312bd0ca637183290e050a26069802f2d160a2448f8423124d0a26a5b80d32d160e6c4ba82890702108c28e89a8870313cc1d383ab135a37b41c0439b943a108c4fb4289a96e0cbc27987930b66269444e40d381a611142f085ef074a0ea49ad40d3888a009400b80d309e60a246ec902d0212105c1d383a50b265862144c5f30bc20e6c36741ab888a06ac2ba828912a50e6e22285e10bde19d424b872d1d4225d4a5b85f30bc24d2c3aa86d512ca1e842468565073614da2b2c4f3143a4e6418d83292a6a26b21cdc4970e5a1d543d0896512ea157c24894b709e617cc2f085ef0bd226044bc839b12b514de1d283a90756451c891844922cd125e017895e891b0eac1d487330abe15dc1ca8947042a062c80b81c488df0e9c1d589b91bda268a1cac5690abe2872017c5f30bc200bc36743818a524452144c555275a28920eac1df0ed2171a0d5c1ab0af615dc50741ab93de15e44f1402f805e5a5c7508555035613cc2f985e10bde17a44b2836d24c226020d5c02f1d4215541d589cf2d2e52dc4a5879309e616cc44e88cd0f2628b4279890b06861c0a0c2d4b7120228244d587910c562bda080c3a5074e0eac315913b1dc612ec77b40cd841232da017c97d005e1e840128017074e0ea495f80d90202171c961896503c6033424381850356250449e855f280106ae2b281ab187224020d5c96506da1594a5b84f30be617842f785e9072a059c49193b5123d059e3ca8166830b52dc3ca84f30052007c012801713c624ec48d856306da059e1a081d4820300bc06c896d12ea0a242aa802f257e25f41d483ab02ce1234080894f13f20e5421190f3227904060b3802f01b24afc2f98025074a005c1d4829d019a04020b3c9570512155401792bf12fa059c4a7968b10c224f20b3c975051215544be81850b4a0e04a5b89650f2a080c1b6846f2d160e5424b89f31c4a1a14070889129e61fc43f588370db606ac0b38b50892f1e54476961f11210e564b2836d040652dc3ca8185074e0eac6f68823072a20d43f4882b03563894099891e88df25941b68795030a0e9c1d4846f29ae21844fc446f92ca583c48442898aaa00bc06c92bf12fa52dc1d383a90f2211bc14484970cfa1a0424289f0851352dc1d383ab0511125e4f187250b4a0e0401283a5002e0e9c1d488af115653cc41588bd13e24bdc24694d7132603348f4941888df52dc3c88555005e036495f897d0e4a16941c083a707520eac237893b145a125c45794f3105624f447693a11285125e1d383a90cfa1a04242893c88df2594a5b8791005e036495f897d030a17cc01283a5002e0ea41b6846f019a040410185550052007c012801711fa125c9a9446f86da155401780d90052007c012801708de4b6c41a87e924fe125e099891a88df0e9c1d494d706da080c2aa897d296e11bc05787d30fca1f9c443882f1c4a23b45a88329135111be2f983a507520406159914481b30e941d4858f282a11c2017c97d005e0364b5a810112c90746b4589708203074427992891132221c2378e252d160402237c1d1296e13cc1d383ab13c638cc4f28ded0736269a0e8c5570ab2278a080d4b709e627c4719849681b300bca5b80d90cda11140c28351074a0ea423784730aaa5adc2ca80af12ca1e544de8d9a81b325d433683a5075203642ca846e81b3155ca5b8e3309e60e9c1d580d9128637b4499839b12c903662799284805f261c017897d2d6a28bca5b84f301b20404b4c81d10d0227c4719855712ca125e4d4839b86524e620e8c1d112e90a2637086e31e19074651794b70aae18b427992c882031c942d28381296e240471988f90dc60404455889911e10406340868311fe123447b40d9830a1c942d28381296e13cc10793fd11320364370884f0201036627993fd11321694a5b83a7075603644fe8ded13561b8c080c8ab0d021a0cb5889f081b313cc9fe8899110e083c2d284450e76155c29b8535092e036447781010dc622ac340868313e612344ca410189e64ff444f88c111320e6c14488ab0d3e522c36f863b0c5246ea06cc4f327fa229444c820f074e0eac080828911561b6c27681530fe2036406d81d085131a0434181d1935212344c7410189e6083c4b2832923b900be5178381296e0e9c1d59461005e278c4f489eb13c2279c47e8e330b46155c39292330f862792017d4b7074e0ea41d581d113ea00bc5048a29144238cc9d08a16805f07444fa848d145e0e04a5b802f0b4a1c940808903140a266449789070ece23842af80d90f9a2304444869f25ee114407f82071255040639285a5091a28bc1c094b709e60e9c1d485590b66228408089d7115d040637086e3131e1b6447c402f8702) (q (ReplayFast.packedGroup 6 0x53b43ba876d018e16243aa8655035a25844aa80e729da1dec11482251306050418d8331064a0c4c4cd414192aa1f9c07394ed0cfa05020d6c58912aa039ca7680c70192084c0c681c2835325844aa80e729da06a40d680c90426043c01185f10aca110c2f085e3002a1c8c2aa8a9708ea19cc06381c303d21d848c4877b04460894209840f09d60d1c7ff84fb0646342a0e1c027002a070a391c95501ce53b433e81a9130617844bf8211256d06b64aa80e729da19f42f087e7035a1c8c3f582031046289c50f92d1264a20d451887e9018e26849128a069047255407394ed0cfa4bea3f5c5e1259a2522391c5e10e0106b62f089cb126e271c4e4855d040a4ada0d4c5e1044608940d680af021203240d487f50e031c0450d87eb12911c0638089450aae24fa380c55d0ada27fa0d4c9550fce039ca7685e10aaa166c06381a9130617843cc92cd1436213c4a441a98bc2272c49b89c7139227144ce81830f2e06a20d6c655004617c44aa8565088611cc23a81ad01ce53b42f08223044a1c042f180152312255407394ed0ef617d42079483110e1654411872312c22634463c36f12b9208e2f08822910f25542f087e71047005c2fa82230bc617c411285eb0ecf4f5c7fd41ad8caa008c2f889550aca110c2f18015035a11d423991890826255407394ed0bc2088c1128701821e084c3b3859b13ba031c1a341ad89de25542f080af01921f9c38081ad2aba289a0d6c4ef0bc206b4aa88948835b1e6427785e104064b6c41a87e9035a28ac50d41ad89de47cc0c181ad0fd7158c5014701939624dc4e391d3139117864aa85650bc6008c2f885e10e0218a498e821701ce19cca76876d25864b848cb85550b061f9c22187eb021e02bc4b08823129a28c4b1d8a1e90471e6441189511446213e0c18d9a904724c4b1d897a8fd70424a1284728357082419e81aa804b08343cc80248fcf1c8c3f2c9610fa724c41b6895c8f87083465b47678452089411381e103c64cc23b0c229044a089c0f481eb26611cce19f862d03551c8e114822706c20d8c0f5877529d91c0e2c184428e0315942fa85e30be208942f58227002a0a74346829b03c61b64380931b2312562a380c7a70b8e00742f594bf07e6174c20c46d9803a005404345e192aa25ac2f08629803a088c1128015010e4dc22f9c9af1d163a222f7c7a50b8d17a60f8829a8bc317c42b28023087e178c14e80e729da19d42f0956102124afc2f489830cae26322f4c223044a324a2f0c76d0be2178c33a821727fe043c48e91448af70cf4ac7456581e61a5ca76453784aa419228ec07b02f107460cb81d089e71a4414d44978f2a5012246c2050ae64522237c3cf10be21dc23f8763231d105e00b92e5018a4d621d9c4d725cd08f61b283610c9e08f21d8c2110d0206aa1d5c0170f464a1a1d4d5991a4a4e921d3c28d05410e9638587110f090e6e0df80a125f90e5626384bf21990e0e374862487031e3c6af839285f7158c2bc856d1a290a2679b90f703463e2a0e8c229044e1cdc1b441ab8f3235da017d2e5038100966a48cb6802f005c017802512c900be2799115005e1494b5a41778412561462240d9918e2642014c4911f49009606c84f32ab5007e2b48d18802f005c00f808d0052007c012801702ee259a0c2c7530cf1036606c969082ef0e941d38d7081b30cf44b240d38dda0c5a044c78d0b6d00be46d83ab0752125c399802f01b205dc10594b70f26022427980d3128228b40d58a751c39034e4ba84971bb24f04155872d07560ea439980d902ee082ca5b84f301a64c7ca818185135a20d42ab88a11c3906160bb80d9142a52da069c7930dc6055417d402fa96e05dc3c980d91bb2034c01784f3030a26dc4da8ed52d3622744dd887b03a24a84197935708dd074606c802f02aa055c237418587560ea439994b701b225941a08185296e03641a0817709e628042ae9398830b52dc0bb879301b2022427983a5074e4a7c03a9619082d04062d2810082ef0224b5a40d9811224ac0bb80d9030a3764a5b83a5074e0ea40e884190c5a24b4336810908e5074649094b7030a03646ec96992d3a242c10280892d3606ac4898700830b00bc48a8089125637640c289650e5a13cc0e892ef2732540c48841d192ea00bc2ab8926830b376406c969b011206140d58a011282157450241ab8356155c2b689468357252c2b18a1c830b376406c969b011252dc0c281ab125613cc3c98e1d1daa083c47941ab811252dc2798a01128224945024185924206ac0c2802f0922249a0d5c89d119a52dc044892b0f2613cc2f985e10bde17a41d383ab0355061644e88cd011252dc27985f30bc217bc2f483a70756061449587930357248c4898ded10461c0a0c2c4cd011214a427983ab229905de044852f143103660698029003e009400b891a811337640698029003e009400b808901b2246a044c3a7075607446ec87a102ee022428f930282ef3764069931d12d902261d383ab03a237b46ec80d3296e13cc044858f0b26278c0d589a711fa4c5449d85a5070605541978919020304cc0bb40899bb2034c04480d913a1022600f801701120a246ec80d3005e00a42f083a5020245cc4da89e311fa0e0403e8149072a3a740998ea48203074400f801701120a241d383ab1bda3764b4b94b7005217840c281010702) (ReplayFast.packedGroup 6 0x12bca6b876d08224ffa257c0e918f61224a9b8486832f065c39b940b095e0d924a0c56f243524fe1099274927b4afc294493b914a20dc2ea493981e200aa49bc20f187524d60628ee4852f0da40fd8297254904f625491852b910006000800b027924ce04e9538925f04d419984f702ae4fd41c840c18182043a496c053285124ae30d9514802f005cb3248df802e237a397c0170e5d064600b81909253005c7034927802e479a492c01726b1248e00b95b89243005c93e491f802e4c4248dc0172b99246600b954c922b005c69d4913802e377a488c0172811243e00b93f6921b005c8eb490b802e3d3a484c0172711241e00b9292920b005c9384903802e4672480c017242d072e00b81ca81ab005c06a48ff802e460233dc0170cf500ae00b802a8bef005c2fb48fd8a1245fa47dc1570f36407247cc09515f923de0138015029923d61148225068a203a479c25522bd23c606381c291df0824ad54023804611ca476c03b076d238604c8dc904b2367a46dc6eb0a4651c2463cf1704aa3cba462c1ed2d55221e11482252cb5213e294841c904708341cc47eb808a48823f3c0e92cf916ee10585ba8fcb02649a247d3889657ea3b3c5af2c251d8606d92e88a6f082c29b475b868a5a1a3a1c6bb2b4d1c8e1088a3c8db316ac89346298a42543221bc68f086d17d600b828301ae4a3a0bac68502e917c628094968bc707fc3ad458989f23e5a29bc5692a5513ee3c794dc86af1e2498b43138d663942158c5771be50a1e0ff898a83a30cbc72041ad8cda477a011c4790b16110a00ec537002e18a400e81d10bea088c2f180230be208942f5828701924c742ca940f0392063497281ad0caa11d423c8443284e3774a10961127ae411a0d6c01d0c5207441438595281e0324114822724ee25740d6818d12f61c9498e897f0f2e168c86080d70d060e142fa85e30be208942f5869f26a2231436d882b0632256437286e312ee2624189921d056225ba189c229044e074493b895d0e4a00742ca80152a0e25cc210855725ed0a1e4b585f10bc606b434c86750452089c0e8927712ba088c0118225050e0d4c81290971f9e422c79091b504a63b0a143c96b0be2178c0d686990cea089c00a9075050e3c7422b884720d10a1e11382231f9608948118023236a094c76041ad803a074495f8629035a0324114822724ee035c01185f112ba260c4b5897f055e10fc4b78b712d3e25ea0d6c1ad0c5200740e880230be2260c3cf82af12d619b42ca847523d6110a0d6c983003a074495f84450c52008c2f882af087e2dc40d6831b12c225fc51b897a850b03a4402401d9262005c00e8229044e074493b80d70bea178c2f885eb050a4c744ae896b0db2504c2aa8585159625eca61886112dd0a1627d828506da2582142c229044e074493b87d31365081696891f90515007600e8229044e074493b87e4803b25fc49882050452089c0e8927712ba060400e8285044a40d2142c96125a20a1441a401d8452089c0e8927701ae0a0c112896112fe0a7c15087d30f3640843b08589047620b475f895923ee529499e801d1bfe25ba0e8c62903a20a1c0cd8935131a1b644b0895d0e861e3c705871f282620bc2aa9300850f26340e8872306ae18a4189842103a2035c141896112ba0a84498878f29864d9c3b0896f12fe20c441a882d0d0a038410887df050e5562391c8c712c10d5e1ab89608a6f088c11295ac86af0c4c0e880d7050626344ae829f1e6a25ac1b78223044a43ec81a8fe708a2094c79b81091da10c4e189872303a225844c6893112ba0dbc114822501ae0d5c11d8959294a25dc14182a1002e17d401385e30be217ac3d393671c2e25cc2588acb12f612448754357802e035c14185f50bc617c411285eb20660a849b38dc715950c4e0e880d7050617d411485e30be208942f58961131a25744bf878f06de08449688831106a20b43ef91f70db20a7c1438e1b12de37fc18994a507ba2564a8e8da9121d0c4e11182252b1a007600b801d0bd60fc42fa82230bc617c411284110ecd0a1e11182270a6e005c114822501ae08ec4ac94a512fe168c2fa82230bc617c42f58287282e1b6c18c831302a60c6c142890d27ae0d5c0bd82531f991d861cb92d112511c8e0e8819b126a2634391874392c225744bf878f1c161c7c2b98d5e8e4726340e8819b126a035c141896112ba1e3c705871f105e22ec36c829f282615543a1428581ae0e14114822504760a144ac94a512ee24342d393b28db3035c14182a083a32634114822706c2062c0e88930870300eca1d41d183a20dec4b042718d5a09c46d741d18db208a4113836103160d8c38d81d112c225ec49883250ace0e0236cc6d912b114de29b8fc88db308a4112822706c60d843b994448bc3055c1a186e1266516261118225044e40841298fc889f71b6411182252b190506a52852881af17844bf84fb12aa05044b08225044e1a3414d879b01ae15ec2fa85e30be217ac48744fb92aa050414e88f48647141ca4f41c38f3e4dfa0a0c9550be215940118141087e088c2f18225002a18a433a93710212588c4b541ad835a088c112902b0446089468041ad84460894815825904be3f020d4cfcf1fb20b547b341418c5206a40a08955038617840d6896112622634986897e83871f9c0d6c58b20a905060d4895501ce)))) (q (q (ReplayFast.packedGroup 6 0x10341d949a18c064dea4cec28d0ca101b6036806903f5266e0f591fd21761a3c245499982561afc71145d180c6020c03085d0932f04340fd4995836607ea24fc045093d264e079923c9323143c98448e58c5a0d0c382471f8e3e0dd4472417384060ccc0b9498f97c62f5c32b8be68a9f10fc21e864d0a9d26363028d7b2c861abc35889650ce5262e37585230e31244637b81631a2e59a40158911032607ea14bc297131605c40b68f6093173aa40b78e96852f27ec757405980b20a5a39bc0590e6d262602c938692bb01644ae492b80b224aa4b2c05912c90e9602c83a4930f0164b30498380b259b2486c0592cfd242602c964c8ea301643a8490180b23ee246ec0592715028e02c80a290cb016443248a780b258c2428c059215d12b602c84ac907b0164ae0481f80b255023fdc0592b851f6602c95bc8f5f0164a8d479780b2572a3c2c0591ae51e0602c8e2e8efb016474146b980b21ae23bbc059279d1dbe02c890c8e0301649ef46b780b224220d8c0590361197e02c933e8baf016492b45d180b2464a2d7c05911b916ae02c924a8abb01646b144f180b22402267c05923a9127e02c919a893301648c843bd80b21e120fdc05903f50b7e55f84f1157508d602c81b32335087602c82250e8e1d34333924b0bed07d62f386b725ea0c6202cc0591cd239cca47823504b2385202cc1f500b2133c3fd41f59ce6174416f825904aa1e0470a40598b5616bc3f788a703ea13bc02c83ad0ede1df425b8ab3249a3644179871883eb07d42d585af077a15742848c5e83df511ca6540bb8086042491880ce80bf4aac01c944680b338fc92682df284e398c73482df295a393c16f80591cda46a4024860b079639cc8c48d6d017612e408b83a3006e08d410e83f503ea16bc0f7805f099e1264428800d18ae37f43ec809705d2127c70745ad84161b84a5e455d83ea16ac2d78c5b18ae13f41de42df85be39ca1dec1f50b5616bc54f8aa309e22a8216fc55d1a850aae17892ec83eb07d415582cf00b239b41de82df1c5a0b8c6c680bb0fd6047c0a581bf1ac10b7e16f8db8877b0b7c15582cf00b239b42d68d331a4634ac1718d1f023e053c05d8d1a85bf0b3c9bb42d5804209fa0fac2d5055637bc0fa877d046a08e418b9179077a0b541558def0d6a0b3c3be81f5046a08e418b82c90026207a155c2cf05560b6416b80591cda4ebc6c680bb0bae3572155c2ab05aa0b7c7028c55046e34cc2d6ce730abb096c11a449987fa0bea16fc2cf1b0a016473680bb0bae359216ac23509324ebc16a82df059e08e418d8df10c1a1df40fa83170d6a508c1644499846a126418d83bc89330c6c3be81f504720c5c18d91791caa36741688da4877b0ef424c8d8305ba361224cc2e105c638121decda11afa0b7c6d242fb899e07bca37942c84e30cdc1988ab483f30d4c138413f834604fa09dc03f027507be26791ca83cf133c6c340df8bf600fc1de405983ce523c11a8e7304b208d411c877d03ea0c5c0f384ef1ce601642d6865f05f6126406f84450b5616bc70485fb0a52260c29386fb0d920fd42ae814b076a363441e8b1d02621ebc5ae86330f2e096ca3e41e78b5616bc38087ef0eee08d40fa8e7303f2079c0f782591c311dde3bb8701046a39cc2d585af04b61fbc6a647778e0208d473985ab0b5e08dc12a87ef1b851c063b7877d0e321c0411b82351ce609546dc47018ede0bec36482351ce615543bb870125da1d522d6c5ad1ce608d412c825b0e02037469749838cbe126453745ad9ce608d412a85ad0f0308dc6dc45ad8b5a1dbc2d585af0efa1c643f78e688e0308e46ac825b1a4516b69298dd7081a08d411c87810efa189406f82fb0b5616b424c87010aaa1ddc3b780170cce1d5232fc77705f61dbc2aa8755249a398c25e80df0cbe11ac6c9465f897638fa17dc49905f6197c68442fb8b5616b417d89830aae15845b549838b5a16ac17d8b690ad62d9a32fc4990b5616b432f947b16b9197e2d585ad0cbd157624c85ab0b5a316c62c855d164516c60088021029908160708685040912662d685b1093225fc4c0cc0f0ab6301a4bfc56b0aae308224cc4990b5616bc2d68c131836124460444998aaa079c0f78499038916c62aa81e703de0714a4980df038e02bca0787770ede1d5432a84650cda11ac4bf85ad0b62397471f8e630a6212ec67b8d0724a2297a4bfc0df03de15540f381c70eee1dbc3aa846b08ca0714a4985ab0b5a397471f8e630a6212ec682497d864e31ca06fc5ab01be2fc42d680df17d6155c5f7497ba4162b542848ce292ef25dc2b68ce492ef2d342ab8b4a81bf037c72e84471c7e25dc06f8e5d089e513c6b640dfa90e037a4bcc00f18c525de06f8e77089a397206fc5ad0b6247fc06f89771c9211646b3497788a611546bc49758a0e3b524b9c3870b561e84396892a878b0f141e1800f0bb60fba4b8c591280d25be2c292c291c3353c470496d813238d412a8da292d72ac4532836f14cd259e3728b5e92cb1a9c55e49618cca19ac2fb495f8cce19bc491495d80864e1a4adc6cb0d8617da4acd52f12af12a46e94955823e0bbc0a64953a8f20b324a8c50329a9253e3d292e0929b3ed47d78f9a9297195c8a54947826649e24a2d4a507e524fe2c5818d127d250eadb95b3151a13dc609473780de2ba2257cc7b0912) (ReplayFast.packedGroup 6 0x4f2c5f54e1d8d52487c6694e1980ce59c41f88e15912e1aa2414cb7f17fa1a144144e0f984e2a346128c092a4e2c524abc9572949382627794110fdd355e22e8d569c0f2f3c5468c13172a3024497c209125d37ce8b68df314fe2f240998b069c0b536c9174829984e2f3c5bf8c13174e2eec3c7823b105137f62b08c1a9b2737cc6138bcf1b262a326f9d16d179629fc6f8d4bb17a937be5418bed09fa2fc22d6c7ef179e2f2c5e985ad14fd377e5418bed02ae23be54188ef178937665418bc517da2fd410496509baf156c5e642c18f3e30e412442bf857e0b041a34dc99eae0984747440188023ab26e1c217021d37068138255215136e600e81c7039201144924a059d36179c00e858b0e72062c3bb80ad1dca0114502455187c60f942a84daf832215324dec1ed137910ce2f3801d0ca236bc0ca843303f648a418583609b5f23fc4db81fa816b3ccc87180b51fc936962f381950a8200ac0c792289b4707a405688fe9b4307a40ca86bd0631105e4928900838b007420b81c49b3f00741098913295607026cec2b906c1364e10493269abf1c346af4d9186ba049c1664d8d8cd2198c491874712c9361e30286ce832b06540c987389b0b0e2447f802b03f6049c18c4d838d4e4d848658d7d1bfe1cac4954d7d820e04349b090cb1bfe515466884dd03f615244b24d7988220e0a6bbc6051ab135ce01093609adb0d3416682f69acf24643ad4d659d9a43541308fde9ac70f7c6ff43e787ce37fa0a3c5fb028e18ca6b0c87b260d357e4c1895a96474b948fa920f164525ee6738c9b12f64e626aec499029133be6628cc18a1233024f7c5d713dd2d6e11d8e1a969f25dc6778ce70ac62d3a4bbcb5b12ed246648c95329ab31f6436749fb93f614a2499c93325c910c621894c298db31b4617483d880639ba355c83d2b8a17da1dac5fb0d560ed26a7c9611a9b1bcc3124d498cf6245cae286ef12c124de37989369a87458c7884cd599aa4312463c8c71e1534ee303944a840b08ec1024d338b362a5a697c79f0d521dd4ace4c31a43e1eba3b8c7710f061aa257dcebb06992ac612d902692231a1c113953d0032552457d852318622ac2118c6890d0e0a74254810d00ce59c4aa48085082200743c1895b12222aca111c2230c1a256c1184d2b8ed6517a618c60b186134962f283f28f830c5cb3d8318816b17f401c86330f8202d2691d4270e313486182834c9a3f0b3c3694d1ba676462a270c0a90322110a0b2c9c909c20c240b24d1589c214a2685c9c911fe0d320a7c2f3029d34261f883eb2a62341e23194c29a0b20542954c6d847631b2680ccc5158b330c27e8ac499cb193439c49598dee25642678d16995f374c3f74cab98a64e646214ca98c9e0ef2649c6ed068a59da62bcc571e1d31ce053802a93c71cdc4f181fa98bf1bdc0b18c5e98c747f47724c5f862e0b94a524c5788a24362140c3eb07da176c1404c55a036098c7574c3b82c61bdc15c83189873198c33480d5157d308664a955b1989301e02994fc96d711e42c194a296d31bc418c4b5f8ca617da383c7910e0d24ce025893294cb0e1c1de84cf14c92d464c18672969b02fc4934b4b93061ce2368c6050da219ca59dc66f0cce1bc250ec01914392c8e39b83f2963b46b49734af78ff6490a578c43110092ba626e852895971cdc1f8454f8a9e23a255fc6f10779016615c8058957b03144f94ab19562106255ac5e724852ace7ff895b068d2ac620f85232a912a963ce879695470d1418287a9042e07ea550c57329752a7e2d5824c94eb0c1c1de4a6f9952326c2ac8caa94cf18143218a658e6217da52fc88d0de617da51eca3d1fe20ff47fe4a3d88060fdc80242df85be2a1c65384fd195524de1f1862485bf0b7c28484f7195d1cd610789370ebe373a1b4c68d0506035c1c5866913d10b0e16183690e6a17da51bc38b1256481a518c4730b16528a517c7fb1ca128b62cf8b3b08e528ae49583ee8de31bd437885f68aa31cbc0c8855094531e7414180d70e1a229c00b4a278c9a0ef2512c50f25ad288e38687130779288680d8ff907f2400a50fc6470bed2876010816494333fe47b584c72031285e7ea8fdf098e3d8238bc70f0e2e0ef250ac6bd0e7128460639504941f24ac4834a099f5e44042638f8e940f436c87c83f921cd281633d8d98940719e439385f694033b4487c840121cd27fe40295c91ae127f64c187510cf127ee20c84df083d19863309144847b027c11e8278813b027406546b98c425a4a186c23901321ae418689f9930617da4fbc09d29d527ae4f590da93eb063c0fd49f3849a249447f81fa93e3078c0e249ef82ca07ea0c2c605030927ae87b844721d127a649184f093cf1d343ec49e58fb217da4f1c4df07d9278617f9466903f207c06749d7a8e2181449149d1924a07ea4e5c11f00552726085810503f5271e305966a8bb32a942ec415994f629dc5408a8502b22a224e2c0a903f526fe397854a937b1de42a849bb8072595a4b5c96b15e126e632684428a8f151c462435f86be09fa4dbc549088526d6809900f0e7a3f9a4d9c09700bd0b860c8843301590b4e4d982e105a63dda4d9cf7f05b641fa4d7d00f03463c424d6c1931357063c01549a9815211024d3d10b29b124ee49d925c934b01ec103833d26261f0a045d60b0115268e1f184148767)) (q (ReplayFast.packedGroup 6 0x223c3058dd309ca5814a0d8e9d0d66353caf848ef8712026411d8ba68e8313bc14e8741083a107c254922d26e11d063a08a7f0a122f223a0c4ef06360a748ec8835105a219c8fb8e8b0e8214244778231111e37fc6e9876796f62fe4ada8e1a84631bac3d1801d134610541ee82310d52586c3b389f891df0e24ada80988e830a7453b8741111e37fc6e98817950a2d6c53d4741853a29dc20a83cd07ba34e454245d38192244a2d5c79b0b7510ce3c7874087230ba4a52415f989646ca05ac15f016a39cc85040b5816a16ac0af8541245a555c5e1843315020cf41c845ab816a1e8c0af801d053a200c47084ad047212a48d192f5283637fc35487970dd219546c6871b1a46281c5e18b7717b22f9c70d878f102d02d60af829d016a10cc2548419245a15062a085ab1fda097476b45ab84be098c7554541a1523f4c1308ec4886710cc2a08ed704ae40e22a0c26304b23ad2219d0a915623b1205ac15f11b631941fa87a30df6007414e869901ee043408481070106021440188e1095a08e425491a325ea506c3f28dff0d52179430886e90b56214432a8d8d1d52275c691871b00562634219844508e213bc0498195059e15540fd830b05ee04b445b8d93033602d42a08f3b1fda180c57e454184be3f9a256c4ad1fa63efc12c8fec895b370412f82512071081627794111599057e6c1834f02be081418d83911d9912865e98a91163254446164431995e0d320afc2051b060a7475f815f083248b4ac6896d077f348420c834d069e0c1c218944f139234bc25094130a5237b43ea83bf28991286027846913ed10c620c92e5086214a46f684a1095a0efc478944c895b0a74256800f10b512b6aca91f10d52176c2f3962889431a943538607094223c46ac44a18d4e3aa2218c29d2826085c3d3806d2b2a47c435485d3077a1d2c44b415f853a08146c184a92b1a0a74254834d069e317c21884a102be54cc1f985db23b512861a782e5053a12a41a68c5f15f6500c69583f3001e4902218c34d053a12a400e868b07be4dcc218953302b6013404d802a8863530c1a68389069e007457d85b90ee634ac50789610c8a182433c405f812a017a102cd83053a10c46ff8205069a0d3c25684a12b5a522417295db1a5649a2250c31b047212845038be517862ddc5ec87951c3647e41c944ad900602140418d83069a0e24083810d003a0a7425694130f4e56b48d192f5060e34841de86a90bca07ec3a58da4895b081404280831b060d341c48431020e043400e829d2b5a4bd469085e703f6064429488ef1bd908162188dff020e04346c1801d053a50442568541245a522490485a1008e0b945038d2b0bb6081497a9269253636122a0c5411ba6267c87a4541a83656b2256c431020e04240868d83003a020c0428415069a0d3c91682f90712374c1678e0922063fec79c8fe92996348417f87f703f6421c40e8191056a12b487e4431820e04240868d83053a12a403384310822576c1a6834f25361874ac396712cf2381ca0987a7077a38bc35486430e96520474d89e32786225ca5289b70a82281415c81989c5f530c720964e9c0f104429744319b060d3c218945d0862504414e84a91b062b347fd48ef8e0212c2218c067053a12a40838109021a01d46c1831b003a0214207834d1c0e52242d082e521f6317c69585db063238246c283f302a6480421888ee9c0f360ca08829d09521c247fd4df397e255445e2420597862ddc5cf8be1040a2f626efca8117c213f45ee4d838e2a360a1c8c29d047212a46ff8a0117b22a045e1839116ed36865c38b9b29222c026c1cd831d420a74a088ed322063afc717825b068a3a5c81b4d838f460a74786834524123abc6d08ebb1e1a0d1414e86a51b0612a497a84a11bfe3bda6c1d2092b5935f66be8d83112d3686786834524121e8c14e8eaf18ca3aec2918f0d068a381c2088dff0826021404192090dda0e240838109021a3a843d1831b003a0a7435289651306377c33581c31b424bd4182843303f636942384da18dda36141c180211b421cbc9be8ee527de37ca6efc38900ea0c6c6ef95ad25ea176c4fe96629d773c341a292091d421e8c14e8ffb23463aec3544f0d9d42007414e941b0e2a1e8c74e8ffb29121aa2750c29d09de50447508ebf1c5e0d1474b93772b193a5e14e8239095237fc5008e969c5f3afc1a386c91d9a12a45008e2e9d9b0bc4ac64ebf883e107491684a92b193a8627794110f463a847668ebb87121bb41a292091d761e8c75f4ef7940e0e0c11c8e969d9b487c35482311ba6250a75fc6a50cda1f646bd4ebb8f460a747548eaf8d52468cad64ea992ca3a964c186050e8e19e2750c4ef0f46007414e941b1d3a1aa4a4495ac9d3b1a1c3448ab29d2f2f0c5bb8b8915022f6419883918412386c8fc83909d1731944a14e898dc22fb2741cfdd21a2098476545d3a8261e9c2e94e77807207ba739ce6f17a60cf45484e6f867e0d0c53f4e6d9706386c6004e69808a579a40cc8191c35398e343868912b5397604c85aa941f1e7c6ff8a0f243d38fe6cc8e3e9cab49246064d07a826341c63d4e4f92562b2a724cbe715022f0c584951117b5390634587e7243d38fe254940307d538d65e1939917c138be5f38a8117862f849e58bda9c5b38949cc8081151938960408a7e9c472a0c5fb8bc517e2) (q (ReplayFast.packedGroup 6 0x249c1f2841d077e01ca15dc213020e020c04289d0818301bc39f80c12a950596588837b1831030600e806f069a0d3c39f8a07042e5044a098e0907120c6c05a8a0f01c6278c06083bf083248b4ab840c180de0d341c4801d069e504c10b80e302ca1e9c503829d09522ac40828acf0b0611b448c80c11a5627243e0831905760662567d5312c1a38541f94ab1869a54cc59185b90bb61b3a0b2c7a72822504ca61937318f6341c90f8a2b0a7a36ec29f816512c9038e558953325ca043c0e0878501c6050e0a1814500552ac605f80c5036e342a240cdd902f6055c5be8c1108461202515c7a729861a2c63d921f0136432a507ce09016a01d44ac89e2940f1e9ca098389018e1aa461c86f50ea1278e488820911960e6441887df02f6055c60b8b111832549c6024959a82210446ff80850106042403a82171c12007414e95291b8e24a409687b724f2232e3ca878f18591ede1bf8a8914ee2a445428a931516169c37087950d0a1c74465473f80de382418d955b03e7382414e8c2516fe2a3460981f30f2a08243708399106220b443d88cd23ee4e94af583cd1c3637fc5fe4281a232298a0f9cc25151a304c3ca820902ae4e320bcd1d910621f7c9cc879b24f2278c9f4406f80de05e45e78715282101be0bc873f00de0a044ac87b70502007414e871503e527e6032838288fb0dec3c7836f162a49e423e8bba8f6f0a040bc873f00de1edc4acc715282244d45f047b7850205e439f806f0e2a1eda49ac0e102ae0402488ca9306f6298a477c1ed118a062c5a547b79bfe50445f08c1317fa269c1e7922d009244e4801933b04aa4112140c1790e7e01bc140871511dd11f6096929485030a040bc873f00de043408480672ce2023402287150f461aa437580b5282239941de8747184e0dec1b78b15252a2eea140c29d095205e439f806f0f461edc23e88ef0e1e2444140937092231a941e687a3126a341c4884935816a2a346098209140e309c3c082af15c52446a61941318f60a9c4b78e17112e3422477d41117c22a340408eec88fb1e8c03787b70d4a0f340bc873f016a0a7494d96732902530c23e891116fe2a3460988ef0412281c6be81c3184d2446a2a85e52902530ca098e411c3225bc220447d8d4a1e8c05a94111cca2a3460983bd0412281c3a38c2682f31cfc037829d12222f0c53f8b751c4a24d46ff8bc708fa35c49168bc926e205e411c87db0b6b47dc70d447d80de24445e189351bfe2f1c14e8b7501c21a1453f820b1c4a1cfc0848bc902f21f6c3ef885f113a11f4a4f85370b6a10845ea8bc50aaa19b423a4179863636a40bc8b9d026a0d145c3493580de24445e18e250e7e24d438a8eec926b0a74254806f0e7e019caed8715208d244639f89f8907b084c064810e8fbb2f9c1bd8b088f6f1dc48e18c308e830de41bb8b1a8e7f01bc27794110e7e2f84546850d18111cfe18d806f0f6e476441788bb0e8213bca0882310f4600743ee883d0e7e557c6e995331d3a57b241ec7711c7247d23eec31b00de1edc8ec882f117620b48fb874109de5044118829d0fba1cfc6ff8d711ba62f645bb8b5b173d1f763b891f5015e4aa46ba473f89de504411886eb0f46007414e873f2386487c354892b29de28ac3438e9d09c61acc00d895b1a2e12c448894788e7f1edc3cd84ef282208c437586550e7e25923a0c7b709de5044118801d053a07cc44787408f6f3fcc5e141f3aabe374c0f987dc8e8313bca0887a3016a019cb38808d0d5201143a081ed070e369c49a883d176d1d0632a831b23b220bc45d879b04621bac3d183bd0e7f1c6c3a394e7159e15ac39f42319bbe13e42898a8880df1e8c00e829d18ca1d043db8b7f11de01bc29189590a46007414e823080df0c6c38a806e940f0c6c1bc878f172a0e641a288311ac22e9a037cc65151a304c269801d053a107420f84a900de107c6328bcf016a30244db8b1506ee54445ca86c9184d134e0ab8c65179e082405a801d053a01d4041808502f630243ed87df10ee20c41cc87590f1e134c613848f0922306c0c8872b0aa6273c328923915c5256620e8959083d1ede38a87b6940b47d497289131dca15543a8812d1be127e618d955a93ef2a0c2b48a8680df1e8c8e18d2b243e1aa449583f30d0e3a7430585f700de1ad418c49b7a89e4b946cf496d82ae082c95081330eb245f23dbc7b70e82107c916829d083a12a4abb47b78e82007414e87b70a463994118c231111e374c3eed41b1d3a35344db47b78e2a041c08680750b461d0418d80b5053a39943ee8dff12da29fc5ba8bcb178e082c1c2815701c24fa43ed91f70f6e386c99e817f06aa08ec13581fb175a2e74180836092db020c084810d0f4602d43cd91d904224e644b688350aaa1dd435288a11b721d540cb47dd810601d43d1831b016a0f34b0686a90caa25b453f8bcb0416055c98293e9173a1f6c3ee83450dda1e5c43b88bb170e1c6c26a874717821d645ea91d11bae1cfa4b6c0830212043405a801d0f3647641089399106a15544508db912d9278e0ab81a5162125b63d186a91cca065c36481c30cc619a40e58ea8832f15549f781972b3e3b54a4f8b1a8e8331943d1801d053a13bc3a08b7f11de25b420e841f1d1625661f1860b136e0d144ac49b78f460d1c74e8d5f0d5125b62778c65003a0a744a186eb0462) (ReplayFast.packedGroup 6 0x12341ba819f170e22745d68bcb104a52c40ee93f3173901b60608a7f179e082c0398bd30f26145414e8b7500de061c5ea82af178e01b40ee8e1b266e206a0fad381178901b6060806f00e6061c5ea82af178e29fc5e7820b17a61e4c28a829d16ea00745e586e103e61554489806d170e0cec9f341f394fe2f2c0ab8bcf04162f4c28a8e73229216b444e88990fbe47dc0bd825b1c35061e53f8bcf04162f4c3c98515053a2dd400e8187271e2f1c0ee8e1b103622842db92590aaa174c5e241dd847208ec40a8b9c830f29fc5e7820b17a639cc5e586e1050103060398e7300de0304aad8e73053a30945bf8a8d03e61e54104938f07322ff4416868501c247dc1458239047620545d3406d8f3e031406480bf0212084c037801d053a031c0c386a9287e00ac9e288e113ba01b49a682c11266179c1228d6c81c72a4c2b78a82818339cc14e84ef0fde44b49c780c1184a2dfc5468ba717fa08ec40c93f28183476441691f70182145440b8a7681832e0c5d5823b1cd901ce037801d053a236c0398a7f12c62dd45e78bcb041613f40ab80e301822c1c0ee8bd50d922f245c3814b15724a844b688fd1f0e36043ac83cd0c2a1f6c3ef8d8d238237fc8fb889d1f12124c5e3933d0a6e17e492241dd8f1a4a845e440e391b62f2c27e820b0f460cac19b8b9d170e0e243768e630d920ef43548bc917aa1c6c32a856b293e1e3444d40c191b62f2c0ab84fd0416168c14e8b75070a02d406082af0d922f245e38b8701c223f409a87ed0fb647dc99e826b06aa4d345d640c197aa236c5e5815709fa082c3d1801d053a2f24a4f94b9113a2e1c3ef887b1cc605ec3548075136e10641e684a909aa277436d92a9140901ce03780b5003a01cc07180c103ba1b240fa8b9506ee2c520fac6c902961e8c9cc855527aa02f46c08d8d26d90776539895711b6065e3cd91d9273220d4450819681c71e8c19e8331064a0e341c78a8d14f229ec73186c90d521e5c5438a930caa1c6c2b5889b293d0306039806f11b61e8c00e829d01820abc07183890dda36342d786a902fb1a2400b40e381c62dfc6098ba717fa08ec40c82fc81c747649cc882d0aaa47dc4898767019215a45bc8be916b62e82060c07300de236c3d180b5003a030437680e3151a304c61384d306f20dbc5ca8bbb1cc61b2c6b384cf2d19038e9cc85551226032470240c180e601bc46d829d01822dfc5468c13184e2e9c104878f0476473c1cc40c180de236c00e829d23b24e644188555104a244c06494db180a27dc5d195b502ae46c2039c06f11b6250a037c06f069e0d3418d801d01822f4c53f8073040a2f0c040863101c6281c5ea878903ba2c1c0be8bc883bb07d4aa540e380de03045e98073178618c453f8081040a0d341c4834f06362f3c3c9820b22ba2f2c37b816301c62c1c0ee8bd50f3e031c47886a9178a1d442b8915a81c72f3c1058bd30f262f0c18d801d01c605fc0c6818b06ae2f345d68bd50e4a23c41578bc526d22f1a071c213139207ec0e3810701c50d5e1058631031a2f342ad926f011101ce0608a7f00de2f4c1a7834d063600740398bcf2822281c277851f17aa2f245e5878902ae4f94469828790fa1f8c9fd8491179a371c583818183fe2642039c29d01822dd453f806f17a60d341c4834f063601cc583818117961bdc0b181dd17aa1e7c06388f10f0250bc1de8bc5175a2f1c395969f1799077614e8b7514fe2f4c05a828706ea22645d691f70f8208e42548e1b06ad060610587930b460a745ba8385071200740ab86e1033e2f543cf80c70d5230e437a8d630f020ef45e38bad0e3606040ee419f82ae082c2d1829d16ea0e1405a828715422274452819f10f61fc49d280e1079a0d5e6ff8bc680e7030453f820b00de2f4c18d807305cb185c5e542819b9e2f22060c06f069e0d3418d80b5003a0a7406086f702c60a0410282e5140e232c0fa8e49122202041049279073220c44168807119a47dc1ab87c1047212a41338dff0c6239b21abcbbf2b3e18c40998357163507d600e834d069e281c3d382172826058c37b8389053a385c07181070c3a07ec4938ded14aa07d42584927895259c42dc88ef0d510e46549836f14f90b960378281040a0d3406086f7069e0c6c05a829d07220b9406387812ab62b8a172ca730636249c1724957a992309a172c34d05ca0d3a493c911119601d4086810924f20c8c9cc81a516322c2423ec6311a890e460378281040a0d3406086f707120d3c18d83910f3e031c47882af077a1cac946955b184a2fc460d8bfd17c218c42119142872301bc1408205069a03040b18389069e0c6c05a829d11960e44172c52f05c90efe1b78bba85cb374c4ab84a905ca55da1c8c21300ea042408381fb031a0c8c9cc855529360724096927886472a3423e8c26850303041408217297d0a0603780c100e60d3437b8389069e0c6c05a83230f3e031c4788781077a2b8c5df82810e5614544bb9398864701bc060807314e60d340b186f707120c6c05a88cb073220d44508927072210741df87c11c1e567c5df897506462c6a1c8c06f069a0d3c14e84a90721249e14e80b5069a0d3c488892702c60e2418d801d021a041c041808503f6064470793ef2731249e277895705722b8c39fc515177d01ce1a6816307120d3c00e82130576038c4898105017e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134ea80891e899f43248588453218912864be8ad68927049c0fd438d871a2cb2246cab7064a2aaa1c6cb2907190afe15f83628903080c3c7874488fb1e3c57a88ce87cf140467543af8ff626fa1c8c45113650e3e1058ab6871b31f4599837519490e1e380890886fb2b1427c851315a90db6583871f17590d5e3758c90866b0cd4548950f17a50d56334879f120e0354446433b920a0ef2191ca5f07790a76160829c82032e6c0808b8685fb2f046a942af855e2a32175c39114fd0b063a094f517a90abe53f8a932922298a14ecda117290a2e7e7900b200e3f2c15b8fe6850f2c245f38be129222f0a140c79f0ea909ae02882ea848b2f84aad8bc2847708943b986f10ab908c6491874707790816054843c83eb02fc062802a83bb244453f41cf831a23ba0cfc1331605065e29d859682c305845a6406f9bbe08c40378a8c830f0cf41928a7a82f3539c2828a8d0a1a2f820bac331067e2e620acc36d1a6104061bd8b00818308440cb40b5867a556a039d55b184901be1188501182501b6037801d053a01b40398b7517860404a0887a702b22c1c0bc8bc7016a2f544b7931d0182544c29581dd20bd02d653f81ff1c4a0a745ba80b506fa0dd45c38bad02ea39cc5e987890be23cfc5e594b1173905d60ff9411053a2dd42908bc902ea2f2a0bcc1010f4e504c036806f298609ac90f8e4112de073a0acc101282213bc3d3807300da2f0c712829d16ea01bc9b38e17040a2f145e49513178e4d0482f886303ba214c5e583cf075d0406039806d178601bc00e8101018239cc0bc8bd2820301cc53f8bcf041601b45e18e25053a2dd40378bd50f1a05645e38dff020212a45e98f3f0bc22e7440a8bca82b3082c2c485bb179622640ee85b482031e8c036806f003a530c0fa818680e701b40378073282650443d381591ce608ec4b78593263a14ac0cf82450202020476480b502124a6c48e843d299a3c54b3884dd16161e04ab241018412504c2c987a712de5044277837f016a007414e8b7716122f645ed8bdf06ee03840808b8902aa281c5cf423b82b239cc039941109de01b405a823b122208243ee847d03e509ae3d382172822504ca618dff243e39043228679112e32143048cd111c2344a11dc159119639cc039941109de085c036806f016a0a749b3954b040a09141048399106220b43ef91f70476020493c817b025a054c7648109020e247463187771e2a448211dcb7717ce2f641bc836f1c362e245d7823b29622e7a122ca9102f22a02102c7a71c2e4d9ca61921f039f28ac94d90ca82b301cc3d3806f016a00740608159067a0cc41928911072229e453d9367070e398c3768ea90d51056603994110a42007405a806f018213bc0368159122239240b282090102055c0bd87db0fbe21dc41883990eb21e3c8c784d518060f346ff415980e65044290801d016a01bc06084ef282615543d3806d053a4d9c70b820502b208240e780811d92520448e94cc839f2f745f38bd917ae2f6c5ef878f09221c7421181cf073105665408a9307222a145448379079e056453c90bd057238fa102c7a71c2e4d9c6ff8e191455067e3cf80b5003a1a2c1f3921f120e19a439386ef14ca22345db8bbf0c62387a039c06d00e60814739806f2ab630945f081798c62431a071d55b151901ce036806f016a00743d180c100e629cc488833d12ae038c375871909de556a071c911067a255c8ec883511420594071817901022f9c8f18b0881c714046ef40c18f461b2436086c726ee24144708d8d0d5101ce3d1806d016a01cc19e8331064a0e4453c8a7b2d0a324a039c073042601b403780b50182067c06082131c6a4e6471680e3064646a408489da83eb1e8c00e94c307ce487c322895b044623844c6419f8aaa556c0714187a43e191429389d681c72f8461380810f1e0dbc93c8bbb025a4eaa060ca8d07224e640c58555281e038a039c7a300da01bc00e829d09de3ffca3892372c361aa43bf86e90dce1bac37689231b1a57f41188aad0c8e530c9e6882880db01b4a0994110f4e3194277851f1ce601cc5e98a7f17922f2c0ab86e10182234c96b8bd512de164c5e68b07092207fc8e040c182ae0a1a039c06d18ca39cca08851f09de1e9c05a801d053a0dfc039818712de07d4104824504d61e540cf80c1073220b48fb8e1b0476319c5888ba506ee281c5c8426b9706305c6008b19181a24d460f4245a63a1e9c4b794111bfe104451541f58f4e25bca0884ef016a00745488a6315122a1c545879506ee080c2488a790732281c4188a7b10f6259a0c3c07300da319473994110a3e13bc05a829d141e244446589e302ca08241cc8831105a23348fb818703e603040cf86e12bd6386a0f9c4a11819061e3d394c318f6356c90f407380da319473994110a3e13bca09855500de0a74a9493671b8e25644658a2b0f6e08241cc8831106a20b43ef88cd1056219c8fb80730182061c0cfc2092b122df20c3ce731c3608e44ee922d08320f34240825b0e090306104958917f501ce6168c0117ea307c72a871d24c901b6037829d00e639cc0608bd314fe2dd45e78515041601b4583818717aa07cc8a4819f11324e3c0ee91f71c362f1a0f9c5550ae207d20cfcbcb14fe2f3c1058bd30a2a0a745ba914903e622745e3887b1bfe0f349d241878a2a0a745ba80b5104e) (ReplayFast.packedGroup 6 0xd34282828301ae2cec063897d28ca555414d450585420a0c06b82a9069a141414d877b2a0a12946c285df2cd2058c3fe8aaf0961141630294ce85770c0c0d682a10506035c1548085021a041c084834f069a223c03386b9060a188c0fd82bb0322194c2398479015200ac3808505085e166c366c6cd0d8a17da329c6050ca61b1410e46538f522d42181c1ad05420a0c06b82a9010a04340838109069e0d344478067079a0c6c03a83030ca61cfc24c82e700565294252829b015645146ec473f8ca60c0c0d682a105520214086810702120d3c1a68411111e019c1e680750fc62cd414180d70636031c14d8301294a2ce2329c303035a0a8414180d705520434083834f069a223c18d830503f60aec04280670506035c0c88623051a0a540848411079a01d439f86c50d9a2c7c2fb865316720f74102473f82122cd2252cc752a910c0e0d682a10552041c1a78677018e0c0c14d86cd277d0c06180812318e607ea181c34d035a019c4b641ad8822223c033806d2736021c0218303094a57543d381ad0b062caa252c30300ce01b4043804324d60d3c1a68411111e0a7c34681c3159e11cc69591c3094a1cfc15c96410f811cfe036829f0d1a3d7414d81eb03c60704823873f2b591296447806700da021c02184790aaa470c239829f0d1a070c141844524d620949cd834f059e0d3420883cd07ea0c6c03a828d05fe591c1b184a511f92b3e181806d053e1a340e18b2286070c0c036829f0d1a2ccc354879f159e019c0438043111e2cd2599c06d053e1a34573834c959f019c0368087008649ac4128411111e07245678b3300ce021c021888f079a0c6c03a8b399bb21fbc2d74b33869a0c6c3fe9647228a2cca567c06700da021c021926b03920a7c3468ace966b167c74989269667559c2dd4b2d88aa3d2a595cb2b0d4a2c8a595ce1d08e50c0e0368303165334ac8e186d9053d0c0e20885c903c6077c036939b069a1a94036829f16521dcc183830306ca37d414d4b298f4e3aa247ec7ef00da3d7448782eb11fa40547cf959b1e8a486483548fd91fa303460282072ca12c8e353866b1ab12bf61ef842f0bed129620889a307ba1ff4a5286b3096212943a0853908e52bee332873912c9129623c84a5152d2bd60f4961695cf1a9c30287d91d52356437a870295ab46149484acf8d4e2b263ec82b2958b121cb05868f19092b063768d8485871baca8b8c91138d063e0c782c2818330240608bc8957f1b2cb024ab9967212a24fac5db252d124e4fa802a8247048c2494ab78ffa10446f64a3d8e821a243124a21947a2882558c7a52c6d2ab65f2862d17c52a9e30289830e8e19ca544c2410705289e5138a8891f737842f696448a8f332c5638ccf11f6325a1c3c547070d2a865c3833d14f12a2654e833d1885230e67a88c294f719242204331866e0cc453f431f866e0cc418f8aa694ef3fd46458f1094cb160ca354a61958e31240988b4094bf005c2cd4a27866e0cc455b46498c92289a52bd1332cb128b638987150dda0e249458a230fb224343fe92e728aa0c642ed94a10e5a1b5a227cf41089e44424d9d11f1366450a2adc2710ab63102515d48128aa1a4c1424a11954a0d1a507c797153d281e360890b0461281636384f093f349a41a349f78c9e192c51149e387121bb44c146ab905219da351c6a30d5524d602089348fbb1f745e149d187122afa4dfd0f71eaa06847d449b7a79216d24d9c44b1ead26467ad81a11f6925f606387508fdb56843f64975aa8625beb2783bc92db19dc1c486b91051259e29e84728ba71bb42e94963867a2a3a4b0c52912b346b4b1c8dec92af2b0457343e786fa0f9c56b4187830e2e741958a7e92a3520c4f74935807200f4781493395062fcc5d08f2717e124a65478c1509ee302a493cbf515062f1449d8bf0923f28b423c491d97a24e6461147ed97a230a454787ed1829164e2c984789227160c9144911803a021c4fc85f6921f437cacd8fe884631e74118490796562d841b78b3491fb295c9cc8a608d071a0c96048f18e26357a477c5df0ce52386317863116d9236eafe8470919f446cacd900c9197245424548c3999218b46634899a1b63cdc2e6906290a7150c29d847083df02540f748298c0a1d344c186748fdb1e543f64827848217da412c01324a91cfe596873f05d5206e2078cae8f6b326c6738ce311f62b4a215c8a30f6a10aa40ccc43189e314c47d8a9c902f1e8c1c486ed1d4a1e5a2e8c0190ba10876337821c8fdb0d044a846858d0a5482393c7272d011f8e00e89288c7f082431f45058a0a572211dc76b04750da633183688f6f01b450843298f2a0ca22f8c7990be11e6e35a8ac88f271e844b747678f2625d23a2c04127f11d0600e89608737118c1cd47258d7a364238fc53908b6177422080210bbe12c2381c6690cc600742fb46ef8472397236dc06d053d080610093528cc300d4461463f89ea562230bc79127d9059e28781668c2b0e8431f45f18c5e4ae22f0c01d1225174ea80890e894b007431192910a0a12944b045bb97e2556c5e245b7920a189215ec2bd05ed05960b28bca8b6b111433045afa40245622d6c29d214916262c48f7d097242ca2c9c70308e5162625b84c51f0112368e6848c8ae349a46c2455b867a2a6a29bd1411eaa112c88e45058822125227cc7892645)) (q (ReplayFast.packedGroup 6 0x597438287ff11aa202c1344165833e0304154810902820a849e4834d00be5234083810d01060c0400e834f05d20b3c92d808501ee0c6c03a8239060e0c140fd819108624ffcb1395f7082a1da45da859d06c6111422d87ed02ca07bc14590e908870e4479b41ef9fde419c8838f931e7a00f40f7416582ca2efcacf86e109ea1c1a218c41306da08148a28bc515062fd45f6863f17d50db623984792cea16f4324414180be03041a7834d0552020c083860505421edc14d896d263a349a02fc2a9020e0424086808301820c0400e834f069a02140cf836d05424f240a08431208e067c154810901820db4083810d010602141a6834f003a0c0415093c9028210c46e982e901ee0c6cac88241060a07ec20a81910c16211c3058a73003a0b3c03a8445088659d422d86350bda465402f86cf0fda1cec32991051e7247147f4465395c62efcacf862d1a8a2cda221c4750b361b143a48b5e82830ba42098141060e0c140fd8191088608148a28926888711cc23c9675015219243a78d3286db03041a7834d0552020c083860505421edc14d83070ca625b2060c0c105410a768778f3b07223fb2060c19f0e2a105430587130e1a0a0c06b80c113ee0a441d3862513c9030638a819f082a182c154828301ae3194041810d020e042418d80c109e60a6c3ba869512162acc514895b1bee0c044a1829d1ff5030638a870d0e26067c20a860b05520a0c06b8083047256443f280c1068e07f436b42afa10a0b6c7c540c18e260aa4084810d0106564411c87e5141e1c54386819f082a182c14180d7076e4f246328085020e0c6c03a86c905d20d1455f8301093e493c060802105c206544a840c194e6245c4a182af27c605ec3ef8831113a0db423a84432c4243d4ad080c115c632dca4f8bd486db15546d2891d06c232dc5ea836d179d0ede4c183b68beb1c5438684150092182c04385f50d861ad44fc45f5810e019441285f5003a242c511829b0c9e2442404c8f3209914de6468906889f14dc596844e8ff319b415446338c661fe447e47eb808a06ec0da89888f83456c8248255201d017e7ad901920f2017c8b542b185622d72383d3830c5a202446887068f6b1ed43e084f52c7d1f0656184f719591ed66588abb0a1e329a393cbb117ee3de4711454d97923464604449f8bca493c27943b5a29e41c48a082b7212507f654484f0835b04dc09a8a6a833f07f40d68713033e0e7614f92d505510c0e1d582a883fb06b42088067020e0434042839d068e07f40b187fd110e07ec380819114ad07f608681070212019c0fe8301810a1f8c24c87ea83fb0e741a381ad18ca021408681070212067c447806705be0c0ca7683b505360c040fe43b5860653b4389870d060a188c94881fb230a0644054864914be4aba0fec1ad00ce0b7c1818a23020e53b41ce810d093e0d1c63280850212067c208888f063601d41da829b15820f7c01080ab014e16d423988190a9a07f439382c12b5915363a4847c83fb15345a781fd1d6625ec5048faf1afd0e76083806d035a0d143dd801d073a0f8c4ad89f709e60a821cec109010a0bcc033810d0fc600740d683450f761b0c364819f111e1b2c1678c65020e10441fa831b00ea394416f83030536288c4fb85f707be16d423e8479073a1ed223ec59b12ce2dba16fc06d0541067e0d6801d033e01b416f83470dda1c4c30289e3076f0a845038b50876b2b0414d80ab060246144a242df835a067c03686cb0e1a1c4c3648b508443048c48141fd953a313c62984fd1955067e0338087008600b49358825273600740d68411111e0f341fa831b00ea0aa43d186a5102e1eec1a382cf0fb21b2444c92430e1a288c75488f10f361c6c222861104420b7c1ce85c92cce07f40b283b503ba13dc982819f1f310ed6acd9015098a12dc7b98f6904aa3ec21cec943202a566c81f825522550b7e7fd87c1126a131425b8f8c84431a943d186fb04422a8c1ce82df03fa261a1ceca73130d0b7e0e781c08443111434c865507ea3fec16f95d50b92160c0ef8afb06c23f141ce83b7076a20ec7f68f91211243fc30181150d5a088216fc2df0e4611f44be4aa3acce268e6078bc906f62c3a4c3c94317462a1c9828c0492fb34349018d02926b438c12a903091331e8c4d18d5e902f1e8c1a288170f2e19b43588d7a8fff24d447e959b0fee1ffc40e87c5016e3d0c15a8f1e8f833d8c2628fe485770aec7a381a51e051cfe5988b3c8577069c0d08f9a835b0aec0d6834d0822223c03383f505420aa41418109020e043404293ff01ae1dac39f87c108e6226414680ab1b09226644782a9021211cc2228067069a0a84083810d0dfe4ffc3b4876d0f421e1c14180d701ee0f3418d807505360c1417f898706c600aca4a87ed11322efc0b282eb0c5a0ea247ec93504591f06033834d035a0a841548107021a021415d841127fe1dac3b6888f0e7e0a0c06b8109079a0c6c03a87c11b0a0a6c0558301228a52946ec47c180ce0d340d682a10552041c04282bb08221bfcb1393ff0f420a0c06b834f154606442ce473fa7fe1e846934505a45224aa249c74d0e8e2742181c6972a910aee0d6834d0822223c03382a105520a0c0848107021a021406b830305761414239873f053602ac7ae88ff09251cfe14180d70ef612946c28163130d141615082a9069e) (q (ReplayFast.packedGroup 6 0x50c4a668f1517ad0fae036881b04af107c91689dd027e221c0fe8267052a095c14982a9042e0fac0874887910e04fc45481fd0552202c8d49626915301b45944887910e04fc154966f0987221c20f850b1ce6130a44cc62f1851221e09f841f00da28cc4438ab128e2061c3758ecf1d8e3b2c2018a8117ba13dc5ed488780da107c40dca331ce6142c7654819acde599c17596009017085cad24713837e03421f5c21700da4ffc3d085c3083e11a433b4387ab920faa19cc2671aed0bae23680d085871e9c96a428788123b6213bc23f03f905d60ba8c990672310212bc6a70e2505c613b829a827f202c16186c90d9605c4167838704ae48b48ed82ed24220bac09f81871c8e22a40f481e125ce070466e8287150104fe76590d1216a3cac8408f830bf6101c08a813f1c69202e0b8880a89873b2c86890b5080e2ab2175c81902e305e426182c30e12250c3648547030e46b415c854105de05c417548179fc2566c85c45058a0a205c3d18fff246e1e5c0c3806d1d9628cc40cc4c3070d205e282880b9ce6430a282c7090a0a51c23ffd291146e13ca143cbc3067a0a1a30bcbe924ba4ad430b43eb902a0fac6cc861f062d1fb69df91310535095e4e982570fda3ae23dac6970f69095e12c82571df51fb6131825720a51f966fa896911ad1f460fe88d70e7e0a6a1c3c3871d051c4e00e841f083a181c31187bb09521c4c61c92911aae46123dac0f305351cfe40a81f1240e1bd418b4727851a07f2389c41d07c61eec18691ac8db3003caf7465383fa0aa4073829a8c4b17ec2ff90d68ae32ae420e429784ce53c445b811d023627249d1417182e205bc2b882968beb01ec10387d089d74024275457184be3a9a161c2c3066a430c16187088a8f431c76482611fb1130e916841e88fb09d40fe441b83de35ea1dbc2912a790b0e16183b6863f0c7c20d8a99064a2a5220dc33d065630ca161c47d26ee277426187bb08360b0c4a144c39ffe48dc23e8aa51286130c3fe453792160a8a282c6eb128513d648581fc8987271c20f44b18f764024aaf447d82f20ede1db90c288874b9c218c7fd0f761394273862120110f9e3759470876f4ddc1c3cc5504ba097c77d4375824e0d9a1b6c7a305510b2e09182ca86630cc455041f383e6340216fccd521610a8648a8484853f08dc011427386c60d9413989aa853b57c41544165965e0594316873f19060dd465e428b812e41ba011c02304cf0e2c0fec2df053d07ce1fa83e683331bb40fe40c19f5e030426189de81833ebc506894c80bf2b440588a6c8047017c1e4805f011e0434083861d25360c6c011834d069e496c17480c10d8a031c0cc81f30dee058c6e984e9294a07ec133813c83e7023cafb8acd059e01b41508107021201d414e89a70a8e07cc2d788ce83e701b43a98aad1f6d0306047806d021a041c084861d1a4e33b40f980c10dee058c6e984e9294a07ec09e86b304cf151425840c1859e13fca2a85af134e2f6c724890f17864a5477286ff031a03020f9c08f00da349c150810d020e042430e807509de14bc29586f7294a08e414a828b027a07cc23c8e93039210c20f9c52f09de4a6c03a85bd077a593c9158e4903e618c438288d51016099a145c16303f61bdc27793c91bda0a2c3598387096216f40c68e9308610a76063967914564b9ca3294c4833314bc29587a10f264afc37b8163077a07ec3968198851711e4239853f06d9008e02f808f00da0a8408381090c3a4a6caba80750e2a1c4cb37828b068e4df4011829d14461f641db85db0bca090436b829b0e5a09fa1dbc06707e23a6c0b18a2d2309008e38a8713076e1c3418d93c91ba6269c61a85471f3e008c36086c703fb242c0fe40238636590c4c7802304d10ede30289e3140e2632145c05f011e1c54b3787130e1a01b4150810d020e042494d9575063601d41a286cb05e61b2436183b71216288c22187bb053627dc13f929508fa0a2a221d3c9134e0c045b781c904d10c0623c84730a7a26e214ecc7528d90a2e23c8e9312662f5a134c179050d07be2f688ee833f14141f8415b92a62952060c0c12732155c2b58cda818332241b78cde80bf067c02f806d053e17d41a6834f05d2056c060819f00be01b414f85f5069a0d3c174815b082a01b414f93c9104a4e6c2098d2b23864b5493486d90f3e021c0218529156e1acca2684b10bba58840f7843f228a1c9a0f7c023123d056e0cf805f00da0a7c2fa834d0d1a181435387d915ce0506346801d0cca1d0437882410c4903060248d2b24d2021a02fc19f055203dc0848107021a020c04280c1069a0d3c16782e9003a0c0402f814105420e9ca52828b082a182c0ad8f5d088657dc82387b504d240ec0f7829c88870e9c40d904682b70074475827302b50a2e060834d069e0ba402f83a7294a0a840cf93c9055200740a08107021204340418301063601d42778413136e14a4145843197e62f145418b0b17d61e644a3428b96d611ca134c7b5166214dc27a850f12d507be0b2903b21d2110c7f34165965e18b4598415b8de215c20a0c6050c8e533c3db849280bf0aa40838109021a020c0608301003a0d3c17482cf069a0be492d808501ee067c1fa831b00ea017ca4681410542059414d93310eda1dd4063815b11fe368c961919706c6591c04984ef08261fb40f98fc30c5a) (ReplayFast.packedGroup 6 0x2d1a560cf75209e12fc8214abfa7ba46b255dcabb0ada15ac58d4abd844a01c40154abb984e15e458a4ab99de6098c8af4ab38c16582248fc91f171e2e545809283170d2ac685b83951f0919c63388d648a9315242204a75852a29d2556c77f09d90406160810085a727c4a6741a985a606a244ccaad0c622262102c53f04092a8e973829b0f6a3202550cc571f652a663b98769154d2a5608780e703f9159e30393be85b34fbc2b342af855e3f3c16c8fe695132e749cc8ba68bd31794120940304fe17a2539cdef0b7512ae7ac8fad034243ea0a8c4ab02a10a861ee82a090c32e345c58b73172621845c2435f81a2012c1af4a6f84ce2d42535ca6b0e2a107ca44802294db0dacac64a6b85521a94353826714d6130c14f841894d7099c3538d7694bf099c19146f58dea229a52ed5b11be5295e25e90b2949307c4aaf4a37802e248c45347d18dda1f42518c4b71ed128b612c901094531e942928718941b090440745478a8e0974778825f1d590976131825d2021282678a8d4304be26ca338d36b1dfa097c75840a5814a232a23dc47b0ce21c44385898291eb3bbc807826122b517ae2f58a0c91d70e2450448df91ea256a11ac1ed0469174e59388de818313bc060418f868a174a013c027031d18fe1a0863e8817190c20541718f4a23aa075c0eb02e1272e11489ca943f089c50f49ff84262af202cc38900b127ce11289f28a9f11142a7473187ea27fa15fc731057d28362f28da494131e7c61c41c584260712186c229061908d60ef82349373140c79841f985ae07e22abc55714dd159e6138c1b0ace2c5216ac3b705a90f8634b89b907c2271a4a6c573181114761a1851c83e307a40f8894c834b281c0d381a51e0126fe4dc83f2851702541454375924a071a055c4711eba02ac328940b2a4600ac1f093c8858f0b241ba82c685130a244df4a079ef6429c0d18f2293f73f64acd90b093f32f1458595b117ea2a0c0b38bea8fa31f4418a49f7816229224f8c647233e4caa071c0e314fd274e4e9841885ab0b541de412785920b1c0939238923f542c5c345b591fa16d48654907920e247c62d49e597562a449908c24927729e45ca893b170d1dfe3b5877e93c7105420f806724d51a6e316869a93bf1494b3349dda40e4a4414d49bd831202b21d7c5e7137a0eba4e9c7bb26e10a264c38288938f03b42454511988e14442898ad8937300ac0768af08c37186ca2a49b783c6465a46fc01d187a237a4d5c7a1258524ce39b8932823b04740e449a99f2a3eac2038e9e930f06940d38f0492fb122c4cd89f0855f0abc17182d71eed105e0a2841692f70b9cb10496f8b7a25ba4bbcad5083125b6249834c823b053408e81c68abf1aec36c42b192ee157c15841c183d6078c0e043198b62053447f811f0631102666b89390806102476d4939a23e101477842d985b23d9a076c0ed127125ae2278c2092cf06847b7415182a25212255c4ab248635cca0f49538a420d3a35dc1bb036a07ea205c74b0d76102a4a8d1a10eed2536056867a92231eec12589d08aaf24442b485571939251e0fd835d0595251647f8318926b384406649338a4a14841f642b7a11a41b489182b7222d07561b181d506c1249e7f5959b21c1247e62c85591899241e4838c510aae314a34ec69d196d0ac64bb82b1169d2476563807b14b9243e3b5890e922751e452a836306c21aec9a149119966327a2afcb4f0abe15dc5b3490f8ee61dec19149078ad2157c63044db8252136a34ed2c50d39240e01d8f108eff1dcc3bd877f064523f632289a891e74f243dd87b490cb11148658599089d207e9b0844e8e7f1eec20a465b98062f1c1b78bb286bf06e440f435b8e7e196a053c0a706bd0b56327835b05aa21922a9c72f0aa523268c3940b1eb922a631e863b20c1206e61a8552901b14f42ce465d9192197210cc2191152206c40688f30f4e00743318d8d030a5872479c2190f4e22a440d880d27a6181433c89e3030d23bea608bd691d71bac98c481b91522034335801d04321e9c336881b0712203c06986b503c21d044828d7b0b8e0e0c4958969122523565e28a8316162fdc5f5952717e923460098af6915339cc9e9489ba5e2330a406c8a904311e062c7938085db20348d9417d82fa1e0210cc9dd05da4bb410c87a313ba1aa43438689044505f600e868702f9221e3d1801d0d821b1c48286a885db206c10c880f05da2772078c805054203c41f8481b830e4f4a40cca63064e2c0a250c4a1193d1e365ea955b184d02263c6889b01111ffea208ca915dd1f96522955b14951416297813e8433086429785048e7f46bc1dc42198e7e086497689dc8fa307c46d1473f843227749e984190d4a490400887e50fa116d605281fa89d719140c244c393ce1d1c495870286b3327cab58cf284331064036839d03fa1db410c829b0e7e235c9e9421983fa106420f84eb051e0864a7084c30b6a0d6457c85ba86b328c423c42198ee2130c03690bf043216d41ac8af913da08642dd8359883e11cc7ae94a32c420d644fd81fa89d730fc4ee44c389de04fa1f5d0b91d8e09847ea42579ba613aa09fc13f07d6095cb3782a884af0fac12b8887027e0aa40fe80e70986085c71c810e87d7095c443813f07d600744eb86650c8e19143d387190dd648dc55881fd103258048c287ff030e)))) (q (q (ReplayFast.packedGroup 6 0x288c205926714cd016602c8b170f4e03fa02cc059160d03fe0e88b090a3e4ffc520802902fe2c34583879501b615ea02cc02903a22c240bf8b0d0a3e016407f8b0a82ff147c1ee9597136e122a07fc34104121a040ec80ff163657dc520405980b22c0c3718b070682033441888cd03a22c2428f87bf163628945874059960e0d04066882f117620d4433882b106221d410481d11612147ca46905102c61ff41e683e307ca2c342478cff14824ffc10b87690f42589c58d855503b22c2c2c18b0f1626295428784cb09f649ec4628b01160a05fc02c41d98d02252a0e8c1d903a229020ecc51700da2c5c3158b0703af0d0449a41d1960e0386103807d0a2e1e541a081d9280900a633e81d7161200a458c80e1162e01b4345868d14822c3457f80db14c601f410392130f961f243ef887b23ee07449de88d916062c4411c88150636125c58340e180522c6433e81d716124ce445f88cd14c6145c47240d98aa6167205ec0db242611bc3e440298eda02f453180290d222bfc3478b0d01b217b42ee838509062c5449886d727fe14da05eca6300521a4457f868f161a03642418b1503ae2c243c187750eda148458887af017903660708385162e120c58a81d7161219f406c402994c60e1458b8483162a075c584867d00521a543498aff161a038420d80d981b205c47ff86c9162213bc58d815713aa0f3c2378b0f0f16218c45e86850d3e21ec520865709a22c2c2488a651625106e0148693161a1db43c187751256298c2418b1503ae2c2420d8521162202f605e814b079e3e8220dca6303ae108c584402994c61db43bd802901b21c62014c0290835036618d8385162e075c584867d160e18bc06c441b8eda298c2418b150a422c440ab84ef070a2c5c9618a41134a2c1a014c38509062c5423f8521161e2c445318b171262005c4ad8b1b017a052c20d8fad0cae2c2c2c18b13176a00a223fca6303ae2c24498895b084702f40a58b0f0a1a3e9a1c2c483162a075c584867d00da1a2c3468a41161a2bfc06d8a6300fa081c90987c910be275423f8b11079a1484aaf81e1205d075e3b6867d14c60ea41c28b0d0b52121c2118b170f222c3c28784e9163613e452093ff0a3e1a24588855503ae2c4c2c18b0b0cae1a7c45f88cd11c9075e370871d09224fec43c887b111222b40eb927a89f3298c1d48385161a121c21185f5162d13a65878a63075213e452084e91616163c34444f9961e121c53183a90eda4ffc063851f0f261a2405e8b111626155443944e994c60ea433e8385161a121c2118b17160e03fe06d82070682551c8a588350f9e219c8fd80fe88472c3c0368a6307521a1c243877b0a1e1a2427c8b0b01a2108c2c28b1b0d362c4428f94bf03c2061427485392c791a6e3c4806d1482081c1a1807b1371108e53183a9070a2c3427c8b0b090e143c3468aff1626284c2118e27227e218c28f887b26ae2c4227cca6307521a242c18b130b1e298c3448555090e143c58d871d160e2c6c0368a41040e1a343438775068234f427c86e306de04045818b0505723962344c48714c60ea43b685c1160e147c31f8b10890f298c4988b19090e1a1c344801712b602f40a581011f1514de36086c70a6d121e58c8a63075231945208385161a2c5c3bd8a2901b60c6c9b187cd10660334583438591160e121d4c3a916290e161c28b150907298c1d4c483161d0e163b68a630d162c5c588867d0dca2c643c886e10a0650dc52092c301d22c3c31683432b321a6c1d488d3079a21f424393fb070a12445858b130cae161458d46e58d161a5c372488b87ba222a241c483067a2c1a241c5092ab62c1a1c2c3851632120c5318b0f11162c4431f8b0691171db43bd851f147d0e1634b868b070a2c24372cc6505490e1634b868b0eda0e1496182a4870b1a2c58b858f16361e2c2168b130e3a116c2aa8b0f14c614342d284830d2e2bfc1c2868f0d2619f447689a7111620ac2908875115e2c4437284911606132c46f8b0091db2c3c22d858f134e2c6c2908b11084210b4589871d26c9185e322968285f701b45fa8bf31506185c5f841e785f62bcc5108fdd1fae3c2c7de8fdb03ce23b217dd0b520fa40a485690b3299a0bea1c7c03b1b124cd2108c211193e082456b421184220e3a1c8d13f201a3d4c1c89158965b0c9c1998c368ea31d444d54b2ba2f642dc86684b7219d2ca68c180fc964f023c09f47018e02591a2e2c5870b892c8e937949e89031f745848be709022f0a57bc01d13a327441a6490d8b2a0722351c40515ed05763bf86a309ca07c40ae890c95f701f40714af787ee3ba2124c30704912bc610a93d895cf177421f4089841602224c8cae71e0e2642573cf8f1e72068c8804ae3817a538a53ccb8f170e2e6c53c93cb172900be109802e95a301b45688c2895872b0c7ab4ad99ea22b563af92d695874044561915e95a301b45e88ba9151e1b8c1048d3c81472bd40518af50eed24ee49d8b9880e701cc5e945318a6211342154acfa1e22f42072c0e501d23494b294aa1a8a22f5230ccbed17622fd45f78bf11c662faa170c59b05c2167a2c4c58919710b7655082dd0c312b1e49583f0918b5294a0183f290cb564c7fa43b5a126431416883b4856f42dc870908d05a20ada2ccc59910ca3a4a2a4c0a90a922312561c391228523864708b490c5a) (ReplayFast.packedGroup 6 0x91c4798107093e03ac056815d13da0bec39f941d044a021423984e103f614a433d8479091e0b843a4874f0ab905760ca8083283a09342f3806d02ba088610e83d882bb02140418107021a04240758225283a02b41239281049a104c13985e702ba088438481b1a14a434c82e8fdd1e5650e4840415d821206540428083020e0894a0e80ad048e093420985db093e1eecac8876902ba06c20cac0850106041c086810901d60894a0e80ad048e4a04126841304e6179c2ed849f0f76564403687a90aba0e0c015819502ba27ba1c1c49902464f8438482f70b5909ce2f3828300da1bfc8cb95f70ed24c3c1108273070600ac24c82f705fa3c8c82c8fd3215641ec90c4383916e0bdc4fa41b181d6104cafb81998fde430a0c8c51f0dfd02b605686c3086902b60429443086a01b4041810d021203acac880852c9206640fe83a7070650741128107015a357417b812300560b841e586ed057206c40c880a914aa2adc1c683a508350e363b49237154e348c2778e7b13da0e341c243cb82460884166876906ba262c4f740ad886a01b41d381fd044a04240868107010602141ba87e3283a126411289250d6e02b436584390796105c291873e886b020c08681092b220214b24819907065074084810d020e021446e848f020229e21c1d41d0f3a14ec50784ef0e5a1d243648db9123d06660848083021a5644a0e822501d6041c042806d059e07f414692090706237424784350f3a066429d8a0f024e104c3858aa70e5a1d2483d89ed08f256c221ac0eb0212123c16090a0870702140418107021a04240759591059e507411285e70bda177c12689e910a2053424782c115c63dea13dca7704be5972075ce730636007413381fd0d0e07f421b8291086a0214041964909e603ac49b83830822250c13d44f3810a510a075c0850106041c0868109003a10d42798267063603ac015849902460bda075c08501060434084801d086a07f421b829109e603ac4ad44f3803a0c6c904831f0dda0c643f18101095910de21a801d03fa041c036865309e61a544ad8330886b061c00e806d074e07f4133831b021a041c041808510a209040158689086a1a1455b4435810a0074041810d020e0c6c428802b0662256c21b864b0d961bb4b24810907e61a3c2098847086a26f4170841b9286106a347c267010a020cb248109020e10542778711130619244de8473228a2972344c085003a020c08681070636214401581fd00da0e9cac8819303620d82343c1990d920c7a342c163155e44ca0ccc6ed19221b0436384110331195e3ba8d79246d192e086810704ce126418d8109010602140fe81871ce610e600e802b05de1b2cb2486c90fa21b0c50681490bee36e421a84390b2d09263b9876b0dde0922320c08104121e643179563005114ee91b8fff141d0cee23682b38ea6061415688970c820acc0f2c6050c520e9206cc7530a1603643d3919703ca204c036859d164e1814386833a81b31e9c409919703be225c156801d0c0a57f406c433b803a1acc29d833a819b03344d3462b91a2211a272c90f09c918a63218a028beb182c6fc4585834200922bdc605238e541451186d08aa7181c22e867482d301940b44537a45a0862281c28303f913e62338676827705b42628405027513a608389968997117c8d2449794f6008448441cb877a0e949bc81ca81db03b496e448f8426021404187e285bb0b7468743b5876a43da243c97d23dd120e047821888ff2b3463f43c5878a572410c446f8e5a1d521c5c4dd1c9d0e069a3838084f309fc13c85e50c960e2c2784161803a058486044238ef61e0c4149568884327dc5f54145828a015a20dc1c9132200921e1c3c3098a28c21e1cff709723d921d4c04725f10e26b0283c2870b427c85190a7239242720bfc88b02fd07660c192ba813308e404c8225140907463469504833f200c09f40cd9d361022012ca63004a0ea2014c33d073100960668aff004a2c440ab8b0703b22c640cf8a41067a07440148b0900fa4ee43f087cd0f7900a6583833d004a2c440ec8b19033e29043d280290a4a0e143e18823162e1e3caea86a90ea62c6a1c2c02516222c1c0ec8b1903a20cf40cf8a41041220c43ef807b25e1076610485030dc20d0469e419f80da2c5c3cc8209004a2c446328b09067a0e6495e80fe82f71e943cb838918ca1224961960b0a7a4b9c4b4819e819b03345208b07041200945888157067a05ec584850127721f6c3f087df10ee1f34418876107322c343ac95af279105ee0668a4100f62c1c19e8209004a2c440ab81d1134a05ec58b87db0fbe21dc41883990eb21e5426a8b19079a149420e84152baa22c416141d1804a2c4427b8b0e819b2c1c1048025162201b458b8799067a033441887df119a03fc5848c6518d62c6207fc1570a02568a02cc62f1de1009607f8b1700b22c640128b0918ca2904014817f161a036c58387990af5009602c8b19004a4a64520402587ea03fc58b80591632148437587a5005203dc03e902f0b8218a40f181e5160e155424783bd004a1c6c29d8b0d162620142108533112220dc066831b164d00969598025079a542440c40ff80b22c64498802901fe2c2429086eb0f4a40bc2e0862903ca1fec1de91c3246e50c46ca840905e2008a07fc5210dd61e94a3894572baa1aa431481e103ca)) (q (ReplayFast.packedGroup 6 0x8d60418a2a83d707ac11a448b84ce1dba0cfc87f033d01a603491aa88ef020c41e422780da089a23ac1b904ce2652220c22513fd03c648a80f088770894488431991ee0c621adc5ff06b5050633581408873084c5a64437803a352221ac6bd128d106e3cf84c2880307ac56243cb8c0a124a1e1c3871ba50eae03d93a927a1029622080a508750c8e8088401200106960d28a071e5a06847c2427d81060232113c3c3010618143238227277e0424a1e94cf07564c743a987470e9a0f2c50f827d05221bd414f832311ae105e29589cc84fb09f432880112a0d0f2ea1e89e70d6a0a444f843c38c0a191c11394cf07560f0c1e5829112d90f2e1e18605299e0eac6e882d287870f0c30294cf07561d343a393bf263a50f4323822713ce0ef41918a1f0c3e04fc427852a87870a440fe43ab844e18143ce86470e8e28dc0fe438d944e1b2457c417384120ddca7481728707009455d894d181d0dd63038d5686e707244d14365806600f474f431195f61f9217dc2fb202217ec7fa42fb8bfa180c88f42e18f4e1aa44fe85c682bf115c2ff815e8583010caf4428988a2450a140ce8f1db6112c775427585120092139c52d048f46b4186881483db261c0f3c1c90049073e30280710c460fc426e83ef28d2089438889830bee1ac44468697095106ee17980b902964afc6a5406ba5ce1ed40358aa282bb19ac2db87408247168410c40aba69655a4278408b808a022c047808704ce1744055408b8212022a055c0450116021c033939b104a49b404781bb22ee05740d881fd0156191c13a8122815745dc0d882a9247a430400e827f15e2062c4aa83112c420d949e0942129461dcc27681cf0c0a02ac33c41cf8a9e11dc2468a7283630aa40fe868d0535048e13f864f05520a0400e81b0811706ec860815d008a020c109808b011a4cec88684791d26019c714831101061234637408b808a048c041808d00ce31d404541238376430402280832676084c8868e290622071c0c681ed2536057454b9523089e123409141bb803a06d40dd81cf03ce020c30e929b03ef099c35b41e783ee1faa0e7c06d04ce1faa0d8c5dd0bda0eac367415d808a2acc041808700c601840ae86bb2956091a0aec0451566020c043806324da2554188806127364a9c6ee9427003a057491e81b10d4e1a94332866d04ce275c6bb41b1a96a00749088475238634ac48b947126aa1fbc46b8db1294606c20aecab301060aa2091d0c122ee00740228123257e08549ca8dad1c02171c24c81fb1baa1db40c4847b138e2a5a091d0c10246057404189e282bb430490880450c3a0234047933b00ce1e140c5818d1c5250840a68b2b059e079a091c0451baa2554091861d011a023c72f852f0a4e05343c284ed0d86537a091c4ef0c0a4844022808302ba49b4a698989059e048c26685290e161b24361871103fa07440e7415d81061fac20981b92422534c16782df07ea27ea091c3f502ba09cc0918fd520523c948e587ab299509ceacd8fd8848f1dc40fb41a992fe37f46134199878640520cac25104be2b020c8c607083d0596183834c81070a7c041415da1063f8485c90a902a70b5cacd4123a16a104485640eb9ffe08c2056c6450aa5020e04194890245020e04180ad01d648b4815408381d604240418f28810b18f48de91b2810703ac0a98083010a0fd40c8810d020e04240b2822702ba024c0158097032a12644f688031fb206a4acd4195a8ea38320c8c0eb216105764f680f702b905964f680f702ca05760ae90b082cb025482d415d8c4a4e7a0a9c0ad01d64b3c8154123815a03ac81540ad80da0e9c056810901060434ac8941d01d6041c04280f702ba054c0b28191088a048c209922d0e12429482e8f2b21a2434c7ee80950072282c31e8e770bb20dcc9a4412388f211cc09191ad0fde065494889610829048e1128123061627140154195891610448614191821203ac0b28153015a020cac8823900ea01b40c889ed05f62fcc5fa9567285e3a24383419181d6054c0ae80ad032105960a9815d015a03ac041808507ea05940c8c413111e374c0cc416580da04340fe824102120a0ca449591283a089408380f7032219dc222827302ca0dd44f9846113790596160810102ca26b46ce416582ca205a0c8c22501ee1d4c6dc82df04e60654ad886670cde124a0a9c153032208863a989aa8323054c056806d1a4d05de27c962682a75074075810d020e0214110815308261bfc17090a082a7088408480eb03fa0a0c056810d010601b407b83f513da09cc0a98db908f2091c0124153815a50740758109021a041c041808500da0b843f181910b2204b435d8ce9178a2a0c5f9815302ed0b860128d5d134607740998f7e84e73c8c82c85cd2139091e5fb8bc517e62fd41bd939c8443042407580ad044a020c04292bf2bee26ac98e84130aaa27b44fc8195935a48e20aec0ad0212020c0869591283a03ac0838085048e0934479862102ba1cfc0ca851f044227b413992bf0f4226ac98e855d0aaa1cb44fc4273849a507413985bd0aba17ac0fd89ef120228749f0830111a909ce6dc847911a908860368751261d0656041824d0bce5074036819504424c3a0cac15d0e7e13bc0848083048e23cc056823901d601d44f682fb08f215545448195025a2794371870715a1065608681090106) (q (ReplayFast.packedGroup 6 0x84c18d810f030e522469d82711412191485d81f71dc909c6036838d0ced061e087850b010609c40c38dab0f09061e138810f030e142c041810904260c6c15e95db0aa613e4031899b01a653da15ec78504e3043c28580830212084c07b819b06361744032933b2bb6012413d8a272afa0b3c94a831b04f609c412f8d6f0c5e404c7888ff52c0e0e047e5427195860af41469472821f061c285808300da0c6c0878957136218bc1388815066214b44cf91568663020c29594b484e3142c041810f136201b44ab862f066a0b3c08480f70336019499d95db009209c411382bd85f63d5c83988f9202109c623c85910a5e2b348ab410f857a142c18d8083030e1bb468d804502120cc40e4831b01061bb468d8045127e012402385ab088a118409e8abf021e269c6ef8271119d0cc604186ed1a36011c3c442bd8a160c6c04181870dda346c022893f009216ac222810908e60cc404186ed1a3601240238045001e18740848213059e1b2494a85c32b2244cc15e85f119ca0e922f8c08308624b9c4d38ddf119d170e57a80d28b571e94a7c410f8b16043a285c50b0a83084c54a450b863630fc2a344d58c0a1aa43a681ca87db3a4c2da844e86cb0834897428799ba0a1c20186a2850f0a1c1ff83fd1dc50a1e143910e84731a7c1f6410f957e149a07fc20902ae03fc28087db0fbe21dc418957b09a900a65e480d716f601b46058799150e00a441a88a104120cf40738239181e142c0878c0912822fac23b89a307064b2a087c50b01062a1c104806d1816085c632810f181a4a7427783650b85142e0368c0b0f322a1c0148835114220c43ef8209067a2f6c07f85ab180a302494c850b253a303211cc06d18161e6454380291066230441a88a1067a15045ed85f10c8216ac5fc823918121a5c24487b50f264c748c34541950e0cf4041870918ca1b2436086c718122e3c9bb890b0f5613bc38a83a527321cac3968bb90a811eae36086c712161b249bb813f0e1a1b5c1a384990e5a09045364709950e08240368c0b181a4a7427795f70e111ea628f93fe8f031e0498e82a88f3752243c543c7853e0f1ca4487888efb1df446343c7888a0a7c3c580bb078e27b4222878b078e02ec3cd965d04b247823cdc4450f160f1c05d879a878f011c20983c68f3740f412c965c8f170a7c3c4d02b0f0b1e14128825f20951e165168fc08f071e0c128825f20ad1df63be825104be3c6a3c1d01f04b23f1a3becf1304b23c2213dc27b13d91a6e0f4869a89873c4c4b38fec84cf099c26144f984ce13e22ecc2670bb11de61338d5c81d7099c07542e184ce0b82055c267015518ae133862a8397099c0e5438b84ce0e2a3bac267126513a613384e88677099c19d477184ce2b22159c2670565139613384e483cb099c0f2453b84ce14ea24bc267092d058613381608147099c051476f84ce2b1a380c2670e011db61338a7488f7099c23d42d584ce0b522dac2670b69157e133855e8ec3099c4b746bb84ce1aea20dc26708350b2e13382ca8eb3099c53d443984ce10e23aac2671531192613386488ea3099c4ba473784ce283a355c2670d550d5613383548463099c118471f84ce356238cc26711e11c5e13389ee8e0f099c72746e584ce2b2a220c26708811b861338a9e8daf099c51146d184ce1c5a35fc26713f91af613389f28d6f099c4e446a984ce263210ec26704391a7e13387368d37099c4c4469584ce2572349c26712551a461338964874b099c1d2468f84ce260a344c26712011a1e13388dc8d0b099c3ec454984ce344a278c2670ef9126613384f08843099c24c43bd84ce0ef20fdc26703f50dce14a91a2839f099c51741c397b6023c21081cf1c721a9497981c3180e0dcc22e813d1401073e353808f039e35c433486630d05108613386a70d4a023c00e943103fa0a4c210891d1ae21024398854925ce188c26e846106aa20341de442183fa0a4c35386a5011e00742108bdb0a93099ca188d7108121cc4973862309ba137c23086450a920d541de81fb0a7a08542cb4421a86207f414986a5011e1a1421084610e622f6a342c2eb011e3a3a341cb1f0875073e04784091ae21a0c9ca81cf0a5d1a0e04789a32aad0b4e012815982b22a82148c29105a519ee0ff8ee68ca3099c0f294708c97052c7c54625953a0c7455541ad965a0c82098c19b02622b4c0d68a9c826304c40998c4c8a231444abc431384ce135c189457b84ce15ea310c6b310410b5e16b91b88c1f117caf445ed8c1e1682207c083081e29aa210c421004917ae133875308f5179e9398c4486230c44122428988b60a221c0c5ff070246ca2efc1150271176630289d7120a0e922ebc4d71869174603294d1010649aa2e6c7a325a90d4e1a98b848103296c03f8081147101ee1a98a4300f629f22dbc7bb03fa06c4479953e8b5b3b4c0d08e908407080c69a4553808e019ca2e80878106021a2a7c04d258d13e62eb95da814707040514365a352107a018c3651ece00c475644f386864fc2270c06d17c22a045f1868316ed133656686eb00dd130e05f81b311fe2722226c2ff0f350a2638f88470022004c47d415b8512450c224911f2352450c226915a825704ac17f86bf02b5127eb19936e892701b49ed428985123d5a014c209005107662b181d886bf099c1af44358ef210d2247c083083d) (ReplayFast.packedGroup 6 0x216441d8055088a2704b2a838c80ab0fd4004805f01be39ac0768e750612112402a8e5a81db007415940df8106002422382c11cb5017e00489c123b636da02ac6b3001236d429c824f1a7e127c2cb84d90e9e192201bd40d001700dc004804f0c160fd47389459289e216c8b7884b1cea11142128e5a800b002c7338009000a013ca13932900aa35041fa8857109217c2002c0051c79002e00584b50972362c02f843501bd002e0028e3d001621b442c8055801246a4735860b0b52513c8b780551ce9017e4368859000a00242d48e3d295e46a43058e751cd645bc02ad4b31cb5002e2d285a72bae10d424e81110012362c025814d05de37ea002c5a90b4a169c02a84b707ee017c24e849b000a002a02fc5a90b4e21ac3d8884910820f4c1ea85cb14e1015602f84bb097e03b402a843481db362c06fc0091bf639ac177951880bf017c41d87ad0025017e2d285a700aa575c24e849b000a04442e783bb07ea0fe41fd8e671aaa362c00480430376022c0a4405590d62124009c31f1ce1002e00585cf2d460f52006c6050e9a199c34985f68013003402a8d8b0012004c6fd811f05de037c7384009801a017c73a85ff001201546c58d6b00760c3c3e9883b1cb621a40768dfb086a04ba076ce7100be39d40768e4d1ad6003401d830f107621bc02a8d8b04d638a46db835104aa3d2412f8ddb1bd2384c14689e081bf101c9be8d40802735ac02f8e75001201546c5800d0bfe16a406f81110232398435996471cb61f4c6e280130e76597a06fcd6b00be39d400480551b1638ac00684570bfe037c6db82d702a61fdc0098869025204be6da8e60825316942d395ce81bf0154198405f80aa362c004800d0b4a169c7258dfb1c56017c7308119025e127443888010252169c02f8e610b4a04bc02a8d8b0012392c6fd8119093a21ac441800d0b461bec06f8e670a3210141fb83f51a824e4c726405f8012017c738412f80aa00247158d8b1c9637ec00685a50b4e046435684b70946399c438880101be04a6a1a82f305ea384cb538db681bf1c547388e1304be1a5a004ce2b001239ac00683ad08aa01546c58d6b0b4a168c0d3857d112a21044d08696801338ac7358d6b034e003425d8e610982399c02a8d8b0d66491c72683ad08aa190434b800d1ad616a42d3860313820e3c41d80092bc101566b5800d007616942d180df1cea115c02a8e6b098e170c6964055801a037c73a85ff00aa39843598d6b0b52169473880ed1c9a04a473384c50806142c72d9647049e14e425383dd199904a606f8e751ce203b472680551cc235ac00684570bfe1acc1d685a70b46175c26b8129049e1d0c72d84730fa633ac1fa85bd0b7e1c1a076cd6b001a00ec1fc86a281bf39c402a8e61001a0eb46b585a50b4617ec02f84551cd6131c0d1904115c1017e00685fb0c0a35ac3a9944d00be396c3e983f508060fe42038e671c9a3504388806709ae1d0c3b7405f88c219146f080212c8d01566b5800d097e575c43687b110b2224c42088e71cea017c02a80df089613ac72d40df81be39c202ac00d097e575c4368893075a35ac2d285a308aa015202fc5a50b4611142138e5b08c20156aec8e6a801b00341fa8e3d006f39c41e494fb0f6a3502009ce5b1b6e114400940158ea60e946c340138b5210a48c688b310ba1f1c3b281d303b61d7430089bb269e46da006c57f1ad638f46c580ed001a35ac73581a30026182c423804900aa1ebc6a040138c1616a42d285a70b46004c1e0801516ae25245b38b65085a154498540159cd6182c2d485a72a4a1e04a268e61097a2d4c0bf8b58802716a42d285a3167e2d1469b8b42801b362c01b85a90026111422d84671cb639d41d08097084e21743e38801002a53ec1e48db71a82086c9559453234e04bc03b800c802b362c2d485a3002a017c5ab81a11c55017e22d860b00be0f7424293a1003a1acc48a405f9b16169c2d18aed19f900562d285a70b0600540bf8cfb16c604cc57540158b5216945aa8cf702662b6a009c60b1b1616a442d86132c2a004c00a80491cce35040b695df1cc21acc1449133186a396c15082c52bc6513494c805f14750b162d485a30b3e33843a984511ce903b63058d8b0b52168c0e480ed10b6184cb0a8013002a01247338d4102da577c73086b3051244cc61a962d05422b72076c60b0b5216942d385a319b2116c2c585910782286c67c8d112bf203b416282a08c27509c6a086130f5f36dc1308e708aff35ac2bf8e3d1bba35043d78e708f6b09846db47af84c21a5e9088db68aff393471e92a7088a39c4a2c884d1096225442c8697084e39d472d845b1cd638ac2d285a3034e1cf42bf47aba8b217c46aa47098b9658ac44044358d5a0464b4a442590b210921e8c3f9086a0f421ffc5a70b4605b41ff95dd0be316a42d395d288eb018c03084748ba716a42d385a307ee146c44088850f5a21042f84449888a112472d81090ba50f6e2d485a707b51a8e21a830e8d2f111422e84271cb50e2630383888c830fe473845f194e20f522e1c8410346580a285c44b084e215471844559ad639ac22a8e3c886b46fca2c438d9b6e0cc69088d8a863f0fe4a2c431580760c3e2ff8e028613112421242bd8ee610d418a4271861e0c2410c41f7863e391c19a4187a3c240f2087c50b01064a6c30e8109003a))))) (q (q (q (ReplayFast.packedGroup 6 0x71c0528667001a582c23b9675156611c2052c01b0ea6084c0e38189039244348bb8421044e0304a1090c1014a017c3bd801d0c0a1d1c01192bf0c2e19d495380ef0192033426a85e12b01033600783d90caa139c55e83e507d21fb406684e081934a9c30b87530a523d3430c401b80be1abc00e87530046006c0dc81b30096044408286b70192099c0b083d90df1044600d94af0182508415380a5003a18143a98023257e1cec0cd811d0cce2cec3bf91790a52044208ec01b295e0304a1082a7014a017c302875300464afc39d819b277e0d7c9a68e291a2a04468a69155227e446c2c0909080371dec302805f02224efc3a3874d0046006c08cc65300aa07f200dc11902121d4c0e2801b0c0a017c08893bf269a1abc3bd802323b607f4329823f059a0bdc36a411980be0aa2088c05f01e3032415440c18d5e1dec00e875316e2273cafe86450c3e1bcc9aa81c908ca121a052c023003a029430286670efe4afc3f740a580be1abc00e86050ea6008c95f93bf014a187cafe85f7018203bc3f783e5099903be8bb89bd039200740a19378818313bc3a98023257e03c40608acc81bf041421c40c18176107a052c75301e213bc01192bf082a2b3202fc6af0ef60074302866308361dfc00e86630cda01b430287470e9a1d4c01180f1127a581405284ff00bd029600e8b710b1a05440f188ca80bf02945da954480471b1c0118747003a017c33189230d21017e011801d0e8e1d4c36086c70d921e7495f873b0336017c36b83bd03961e5c1ab86e91246257c50f95fd0c6a4d341638b71176a03c406f80c1242208bc0e440df81be03bc15b40f1a89e52a40e440ef9bde0eb44f5836b165612dc84c907705a20d4a06fc9070aae2ee41c2831d01be130425a90dc81bf31c463c855918ed03060608907177243f486f90ed0b02421a060d101225240648b49161213641e42fd81f880bf008c00e87530d821b1c36480a312360a8c109913101922434a07811d00be06340298a968157007448240a38506035c485405f802251fa011c6c10d8e1b243ce801d00461cb49a6805f0e16072c0be890b076e53fc15185b10426028a02fc79d004611bc2ca934d0e5a017c04f91b5076e1b5c09f405f80464f04364934d0e5a017c8bc85b1076e2a9202fc0230d82062c396801d0d8e3b9402f86d712162414152405f80464d3400e86c7192211f4491402380461b1c360801d0605008e05580c10f3a1b24360802300be2bd40e487490382084c1658e47027e48240fb855d205502ae3ce86c90d8e1b04011805f03921d2400e84f50395017e90880ab00461e748f592bf01be55a48bb805f08f22acc23b829c80bf1b242d8879d254e1d64474805e81bf008c363801d01561b242d880c10f3a47ac36092bf0aaa16543a492ad0eb20ef448d890b00be0b7443040ab80461b1c36492bf0dd61c2c9a58595255a250c2d7805e804702ac0dc804b0d92008c15481050d0d02ae0788e5301be02ac060801d0d821b1c3ce81fd027e242c38583bd09321d2407781c481e302ac00e86c10d8e037c03681fd1216194a06fc023055102ae060801d0d821b1c364879d28662bbc04f890b0bca1ca40e580ab027e16548da40c18e1a1e7400e86c10d8e1b24060802303fa242c24c87ff068e090432940c183fa1c3400e86c10d8e1b243ce890b077a12643a481c91c5216c42f48346800b00143f8409b800a22aa02fcb8b15062fc45f58bc50a120cccaad40558eda0d32011c88700170074011800b0d82198c3a385d88017008c302806d003a002ca38923713ae3ffc37386e90dd6191433280d11a3a0154259805f289e030404d80f1236a107a060d6672a3e03346ef954480bf008c00594710dd61b9c036801d13ae199468e92370c8a034402a84b32cce39f202ac18d1035002e011806d003a1e8c385868f00aa176430286790e82513c36d805f04320904005405f811e394c32b400b8f461c2c347944f0c0a19e402a8741004608643118d710832007436d82431af60cec10c92a900da007455481c3001619c41f584c7142e3e1c1308e9880ab1c2c01bc6b10d21008e01187a30e1a1a3c302801d0d8224141184023a5521e8c38a870d0d1e181433c846d0b821194036944f14d60074354871900460bcc9b89397027a070c01b8fb71432098476f8ef9098e3a8a01bc4091bbe0304ae289131dc22edc9ba40138dc20862005c2970186050a004c40d2651001600280090f5d00160028d40801330fc0044005800a019c7228008800b3934002801300aa002c73c8d471cfe017c6c78261242236f2005c0550026002c1e682870f561eb441d80370012399c7388d4100be238c1318d8b0982384c090814f1cd5017e02a8037098a0ffc1e88d5480ab39c402a80051cc2362c02f8e1304b217446ed405f85e650aa02ac0131cce00dc2d485a70b460fdc26283d100aa372c11b8e2102de146c38485d280ab00dc26283d107ee00243a2883b0f5a0f6c7298de4806f002c71e4013801600140048e3d1cc2004c2ee86050c1a39d47388db707f20c7c42587ad10b220ec18489c11cb6114c69f8e6a8027002c71e864100aa350400987ad1076002401b800b1c7a017c0b483c680ab39c40028e6104c2098c6db86211c25004e00580131c7900de0028e61001638f41fa80371ce217ec18f884b0f5a) (ReplayFast.packedGroup 6 0xbcc90a4085843e021211dc4450b3107b62aa81ec817f02fc22042378f063af20b9c33302e508763b5838a83cb15941f041cb85260a8a0d4cf6704be3eaa072cf7f01ca097c12c8f5e81cb3dbc1288f7480c3018491f405f9a4e361c3d386a50d09005600a879a806f1abc01b401586e60054072874d0e8e06a402f83a5049d07260f78677261e236a090c1211f763e7425d8fb0824344942638edc81cb005472983730c0a509c07286450ce601b402f808e81cb11c40f240159ca60dcc2e881bb044a509c3a982b30d52111416780150d3201b43538665011e1dc44ad83f50df618440729011284e06ec2e88e5300ca021c0168753044a0acc22286a9059e0dcc00a869900da023c35387710cca0fd437d895b0c2203940a38ff481cb039409040158ea607bc3aa80148243566c88f40e58bfa18ca02fce5306e6020c2e8942714d601940e4821d01ca00940d28a8306860cac1128ba117ea017c09040e59ca60dcca13860508e2072c322823b01c9087672980832736509c5358605088a113c32293610c2e08dc33c41cb9ca61744a13808314d6200c17b86b500ca021c01682250c0a111410e84710c8a57f433986110d320b3c40183f5284e09547c581cb1e6d09560e482cf07ea095401282bb2b36130a12ac1c907ea00940d282bb1cde051a0e5c1cb124d017e112874d0e8e017c07882a8849f1d1c032874d0dc2017c37787530c0a023c036842300aa4b0c13941e5803a181444b867903ca34a2126c4e3156a55ba123c6852bf908f6705837b26be178a098c025029604c211bc79f03fa264c2088683043108a629280ac826304c47bf421b8c4612a43dd86290ed9035606a821b0711035606a86a5083608a210dc2290faa52a410d874b02c9086e10d80d50d4a1b4430386a7003a08a433189d0846325e405d86b926e108a606a86a70c0e19e4347821b055a1fca10dd22d0c0e211c024854682cb072413a40d58552007430391310ace194c0b2822907b248b410d80d50a8d086e114821b027d08a60418d3a843719dc14f92e5152a48e410995b126e905963039448813f0594355408b8086022c23a809e835b0c840d68624840f2c7440741f983f2010401c8f4083f3240c7fa41f7820207120f3c70b0e2229ba0efc3ef0a460fca0edc6ed09a503d6346868b01e9074e5e8806d148907463ca879117a1072e09685550346079a0e3c40f0829027e00e8091013e06cc0dc89cb005608f41478420838b17b40e280652b59071602480868387019404341c1853e12b2046c05312a9021e043808c8377011c92f806504f906a6342821c81df1d1c07740d58c0a216c007847b049a47c406a874d0ed9063e5198ef0830b052447a417f85e61aa2058c0b10049018e0318a6082fb3f8c86141778296539419a8f7e82df1a9c123416995620e5452b41618a4225c20aecb250c95047e08f82e7278d054e0848694800b0014448415194220d3a056c01d015a054c3d386a5053e057420a815100ce1cfc311853b11d60ce20a8c15103f905760a980ad116257520a8c1532baa02b445881530b92077c35287a702a202b49cd81e3053637d432f829f003a191c4eb95d5082a05746768741030905764b9870282a7054415440ad82a2064420e841f015a57542e487a70d4a119c0f186bf03fa187c3528191003a04fc0a793eb036201c435c414f91d60da41a640ad82a20a9405681d10f023a52056c151015a0a948c281530cee533c98781ef1a4e053c0b889dc82a71e843a985c082a301b404195f702ee107a0a0ca6b02a205040fe4151803a29ac33583c104660544233829f0fe9054622e84670cca19ac16c92df05a61a9c352958d075e223c2fb815d1a9a1dcca0f414188ce5494aea932d069a10340f085b90281053e535846705521a94aea840d0cca1a9ca928607003a17dc0a7877302ba0d3436d82ff2445053ea928af6829306a44c08c08809f013c30741379ba612c209ad6352365042e1b6879681cb03943aa867301df1d341de40e58cda1aa206fc5071645018e03180ef14d1033e22f804f014201c431182251bce033c06f810b01ca1af2097c15729390036006934a818b06dc06280bf11fe1ada094c7490e9e0ef2093c00f003209dc26940f18d1a1e7cab986f511d502f60ab820700fa02f2009c0f10025048644b81e4823b150c24b4111818e582a009c68b0f4657cc9b981fd132646141ef86450ca20da44eb87730dda0dd4208801281e301b4af98a6b03fa264c8c283df06d20dd2077c133026e2a6a031c133026a2c82030c06100c6157a066c0f7051602da064cc232aa22f42060cb29148d029611f818e8147114c807408b813e4eea010c2e9069e0ba435a86c70e1a1e74114802105fe07f405180e70f2e0a6c3968cbb04f10086164812700420b5202fc6ef23e1006e3a9874d0e8e181400683bd0d2244c400d81c900be1ad471480a324760a9202fc05f00461d1c3a6800d077a02943a9801b0392181495f87b7069e022c282405f8e8e0034348805f054502963a9801b22ee1d1c3a6800d077a1a44302913108ee0a8c05186b500bf1d1c3a6800d077a181434882910ea6006c0e4921122ee430401192bf01460a543629331069245c449d401b8e8e1d3400683bd0d2218140789130801b017c1548753003645dc0e480c10d5e1dec00e87470426)) (q (ReplayFast.packedGroup 6 0x29c4d380c91d264514b2595430749032605a80bd0162029c4d380c9087e550c32683a481a717443c440c9950652646b8829f018e533408480f704be0cdc56140b59ae20fd494d40b1818e0fd46b880bd134e4a6c05a80c9016a1e949618d7107ea0a7ca66810f1cd205c494d861d018e02f408681070212034c8a2802515060cf464d8133016206a205acd71053e02d2069c751040a1bb438b40b1818e35c414f94cd017a269c05883f5053e06ec08684f903d2034caed8019078e1234064c10908e629941808cd30749031e6b88015134d02f69e481fc816b35c44d380151ae20424a6689a707ea14ac05a8af908e611e44ac88d6816b35c4084827b0163269c6b883f50376341446b94cc814f0fd429789a6813f005c53540218c9e029a00dc589032a066200bc01700da349c00b8021010601b409f860503cd005e04f801d0f3a006c333806d12be005c3aa88a703f9027e058809f003502c60108083027e00843a989ab0036199c337801d00da1d543a680b502ed006e036801b0106107c2f584190c0a1d5433b86ab22620e944d58ae8803701b495386770ea6006ca278274813f020caa9402181621d1c3a9874d0106089c0368021083a1a4c04f84230dae046204fc01d0cce005c366834e804302c400e875313561d1c3a686050e2a008404f8667016a0d3a04fc06d013d008638a80b10ea626ac3a3874d0106089c036802108460462010c715003a00843a3874d0c0a199c05a834b12322da205ac0c714be14a2058c60500da0074058930f03de1c6436740b180da15ea042c605079619ca03ec2a9010a305454780bd0336302c5e880b5172e01f405884f718ca2f8c19e80ff2a220f341e78c2b02222ffa05ac267125d01f603e8bf3017a302c2bb819b016a308a058cc0b151e021460a80b1185102f65e88963151e0824012807d17e6021460a8157019230ac3c780bd0732308c4188835105e21d441588bb181624a42ba85e7025a58cc60e871d092256ec26485328193009403e8bf3257e308c06481d8817b01f45f9856f03b101f6605807d151e021460a80b18c7e2f4203ecc2917a201f46118a8f01620cf40ec40b1817a01f46118023016230aa05ec07d1846009405a856d181502d65e88085182a2a3c27e9261029a076203ec07d17c602f461580b51852253ca928025159e2f442c180e1183902d65e88085182a02d454740bd80fa2f8c5478085182a3bd46148bd1016b18fc605407d810a305454781570a0203d401280b5263a1e842c78a4d17a202f403e8bff02e634dc5cb85c7183a302c0f081830266158c3ab85e70402072cad040f5951e021460a894f1852390c5e840b598562a3c0428c15004a2f445678e431852038460e8d3714ca02d2070c78f151e07fc1cb8835105620c443d8085182a03d460540b5949a02f45ff4085810a2a3a058c56b181502160588a4d016a30a40428c230416497444f87cd06860eaa064c569181502c604280b501622b945e88c23021e556a05ac085184603245f18513016a2f42064cc0b0dd60214611850901c21da43ce8c2b17a20324aad837906de0c6c193827281c30214611850913160c6caad8bd0810b2f4410480b1257e30ac605808506f20dbc5cb8bbd01c230a41a0850f1a7a1b8c5d482b918760e9cb5440e1816208540b3408581624afc615878f04120e5c418882f119a22ec04280e102aa30a43d285c52d5a30720aac3411ea2143c56a40e1810a02c495f8c2b0f1e08241cb882f117620c446684ef0a4230a41a08ad8810b02c495f8c2b0f1e08241cb882d23ee20c44668215130a15842ba8c1d17e6063469b816117fe30a41a0850f25ae1c14194875f0dba1b7c5d4843302c617e40fd8085267a2e040738a4d296a147c0708be2816300940aa8c2b17a22b3c70588350fd205745d483270302308c60595272a2230a4277850d0f4a2f8c3d48a4d0af2009409981af2d5e307405885832c0106062b981d882bb06046148155185600945e88e0b105e22ec5678c0b04ee5a140ae418182aa30ac0128bd12a4e302a0b3c521205d055613c8b970d92302c61480250266143c0aa8ba9065e06043ef883104062f420aac28718461e84614815504f22e5c01281ff03262f440e895a102ce0e5c2b18831183a1f7c13e4167aa9e059a0c9c72d28ee5194ad483bd03260a6213ecc290a1e0094099828718461e840aa8279172e1cac1de80c704f90a1e614802518161d9c45288370baa2f4213ec51d14990606197867a82ab009437b86eb175230a40aa832f17a2080c41887df0302302a13cc27904ce2f4213cc2cf02b909de0128c2b0af22f443c78acf25622ef2139cba9172e294c5de41d9a732302c2848a8e829b2f441338b972b422b3c0a681e9151e072e1a0832718521d6c5d4414da8ee0c945d440b181622fca097c415002a1062082c82527360124032802a81eb07643af812e80d3020c10b8a94801b06e4006804b05e6008ca9d870d0d0e0d1c0348318801b0bcc0dc804b0d0e04141a581b900961a1c2d880f51b2e00740df86d3001a072c4a240f58372012c1798687029a03d413995f124b509ce005834e84d71f5420c426786ee0092097c4f7025d02f628080bc84ab078434d425188ae0e02126c6012365057e01d815e843b1dcc10e4125824a09320f5c04b03d503d603680f4849f) (q (ReplayFast.packedGroup 6 0x401c1d99205051205847e789af02da177a02ecf1100f201dc09c8e85135e0a2480340018fae3ab41d181170f6601e402e8001200212e4b128160800b3c446f1886f116620443e28095043e17e46d98445236602dca1d862701f601dc07c819d034626bc22d9007074210ac30a87b30e42044c08b80050a6905067e5800b202640442fc87d508d2117c8079007114621bc45989b52331033e22f80cf04d6132a07ac00b006207f414180ed26e20a3408e81370c0218f40a0814f04c2057411692190fee372443788a304de03d405c415d859e0b6c1a382ff2129053e005814f059e0b6c1a382ff1d85053e1468283045a35a43fb886f114609bc77580f58126117c06793c915ce03d20a0ce9f04c23eaa09bd2e322bd047683982611d81046683982631d810416768826321f103feabf93d31d6e096477840f584d64692077c06d00f903b688f80ed01de3b6a076c29f216203b47fa825f223d03be07682611fe903b607688031db503b643f90b104c6447a06cc4931505031e32389d7299d02ae02286d9010d027e7688e9f0b0a3a3a044c6d526f21acc272401980320044043406f85ca2f4a02fc2f1069d015e0b48f7e80ab323c012400b81de0aa4044806f00be002c3d386a503fa0154149864300ae085495f8e17112e0ab44a8873880af017c07780d10112002c3d3806f0d4a015c00a80550c8607f41498727004a28cc04f8e872952531c0ea80ab11de2edc74640abaaae02a40ac86690d05027e38d801500ae002c18d86550aaa50c42df874b112e12048d087310a7a16d2044c05f00161e9c02b80ef053e170440980d905d6009451985ad1d223a8c47794ab081101be155806f00be002c3d38057053e170406c957680df01bc00e805f00160acc9ca406f802a01bc005932d03c6017c07780d1055606c408c802480df015c00a82ab00be002c3d380ef003a50c4037874b011202a434986a5029e07f2044c0d111de17ca037c05700be03bc068806f0fba23bc79b406f80ae50c402f80ef01a20aac00a955705a604042f98025034226a44bd859c80bf002c3d380570cda19ac9b382ab00de119c044829f013e017c204409f8fba563202fc6a500bd0226393866d00164d9c037846708c2160c3d38057011204f405485550636195415f87410dde1c6c240408980ae04f40548bdb150200945e18be7190e08f2037c6a500165754335866d0f4e017e38a871e80af002c056852500ae1e0402f40578016015c044806f265902260f1800b015a14941a680570f4e022404f860701de007435281fd0362090431480548113027c303800b01124efc3c094ce8113191c04f800b015a181c29280ef003a1e9c1a7834d0de202249ca80ab0f021c9c0a040ab8c0e211c9f58011032637d2044c6470c0e119c0ae86bf0d8a02aa037c00b015a027c23380ec80af03bc154400b81de0aa407782ab0016015c9b88015011e103c0e3939b0092411c21b894280af01bc005866b0cda022402b82ab01de0074063809f06ea04141c18149083a03d497540c7811e05e40b0406f80de03bc519829f09de0c6c77882450c621c54039406f853e002c33680890556027c0bf846b00dd02e68038261228501be0f693748017015c005809f0faa52a40b2400b8d4e1a9403782ab053e4dc402a80b900161c542964055877a1b4402a824881730aac14f93710d4a02c6353801d0c46091c09e400b85560a7c9b88089001646841828897069a1cac01182b080171dcc03784ef00ae1a94353831b09da14bc00592f3023a02a44b5406f83fa0aac05c816101fe1a9c9b880c700ae1a9407793c900de0ef437780550eda1b841188137001e00640f995bf016101be15580b902c203fc3539371018e1dcc0378dd304ae0d1c1a686c9112d0586ac1915681ff1a9c05c82ab26e2031c35284a925ce1eec09e87fd060e04743b640c7803a064410d841c817303bc04781c70092031a044c057055603bc00e900f22b61f041308eef002a023c08281c680af03bc35280572956027c0478a33017205e47764057855603bc0b3808f26e203bc0b3808f02c2002c3a986a70556007439380890dd61a44347815d00ae03fc35f8461027a07c4556885308162954b54859a81ff1bac34887530bb619ac8d081970b2e13b429e813c8113059c97381610ea61a9c32a80ff0d221a3c38d815d015215545f08a8117ce01bc04440ff81de023c18d870f01fd059e0b087530d4e027c1ba860708ce057435f86430dd6059a0b0c7530d4e0d340b0809f06ea181c233815d0d7e190c37b81678c5639f20b0c0ef011e0aac9b886a7069a0c1c347801d03fa1a14302882682bb181c951415588ce11ac0b2414d80ce1dba08cc1190be6069cac6412da8f223f41b041198e4e1fd2077c06d044e0464329812d069a0c1c03680ef1a4d04b603681190eaa1b5a08cc2ab03fa0a54088c29f26e103fe26683111dd903d6311872e819346140fe40c7a8c6027a05ac0230d5102c6222881e81530fd4053808f1ae1029e6b8810907ea0a7c05e80c70162029c05a80a9134e1e2494d837306020e92054cd710212031c05a847908e60fd403680bd021a06ec27c80a90a7e528c6698652816b031c6b883f5053e02f40588109014e533408680b5019206ec02384f903b61234070ce93040a4512064c0b5018e35c405e80b10212) (ReplayFast.packedGroup 6 0x1994b02802c8103004400580b5002202043368605006e5812040c6a70d4a0ce2016c06d016e004600a801107ea035c01b80a88023031c01b8419001601b42a38609187e08cc008802d26c202c4059957d01023b22059c28104c63c52058c9b32afa431a024c0491ead00b600580370832151c30482330cda1a9c3328445005a03b406180b125c21f7405940c38a8e01b434c86fb044618440a3818e8163002c09f84ef1362091201bc0b101a6030c00580cf006e104420682ad112e086403881df1b0d033e00580b12b92033c10c80d7ac2a181cb0481548163030c00a80b0819310441de84dd029902c606b868b0162035c00582192c2a117406440d78d4e0f7c345801d048e0322067c0150187033c06180370016034c44b80d707e6019c09f40d78c0a030c01b80d30cf2191406440d38d4a106a067c0c3003a0f8c06786a506a9033e0618037055a002c1f38d86806f1a9c35286850cca00dc067800b04320074097841113ae19b46c340cf806e04bc35386650cd60074311843b0d6217da01bc46b08ce00dc0b240c7875a0002061c06d016f002c59340b580da2c9a056c7e71d3502362ff85fb22bd01d601d8370805745140158c9500ea32fca6b80ad18f60234a2e80b6815b2a0c6628cc12aa101d664a8a83041201b466392d91066230441691f7106a219c41887df0f321a0465a86a100ea30bc69c8e1b079a02b4662955106fa13bc6e98c6c815b01b410b80ad09de40bc46140ad95063254104806d198e02b43998cc8815b2a0c64a82092532096c661957d25e101d65418c95041201b4073898f2afa230c0568dc32bee4a6403a84ef113502b65418cef184100ae8a280b5042202b4054806d0056030c19683590a220e1caa880e9100a3284651867d22c9030e05680b5228a00ac0548a8301ee030c2048fff046a517414283c3094206b428982cf0721030e05a914509de37ca05bc13d0f1100ae8a2806d02fa431c277862f005502d605680a9228a02d463d8489095e4a641b9945d15f240aa05ac217015202dc05a80a9070e01b419688c3218d02de10b902f15f205f205ad2990eea520497240ad853e555a046c29f18f501a6080818b05f9014e01a83ba805733c4aad8ca080430efc61340138f3207445e940099baa002410981fd152a039c0154009801200340dc80210552375402981fc80133754154824f00d2002410c87bb03fa090400980530d761a34277808d0a5202b423c866b02dd02b673982df0b750236120868d06da391c2e686050619014e14982190013014c004405188f23a4c2dd402183fa3754015801305520a0c06b868d00a2023426e81fb031a06243bb80690a5e13c40119229004216dc09381430579023626b81fb031a06243bb86bb0506035c6ea840d0a460f941ee821902862a5c21e87bb057a0cd41f680f101b901460fd818900d23754293840d04321eec0388143057a042c294401380d2137c2938dd52a660aa426f811b03fa01a420682192522004c0f28051028a14a405a85cc80273754a9982a903fa0a0c06b806900260232015c28301ae06e40d9804b08421a7c0fd802b03ea122c26f80c3014206c403587d512ed023626f852880d337540fe828301ae031c20689df00d2039c490829305520d3c10c4069842a02b434f81fd0506035c2108069037e07d40464069842a02b40fd869f016e1a24063840d094a07f495f8dd501a601a42c885bd0b0e0aa41ce827100161afc1de8219244e581c4bb830b0259031e10a80ad0d3e02dc25281fd1baa08e410e806b0dca03cc24585db18f60aa49b382e0816f02b40fe828301ae08546ea851f0a42137c0fd8921069e031a056c1fd0506035c10a8189036a062c0d980d3019e14840568953069a0b9c0a1823f294902b60c4818b042a06d40d980d3019e148405b80ac81bb3f441c240d380d20232067c1fd00d63d741db827f0bca4bfa056c2151baa147c26f80c7015a07ea063c1fd01ce03cc1549367078902b610a81b503d602b205bc1fd0506035c10a8dd5124214ac26f81fb0d7606cc056d2e5011b4cb41544037a956181c0058053254e4844ae880ad011a104c20680370d5208a4385871113161b0c9aa8a6f0e8228f405b824303f902de00e8daf030902b69538017802e1fe201bc6070d9e00dc693408d86ea181c02992a7011a52bc05686b10d5e1a440f740ad815a002c00e8d87246e02dc2a580c702920ed2063c00b018d02de00e942126aa58849d385511bea2922045c109011501e62fc901280030004076802780f20a7c03c80dd26ea01e408f807901ba4dc400e80530c162acc17992a7049e24b420e84310ae2581c12580710c4612544df8afd004e1ac40a882fc80f348b403c40b3820a428203cc0d30a8d0006076922d000101de74f8fab04c63dfa024cf2904c63a3a000c0ed000201240e1878b00010176300822c806317341a7400583523dfa000c54703fa03b407a8ead00620a0c9b8828d1f96000402e80052016002c809860b2352403c0678531200d01767e5821f0016404c7b38f111bc6025440887c5000a402c1d181170f6601dc72b80b2800b0b3c4cc82ae80034dc41468fcb043e4044756800b20263d9c018828302823c446f1809510221f5c0028001201601e402e811502563f3a02ec7c50fae01743d94079a6e23ab41cf83a12002)))) (q (q (ReplayFast.packedGroup 6 0x18bc013400d82120084063800d0dfe1644019400d806e020c084806d015626c400690c7034a238201bc083020e008410b80c7014e019c01e803f07e200dc0228778806f008469b80c7006e029c98e806d0106042408382171a4e34a4369847908e61c04945804102fa1ff446b4041842e137c2de854901921a1439c835d05ed00fe010931d19d900f606380a700424c740418ced1d3500e611086768067005423c400d810600844d8859101560032018c109018e020c03689ed198e2a0c66484f3131e020c4d880c717ae0b7c3a989ec804339cc041847e8023020c98e9384801b01547bf40099802145454240078042002400881fd25aa1e1c003806d22be00340ad8051007211141608ef122b61c4c7d580d10336013c07690110c0243e4171813b0b66227446682c30b9a09743828072801b0084004800722b601440fe8039015e004434695730b9a40448af869900620c6c68c81d317aa2f4c5e2800d041e0004231803301be210c8a14021802207f434695730b9a001c0108031007a41cc1468051022100f60038051202200448af8699049a22e440080011a3e3732018c01103fa173400380279ce6431a010c011000e457c0ad8011000e457c036845908a63d5c02780ec801300243cf806d00220e72004c1fd00a200e40578007002201b48e1915b0b9a4b541618787184a2f3c5258723067e0d941cc80db106a2ff43e7918501fa118cab890f901a20a349e68020800f0044036869900a2001c0fe868d00724b541619573015e1e1c004825f004e2f3c52587230732098496940279a3200fa006c1d300622f52004c00900a207f401c80af00221a34ab982c30b9a001c024806d0d321cf46168c2714a2000413080c10082114c260865c8013001c1308699000e00440fe868d2ae6014401c80af00da173416192d50f0e009c02180091f1600f40248ed1038a03b412f800c804f30945e7833f04c2009a021d2cd007f074c5ea8261006303f41079183265d009e5e78a4b25a60e4a006c4530d3200345e981d317aa1cd45e4400d80da1a641bf88392aa220d441684030f9e0d6c07e86390c6e293c37e809a801300440fe868d2ae6014401c80070092470c036802701da01040048031037206cc00681530a8d00c6025806d0d32024406880cb013a1114050836706b60b4c4544009806235442048009052d00c602183f525f202a2003c0310092004402880470d3201e401f8f6700fe022c7e5863d000201bc1ad91b3116621bc281800680ff014401f8f670a8e01ee0068296807f01e40088051008e00fc8d480ed00f61114b2a883f116a020403f8eac810301b491a81bd036e054a03dc06d00a2020400891c3017601ec028937080f73f9c05d8ead12f2347422681031f9e0d8c03d8fca810302040288fd91ca61e12040c0510a8d01fe024801100a2011c34c825b1f8207f414691b31f9500fe03c8051201e031c07684c7007e004402383bb107e22d402480a3136a00440248051008e1a6432c863b0c7a401c7e5899d0f164dc203cc05107ea01e42fa939080f301e41fa95e480f30144054832320020ff4a13900c80df0eb40248051002201b4432839b0145012602880110092404a028cc3f0061012600888090062394c0088136808f17f403c403183fa004401c804705e200c2023c011007248b402489ed005a03b422b804704b22ae40dd81868093011c01c8011245a03b4046802d00760a0c02483f5077220ec43780510e4e01bc6f1905b10060462037c039002243244018ab880a300e4916860d02450126008922d01da1a34ab982c30b9a01b434c8049136209a4864819b04a2416c39384828093004491680ed011a0a0c0368699080e02a41d485371de61c9ca5382ed1bc5011e0088039245a03b42e6806d0d3200b48af804710fe431c4d880a907523bc429b872720e601fc0af40478022457c91680ed25aa1e1c16185cd05060fd418a883b10de1eb46f190730e4e067c02f84ef20960fd40088d2b00da0864863957f008e104412a9137062e0f5c51a8e3718d100e601c829f00a100e6008804907ea1a64016806f21923f6401c80c701da270c1ad87890c7a0a3482d406f810239ca028c54700a20a349b840518636004496a87870d1a55cc16191c30092020403680c7083e106427783cd00e61e343f289d326e208fc1208e3b00a21554042854d179e1cd41078dcf00de0d8c3b183dd1b7e196a042c31b083e13bc039806d0fca083469a882f1176556c3c680112386155427d83631775020600885cc809301b4024808f0a8d01260088001075a01242e682c3010211cc0368089133a0212044c01100020eb402485cd0586020423c855506363bfc3469573005a044400083ad015200448e1920506c60a7c0088001011a00ec1d6869926ea529c9c8813702b204d2042c08f26e102065eb8bc517ea43945f84049802200b400083ad1916115c8a9813704be0a7c864402d809200b4788404990fe3ca47ab804904b206ec78c403787ea5174054402d9eae372412f829f1e51005e0168017001600dc05483c9027d00de00e800b0cce1d1c008874d01d61d4cafa8037010a297c52c8416806f1d4cafa801d0022002c01b87b72c5e1b3201bc01d011205d420b402d81aa02a45eb80d5025d004600880370179004601b801d00160044302808113ae) (ReplayFast.packedGroup 5 0x39cc036807d0026005403980e303ae00345e74015800207f407382831ce6000c036880b218e3bc4005805f069e0d34ab8803522be404416782f905fe0c141d38241047e017484a86b720e602fc3fb863d10de2074451826d056a450c1a884db22a10046036807d0006226400780010c5a0eb46128a91083e1064b50851f079a20c46068c170fbe21ec0ab84d1097e3112007c06d1132000c27780c7083d00365e98a7f0c5a145492e820b15be22743b1920c800b151c001c29f002e0014006800300461b2451381308007001400b8beb0006019c04380450aa6004400780830032005474084e9024a110c00d4015801a020c00181fd002e005400280110c3a008461a8235119201aa010c08317d618740848021024a058c2468b2a8043020c2749659226606342a292df2b6200aa00cc005002e2fac0018067010e01142a98011021a041c00780830626149c26f84e91d02048402b825f1ed9005e00b800301060054084801108e64a2c0069673021a041c007801925ce188cae487bb0132137c217842d040e498c3bb8a1507490066001810900ce021c02285530efa40ac072810f0b0a070200bc109002a004423c84730006154c041810d020e1c042218788802b003404180032ce60044aba810900da00547ff8c910d56072498780ac800b000c2a9800d010659cc008806d088a1aac084827a8007004408681090106005c00c800313da597400284f904be29da002c44508020382001c00d0006482436585a08007006400880a901da0234084802d00760ee442287c7010603dc3c485d115022f6c00181330009006600b80110152042403682270ea6522433b844508c203b401682fb03f20ee442287c70199005e008810d020e020caba80190212003c006806d0042005430281c90e9a3ffc1ab80eb0046005c0e795ff0475008600880a90212020c23c8e9317ad004604183c8801f00340418021004e02a400893850b56003c0fb4027803200340b882170bde40bc0419673046a515430d87610252003ca9d4021804200342d582170bde020c0308027001f041c0068217205e17bc0418061002a55d430e801902124c7453281710f4a00cc01b80310dda1e5c6918d1b0602003c0bd403180621c5a01bc019021248b42d085530bba582c2c9403382e21e943bd861b1a461b0c36584731196334a018c2f70e4a0e92010c00d00421b2410b85ef0106018495f802780c6156c7bf4021810600cc9c28109100600844f68bd680430034019808300da263c11b80190212020c9c282170bde1e9403283730e6e593c8a2957c801b020c010800d0066009c4d88030806701b401c402781de)) (q (ReplayFast.packedGroup 4 0x36016800300020eb4007802f001a26a42c29556801b00b400080050016003c1158003005e00942558457013e180c07b82530cc201d400680970172267408e400f8006001417985410295003681a85851ee100160018547000a0034001800f02d6484403b400fa422000c006810f187e027a002c005001a043c00181dd02090016002800d1ce61b249bb400d8006001407f8009000648b44ed813f09de003420c81fd048a30fc405400da45a03b4393905b000604fc764862300e21eec12584a903be1bb41419185218e0264006883b10de003c1378093012a00b402680a5045d003e03686350c7a4ec4864400d8dda48b4112806d1bd602642228677099e27b4062854e801301b403e8e73001200343168bd32ab60042004c01d03fa39cc036807d0026000c277800f027e0d3400a8a7f002e0024566401794fe01b403e80031016589cafb8017015e155406281dd0d3a00940e68d9a801301b403e87ef151a47941d88008802f000c40596272bee02bc0628a9301b200944ec85831515005600184ef027e0d3417c834f059e017c00781fd1ce600545e9850f17910056000800309de04fc005808d075a0a0c036807d03565a8433f8831100e005400b893917c9005e27783ad091d005600080030a1e145c62e8ead04ca014c3dc805a801b) (q (ReplayFast.packedGroup 3 0x2453b806d005a000c04680f726e24e441d380751f950026004800503fa0a0c00680010e2a01ec8068f67098a00a2006c00d00060044115800500020eb400789d2801b000c008822b000a003400093711aa21eec007c3450011003600681fd00060044115800501de4dc4130828d17862a0400481ab068a1a044798bd8801b07f40018011059e003c006822b000a002c18d806d1de2004c0009371075a0a3444c8bc32b3631741a2801f088a47b44798be1131e1e4c8ff401381de000c02c401180220034115800500060d1c18383050d6e07f41a78295048202640349374802308ac0019370801f00140058003026d) (ReplayFast.packedGroup 0 0xe0aa4002887f001a00140058001075a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33826 : (runProg 6 (evenMask 217) (s33826,get4 s33826 0) p33826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h84 h86 h88 h94 h96 h104 h106 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R (R Z7258 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4656 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R (R Z5395 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u49 Z2548 49),Z6432,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3725,Z7573,(R u20 Z161 20)⟩,⟨Z1075,(R (R (R Z4942 u22 22) u76 76) u86 86),Z1075,Z1075⟩,⟨Z2003,(R Z5660 u96 96),Z2003,Z2003⟩,⟨(R u63 Z2814 63),(R Z6678 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4024 u106 106),(R Z7723 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5074 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2251,(R Z5841 u106 106),Z2251,Z2251⟩,⟨(R Z3092 u58 58),Z6889,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4300 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5324 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2373,Z6122,Z2373,Z2373⟩,⟨(R u127 Z3260 127),Z7112,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,(R Z7296 u94 94),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4700,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R Z5411 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R Z6483 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u65 Z227 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4973 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2108,(R Z5722 u96 96),Z2108,Z2108⟩,⟨(R (R Z2884 u24 24) u40 40),Z6742,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4096 u76 76) u106 106),(R (R Z7752 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1397,Z5105,Z1397,Z1397⟩,⟨Z2274,Z5962,Z2274,Z2274⟩,⟨(R u63 Z3136 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z688,Z4410,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5343 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2401,Z6188,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7358,(R u1 Z45 1)⟩,⟨Z961,(R (R Z4752 u22 22) u86 86),Z961,Z961⟩,⟨Z1922,(R Z5532 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2727 113),Z6548,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z277,Z3829,Z7665,Z277⟩,⟨Z1274,(R (R Z5009 u76 76) u96 96),Z1274,Z1274⟩,⟨Z2147,(R Z5754 u106 106),Z2147,Z2147⟩,⟨(R u122 Z2992 122),(R (R Z6786 u40 40) u104 104),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z485,(R Z4164 u106 106),(R (R Z7799 u40 40) u104 104),Z485⟩,⟨Z1413,(R Z5150 u106 106),Z1413,Z1413⟩,⟨Z2331,(R (R Z6003 u40 40) u104 104),Z2331,Z2331⟩,⟨(R Z3199 u58 58),(R (R Z6994 u40 40) u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z718 u94 94),Z4510,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1751,(R (R Z5362 u22 22) u86 86),Z1751,Z1751⟩,⟨(R Z2501 u104 104),Z6214,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3373,(R (R Z7181 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R Z7436 u94 94),(R u65 Z115 65)⟩,⟨(R u20 Z986 20),(R Z4885 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1958,Z5577,Z1958,Z1958⟩,⟨(R Z2779 u22 22),(R (R Z6631 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R Z7693 u94 94),(R u15 Z320 15)⟩,⟨Z1302,(R (R Z5037 u76 76) u106 106),Z1302,Z1302⟩,⟨Z2225,Z5792,Z2225,Z2225⟩,⟨(R u63 Z3024 63),Z6844,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4270 u22 22) u86 86) u96 96),Z7833,(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R Z5177 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2354,Z6052,Z2354,Z2354⟩,⟨(R u63 Z3238 63),Z7041,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4592,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,(R (R Z5378 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u113 Z2528 113),Z6276,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,(R Z7235 u116 116),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3512,Z7270,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R Z4664 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1838,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2574 113),Z6456,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R (R Z7585 u94 94) u116 116),(R Z189 u76 76)⟩,⟨(R Z1153 u24 24),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z5668,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),Z6714,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4040,Z7733,(R u88 Z391 88)⟩,⟨Z1377,(R (R Z5078 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2255,(R Z5846 u106 106),Z2255,Z2255⟩,⟨(R Z3097 u58 58),Z6901,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4306 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5330 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2382,Z6136,Z2382,Z2382⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7333,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4712,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,(R (R Z5415 u22 22) u86 86),Z1894,Z1894⟩,⟨Z2658,(R Z6504 u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z238 65),Z3767,(R (R Z7640 u94 94) u116 116),(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4981 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2125,(R (R Z5733 u96 96) u106 106),Z2125,Z2125⟩,⟨(R (R Z2906 u104 104) u116 116),Z6752,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4106 u76 76),Z7759,(R u65 Z450 65)⟩,⟨Z1401,Z5129,Z1401,Z1401⟩,⟨(R (R Z2291 u76 76) u106 106),Z5978,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,Z4440,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5349 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6196,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u96 96),(R (R Z7154 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R (R Z7379 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R Z965 u84 84),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1930,(R Z5544 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z6564,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z288,Z3854,(R (R Z7671 u40 40) u104 104),Z288⟩,⟨Z1285,(R Z5015 u76 76),Z1285,Z1285⟩,⟨(R Z2157 u58 58),Z5759,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z3004 122),(R (R Z6822 u40 40) u104 104),(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4174,Z7808,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5155,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2341,Z6008,Z2341,Z2341⟩,⟨(R u122 Z3209 122),Z6999,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4538 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u104 104),(R Z6222 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3392,(R Z7191 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R (R Z7446 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4911 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1968,(R Z5604 u96 96),Z1968,Z1968⟩,⟨Z2790,(R (R Z6636 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z335 79),Z3884,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z335 79)⟩,⟨(R u122 Z1318 122),(R (R Z5041 u76 76) u106 106),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2238,(R Z5800 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3049 127),(R Z6853 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z577,(R (R Z4276 u22 22) u86 86),(R Z7843 u116 116),Z577⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨Z2359,Z6068,Z2359,Z2359⟩,⟨(R u127 Z3248 127),Z7047,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4608,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z5382 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2532 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7243 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R (R (R Z7275 u40 40) u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4676,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1853,(R (R Z5403 u22 22) u86 86),Z1853,Z1853⟩,⟨Z2594,(R (R Z6466 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3741,(R (R Z7613 u40 40) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,Z5706,Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6726,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,(R Z4068 u76 76),(R (R Z7741 u40 40) u104 104),Z406⟩,⟨Z1388,(R (R Z5082 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2259,Z5853,Z2259,Z2259⟩,⟨(R u122 Z3109 122),(R (R Z6910 u40 40) u104 104),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4336,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R Z5334 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2389,Z6148,Z2389,Z2389⟩,⟨(R u63 Z3269 63),(R (R Z7125 u94 94) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7343 u94 94),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4726,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1901,Z5509,Z1901,Z1901⟩,⟨(R u20 Z2667 20),(R Z6516 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z262,Z3794,(R (R Z7645 u40 40) u104 104),Z262⟩,⟨Z1251,(R (R Z4991 u76 76) u96 96),Z1251,Z1251⟩,⟨(R Z2134 u106 106),(R Z5741 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6760,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z471,(R (R Z4126 u22 22) u86 86),Z7764,Z471⟩,⟨(R u20 Z1405 20),Z5136,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2300,(R Z5986 u94 94),Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6980,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,Z4464,Z697,Z697⟩,⟨Z1729,(R (R Z5354 u22 22) u86 86),Z1729,Z1729⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6204,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7160 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7388,(R u65 Z69 65)⟩,⟨(R u20 Z972 20),(R (R Z4798 u22 22) u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1934,Z5554,Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z6580,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3862,(R Z7679 u116 116),(R Z297 u86 86)⟩,⟨Z1289,(R Z5021 u76 76),Z1289,Z1289⟩,⟨Z2211,(R Z5772 u106 106),Z2211,Z2211⟩,⟨(R u122 Z3013 122),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4186,(R (R (R Z7820 u40 40) u104 104) u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1447,Z5164,Z1447,Z1447⟩,⟨Z2345,Z6016,Z2345,Z2345⟩,⟨Z3217,Z7014,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z4556,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1783,Z1783⟩,⟨(R u49 Z2514 49),Z6248,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,Z7222,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R (R Z7470 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R Z4916 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1972 u104 104),(R Z5618 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2800,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u79 Z344 79),(R Z3976 u76 76),(R Z7710 u94 94),(R u79 Z344 79)⟩,⟨(R u122 Z1329 122),(R Z5046 u76 76),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2243,Z5811,Z2243,Z2243⟩,⟨(R u127 Z3057 127),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z585,(R (R Z4284 u22 22) u86 86),Z585,Z585⟩,⟨Z1506,Z5192,Z1506,Z1506⟩,⟨Z2363,Z6084,Z2363,Z2363⟩,⟨(R u127 Z3252 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4624 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R (R Z5386 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u113 Z2536 113),(R Z6408 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,Z7248,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7283,(R u65 Z24 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4688,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5407 u22 22) u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2610 49),Z6474,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,Z7619,(R u1 Z213 1)⟩,⟨Z1168,(R (R Z4968 u76 76) u96 96),Z1168,Z1168⟩,⟨Z2096,(R Z5715 u96 96),Z2096,Z2096⟩,⟨Z2859,Z6736,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),(R Z4084 u76 76),Z7746,(R u1 Z426 1)⟩,⟨Z1393,(R (R Z5086 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2263,Z5918,Z2263,Z2263⟩,⟨(R Z3122 u116 116),(R (R Z6925 u40 40) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z669,Z4356,Z669,Z669⟩,⟨(R Z1631 u24 24),(R (R Z5338 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2396 u106 106),Z6174,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3273 63),Z7132,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R (R Z7350 u94 94) u116 116),(R u1 Z41 1)⟩,⟨Z917,(R Z4742 u76 76),Z917,Z917⟩,⟨Z1917,(R Z5514 u106 106),Z1917,Z1917⟩,⟨(R u49 Z2705 49),Z6540,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3817,(R Z7649 u116 116),(R Z271 u22 22)⟩,⟨Z1262,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1262,Z1262⟩,⟨Z2140,(R Z5750 u96 96),Z2140,Z2140⟩,⟨(R u113 Z2953 113),Z6774,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z480,Z4152,(R Z7788 u116 116),Z480⟩,⟨(R u20 Z1409 20),(R Z5144 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2326,Z5994,Z2326,Z2326⟩,⟨Z3175,(R Z6987 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z708,Z4492,Z708,Z708⟩,⟨Z1735,(R (R Z5358 u22 22) u86 86),Z1735,Z1735⟩,⟨(R Z2478 u40 40),(R (R Z6208 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,Z7165,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z7423 u94 94),Z88⟩,⟨(R u20 Z979 20),(R Z4857 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1944,(R Z5567 u106 106),Z1944,Z1944⟩,⟨Z2774,Z6596,Z2774,Z2774⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7689 u94 94),(R u15 Z308 15)⟩,⟨Z1294,(R Z5027 u76 76),Z1294,Z1294⟩,⟨Z2218,Z5779,Z2218,Z2218⟩,⟨(R u122 (R Z3017 u106 106) 122),Z6839,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4262 u22 22) u86 86),(R (R Z7825 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1490,(R Z5172 u106 106),Z1490,Z1490⟩,⟨Z2350,Z6032,Z2350,Z2350⟩,⟨(R u63 Z3233 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4576,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,(R (R Z5374 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R (R Z7231 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3718,Z7479,(R u20 Z149 20)⟩,⟨(R Z1070 u86 86),(R (R (R Z4938 u22 22) u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1976 u104 104),(R Z5634 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2804 u86 86),Z6655,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z354,Z4000,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z354⟩,⟨Z1341,(R Z5052 u76 76),Z1341,Z1341⟩,⟨Z2247,Z5828,Z2247,Z2247⟩,⟨Z3068,Z6874,Z3068,Z3068⟩⟩,⟨⟨Z589,(R (R Z4292 u22 22) u86 86),Z589,Z589⟩,⟨Z1513,(R (R Z5318 u22 22) u86 86),Z1513,Z1513⟩,⟨Z2367,Z6096,Z2367,Z2367⟩,⟨(R u127 Z3256 127),Z7102,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4640,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1821,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z6420,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7252,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7260,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z4658 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,(R (R Z5396 u22 22) u86 86),Z1832,Z1832⟩,⟨(R u49 Z2551 49),(R Z6438 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z174,Z3726,(R Z7575 u116 116),Z174⟩,⟨Z1129,(R (R (R Z4943 u22 22) u76 76) u86 86),Z1129,Z1129⟩,⟨Z2015,(R Z5661 u96 96),Z2015,Z2015⟩,⟨(R u63 Z2815 63),(R Z6690 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4028,(R (R Z7724 u94 94) u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R (R Z5075 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2252,(R Z5842 u106 106),Z2252,Z2252⟩,⟨(R Z3094 u58 58),Z6891,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4302 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5325 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2376,Z6124,Z2376,Z2376⟩,⟨(R u127 Z3261 127),Z7113,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R (R Z7300 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4706,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,(R (R Z5412 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2636 113),(R Z6494 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R Z7637 u94 94),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4975 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2109,(R Z5723 u96 96),Z2109,Z2109⟩,⟨(R (R Z2885 u24 24) u40 40),Z6743,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),Z7755,(R u65 Z446 65)⟩,⟨Z1398,(R Z5108 u106 106),Z1398,Z1398⟩,⟨Z2276,Z5964,Z2276,Z2276⟩,⟨(R u63 Z3137 63),(R Z6971 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6190 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z7359 u116 116),(R u65 Z62 65)⟩,⟨Z962,(R (R Z4787 u22 22) u86 86),Z962,Z962⟩,⟨Z1923,(R Z5533 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6552,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z282,Z3830,(R (R Z7668 u40 40) u104 104),Z282⟩,⟨Z1280,(R (R Z5010 u76 76) u96 96),Z1280,Z1280⟩,⟨Z2149,Z5755,Z2149,Z2149⟩,⟨(R u122 Z2995 122),(R (R Z6811 u40 40) u104 104),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z491,Z4168,(R (R (R Z7800 u40 40) u104 104) u116 116),Z491⟩,⟨(R u20 Z1414 20),Z5152,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2338,(R (R Z6004 u40 40) u104 104),Z2338,Z2338⟩,⟨(R Z3200 u58 58),Z6995,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z719,(R Z4520 u96 96),Z719,Z719⟩,⟨(R Z1759 u106 106),(R (R (R Z5363 u22 22) u86 86) u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2502 u104 104),Z6216,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3375,Z7183,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1959,Z5589,Z1959,Z1959⟩,⟨Z2781,(R (R Z6632 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R (R Z7694 u94 94) u116 116),(R u79 Z328 79)⟩,⟨Z1305,(R (R Z5038 u76 76) u106 106),Z1305,Z1305⟩,⟨Z2230,(R Z5796 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z6845 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4271 u22 22) u86 86) u96 96),Z7835,(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z5178,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2355,Z6056,Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R Z7042 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4596 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,(R (R Z5379 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2529 113),Z6280,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7236,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3515,(R (R Z7272 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z4666 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1840 u40 40),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6460,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R (R Z7590 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R Z1154 u24 24),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5679,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),Z6715,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4052 u76 76),(R (R Z7734 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1381,(R (R Z5079 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2256,(R Z5848 u106 106),Z2256,Z2256⟩,⟨(R u122 Z3100 122),Z6905,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4308 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5331 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2383,(R (R Z6143 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u63 Z3266 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7336 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z864,Z4714,Z864,Z864⟩,⟨Z1896,(R (R Z5416 u22 22) u86 86),Z1896,Z1896⟩,⟨Z2664,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R Z7641 u94 94),(R u65 Z239 65)⟩,⟨Z1235,(R Z4982 u76 76),Z1235,Z1235⟩,⟨(R Z2130 u106 106),(R (R Z5734 u96 96) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,(R Z6753 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u76 76),(R Z7760 u116 116),(R u65 Z452 65)⟩,⟨(R u20 Z1402 20),(R Z5131 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5980,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),Z6977,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,(R Z4444 u106 106),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5350 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6198,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z4795 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z5545,Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z6572,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3858,Z7673,(R Z294 u86 86)⟩,⟨Z1286,(R Z5017 u76 76),Z1286,Z1286⟩,⟨(R Z2159 u58 58),(R Z5768 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3006 122),Z6824,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4176,Z7813,(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5158 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2342,Z6010,Z2342,Z2342⟩,⟨Z3211,(R (R Z7009 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u94 94),(R Z4542 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1763 u106 106),(R (R (R Z5367 u22 22) u86 86) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2509 49),(R Z6223 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R (R Z7195 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,Z7448,(R u65 Z127 65)⟩,⟨Z1023,(R Z4912 u76 76),Z1023,Z1023⟩,⟨Z1969,(R Z5606 u96 96),Z1969,Z1969⟩,⟨Z2791,(R (R Z6639 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R Z7706 u94 94),(R u79 Z340 79)⟩,⟨Z1322,(R Z5042 u76 76),Z1322,Z1322⟩,⟨Z2240,Z5803,Z2240,Z2240⟩,⟨(R u127 Z3050 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z579,(R (R Z4278 u22 22) u86 86),Z7844,Z579⟩,⟨Z1501,Z5189,Z1501,Z1501⟩,⟨Z2360,(R (R Z6075 u40 40) u104 104),Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z7048,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4612,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2533 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7244 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R (R Z7276 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4678,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1859,(R (R Z5404 u22 22) u86 86),Z1859,Z1859⟩,⟨(R u49 Z2596 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z194,Z3745,(R (R Z7614 u40 40) u104 104),Z194⟩,⟨(R u88 Z1161 88),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2086,Z5707,Z2086,Z2086⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4072 u76 76),Z7742,(R u1 Z408 1)⟩,⟨Z1389,(R (R Z5083 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2260,Z5858,Z2260,Z2260⟩,⟨(R u122 Z3110 122),(R Z6914 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4344 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R (R Z5335 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2390,Z6156,Z2390,Z2390⟩,⟨(R u63 Z3270 63),(R Z7126 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7345 u94 94),(R u1 Z38 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4735 u22 22) u76 76) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1906,(R Z5510 u96 96),Z1906,Z1906⟩,⟨Z2668,(R Z6520 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z268 u22 22),Z3810,Z7646,(R Z268 u22 22)⟩,⟨Z1254,(R Z4997 u76 76),Z1254,Z1254⟩,⟨Z2135,(R Z5743 u96 96),Z2135,Z2135⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6762,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z472,Z4140,(R Z7766 u116 116),Z472⟩,⟨Z1406,(R Z5139 u96 96),Z1406,Z1406⟩,⟨Z2316,(R Z5988 u94 94),Z2316,Z2316⟩,⟨(R u127 Z3164 127),(R Z6982 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,(R Z4470 u96 96),Z702,Z702⟩,⟨Z1730,(R (R Z5355 u22 22) u86 86),Z1730,Z1730⟩,⟨(R Z2475 u40 40),(R (R Z6205 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,Z7161,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7389 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R Z4827 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1941,Z5555,Z1941,Z1941⟩,⟨Z2750,Z6584,Z2750,Z2750⟩⟩,⟨⟨(R Z298 u86 86),Z3863,Z7680,(R Z298 u86 86)⟩,⟨Z1290,(R (R Z5022 u76 76) u106 106),Z1290,Z1290⟩,⟨Z2212,(R Z5773 u106 106),Z2212,Z2212⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6834 u94 94),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨Z512,Z4188,(R (R Z7821 u40 40) u104 104),Z512⟩,⟨Z1452,(R Z5165 u106 106),Z1452,Z1452⟩,⟨Z2347,(R Z6018 u116 116),Z2347,Z2347⟩,⟨(R u122 Z3220 122),(R (R Z7017 u40 40) u104 104),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4562 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1786,Z1786⟩,⟨(R u49 Z2515 49),Z6256,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z7227 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R (R (R Z7471 u40 40) u104 104) u116 116),Z139⟩,⟨Z1063,(R Z4917 u76 76),Z1063,Z1063⟩,⟨(R Z1973 u104 104),Z5621,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2801 u86 86),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3980,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z346 79)⟩,⟨(R u122 Z1330 122),(R Z5047 u76 76),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2244,Z5812,Z2244,Z2244⟩,⟨(R u127 Z3061 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,(R (R (R Z4286 u22 22) u86 86) u106 106),Z586,Z586⟩,⟨Z1507,(R (R Z5313 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2364,Z6088,Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z7062,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4628,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R (R Z5387 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,Z7249,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7284 u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4694,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1868 u116 116),(R (R Z5408 u22 22) u86 86),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2632 113),Z6476,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7623,(R u65 Z221 65)⟩,⟨Z1181,(R Z4969 u76 76),Z1181,Z1181⟩,⟨Z2104,(R (R Z5718 u96 96) u106 106),Z2104,Z2104⟩,⟨(R Z2880 u40 40),(R Z6737 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4086 u76 76),(R (R Z7749 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5087 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2264,Z5956,Z2264,Z2264⟩,⟨Z3124,(R Z6929 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨Z1659,(R (R Z5339 u22 22) u86 86),Z1659,Z1659⟩,⟨(R Z2397 u106 106),Z6182,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3274 63),Z7133,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7351 u94 94),(R u1 Z42 1)⟩,⟨(R u20 Z922 20),(R Z4743 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1918,Z5519,Z1918,Z1918⟩,⟨(R u49 Z2706 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3823,Z7650,(R Z272 u22 22)⟩,⟨Z1264,(R (R Z5006 u76 76) u96 96),Z1264,Z1264⟩,⟨Z2141,(R Z5751 u96 96),Z2141,Z2141⟩,⟨(R u113 Z2955 113),Z6775,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z482,Z4156,(R Z7791 u116 116),Z482⟩,⟨Z1410,(R Z5145 u96 96),Z1410,Z1410⟩,⟨Z2327,Z5996,Z2327,Z2327⟩,⟨Z3177,(R (R Z6989 u94 94) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z710,Z4496,Z710,Z710⟩,⟨Z1736,(R (R Z5359 u22 22) u86 86),Z1736,Z1736⟩,⟨(R Z2479 u40 40),Z6210,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3335,(R Z7167 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R (R Z7427 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z980 20),Z4859,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1955,(R Z5568 u106 106),Z1955,Z1955⟩,⟨(R Z2776 u22 22),(R (R Z6603 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u15 Z309 15)⟩,⟨Z1296,(R Z5031 u76 76),Z1296,Z1296⟩,⟨Z2219,Z5782,Z2219,Z2219⟩,⟨Z3018,(R (R Z6841 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4264 u22 22) u86 86),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u79 Z550 79)⟩,⟨Z1491,(R Z5173 u106 106),Z1491,Z1491⟩,⟨Z2351,Z6034,Z2351,Z2351⟩,⟨(R u63 Z3234 63),Z7027,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4578,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1791,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2525 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,Z7232,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3719,(R Z7567 u94 94),(R u20 Z158 20)⟩,⟨(R Z1071 u86 86),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,Z5648,Z1977,Z1977⟩,⟨(R Z2805 u86 86),Z6656,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z364,Z4004,(R (R (R Z7716 u40 40) u94 94) u104 104),Z364⟩,⟨Z1364,(R Z5053 u76 76),Z1364,Z1364⟩,⟨Z2248,(R Z5838 u106 106),Z2248,Z2248⟩,⟨Z3071,(R Z6875 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z590,(R (R Z4294 u22 22) u86 86),Z590,Z590⟩,⟨Z1516,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨Z2368,Z6102,Z2368,Z2368⟩,⟨(R u127 Z3257 127),(R Z7107 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4650 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1822,(R (R Z5391 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u49 Z2544 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z7253,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R Z7262 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R Z4660 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1833,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1833,Z1833⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6452 u94 94),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨Z180,Z3729,(R (R (R Z7581 u40 40) u94 94) u104 104),Z180⟩,⟨Z1141,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1141,Z1141⟩,⟨(R Z2024 u104 104),(R Z5665 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),(R Z6702 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4032,(R Z7725 u94 94),(R u88 Z382 88)⟩,⟨Z1375,(R (R Z5076 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2253,(R Z5843 u106 106),Z2253,Z2253⟩,⟨(R Z3095 u58 58),(R (R Z6894 u40 40) u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4303 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5328 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2377,(R Z6128 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3263 127),Z7114,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7325 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4708,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1892,(R (R Z5413 u22 22) u86 86),Z1892,Z1892⟩,⟨(R Z2645 u116 116),(R Z6496 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7638 u94 94),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4977 u76 76),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2121,(R Z5724 u96 96),Z2121,Z2121⟩,⟨(R u88 Z2889 88),Z6744,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R Z7756 u116 116),(R u65 Z447 65)⟩,⟨(R u20 Z1399 20),Z5112,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2285,Z5968,Z2285,Z2285⟩,⟨(R u63 Z3140 63),Z6972,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R Z4428 u96 96),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5346 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6192 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7365,(R u65 Z63 65)⟩,⟨Z963,(R (R (R Z4788 u22 22) u86 86) u96 96),Z963,Z963⟩,⟨Z1924,(R (R Z5535 u96 96) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2732 113),Z6556,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z284,Z3831,(R (R Z7669 u40 40) u104 104),Z284⟩,⟨Z1282,(R Z5012 u76 76),Z1282,Z1282⟩,⟨Z2151,Z5757,Z2151,Z2151⟩,⟨(R u122 Z2998 122),(R Z6818 u94 94),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z502,Z4170,(R (R Z7801 u40 40) u104 104),Z502⟩,⟨Z1424,Z5153,Z1424,Z1424⟩,⟨Z2339,Z6006,Z2339,Z2339⟩,⟨Z3201,Z6996,Z3201,Z3201⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4526 u96 96) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1760 u106 106),(R (R (R Z5364 u22 22) u86 86) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2503,Z6218,Z2503,Z2503⟩,⟨Z3378,Z7184,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R (R Z7441 u94 94) u116 116),(R u65 Z117 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4909 u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1960,(R Z5598 u96 96),Z1960,Z1960⟩,⟨Z2782,(R (R Z6634 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z331 79),Z3882,(R Z7695 u94 94),(R u79 Z331 79)⟩,⟨Z1316,(R (R Z5039 u76 76) u106 106),Z1316,Z1316⟩,⟨Z2236,(R Z5797 u106 106),Z2236,Z2236⟩,⟨(R u63 Z3037 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7837 u116 116),(R Z562 u76 76)⟩,⟨(R Z1496 u94 94),Z5179,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2357,(R Z6060 u94 94),Z2357,Z2357⟩,⟨(R u63 Z3244 63),Z7043,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4600,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1800,(R (R Z5380 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u113 Z2530 113),(R Z6283 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R Z7238 u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R Z7273 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z4668 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1846,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1846,Z1846⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6462,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3738,Z7593,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,(R Z5692 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z6720 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7736,(R u88 Z396 88)⟩,⟨Z1382,(R (R Z5080 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2257,(R Z5849 u106 106),Z2257,Z2257⟩,⟨(R u122 Z3101 122),Z6907,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4310 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1618,(R (R Z5332 u22 22) u86 86),Z1618,Z1618⟩,⟨Z2384,(R (R Z6144 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R Z7122 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7338,Z35⟩,⟨(R Z889 u22 22),Z4716,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1899,(R (R Z5417 u22 22) u86 86),Z1899,Z1899⟩,⟨(R u20 Z2665 20),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z244,Z3773,Z7643,Z244⟩,⟨Z1239,(R Z4987 u76 76),Z1239,Z1239⟩,⟨(R Z2131 u106 106),(R (R Z5736 u96 96) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R Z4112 u76 76),Z7761,Z459⟩,⟨(R u20 Z1403 20),Z5134,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2293 u76 76),Z5982,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3154 127),Z6978,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z4452,Z695,Z695⟩,⟨Z1712,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6200,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R Z7156 u40 40) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R (R Z7381 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z4796 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1932,(R Z5552 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z295,Z3860,Z7674,Z295⟩,⟨Z1287,(R Z5019 u76 76),Z1287,Z1287⟩,⟨Z2189,(R Z5769 u106 106),Z2189,Z2189⟩,⟨(R u122 Z3009 122),Z6825,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4178,(R (R Z7818 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5160,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2343,Z6012,Z2343,Z2343⟩,⟨(R u122 Z3214 122),Z7011,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4548 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2510 49),Z6226,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R Z7216 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,Z7449,(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),(R Z4913 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1970,Z5608,Z1970,Z1970⟩,⟨Z2793,(R (R Z6640 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u79 Z341 79),Z3886,(R Z7707 u94 94),(R u79 Z341 79)⟩,⟨(R u122 Z1323 122),(R Z5043 u76 76),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R (R Z6864 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z580,(R (R Z4280 u22 22) u86 86),Z580,Z580⟩,⟨Z1503,Z5190,Z1503,Z1503⟩,⟨Z2361,(R (R Z6076 u40 40) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3250 127),Z7049,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4616,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,(R (R Z5384 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u113 Z2534 113),(R Z6338 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R (R Z7245 u94 94) u116 116),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7278,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4680,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5405 u22 22) u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2597 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z4966 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2087,(R Z5708 u96 96),Z2087,Z2087⟩,⟨(R u127 Z2850 127),(R Z6728 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4076 u76 76),Z7743,(R u1 Z414 1)⟩,⟨Z1390,(R (R Z5084 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2261,Z5865,Z2261,Z2261⟩,⟨(R u122 Z3113 122),Z6915,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4348,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,(R (R Z5336 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2394,(R Z6158 u116 116),Z2394,Z2394⟩,⟨(R u63 Z3271 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),(R Z4738 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1907,Z5511,Z1907,Z1907⟩,⟨Z2700,(R (R Z6522 u94 94) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z269,Z3813,Z7647,Z269⟩,⟨Z1259,(R (R Z5002 u76 76) u96 96),Z1259,Z1259⟩,⟨Z2137,(R Z5748 u96 96),Z2137,Z2137⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6768 u94 94),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z475,Z4142,(R (R Z7777 u40 40) u104 104),Z475⟩,⟨Z1407,(R (R Z5141 u96 96) u106 106),Z1407,Z1407⟩,⟨Z2318,Z5990,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z6984 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,Z4480,Z704,Z704⟩,⟨Z1733,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1733,Z1733⟩,⟨(R Z2476 u40 40),(R (R Z6206 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3326,Z7163,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R Z7392 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z974 20),Z4836,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1942,(R Z5559 u106 106),Z1942,Z1942⟩,⟨Z2753,Z6588,Z2753,Z2753⟩⟩,⟨⟨(R Z299 u86 86),Z3864,(R Z7682 u116 116),(R Z299 u86 86)⟩,⟨Z1291,(R Z5023 u76 76),Z1291,Z1291⟩,⟨Z2214,Z5775,Z2214,Z2214⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6835 u94 94),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4254 u22 22) u86 86),(R (R Z7823 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1455,Z5167,Z1455,Z1455⟩,⟨Z2348,(R Z6019 u116 116),Z2348,Z2348⟩,⟨(R Z3227 u94 94),(R (R Z7018 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4564 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1787,Z1787⟩,⟨(R u49 Z2516 49),Z6260,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3417,Z7228,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R (R Z7472 u40 40) u104 104),Z141⟩,⟨Z1064,(R Z4920 u76 76),Z1064,Z1064⟩,⟨(R Z1974 u104 104),Z5623,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2802 u86 86),(R (R Z6647 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z349,(R (R Z3986 u22 22) u86 86),(R (R (R Z7713 u40 40) u94 94) u104 104),Z349⟩,⟨(R u122 Z1334 122),(R Z5050 u76 76),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2245,Z5814,Z2245,Z2245⟩,⟨(R u127 Z3062 127),Z6870,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z587,(R (R (R Z4288 u22 22) u86 86) u106 106),Z587,Z587⟩,⟨Z1510,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1510,Z1510⟩,⟨Z2365,(R Z6090 u116 116),Z2365,Z2365⟩,⟨(R u127 Z3254 127),(R Z7065 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4632,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,(R (R Z5388 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u113 Z2538 113),Z6412,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R Z7250 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R Z7287 u116 116),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4696,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5409 u22 22) u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z6480,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z7633 u94 94),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R Z4970 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2105,(R Z5720 u96 96),Z2105,Z2105⟩,⟨(R (R Z2882 u24 24) u40 40),Z6738,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4088 u76 76),(R (R Z7750 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1395,Z5102,Z1395,Z1395⟩,⟨Z2266,Z5958,Z2266,Z2266⟩,⟨(R u63 Z3127 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,(R Z4378 u96 96),Z676,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2399 u106 106),Z6184,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3291 127),(R Z7134 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R Z7355 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z943,(R Z4747 u76 76),Z943,Z943⟩,⟨Z1919,(R Z5521 u96 96),Z1919,Z1919⟩,⟨(R u49 Z2707 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3826,(R (R Z7653 u40 40) u104 104),(R Z273 u22 22)⟩,⟨Z1265,(R (R Z5007 u76 76) u96 96),Z1265,Z1265⟩,⟨Z2143,(R Z5752 u96 96),Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6777,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z483,Z4160,(R (R Z7797 u40 40) u104 104),Z483⟩,⟨(R u20 Z1411 20),(R Z5146 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2329,Z5998,Z2329,Z2329⟩,⟨Z3197,(R Z6990 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z712,Z4500,Z712,Z712⟩,⟨Z1737,(R (R Z5360 u22 22) u86 86),Z1737,Z1737⟩,⟨Z2492,Z6211,Z2492,Z2492⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,Z7429,(R u1 Z92 1)⟩,⟨(R u20 Z984 20),(R Z4861 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1956,(R Z5569 u106 106),Z1956,Z1956⟩,⟨(R Z2777 u22 22),(R (R Z6604 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,(R Z7691 u94 94),(R u15 Z315 15)⟩,⟨Z1299,(R Z5032 u76 76),Z1299,Z1299⟩,⟨Z2223,Z5784,Z2223,Z2223⟩,⟨(R u63 Z3019 63),Z6842,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4266 u22 22) u86 86),(R (R Z7828 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1492,(R Z5174 u106 106),Z1492,Z1492⟩,⟨Z2352,Z6036,Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z7032,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4582,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,(R (R Z5376 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,Z7233,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3722,Z7568,Z159⟩,⟨(R Z1072 u86 86),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5654 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,(R Z6662 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4016,(R Z7718 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R Z5054 u76 76),Z1366,Z1366⟩,⟨Z2249,(R Z5839 u106 106),Z2249,Z2249⟩,⟨Z3079,(R Z6878 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z591,(R (R Z4296 u22 22) u86 86),Z591,Z591⟩,⟨Z1519,(R (R Z5321 u22 22) u86 86),Z1519,Z1519⟩,⟨Z2370,Z6104,Z2370,Z2370⟩,⟨(R u127 Z3258 127),Z7108,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,(R Z4652 u106 106),Z758,Z758⟩,⟨Z1826,(R (R Z5393 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u49 Z2545 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z7254 u116 116),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R (R Z7265 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R Z4662 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2573 113),Z6454,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3733,(R Z7583 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1142,Z1142⟩,⟨(R Z2025 u104 104),Z5667,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4036,(R (R Z7730 u94 94) u116 116),(R u88 Z385 88)⟩,⟨Z1376,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1376,Z1376⟩,⟨Z2254,(R Z5844 u106 106),Z2254,Z2254⟩,⟨Z3096,Z6896,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4304 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2378,Z6132,Z2378,Z2378⟩,⟨Z3264,(R Z7115 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R Z7332 u94 94),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4710,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1893,(R (R Z5414 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u20 Z2654 20),(R Z6500 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R Z7639 u94 94),(R u65 Z237 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4980 u76 76) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2122,(R (R Z5732 u96 96) u106 106),Z2122,Z2122⟩,⟨(R u88 Z2900 88),(R Z6745 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u76 76),Z7757,(R u65 Z449 65)⟩,⟨Z1400,(R Z5120 u106 106),Z1400,Z1400⟩,⟨(R (R Z2290 u76 76) u106 106),Z5970,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),Z6974,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,Z4436,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5348 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6194,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R (R Z7378 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z4789 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,(R Z5540 u96 96),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R Z6558 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z286,Z3832,(R (R (R Z7670 u40 40) u104 104) u116 116),Z286⟩,⟨Z1283,(R (R Z5014 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2154,Z5758,Z2154,Z2154⟩,⟨(R u122 Z3002 122),Z6819,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z506 u76 76),Z4172,Z7804,(R Z506 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5154,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2340,Z6007,Z2340,Z2340⟩,⟨(R u122 Z3208 122),Z6997,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4534 u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1761,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1761,Z1761⟩,⟨(R Z2504 u104 104),Z6220,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3380,Z7186,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7442 u94 94),(R u65 Z118 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4910 u76 76) u96 96),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1967,(R Z5599 u96 96),Z1967,Z1967⟩,⟨Z2787,(R (R Z6635 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z334 79),Z3883,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u79 Z334 79)⟩,⟨Z1317,(R (R Z5040 u76 76) u106 106),Z1317,Z1317⟩,⟨Z2237,(R Z5798 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3045 127),Z6851,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z568,(R (R Z4274 u22 22) u86 86),Z7838,Z568⟩,⟨(R Z1497 u94 94),Z5183,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2358,Z6064,Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R Z7046 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4604,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R (R Z5381 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2531 113),Z6288,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R (R (R Z7241 u40 40) u94 94) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z7274 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4672 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1848,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2577 113),Z6464,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,(R (R Z7605 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R (R Z6724 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7738 u116 116),(R Z401 u104 104)⟩,⟨Z1387,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1387,Z1387⟩,⟨Z2258,(R Z5850 u106 106),Z2258,Z2258⟩,⟨Z3107,Z6909,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z656 79),Z4320,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1619,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1619,Z1619⟩,⟨Z2388,Z6147,Z2388,Z2388⟩,⟨(R u63 Z3268 63),(R Z7123 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7341,(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4724,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1900,Z5464,Z1900,Z1900⟩,⟨(R u20 Z2666 20),(R Z6512 u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z247,Z3774,Z7644,Z247⟩,⟨Z1242,(R Z4989 u76 76),Z1242,Z1242⟩,⟨(R Z2133 u106 106),(R Z5739 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6759,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z465,(R Z4116 u76 76),(R Z7763 u116 116),Z465⟩,⟨Z1404,Z5135,Z1404,Z1404⟩,⟨(R (R Z2294 u76 76) u106 106),Z5984,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R Z6979 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,Z4456,Z696,Z696⟩,⟨Z1723,(R (R Z5353 u22 22) u86 86),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6202,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7159,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7385 u116 116),(R u65 Z68 65)⟩,⟨Z969,(R (R Z4797 u22 22) u86 86),Z969,Z969⟩,⟨Z1933,Z5553,Z1933,Z1933⟩,⟨(R u113 Z2744 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3861,Z7678,(R Z296 u86 86)⟩,⟨Z1288,(R Z5020 u76 76),Z1288,Z1288⟩,⟨Z2191,(R Z5770 u106 106),Z2191,Z2191⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6826 u116 116),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R Z510 u106 106),Z4180,(R (R Z7819 u40 40) u104 104),(R Z510 u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5161,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2344,Z6014,Z2344,Z2344⟩,⟨(R u122 Z3215 122),Z7012,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4550 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2511 49),Z6244,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R (R Z7220 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R (R Z7461 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R (R Z4914 u76 76) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1971 u104 104),Z5615,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2796,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z343 79),Z3950,(R (R Z7709 u94 94) u116 116),(R u79 Z343 79)⟩,⟨(R u122 Z1324 122),(R Z5045 u76 76),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z581,(R (R Z4282 u22 22) u86 86),Z581,Z581⟩,⟨Z1504,Z5191,Z1504,Z1504⟩,⟨Z2362,Z6080,Z2362,Z2362⟩,⟨(R u127 Z3251 127),(R Z7050 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4620,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,(R (R Z5385 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u113 Z2535 113),Z6404,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z7246 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z7279,(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z4684,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1866 u104 104),(R (R Z5406 u22 22) u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2598 49),Z6472,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R (R Z7616 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1167,(R Z4967 u76 76),Z1167,Z1167⟩,⟨Z2089,(R (R Z5710 u96 96) u106 106),Z2089,Z2089⟩,⟨(R u127 Z2852 127),Z6731,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4080 u76 76) u96 96),Z7744,(R u1 Z415 1)⟩,⟨Z1392,(R (R Z5085 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2262,Z5869,Z2262,Z2262⟩,⟨Z3116,Z6920,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z660 79),Z4352,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R (R Z5337 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2395 u106 106),Z6172,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3272 63),Z7131,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7348 u94 94),(R u1 Z40 1)⟩,⟨(R Z915 u86 86),(R (R Z4740 u76 76) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1913,Z5512,Z1913,Z1913⟩,⟨(R u49 Z2701 49),Z6536,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3816,Z7648,(R Z270 u22 22)⟩,⟨Z1260,(R (R Z5003 u76 76) u96 96),Z1260,Z1260⟩,⟨Z2138,(R Z5749 u96 96),Z2138,Z2138⟩,⟨(R u113 Z2952 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,(R Z4146 u96 96),(R (R (R Z7779 u40 40) u104 104) u116 116),Z478⟩,⟨(R u20 Z1408 20),(R Z5143 u96 96),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2319,Z5992,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,(R Z4488 u106 106),Z706,Z706⟩,⟨Z1734,(R (R Z5357 u22 22) u86 86),Z1734,Z1734⟩,⟨Z2477,(R (R Z6207 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3327,(R Z7164 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3663,(R Z7395 u116 116),Z87⟩,⟨(R u20 Z978 20),(R (R Z4852 u96 96) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1943,(R Z5566 u106 106),Z1943,Z1943⟩,⟨Z2767,(R Z6590 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z300,Z3866,(R Z7685 u116 116),Z300⟩,⟨Z1293,(R Z5025 u76 76),Z1293,Z1293⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨(R u122 (R Z3016 u106 106) 122),(R (R Z6836 u94 94) u116 116),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4256 u22 22) u86 86),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u15 Z519 15)⟩,⟨Z1464,Z5168,Z1464,Z1464⟩,⟨Z2349,Z6022,Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4568,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1788,(R (R Z5373 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2517 49),Z6264,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3418,Z7229,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3716,Z7475,(R u20 Z147 20)⟩,⟨Z1065,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1065,Z1065⟩,⟨Z1975,(R Z5633 u106 106),Z1975,Z1975⟩,⟨(R Z2803 u86 86),(R (R Z6648 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z353,Z3992,(R (R (R Z7714 u40 40) u94 94) u104 104),Z353⟩,⟨(R Z1335 u94 94),(R Z5051 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2246,(R Z5818 u106 106),Z2246,Z2246⟩,⟨(R u127 Z3063 127),(R Z6871 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z588,(R (R Z4290 u22 22) u86 86),Z588,Z588⟩,⟨Z1512,(R (R Z5317 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2366,(R Z6092 u116 116),Z2366,Z2366⟩,⟨(R u127 Z3255 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4636,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1820,(R (R Z5389 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u113 Z2540 113),Z6416,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7251,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R Z7290 u116 116),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4698,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5410 u22 22) u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2634 113),(R Z6482 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R Z7635 u94 94),(R u65 Z226 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4972 u76 76) u106 106),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2107,(R Z5721 u96 96),Z2107,Z2107⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6741 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u76 76),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z440 65)⟩,⟨(R u20 Z1396 20),(R Z5104 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2273,Z5960,Z2273,Z2273⟩,⟨(R u63 Z3128 63),Z6961,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z677,(R Z4380 u96 96),Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5342 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2400 u106 106),Z6186,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3292 127),Z7135,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7357,(R u1 Z44 1)⟩,⟨Z960,(R Z4749 u76 76),Z960,Z960⟩,⟨Z1920,Z5522,Z1920,Z1920⟩,⟨(R u49 Z2719 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3828,(R (R Z7660 u40 40) u104 104),Z275⟩,⟨Z1268,(R (R Z5008 u76 76) u96 96),Z1268,Z1268⟩,⟨Z2145,Z5753,Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R Z6782 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z484,(R Z4162 u106 106),(R (R Z7798 u40 40) u104 104),Z484⟩,⟨(R u20 Z1412 20),Z5149,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2330,(R (R Z6002 u40 40) u104 104),Z2330,Z2330⟩,⟨(R Z3198 u58 58),Z6993,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z715,Z4504,Z715,Z715⟩,⟨Z1750,(R (R Z5361 u22 22) u86 86),Z1750,Z1750⟩,⟨Z2493,Z6212,Z2493,Z2493⟩,⟨Z3372,(R Z7177 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R Z7431 u116 116),(R u1 Z104 1)⟩,⟨(R u20 Z985 20),(R Z4884 u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1957,Z5573,Z1957,Z1957⟩,⟨(R Z2778 u22 22),(R Z6618 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,(R Z7692 u94 94),(R u15 Z318 15)⟩,⟨Z1300,(R (R Z5036 u76 76) u106 106),Z1300,Z1300⟩,⟨Z2224,Z5785,Z2224,Z2224⟩,⟨(R u63 Z3023 63),Z6843,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4268 u22 22) u86 86),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z555 79)⟩,⟨Z1493,(R Z5175 u106 106),Z1493,Z1493⟩,⟨Z2353,Z6040,Z2353,Z2353⟩,⟨(R u63 Z3237 63),Z7037,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4584,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,(R (R Z5377 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u113 Z2527 113),Z6272,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z7234,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3724,(R (R Z7571 u40 40) u104 104),(R u20 Z160 20)⟩,⟨(R Z1074 u86 86),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5659 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),(R Z6663 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4020,(R (R Z7720 u94 94) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,(R (R Z5073 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2250,(R Z5840 u106 106),Z2250,Z2250⟩,⟨Z3091,(R Z6881 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z618,(R (R Z4298 u22 22) u86 86),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5323 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2372,Z6108,Z2372,Z2372⟩,⟨(R u127 Z3259 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4654 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1827,(R (R Z5394 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u49 Z2547 49),Z6428,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7255,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33826 ok33826)
