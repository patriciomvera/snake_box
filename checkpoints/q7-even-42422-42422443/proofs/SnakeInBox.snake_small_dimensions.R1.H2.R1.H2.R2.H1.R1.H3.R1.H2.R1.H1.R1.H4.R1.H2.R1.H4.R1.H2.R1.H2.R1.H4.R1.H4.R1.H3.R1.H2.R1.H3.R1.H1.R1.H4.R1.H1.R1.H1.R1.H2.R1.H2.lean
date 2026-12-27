import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s21673 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 981891931620196380) (lf 90119) (lf 90119)) (node (lf 16040452263) (lf 138552827412566) (lf 16040452263) (lf 16040452263)) (node (lf 1843415) (lf 9002920926362240368678) (lf 1843415) (lf 1843415)) (lf 8255135803)) (node (node (lf 11476770955) (lf 900827140340645946) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 945860934235734024) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 884796) (lf 1843423) (lf 1843423)) (lf 17248821441)) (node (node (lf 3691175955) (lf 85771570872336) (lf 3691175955) (lf 3691175955)) (node (lf 125907840311429) (lf 8117396129536604045320) (lf 125907840311429) (lf 125907840311429)) (lf 1908841) (lf 3473729)) (node (node (lf 1269903) (lf 11677630510) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 945863679390810132) (lf 59929625468941) (lf 59929625468941)) (lf 7986896947) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 12885450816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 8265006138411358617658) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 9002839868166017318962) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672658419804)) (node (node (lf 112710479093899) (lf 981890282822516800) (lf 112710479093899) (lf 112710479093899)) (node (lf 1126004372998078634) (lf 127556167467044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 134153572876356) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 1515681) (lf 117657408552976) (lf 1515681) (lf 1515681)) (node (lf 127008023109831) (lf 1098955282677137420) (lf 127008023109831) (lf 127008023109831)) (lf 1117024664621465828) (lf 3244363)) (node (node (lf 15100813469) (lf 109963645616186) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 91263491948580) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028083) (lf 3506557))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (node (lf 4094107685) (lf 8043699260418551283784) (lf 4094107685) (lf 4094107685)) (node (lf 68725718605853) (lf 990893079265771576) (lf 68725718605853) (lf 68725718605853)) (lf 115457138689183988937637950)) (node (node (lf 5301985295) (lf 1080976073842098252) (lf 5301985295) (lf 5301985295)) (node (lf 516151) (lf 13154115652) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 134153707094086) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 14698373275) (lf 963849490866536464) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147913) (lf 115458116829196) (lf 128106595147913) (lf 128106595147913)) (lf 68727060930661) (lf 3391835)) (node (node (lf 30239724199943) (lf 138551351017536) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020455122562727954) (lf 491556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130743) (lf 878287698908119056))) (node (node (node (lf 1188959098322862084) (lf 878301994572759086) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 65424633258023) (lf 9298276018015710412876) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766861) (lf 12348915768) (lf 139103053766861) (lf 139103053766861)) (lf 8658067553)) (node (node (lf 9731956877) (lf 981902379597906006) (lf 9731956877) (lf 9731956877)) (node (lf 565315) (lf 630578717038575624) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 15570141288) (lf 7449944167) (lf 7449944167)) (lf 3440943)) (node (node (lf 120957017759898) (lf 7379535384781250838556) (lf 120957017759898) (lf 120957017759898)) (node (lf 113813212455051) (lf 1098969576328445972) (lf 113813212455051) (lf 113813212455051)) (lf 16040943823) (lf 3195235)) (node (node (lf 15772016811) (lf 136353133035596) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509879364) (lf 15570108452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141303956283625) (lf 10940022812)))) (node (node (node (node (lf 1138821) (lf 1080971123422527516) (lf 1138821) (lf 1138821)) (node (lf 1433745) (lf 131956428636256) (lf 1433745) (lf 1433745)) (node (lf 2040033) (lf 9002956955159259398182) (lf 2040033) (lf 2040033)) (lf 16980598971)) (node (node (lf 11476885643) (lf 927848738104918074) (lf 11476885643) (lf 11476885643)) (node (lf 16711688377) (lf 12818939916) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1098999263142838332) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 1237127) (lf 702640712344371216) (lf 1237127) (lf 1237127)) (node (lf 1026932878448541828) (lf 107761266884616) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 66528037642313) (lf 3178821)) (node (node (lf 1564823) (lf 136351119769646) (lf 1564823) (lf 1564823)) (node (lf 121509793849485) (lf 13288128532) (lf 121509793849485) (lf 121509793849485)) (lf 16443662547) (lf 3408249))) (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376418857106) (lf 918836584202731578) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029609626) (lf 1098976173398392882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067245789)) (node (node (lf 112710479126669) (lf 918844288233209928) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362575931) (lf 1044940128319766570) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 9002956971651933814852) (lf 1925349) (lf 1925349)) (lf 3326221)) (node (node (lf 3959660571) (lf 136349106503696) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 101164465455116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1117024664621449416) (lf 3457359)) (node (node (lf 15100813457) (lf 123157785346106) (lf 15100813457) (lf 15100813457)) (node (lf 999912930287337614) (lf 828760191729549348) (lf 999912930287337614) (lf 999912930287337614)) (lf 138555110105330) (lf 3441023))) (node (node (node (lf 4765048839) (lf 15033172003) (lf 4765048839) (lf 4765048839)) (node (lf 7852204069) (lf 1008916274136907848) (lf 7852204069) (lf 7852204069)) (node (lf 68725987057741) (lf 107764488110136) (lf 68725987057741) (lf 68725987057741)) (lf 2105535)) (node (node (lf 13892706443) (lf 981897981551394894) (lf 13892706443) (lf 13892706443)) (node (lf 1564855) (lf 1044943978019749958) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 13556875338) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 51131384569877) (lf 100066027552796) (lf 51131384569877) (lf 51131384569877)) (node (lf 15638012041) (lf 134149814779916) (lf 15638012041) (lf 15638012041)) (lf 13429788193594314408012) (lf 3539291)) (node (node (lf 127005875364007) (lf 117661166649416) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089988771729391762) (lf 134148203708452) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9150697582724241866934) (lf 837759150552727568))) (node (node (node (lf 9731907719) (lf 107214061338670) (lf 9731907719) (lf 9731907719)) (node (lf 101717107957911) (lf 9298276025712291807322) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890863261) (lf 990893080339775544) (lf 123709890863261) (lf 123709890863261)) (lf 8658034753)) (node (node (lf 720655664502898824) (lf 1008926174237950042) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1614019) (lf 74770817384456) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 9003002015344788996178) (lf 7986798631) (lf 7986798631)) (lf 3424565)) (node (node (lf 270363) (lf 900805693018800156) (lf 270363) (lf 270363)) (node (lf 8634058123378647646346) (lf 1098976173398310932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040714415) (lf 3178857)) (node (node (lf 1400973) (lf 131955220676686) (lf 1400973) (lf 1400973)) (node (lf 1761367) (lf 127550597431332) (lf 1761367) (lf 1761367)) (lf 16712114361) (lf 878301993364799516)))) (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1138823) (lf 1138823)) (node (lf 1974417) (lf 138554572243056) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 108863060230186) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 15944059559947) (lf 981891933633462330) (lf 15944059559947) (lf 15944059559947)) (node (lf 67624059232299) (lf 1564692) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695200) (lf 111063828348996) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293443)) (node (node (lf 14429642899) (lf 95667175669776) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 111059801817096) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13282196226605860044872) (lf 3293509)) (node (node (lf 4362346525) (lf 109963377180726) (lf 4362346525) (lf 4362346525)) (node (lf 120960038027404) (lf 15570108436) (lf 120960038027404) (lf 120960038027404)) (lf 16846315731) (lf 3506553))) (node (node (node (lf 4630618117) (lf 13825761358) (lf 4630618117) (lf 4630618117)) (node (lf 3825623061) (lf 9298059838636526469184) (lf 3825623061) (lf 3825623061)) (node (lf 53332555817037) (lf 134152364916786) (lf 53332555817037) (lf 53332555817037)) (lf 140754468946140)) (node (node (lf 13758472325) (lf 1080973874818842696) (lf 13758472325) (lf 13758472325)) (node (lf 8389107771) (lf 11946156082) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 1044942872938086468) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 10537361555) (lf 837748701165731856) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 7453367388276404027404) (lf 1646665) (lf 1646665)) (lf 7181262891) (lf 3195219)) (node (node (lf 319523) (lf 112163071557696) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 1098976173398310948) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 89620667195420))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (node (lf 7852236821) (lf 9298276015816687157320) (lf 7852236821) (lf 7852236821)) (node (lf 51132995575837) (lf 9002893914660080746552) (lf 51132995575837) (lf 51132995575837)) (lf 2023663)) (node (node (lf 7600842263877932630150) (lf 117660831105108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11806492703664705601592) (lf 14765514844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 990902975944425546) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 85837127663781805736280084) (lf 112160655638556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979639883) (lf 294932) (lf 58829979639883) (lf 58829979639883)) (lf 7584211047) (lf 3375457)) (node (node (lf 1035923583015338118) (lf 136352864600136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995624981) (lf 107759387836452) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710259515496) (lf 107212048072720))) (node (node (node (lf 13490069641) (lf 1080971124630487086) (lf 13490069641) (lf 13490069641)) (node (lf 7010591510958326464662) (lf 9298276037806919712880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197264028) (lf 1098986069003108412) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 17249050873)) (node (node (lf 12013723795) (lf 1080987066810892384) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1098953083653881864) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3359035)) (node (node (lf 221199) (lf 9150593952646429409308) (lf 221199) (lf 221199)) (node (lf 59928551710789) (lf 1098979471933243412) (lf 59928551710789) (lf 59928551710789)) (lf 1657386792662171752) (lf 3178861)) (node (node (lf 61026049810471) (lf 15033172052) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134471) (lf 882796790993616934) (lf 14430134471) (lf 14430134471)) (lf 2056315) (lf 918823944650850332)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (node (lf 7717969971) (lf 8265042165009354391606) (lf 7717969971) (lf 7717969971)) (node (lf 121510733439179) (lf 134151828045866) (lf 121510733439179) (lf 121510733439179)) (lf 68727329366109)) (node (node (lf 9887797112474035109892) (lf 1080971125435793466) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94905178124558541550665754) (lf 107764957872164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 115461874925636) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178761)) (node (node (lf 1237129) (lf 109960827043856) (lf 1237129) (lf 1237129)) (node (lf 98531217821735768159698950) (lf 9127690248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136905372803301) (lf 3227975)) (node (node (lf 6510092321) (lf 131953610063926) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 1044950569250865172) (lf 61028197556295) (lf 61028197556295)) (lf 68727597867093) (lf 3375485))) (node (node (node (lf 9463472261) (lf 1597524) (lf 9463472261) (lf 9463472261)) (node (lf 7852236851) (lf 8855446067257749012544) (lf 7852236851) (lf 7852236851)) (node (lf 68725718605909) (lf 891813885987225656) (lf 68725718605909) (lf 68725718605909)) (lf 1056879)) (node (node (lf 1140973575) (lf 963882483530252364) (lf 1140973575) (lf 1140973575)) (node (lf 68723839311901) (lf 1564732) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 115462009143366) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 108861046964236) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187) (lf 3408215)) (node (node (lf 1400995) (lf 119859653066816) (lf 1400995) (lf 1400995)) (node (lf 63228026183699) (lf 1044936275599491108) (lf 63228026183699) (lf 63228026183699)) (lf 7986896951) (lf 117660831105059))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950563344404) (lf 1135019264605585484) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 105180088500219139439820828) (lf 9002920936257845018680) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 9445859000902036996286)) (node (node (lf 1224988445433233416) (lf 123158389325908) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953526433) (lf 884831) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 134154512400466) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 121506572230797) (lf 123155772080156) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291179273090748661770) (lf 134148203511828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194347) (lf 3490145)) (node (node (lf 58827831894059) (lf 117661435084876) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 13556596772) (lf 64327672045637) (lf 64327672045637)) (lf 136905775554793) (lf 1008895936393117712))) (node (node (node (lf 2885902347) (lf 981891933365026870) (lf 2885902347) (lf 2885902347)) (node (lf 9076653868811560468630) (lf 882810539452432392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1098989367538040892) (lf 794719) (lf 794719)) (lf 17249018097)) (node (node (lf 14161436819) (lf 1135030264486920288) (lf 14161436819) (lf 14161436819)) (node (lf 97926681115941660810297348) (lf 1098953083654012936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959) (lf 3350935)) (node (node (lf 1319063) (lf 105564793733166) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 127550328635412) (lf 59928551710733) (lf 59928551710733)) (lf 16175194345) (lf 3375473)) (node (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 9002893904764476096550) (lf 14430036119) (lf 14430036119)) (lf 8255332443) (lf 89620667334684))))) (node (node (node (node (node (lf 155655) (lf 1008895937198424092) (lf 155655) (lf 155655)) (node (lf 16040452239) (lf 123159932829786) (lf 16040452239) (lf 16040452239)) (node (lf 1761481) (lf 115459861659686) (lf 1761481) (lf 1761481)) (lf 16980599027)) (node (node (lf 13624254603) (lf 918836589504331834) (lf 13624254603) (lf 13624254603)) (node (lf 8120705081) (lf 990896930509520904) (lf 8120705081) (lf 8120705081)) (node (lf 1827035) (lf 16375513148) (lf 1827035) (lf 1827035)) (lf 9482761497348356702400)) (node (node (lf 3691175943) (lf 6862891436130552741904) (lf 3691175943) (lf 3691175943)) (node (lf 1026932878649893058) (lf 9002839845076273135624) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 66528037642343) (lf 3506497)) (node (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 12249124504285601153036) (lf 990899676335603732) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7718199347) (lf 3539313))) (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (node (lf 837769598262853778) (lf 7527172404258653405242) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 11945869362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658288700)) (node (node (lf 13758472331) (lf 1008911880586788928) (lf 13758472331) (lf 13758472331)) (node (lf 1126004372998078618) (lf 12819152934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942187) (lf 8117513256112264724548) (lf 942187) (lf 942187)) (lf 3178765)) (node (node (lf 1515657) (lf 119856431841296) (lf 1515657) (lf 1515657)) (node (lf 118211393151111) (lf 882782497342259212) (lf 118211393151111) (lf 118211393151111)) (lf 1080992019110461640) (lf 3391821)) (node (node (lf 1319057) (lf 112162668904506) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 11140382756) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028069) (lf 3359103))) (node (node (node (lf 1543577607) (lf 14631067738) (lf 1543577607) (lf 1543577607)) (node (lf 4094107669) (lf 8265060189303468556360) (lf 4094107669) (lf 4094107669)) (node (lf 53332555767885) (lf 1044936275599523896) (lf 53332555767885) (lf 53332555767885)) (lf 2105595)) (node (node (lf 9731956875) (lf 1135019269370642508) (lf 9731956875) (lf 9731956875)) (node (lf 516143) (lf 1044942878508122180) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 9002956972751445442630) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 1286173) (lf 1116971880478834704) (lf 1286173) (lf 1286173)) (node (lf 15638012101) (lf 120955675049996) (lf 15638012101) (lf 15638012101)) (lf 68727060930637) (lf 3440987)) (node (node (lf 56628540203047) (lf 112163608428616) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361344659) (lf 120952453562404) (lf 133605361344659) (lf 133605361344659)) (lf 16577880247) (lf 10939924496))) (node (node (node (lf 9740205138888510980100) (lf 878304193596047406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855654) (lf 1117015860944044116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733389981) (lf 134152767569976) (lf 121510733389981) (lf 121510733389981)) (lf 8658067521)) (node (node (lf 9731956873) (lf 1008923975214694486) (lf 9731956873) (lf 9731956873)) (node (lf 581699) (lf 7231754255613330292744) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 134155988795496) (lf 7986815079) (lf 7986815079)) (lf 3457327)) (node (node (lf 990879889489084556) (lf 9297996768450533867548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8634058124478226456770) (lf 11408850964) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16040943791) (lf 3228003)) (node (node (lf 12550758539) (lf 138552156323916) (lf 12550758539) (lf 12550758539)) (node (lf 12544200348022960848916) (lf 884772) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17249018101) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 1134996726765027356) (lf 1204357) (lf 1204357)) (node (lf 1974447) (lf 136354475212896) (lf 1974447) (lf 1974447)) (node (lf 2040009) (lf 801734196187250730) (lf 2040009) (lf 2040009)) (lf 16846315739)) (node (node (lf 13624369291) (lf 107214866645050) (lf 13624369291) (lf 13624369291)) (node (lf 136352328261814) (lf 9396019212) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585337444088922204) (lf 1099005860212703292) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3219847)) (node (node (lf 1499287) (lf 7895909104260166680592) (lf 1499287) (lf 1499287)) (node (lf 1630279) (lf 7748515291257270468616) (lf 1630279) (lf 1630279)) (lf 13282196226605860044900) (lf 3195205)) (node (node (lf 1564815) (lf 138550143057966) (lf 1564815) (lf 1564815)) (node (lf 121509793800333) (lf 13556596756) (lf 121509793800333) (lf 121509793800333)) (lf 16443662515) (lf 3424633))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 9298167921729048674362) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 9002902918560800620594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719069)) (node (node (lf 13758505101) (lf 109956800512035) (lf 13758505101) (lf 13758505101)) (node (lf 35738222026781) (lf 882810542271004722) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 8560280149878373056580) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 6107144219) (lf 138548129792016) (lf 6107144219) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 8117396131735627300876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742795) (lf 3490127)) (node (node (lf 15101075617) (lf 131953878499386) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998050958) (lf 97860561813540) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 136355885498596) (lf 3473791))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (node (lf 7852204053) (lf 1080973869248577608) (lf 7852204053) (lf 7852204053)) (node (lf 53332555702301) (lf 7748515317645549535288) (lf 53332555702301) (lf 53332555702301)) (lf 2056439)) (node (node (lf 11745222791) (lf 1008919579315667022) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 13556768842) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 134153975529546) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 51131384569869) (lf 102265050841116) (lf 51131384569869) (lf 51131384569869)) (node (lf 1044945627757707400) (lf 990868891083964428) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13429788191944845590604) (lf 3244381)) (node (node (lf 127005338427527) (lf 119860189937736) (lf 127005338427527) (lf 127005338427527)) (node (lf 1089990970752647314) (lf 13153894436) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2039929) (lf 878304191582781456))) (node (node (node (lf 13490004103) (lf 963877534318641198) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669491) (lf 9150666047623862812768) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 9003056044246666379320) (lf 139103322218653) (lf 139103322218653)) (lf 8657969249)) (node (node (lf 1543675923) (lf 1008926176385433690) (lf 1543675923) (lf 1543675923)) (node (lf 1630403) (lf 882780298318872584) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 9003056058540317540434) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 270359) (lf 1116978477548601372) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 882806686598234132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8855513644349823500462) (lf 3211625)) (node (node (lf 1392780) (lf 136353267253326) (lf 1392780) (lf 1392780)) (node (lf 12618104422856248672326) (lf 1099005860212703268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249018089) (lf 837759151358033948)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (node (lf 131954281660560) (lf 138555109113976) (lf 131954281660560) (lf 131954281660560)) (node (lf 104575551798932480008470554) (lf 111062083518506) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 9298289549712696230074)) (node (node (lf 42332338626571) (lf 1008908582051905594) (lf 42332338626571) (lf 42332338626571)) (node (lf 32439015923739) (lf 778260) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585337444088922144) (lf 7748542345840383574084) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3350935)) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 98530627489893313900199942) (lf 115457848393736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13282196226605860028488) (lf 3342661)) (node (node (lf 6509830173) (lf 112162400469046) (lf 6509830173) (lf 6509830173)) (node (lf 990904631520952460) (lf 884756) (lf 990904631520952460) (lf 990904631520952460)) (lf 16846315699) (lf 3539321))) (node (node (node (lf 2483200005) (lf 13825065027) (lf 2483200005) (lf 2483200005)) (node (lf 7852204083) (lf 963875879145603136) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057755) (lf 9003001997752602951730) (lf 68725987057755) (lf 68725987057755)) (lf 139105000128732)) (node (node (lf 13758603405) (lf 1135017070347386952) (lf 13758603405) (lf 13758603405)) (node (lf 68723570860061) (lf 12819300408) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 9003056050843736145988) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 10537361547) (lf 9297996761853464100880) (lf 10537361547) (lf 10537361547)) (node (lf 57729259987013) (lf 107761535320076) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819) (lf 3277139)) (node (node (lf 352291) (lf 113262583201856) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 101159096746020) (lf 50033618231379) (lf 50033618231379)) (lf 8121147495) (lf 1597475))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (node (lf 7852040213) (lf 963882476215369804) (lf 7852040213) (lf 7852040213)) (node (lf 68725718556701) (lf 108863999754296) (lf 68725718556701) (lf 68725718556701)) (lf 2023615)) (node (node (lf 1187857) (lf 119857706909780) (lf 1187857) (lf 1187857)) (node (lf 96718788228421268288241696) (lf 14764728412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 1098989367538319434) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 85837127663781805736280076) (lf 10469670940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081278475) (lf 115454224138260) (lf 50033081278475) (lf 50033081278475)) (lf 7584211023) (lf 3408225)) (node (node (lf 1035927981061849222) (lf 138551887888456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135158341) (lf 1098986069003108388) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950943288) (lf 963877532305375248))) (node (node (node (lf 900799099506311300) (lf 918841538581725238) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925158) (lf 105012487553032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 13288128572) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050865)) (node (node (lf 14161207443) (lf 1080987068958376032) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 828737101985251336) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 3440955)) (node (node (lf 188431) (lf 9298167905236374257692) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 107756703416340) (lf 42336231399437) (lf 42336231399437)) (lf 1657395039200723052) (lf 3244397)) (node (node (lf 11142328850567594852390) (lf 16107044948) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650899) (lf 11140562982) (lf 16577650899) (lf 16577650899)) (lf 8389615723) (lf 918841536836894748)))) (node (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (node (lf 7718002739) (lf 918834385179476022) (lf 7718002739) (lf 7718002739)) (node (lf 138003542139091) (lf 9003001993354556440618) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366077)) (node (node (lf 9731940491) (lf 1135009371618508858) (lf 9731940491) (lf 9731940491)) (node (lf 94905178124558541550600218) (lf 1564708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 120959433146436) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 1515671) (lf 112159850332176) (lf 1515671) (lf 1515671)) (node (lf 118211393167559) (lf 134149546344456) (lf 118211393167559) (lf 118211393167559)) (lf 132506789388489) (lf 3342663)) (node (node (lf 1319069) (lf 136351656640566) (lf 1319069) (lf 1319069)) (node (lf 12322848423038629232654) (lf 1098993765584617492) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8389599349) (lf 3391869))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (node (lf 3422855189) (lf 9298167925027583557696) (lf 3422855189) (lf 3422855189)) (node (lf 51133398294557) (lf 909828284765143096) (lf 51133398294557) (lf 51133398294557)) (lf 1007735)) (node (node (lf 3154255887) (lf 981896882039767116) (lf 3154255887) (lf 3154255887)) (node (lf 8389107741) (lf 778300) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 120959567364166) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 14698111123) (lf 7527172381168909221904) (lf 14698111123) (lf 14698111123)) (node (lf 13490512069) (lf 111060070252556) (lf 13490512069) (lf 13490512069)) (lf 1126030764498567338) (lf 3424599)) (node (node (lf 1466531) (lf 123158187999296) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 1098979471933243428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7986667575) (lf 119859854393379))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950965997588) (lf 8043744298613848326220) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709890977997) (lf 115461069619256) (lf 123709890977997) (lf 123709890977997)) (lf 2105473)) (node (node (lf 1224996691971784716) (lf 131954482479188) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 17248559289) (lf 16376127604) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 127558113624156) (lf 15638241477) (lf 15638241477)) (lf 3244331)) (node (node (lf 121506840682637) (lf 131951865233436) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233316286277107722) (lf 882796790993436692) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16175194343) (lf 3514795)) (node (node (lf 10994736874783047434250) (lf 119860458373196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 111057922768932) (lf 51132995510293) (lf 51132995510293)) (lf 16712130805) (lf 1008913528579162128))) (node (node (node (lf 5033517067) (lf 1008913531129298998) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 891817738707189768) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 14093533244) (lf 778331) (lf 778331)) (lf 17249018049)) (node (node (lf 945853788618670227) (lf 1117024659922944112) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97926681115943859833552900) (lf 93467615510536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781927) (lf 3375425)) (node (node (lf 1319055) (lf 109962840309806) (lf 1319055) (lf 1319055)) (node (lf 59929625468997) (lf 7248248852) (lf 59929625468997) (lf 59929625468997)) (lf 17248952553) (lf 3441009)) (node (node (lf 11745452175) (lf 123159664394326) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 108862791794726) (lf 135804116066455) (lf 135804116066455)) (lf 8255332411) (lf 107212853379100))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529384468508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 131956025983066) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2040023) (lf 120957419880486) (lf 2040023) (lf 2040023)) (lf 16980599019)) (node (node (lf 11476787339) (lf 918841538850160698) (lf 11476787339) (lf 11476787339)) (node (lf 12953526455) (lf 1044940126038065160) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 990907372917112892) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 5838921751) (lf 7084252365015470014480) (lf 5838921751) (lf 5838921751)) (node (lf 918844288368394372) (lf 9127297032) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129454243913) (lf 3522881)) (node (node (lf 1826971) (lf 123156980039726) (lf 1826971) (lf 1826971)) (node (lf 121509793849541) (lf 1044942872669356052) (lf 121509793849541) (lf 121509793849541)) (lf 16577896691) (lf 3252619))) (node (node (node (lf 872488965) (lf 13422362659) (lf 872488965) (lf 872488965)) (node (lf 1089973376620322978) (lf 8265042167208377647162) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191345281055680184474) (lf 1044932977064640562) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672121417788)) (node (node (lf 9731940485) (lf 1080969474624847936) (lf 9731940485) (lf 9731940485)) (node (lf 1126004372998013082) (lf 11140849702) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106994141370981130044981282) (lf 8560235113882099269700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301)) (node (node (lf 101165808402568) (lf 123154966773776) (lf 101165808402568) (lf 101165808402568)) (node (lf 127007486173319) (lf 9395535884) (lf 127007486173319) (lf 127007486173319)) (lf 1117020816129425608) (lf 3359055)) (node (node (lf 1581217) (lf 12482936890) (lf 1581217) (lf 1581217)) (node (lf 131405532717199) (lf 93462515236900) (lf 131405532717199) (lf 131405532717199)) (lf 1135043461982863588) (lf 3383707))) (node (node (node (lf 2617319431) (lf 14630469699) (lf 2617319431) (lf 2617319431)) (node (lf 7852236857) (lf 9150503904843137646664) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057749) (lf 101162318004280) (lf 68725987057749) (lf 68725987057749)) (lf 2105591)) (node (node (lf 9731956871) (lf 113262784577614) (lf 9731956871) (lf 9731956871)) (node (lf 1581247) (lf 13289119814) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 115462277578826) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 33537050976269) (lf 1134986279256752144) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490495625) (lf 127552744914956) (lf 13490495625) (lf 13490495625)) (lf 13429788193594314408036) (lf 3473755)) (node (node (lf 10847144907794593103878) (lf 113263120072776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 127550328635428) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577781943) (lf 878297594512916496))) (node (node (node (lf 9740205138888510980100) (lf 918841538044854318) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855638) (lf 1135043453861691476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 9002956965054864048184) (lf 139103053766813) (lf 139103053766813)) (lf 8658034801)) (node (node (lf 9731940489) (lf 1008923977362178134) (lf 9731940489) (lf 9731940489)) (node (lf 614467) (lf 74769206771720) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 16375513196) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 120956816408716) (lf 7379562406379015110684) (lf 120956816408716) (lf 120956816408716)) (node (lf 8043708269824413548682) (lf 11945787412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911055) (lf 3309923)) (node (node (lf 15772115115) (lf 13825114190) (lf 15772115115) (lf 15772115115)) (node (lf 12544308438262509879316) (lf 16375513124) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712114409) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 1135014318951071772) (lf 1335429) (lf 1335429)) (node (lf 1581201) (lf 138553498501216) (lf 1581201) (lf 1581201)) (node (lf 136354475983048) (lf 11408998442) (lf 136354475983048) (lf 136354475983048)) (lf 16846315707)) (node (node (lf 13624500363) (lf 963877535123947578) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 1044940126306500620) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348640) (lf 7453376426261984362564) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227907)) (node (node (lf 1761431) (lf 8264843985735028801552) (lf 1761431) (lf 1761431)) (node (lf 47834058006599) (lf 9002893888271801679880) (lf 47834058006599) (lf 47834058006599)) (lf 13282160193960349040712) (lf 3227973)) (node (node (lf 8191210140627507527822) (lf 102266795671606) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120960038027460) (lf 14093533204) (lf 120960038027460) (lf 120960038027460)) (lf 16577880275) (lf 3449251))) (node (node (node (lf 1409392645) (lf 13691543628) (lf 1409392645) (lf 1409392645)) (node (lf 4094107699) (lf 7527172407557188288576) (lf 4094107699) (lf 4094107699)) (node (lf 1810525) (lf 9002920932959310135346) (lf 1810525) (lf 1810525)) (lf 1153060609606975708)) (node (node (lf 10537246853) (lf 981894683016511560) (lf 10537246853) (lf 10537246853)) (node (lf 68723839311931) (lf 891817741525762098) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 990899677409542212) (lf 1876163) (lf 1876163)) (lf 3408145)) (node (node (lf 3959644179) (lf 819734302656217104) (lf 3959644179) (lf 3959644179)) (node (lf 8486466154191170060422) (lf 828739304498331660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315742763) (lf 3539279)) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 11945787428) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 138554908754148) (lf 3506559))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (node (lf 4093943829) (lf 1117002666804412488) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057693) (lf 8117450199120411656248) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 13892706439) (lf 1080977173353726030) (lf 13892706439) (lf 13892706439)) (node (lf 1581121) (lf 1044946177043005514) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 8117513259410799607882) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 85835946946058649289785356) (lf 105563585773596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 107756703219732) (lf 1663051) (lf 1663051)) (lf 13429788193594314358860) (lf 3277149)) (node (node (lf 819750800901554310) (lf 123158724870216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132995625029) (lf 945863679390810148) (lf 51132995625029) (lf 51132995625029)) (lf 66528440393833) (lf 918841536031588368))) (node (node (node (lf 9731907717) (lf 981891932828155950) (lf 9731907717) (lf 9731907717)) (node (lf 101717107859607) (lf 9298240000213807661152) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053652125) (lf 13153894460) (lf 139103053652125) (lf 139103053652125)) (lf 8657969217)) (node (node (lf 5570207763) (lf 1080983770423492698) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 9126969352) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1098999263142969436) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 270351) (lf 1134992876326518812) (lf 270351) (lf 270351)) (node (lf 1679437) (lf 12348489748) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 3309929)) (node (node (lf 1433647) (lf 14362001492) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 828753594928267302) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712016057) (lf 878304192388087836)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 7527109351664846848054) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 120957688315946) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072701)) (node (node (lf 15944059559941) (lf 1008913531397734458) (lf 15944059559941) (lf 15944059559941)) (node (lf 67623924949035) (lf 1826836) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821469) (lf 8117477227315245695044) (lf 17248821469) (lf 17248821469)) (lf 3482023)) (node (node (lf 14429642887) (lf 102264245534736) (lf 14429642887) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 120955406614536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803303) (lf 3162439)) (node (node (lf 4362346513) (lf 12214501430) (lf 4362346513) (lf 4362346513)) (node (lf 120960037978252) (lf 16375513108) (lf 120960037978252) (lf 120960037978252)) (lf 16309182643) (lf 3187075))) (node (node (node (lf 4630683653) (lf 13826023502) (lf 4630683653) (lf 4630683653)) (node (lf 4094058533) (lf 981890277923520576) (lf 4094058533) (lf 4094058533)) (node (lf 53332555816989) (lf 9003056040948131495986) (lf 53332555816989) (lf 53332555816989)) (lf 140754468896988)) (node (node (lf 7526974222789667537028) (lf 927853686511222860) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362575901) (lf 12348809272) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 1098986069003436100) (lf 1892547) (lf 1892547)) (lf 3375389)) (node (node (lf 12550643867) (lf 864770298930003984) (lf 12550643867) (lf 12550643867)) (node (lf 40136939708425) (lf 8117450174931155845132) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 3342675)) (node (node (lf 417827) (lf 12885590080) (lf 417827) (lf 417827)) (node (lf 47834460741651) (lf 12348489764) (lf 47834460741651) (lf 47834460741651)) (lf 8121147479) (lf 1335363))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950966112292) (lf 981896874993287244) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725718491165) (lf 9002902921859335503928) (lf 68725718491165) (lf 68725718491165)) (lf 1958111)) (node (node (lf 9346855575561) (lf 119859854393428) (lf 9346855575561) (lf 9346855575561)) (node (lf 11806492703664705601568) (lf 15570821224) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 127557442535506) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 85837127663780156267462668) (lf 117658213859356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291233317385855918146) (lf 120952453365780) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 7584210991) (lf 3440993)) (node (node (lf 8486322024707295297670) (lf 113263388508236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734814781461) (lf 13288128548) (lf 46734814781461) (lf 46734814781461)) (lf 13872528070710259515448) (lf 981874338628845584))) (node (node (node (lf 2885787659) (lf 927848737836482614) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 860280996443275272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763637916) (lf 1098987168514752572) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249050849)) (node (node (lf 12013756563) (lf 1117015863829921888) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115943860034904130) (lf 882780298319003656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040911047) (lf 3506491)) (node (node (lf 86441664369572614215221262) (lf 9298275991627431346204) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625469003) (lf 491540) (lf 59929625469003) (lf 59929625469003)) (lf 1657395039200723048) (lf 3342701)) (node (node (lf 11142328850567594852366) (lf 16643981396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134423) (lf 107763280150566) (lf 14430134423) (lf 14430134423)) (lf 8389615707) (lf 927831143905607708)))) (node (node (node (node (lf 1597579) (lf 12885426211) (lf 1597579) (lf 1597579)) (node (lf 63225610002451) (lf 7379562422871689527354) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733439131) (lf 828760191998033970) (lf 121510733439131) (lf 121510733439131)) (lf 68727329235005)) (node (node (lf 112709673787531) (lf 1135014320964337722) (lf 112709673787531) (lf 112709673787531)) (node (lf 138001260109979) (lf 778276) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 127556503011396) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 12416458889) (lf 113259361976336) (lf 12416458889) (lf 12416458889)) (node (lf 127007486189767) (lf 9002956938666584981512) (lf 127007486189767) (lf 127007486189767)) (lf 136905372803273) (lf 3162443)) (node (node (lf 10805813393) (lf 138550679928886) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339945998) (lf 1098999263142838292) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121131093) (lf 3416479))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (node (lf 7852154917) (lf 918844280784126024) (lf 7852154917) (lf 7852154917)) (node (lf 68725718605901) (lf 12348522552) (lf 68725718605901) (lf 68725718605901)) (lf 1007727)) (node (node (lf 5301739535) (lf 1008918477656555596) (lf 5301739535) (lf 5301739535)) (node (lf 532543) (lf 1826876) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 127556637229126) (lf 1990851) (lf 1990851)) (lf 3522845)) (node (node (lf 12550627467) (lf 900799095949033488) (lf 12550627467) (lf 12550627467)) (node (lf 15638012103) (lf 8117477196528920117260) (lf 15638012103) (lf 15638012103)) (lf 68727060930667) (lf 3490135)) (node (node (lf 1315106069256880132) (lf 131954281152576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102157552558725185994768402) (lf 107756703416356) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712130791) (lf 123158389325859))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 8265105227498765598796) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 120958627840056) (lf 139103322218715) (lf 139103322218715)) (lf 8658067577)) (node (node (lf 1224996691971784712) (lf 136352529055828) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1153027620231119008) (lf 16375513183) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 14764834908) (lf 16443547845) (lf 16443547845)) (lf 3309867)) (node (node (lf 87971467575436) (lf 136349911810076) (lf 87971467575436) (lf 87971467575436)) (node (lf 120410416455883) (lf 11140382740) (lf 120410416455883) (lf 120410416455883)) (lf 16175194319) (lf 3539297)) (node (node (lf 10994736881380117200906) (lf 123158993305676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 14093533220) (lf 64327672045589) (lf 64327672045589)) (lf 136905775554745) (lf 1080971122617221136))) (node (node (node (lf 9597722763) (lf 1080971125167358006) (lf 9597722763) (lf 9597722763)) (node (lf 4362543159) (lf 909832137216704520) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 14764703804) (lf 778327) (lf 778327)) (lf 17248952545)) (node (node (lf 5704491029) (lf 1117024662070427760) (lf 5704491029) (lf 5704491029)) (node (lf 112713432342661) (lf 828737102253850632) (lf 112713432342661) (lf 112713432342661)) (lf 15503777959) (lf 3408193)) (node (node (lf 1564833) (lf 112161863598126) (lf 1564833) (lf 1564833)) (node (lf 51132458639373) (lf 134148203708436) (lf 51132458639373) (lf 51132458639373)) (lf 140753663541480) (lf 3457393)) (node (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 9002902911963730853926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255266907) (lf 963877533110681628))))) (node (node (node (node (node (lf 1106053) (lf 1080953531236483100) (lf 1106053) (lf 1106053)) (node (lf 1581231) (lf 136354072559706) (lf 1581231) (lf 1581231)) (node (lf 1843401) (lf 11140956198) (lf 1843401) (lf 1843401)) (lf 16980599003)) (node (node (lf 13624270987) (lf 927843788759089210) (lf 13624270987) (lf 13624270987)) (node (lf 16711622839) (lf 105012488142856) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 1098993765584617532) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 1237139) (lf 7600761199080276983824) (lf 1237139) (lf 1237139)) (node (lf 1026930679425286276) (lf 7305793433487435923464) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66528037642341) (lf 3547567)) (node (node (lf 1237135) (lf 131953073193006) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 1098986069003108372) (lf 112713566560397) (lf 112713566560397)) (lf 16846332147) (lf 3375481))) (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (node (lf 1089971177395601554) (lf 9298059835337991585850) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 97863783120946) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792886373586534460)) (node (node (lf 10537279629) (lf 1135012670153392192) (lf 10537279629) (lf 10537279629)) (node (lf 9224227823600260169882) (lf 11409285162) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 945863681135755332) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 1269787) (lf 131951059927056) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093634) (lf 7231952416195958210572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1117024664621465800) (lf 3408207)) (node (node (lf 1843361) (lf 117660227125306) (lf 1843361) (lf 1843361)) (node (lf 1071978770998051014) (lf 11408850980) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135043461982863588) (lf 3408255))) (node (node (node (lf 4764803079) (lf 14631329882) (lf 4764803079) (lf 4764803079)) (node (lf 3825508373) (lf 9298077857433082495048) (lf 3825508373) (lf 3825508373)) (node (lf 53332555767837) (lf 1098979471933276216) (lf 53332555767837) (lf 53332555767837)) (lf 2105583)) (node (node (lf 13892722831) (lf 963883583041880142) (lf 13892722831) (lf 13892722831)) (node (lf 1564859) (lf 13288333382) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 120959835799626) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 128106595131529) (lf 9396125708) (lf 128106595131529) (lf 128106595131529)) (lf 13429734148749317144652) (lf 3490139)) (node (node (lf 10847144912192639614982) (lf 13422461000) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 7248248868) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577650871) (lf 878301992559493136))) (node (node (node (lf 1188989884648439812) (lf 927848737299611694) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101717107957927) (lf 9298276023513268551766) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218701) (lf 8560280143281303289912) (lf 139103322218701) (lf 139103322218701)) (lf 8658034785)) (node (node (lf 10805715085) (lf 1080981571400237142) (lf 10805715085) (lf 10805715085)) (node (lf 680003) (lf 828737101985120264) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 990907373990936658) (lf 7047274535) (lf 7047274535)) (lf 3522863)) (node (node (lf 120957017759884) (lf 8265006121918684200988) (lf 120957017759884) (lf 120957017759884)) (node (lf 8634004080183119200394) (lf 1044932977064558612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040911023) (lf 3342691)) (node (node (lf 8633913991695749628042) (lf 117661569302606) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509764628) (lf 1098993765584617508) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 136905641238713) (lf 878297595318222876)))) (node (node (node (node (lf 1597573) (lf 11678277678) (lf 1597573) (lf 1597573)) (node (lf 1974465) (lf 136355548954736) (lf 1974465) (lf 1974465)) (node (lf 1794139) (lf 107763548586026) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 1155085) (lf 981886984287633466) (lf 1155085) (lf 1155085)) (node (lf 33539064487979) (lf 91265840758804) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 108864805060676) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3285391)) (node (node (lf 12282159251) (lf 9297861653864642740240) (lf 12282159251) (lf 12282159251)) (node (lf 56630687948871) (lf 108860778528776) (lf 56630687948871) (lf 56630687948871)) (lf 13282196222757368004680) (lf 3260741)) (node (node (lf 2214830097) (lf 105565330604086) (lf 2214830097) (lf 2214830097)) (node (lf 112713499443340) (lf 14764703764) (lf 112713499443340) (lf 112713499443340)) (lf 16577880243) (lf 3473785))) (node (node (node (lf 2483134469) (lf 13690830915) (lf 2483134469) (lf 2483134469)) (node (lf 3825623077) (lf 900825484228100160) (lf 3825623077) (lf 3825623077)) (node (lf 53332555817045) (lf 11946262578) (lf 53332555817045) (lf 53332555817045)) (lf 140754468946164)) (node (node (lf 112710479093893) (lf 1008916280780783688) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094124061) (lf 12819251250) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 9003002007648207601732) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 6107389979) (lf 7084387473004291375120) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 9395732492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8255266891) (lf 3162451)) (node (node (lf 303139) (lf 109964048269376) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 1044932977064558628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 138555110105316) (lf 3539327))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 7852236837) (lf 1135017065582329928) (lf 7852236837) (lf 7852236837)) (node (lf 68725718556749) (lf 882806689282687032) (lf 68725718556749) (lf 68725718556749)) (lf 2056383)) (node (node (lf 13892968591) (lf 1135020368882270286) (lf 13892968591) (lf 13892968591)) (node (lf 11806208975238779568160) (lf 14093639762) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 9002956974950468698186) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 85837127537679366701088780) (lf 109961632350236) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033081294923) (lf 108856349065236) (lf 50033081294923) (lf 50033081294923)) (lf 1957999) (lf 3318163)) (node (node (lf 1035927981531652258) (lf 131954818023496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327672045651) (lf 1044942872669356068) (lf 64327672045651) (lf 64327672045651)) (lf 66528306077753) (lf 927848735286345744))) (node (node (node (lf 13490004101) (lf 1008913530592428078) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669479) (lf 9298276029010826690656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520908) (lf 990899676335603772) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 8657838145)) (node (node (lf 5570224147) (lf 1135026965952036954) (lf 5570224147) (lf 5570224147)) (node (lf 1728707) (lf 945830694041583624) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1099005860212736104) (lf 16577798375) (lf 16577798375)) (lf 3473719)) (node (node (lf 221207) (lf 8265105201110486532124) (lf 221207) (lf 221207)) (node (lf 51132458688581) (lf 945857082320945172) (lf 51132458688581) (lf 51132458688581)) (lf 62129856946281) (lf 3342697)) (node (node (lf 25841409253391) (lf 14630469716) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 101166210285606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445854497302812360888) (lf 864780749122306076)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (node (lf 3959873587) (lf 864791189650931766) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 127554758180906) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732084845)) (node (node (lf 42333143965709) (lf 1080966176089964602) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924883483) (lf 105015306240036) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101304993) (lf 909834884116725828) (lf 15101304993) (lf 15101304993)) (lf 3383707)) (node (node (lf 14429905047) (lf 105562780467216) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 127552476479496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789404873) (lf 3211591)) (node (node (lf 6509830161) (lf 123157516910646) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 990907372917112852) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 3219847))) (node (node (node (lf 4630814725) (lf 1335380) (lf 4630814725) (lf 4630814725)) (node (lf 4094058517) (lf 1135012667535818816) (lf 4094058517) (lf 4094058517)) (node (lf 51133398294605) (lf 882806686598266936) (lf 51133398294605) (lf 51133398294605)) (lf 1056891)) (node (node (lf 1171471) (lf 112163272949836) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 1044940129259290680) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 111063962566726) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 14698127515) (lf 8265006115321614434320) (lf 14698127515) (lf 14698127515)) (node (lf 57729259986953) (lf 882782500026875916) (lf 57729259986953) (lf 57729259986953)) (lf 16846250187) (lf 3424597)) (node (node (lf 1368227) (lf 117660629778496) (lf 1368227) (lf 1368227)) (node (lf 63228026200147) (lf 990893079265738788) (lf 63228026200147) (lf 63228026200147)) (lf 8121147447) (lf 13086916643))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950966112276) (lf 1117004865827668044) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 105181121531399715726983244) (lf 111063023042616) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1958079)) (node (node (lf 10035172900632860393480) (lf 123156241842260) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11806492703664705568800) (lf 15570108511) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 14093746258) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 85837127663781805736230924) (lf 119857237147676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99739700883462732043010058) (lf 127550328438804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449731119) (lf 3473761)) (node (node (lf 1400875) (lf 13690896460) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1098987168514752548) (lf 64327135158293) (lf 64327135158293)) (lf 13872528070710259417144) (lf 981891930814890000))) (node (node (node (lf 5033271307) (lf 107214598209590) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 860285394489851912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232406172) (lf 13556596796) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 17249050817)) (node (node (lf 14161240211) (lf 1117015865977405536) (lf 14161240211) (lf 14161240211)) (node (lf 97926681079912863791333380) (lf 9127100424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3522875)) (node (node (lf 1319067) (lf 100067235512366) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 120952453562388) (lf 51132458688525) (lf 51132458688525)) (lf 1657395039200706664) (lf 3285391)) (node (node (lf 11142328850567594819598) (lf 16912449620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650887) (lf 7748515307749944885286) (lf 16577650887) (lf 16577650887)) (lf 8389615675) (lf 927848736091652124)))) (node (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (node (lf 63225878437907) (lf 864793388674187322) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 101167015591986) (lf 138003542139083) (lf 138003542139083)) (lf 68726792364093)) (node (node (lf 10537246859) (lf 107215269298240) (lf 10537246859) (lf 10537246859)) (node (lf 855786745484361882) (lf 1826852) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876647) (lf 13154222148) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 1319049) (lf 9664364560) (lf 1319049) (lf 1319049)) (node (lf 113812943986823) (lf 9395404812) (lf 113812943986823) (lf 113812943986823)) (lf 9150666052579048063176) (lf 3195211)) (node (node (lf 12953329821) (lf 105565599039546) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339913230) (lf 1099005860212703252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8389566549) (lf 3441021))) (node (node (node (lf 107761535877253) (lf 14362001475) (lf 107761535877253) (lf 107761535877253)) (node (lf 7852154901) (lf 7896125307828606435400) (lf 7852154901) (lf 7852154901)) (node (lf 51133398229021) (lf 945857082320977976) (lf 51133398229021) (lf 51133398229021)) (lf 974959)) (node (node (lf 3154239495) (lf 1008918479804039244) (lf 3154239495) (lf 3154239495)) (node (lf 516155) (lf 13154902084) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 13288439878) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 14698111115) (lf 8043699229632225706000) (lf 14698111115) (lf 14698111115)) (node (lf 13490512009) (lf 909804097791148044) (lf 13490512009) (lf 13490512009)) (lf 62129722712141) (lf 3359067)) (node (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 108856349261860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130775) (lf 734172510832263184))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 9150566957436944203852) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977949) (lf 127555697705016) (lf 123709890977949) (lf 123709890977949)) (lf 8658067569)) (node (node (lf 1224996691971768328) (lf 138551552344148) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1597507) (lf 127556167499880) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 134155183489116) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 990879889489084556) (lf 138548935098396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129206509478091) (lf 945847186716147732) (lf 129206509478091) (lf 129206509478091)) (lf 16175194287) (lf 3162467)) (node (node (lf 12550791339) (lf 131955086458956) (lf 12550791339) (lf 12550791339)) (node (lf 64327135043605) (lf 14764703780) (lf 64327135043605) (lf 64327135043605)) (lf 16712130793) (lf 10469269532))) (node (node (node (lf 10403029131) (lf 864793393975787578) (lf 10403029131) (lf 10403029131)) (node (lf 8120639543) (lf 9127583752) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 15570108476) (lf 778319) (lf 778319)) (lf 17248952513)) (node (node (lf 1237015) (lf 1135043458626453624) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 101164197019656) (lf 125907571875973) (lf 125907571875973)) (lf 9076870068535266164902) (lf 3440961)) (node (node (lf 1269911) (lf 113261375242286) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 13153894420) (lf 59928551661581) (lf 59928551661581)) (lf 7852679251) (lf 3482023)) (node (node (lf 11745419407) (lf 136353804124246) (lf 11745419407) (lf 11745419407)) (node (lf 15101255881) (lf 111061815083046) (lf 15101255881) (lf 15101255881)) (lf 8255266875) (lf 981874339434151964))))))
set_option maxRecDepth 524288 in
private def p21673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb46a44d4b85da352a696c2ed1a5917660dd85d89a470afc6914b4785da2d1a2f0c03d0bc12eee2328bba840b0b2c10243af890e0eba679c2ed19e5108e241842286070ba4181436b85da0daa1b2c2ed06c90d8e17683628753121c1d443a7890e0e9a1d6c487075909ce164827284ef0b2413b4279859209e21e2c2ef07890a9e16382a685430b1c150429f858e0a7a0e9c1b703a5073e0db81ce83ab06dc0ea41fb837207ea111c1bb0445089e0dd8226878f0bbc1e341cd836e0732196c2eb06590ff624283fc84eb0b2413a422b837608aa112c1bb044908a60dd822883cf06e40f3432f85d60cba195c2eb06550c9e175832686530bac194436785da0d9a1b4c2ed06d10f2e17783ca8857120c21544278906109a212c483084910a62418428848b0bb41224499890212626b8c2ef1ae116f60dd85bc9a1f0b246874da1806a0be26cfc4b30b4d1cf63ad873c8ddb1e343764b61826a05725afcb5f16c10be617082f89b3b12d400b81d09b3711e4337848e97ef0aac6cc43c985de0f225afcd9b16be0f7c5fb4d9b87ae0f4c5ad4d99888e363a6cbc3d7194532961ef83d71949365609f80c3031905ae333847d1b1a0ecc39f87410f4a1e743a88739091e05ac1f64d938cce111c6c08d9183261d740a886bd8e0e1af26c7c1991af136360978601076610526c5c1a30249362630482a0892711e4249430780760c1a6c3c4f30a4936162ad8559098109c6164810b04e1360e3aa878b8f1a1e2a6c0c4790326111c247481b8fca208c427881b055635e26bfc4f30a4135f65ce8caf07aa33a21e4c59507913026099809f02b92fe6339862e96c32d8460483d517f135ee5be8c8707aa31c21e4c0f9079135e623c866f091e349c16a4d7782560ecc2094d7585da14e42604309807a0c22151c2c7054535ce0bb817f024935c62418485078935be27d84f70cb135b60cd81249ad718241514d218ce6348216ec67705b935a617783c88a1f1394023850f1acf019c3b6869f8e9e1a7a6b2c10b04ed342e0db84f3039d1b7e68586de8b0302ec0fb44e989d2160413084a5038e1a4c3b342a5858e0a926b1c2c70c120a925a5c13502c52cf6264850e966f159c2b184c0966b06cc03a81dc96632cc459b8b3506e22d2a59bcb31167a0dbc59b4b3f8672132417c4b3d86ea2cc659f8b3d06f62cc2656c65f0c450dde1bb8373195935860188d5c9abf06cc03d81dc9abb133c17d47118e9e1c42309c4b10966184a34ac4fd0d29193e07e81508397193c32681cb04091d8e162868103560b7236dc68109311b5633b86308d5f065c33584790aaa0b0c05d828d0ea21d5c3d2877f0d7e1b7c3d186af0efa356c0fb80db01ba15cc2ba81d709ce011403a80250a5a13140ee86dd0db61d3c3c286910ec61b5400284a5038e04042dc81750c82049c2f882a49ab7155416180bb03e9356633182d29aaf11e433584909aab0bdc2a1850c9aa734ec33886589aa3068c6a7c0c701d113362668c9f09a63392266c4cd099e3282132c2c104c9018e031869b0e15349615e8d249a9b00ac17b4d4b81060d926a4c13702660d926a3c6fb1a8b1e9436f4d4382fa062c0744d4188f212440a78d3f8ea634f63ce86b69a77181430184c08ad714cc2b541d1836e07425a3c08306cd1a560db869496772cec64f8d2f19212cee59d837306e22d1a59dccc906fe2cea69ccb0916320dc45884d37858a0b7269ac4d90bce1482699c17101b534c630384650c6134be1bc837116650eae24380cf075534b604183689a5734ac64f837d168d34ae1bd8381166534a65a18cdd06fe326a693c7030eb31d6c3ac4d2583320b5a691c601025e0a62690c5590cb116f62ca80f9044d059e2c284c10b7a16aa0b2c16502ee059a3b8c4a50ee2152a68fc0650f2f1b2c34dc7970d35347602380669a37182432c4d198ee61b3268bc6870e111dc63b887950ebd345629585469a2714b42a34d118e1a1dce3c287729a1f171c08b82748e3b1c743ca87088bc312f4255830987160c222ecc5930c2208a22a6c5d90bc219622a4c2ed1a1d12762a6849d0a91343e29c808d06cd340624f850c875715a41d54635890e15a41d7430585d20c12319c6330c8618d236bc48707551a4e34986d68db3340436c4d0d8c8215d43d18d0b8f4a1de2684c7950e391c5617483088d0f1a1c38a4cff85d233fa683c7950db11cce086818c8d1f1a3c399476b89ca0c52345c68b0ed51c5e34587169a0b07a45d34d0385d20c1a680c7950ee133fe26e830899fb19942ea46d38f2a1b4a67dc7850db533e606f8cf78eae311e3bf86ae8223044408a8020983f044c0878020820f042408380209777181c09b84268d2f02ec06e469580b6074a16ac2bd05a916be2aa866b08f602ec0cb84910ea21d5c34b86950e7e1abc3be841701b60de42b941fb810a07ec0f345a98b5e12ac2d44bb197620a0c13e899a976326fc13f898e975305e40bf8162848b04cc09b8368847305ec0c08162837b06bc0de422f847209145d4422d983e08bc1168241175908be611822f178109165dd8bc9045e30a211cc239048a08b41208bb0984322ec60ec3b311712eee119824917552ea660e8239977608e41278ba897772eec11a8c20983b2ecc60e823d188d307e60f8bb5046a30f267ac05300ae0632679c03d070e0c22678c19905a5) (q (ReplayFast.packedGroup 6 0x27da739c193025610d46d64e718a122822737c11707f939b62da85d499a32cc41bb8c9506fe3342079c0f701e60632735c5f5087232b2734c2c7026a0632733c135054939962b480cf0759392e0828e4a9a8f351c0fa4dbb833236ea731c6011bb5398609a8d6a9c3b04ac21d864e8a531b1c70e45278a4e129c2944d33831e1ac435d8d328f5b025c0c787ad1cbf33dc06d4e5d826a388a72bce570276088a72dc045038d395e2de8e57044939660c987ac9caf164c21345d98c96176413a4e55873a394e39487569ca302cc0ae4e4f842e348a726cda31abb3574311442585de0bb42124e4b8b760992723c35d1c8d392609d818c9c8f190c323842903021b5a37ac6bb0de905462268150842b085413a4e4582561052721c1810851390609682988e171a2c3854dfb834237ea71fcd5d1b4538f601d83049c7713e41964dc38c0e370a71cc67d0c71389625484b90b55078e0f18e248bc31cec3aa43ff972633941ef83d7193e335c01e85e1060a0ffc1e24e3789b216aa71ac467093138ce0eb81ea9c631d043a94e2f834211a46fd41638336058a716c2d502a61aec3814dc18cea3702715c0bd01b5369633a8da49c530d341d54e27821a0ff2712c2210041388e0ef8d629bfb04a46fe4e21826204cc0104dfd856637f270fc13702c51c9e3a087269c3b1de42b94e1b826a358a70cc4dd0b5516be09786010b5d385e322864b0c611aa63548774969702cc5a581630c6204cc70ac6051c27079c0f54e118c1218c2707c34f0aae0e722c7c58f0cb138362ab81f49c171a2c3654e098e061d642494e0780620262702c60708ba18c23c1c0bb0aaa1e0a701c1290556054a6e8c2b91ba1380605d80da9bff19846d14d79857235e26fec5f7053537ee33e84988e6713746814485890a1cca6fcc7770df9369e6d385729bef00f41824df58cea119c0d44df382e237726f8c6d10e2537be0c381249bdb18041a7841683c3078429d4deb983e09da6f4c0c1073d35e60c8844d1af1379e308842a9bcb029404d80209bc716ec08283ee9b6b154c6da4de1817a0e7c19b85749bbf02ec6eec2d51b7a036a6e2c5430cbe115409585f5069e18946e284169bb704bc20b4dd989e6375e02781d09a6734cc0a94dd58abe15f26e9c4f303a1374633182d49b9f04dc2144dcd89fa0cb26e5c18101d1372609584411b8f17d420b4dc58df21e826e1c35d0851370623386389b7334642a54639834e12622bbc1931b7115c62bb86390ae136fe0c8866d05a936f635887029b4b11ac6d24dbb8cde0b526dccd5f1a7e054a6dbc7590dc936d605e839c9b6713642924db18efa15d26d7c0ab072936b60a98dab9a7e368a6d4c553061a0e7a0d4c1a90931369e6bb84929b4b068424c404d809a01ca6cac12b0bea0ecc20a4d8d9b4635de3ac87809acb1a3c3874d618bea10526aec7770ea535666af8d5599ee03726a6c2f71a831c443604d2b872a0e3c1ae84729a531b1c3a8404d809601340c64d21800a1b0267cccf91abd33c60ba87608f07036c2b986b30f052cfe2ae857c8f5f02f406e47ad8cc211346d147ab8dee1d723d4c0f90b2a08a2357c2c70d5d1e9e2628d548b5f10c42d7416b8b6a05aa3d2c2c91ac913a60d884e88a1f0cdc28747a3832635023cec47b1aed123e333848e8f3734ac6944795890636523c6c47b1b190dde1bc83768f0b0dfc6b0477f80562cfa36dc6051a41160616185808903120436d476b857a35623adc2e11ab91d3e1708d4c8e8f0b8c3b542d7857a0b5a0fac2c303e907760d981dc83b706cc0ed4697832a1a5a188c2e306210c5e1718316838f06c40e341c5836207120fbc2c303ed0d66172835884c70b0413141f3858607ca383c2bd19e10b4e15e82d285a30af416842cf857a0b3a17bc2e105ed0bd617082f485f70b8417d43bf85ce0efa189c2e306250c56171831486330b8c18c43bb85ce0eea1dec2e70779104e23d8412882f11ec20b439d88fe0e7235bc7070d6d1c1638387048def1c1c37b46e78e0e1b9a359c7070d6505d63ad81748d771d6c35d472b8eb61caa37cc75b0e8d1ac63ad86b08da31be436846a98df21aa2350c6f90d4100163a780048d4f1d3c353477d8efe1df2394c77f0e511b8e3bf86e28e6f1e3439b46e98f1a1ba239dc78d0e751dde3ce879a8e831e743a047238f3a1c8a363c7a50d8d1a363d2868c8e7f1e9439f47258f4a1c92378c7a50de11bae3d286ea8e9b1ddc3a6474b8f0a1d2a390c7850e411a963c286a48d8b1e5436244918f2a1242397c7950e5d19063d586408ecf1ebc32047658f4e19023b0c7ad0c811d7e3d486408d8f1e8c32044a58ec21292362c75f09491b0e3b384a48d831d9425241758d8a05d235fc6c302e91ade36381748d231b040ba468d8d7e05d2002c69100091a2634680048d0b1a2400244918d0a00120a8c19308f212443a9879d0d6e04a40a8879b0bee188c3a887a50de208fc14cc2bf05310a6e15f829a882b11ec20a43eb88fa0faa1f6c47d07d90fbe23e83ee873711fc1cd439f88fe0e7a1abc2e506ad0d6e172835a86ab0b941aa43c185ce0f026d1c479091d122e23c848a891b11e42464d9b8332366a6c4c2c71b110c1e174830685bb0b1416e430985d20c226bac1b91ae935ae1638d6a9abf065c6ab45318cde34920e5c5311abd032e06581ca9a93) (ReplayFast.packedGroup 6 0x22ae3858da28edf19bc69280c10aae351a3a3c6a50d391cd634982d68e5f19ac6af870b9aee15d2369c66d05a11a4e6d887008c4f37e4311457f8b1235c229fc05106511416330862689b7115404b818f0cbe0ae46f98e2c898718440a082a48947016c6e643e988f211142cc848f077f360c2ea43978ce6346a180c70b0a190bfe0798d6884bb05dc6e541218ca215f2011c6070845000e29c8368800300f401d84dd06020bfc26d800100060f5c58d800300460f5c5a4402380060f5c5f2800307ae3394011800307ae2b1426184a7037a1b3c34f812114ee008c0de86c91a12001c66583bf19820e5c19541218046130c0de86c90d0e0f5c1e884a9094e0024003836906ce0e5c12e848319be2b6c6608421065a0e8c1fc818d048e048474543c18242046c0c64003972a000c5a843bb88de04dc23b41af88de11dc032c1370855000e1278b748003008c0048007158600040328b1f172612a426184a716a22e540de86cd0ee61b240d782e70afe000c5c5852b06f21b142a385051479000e2bf81bd0d921cbc343836906ce103c1cb83c10776000c1f4832d0e8e2e22250c23d16c90efe03b852b0da501965728af1049e2ba2000c00b0012001c000806504a62bda032c06504a60c5611f8bac84bb139419b80470629019625384c304a615fc07684ab09520b9c128824b044e019438d87350ede0efc1e083e9081e0cb41b48bbf09ca0cdc02383150a1a22ac51e834f0d8614fc5ed406584ba1a4c0328ba104ce2eca0e3c6090c5d01962738e5a80032d246728b1b095612a426184a717ca03b4011800b0012001c0d781bd048e1b243678d090e5e1a7c11d824d00ca0004022804709420cac196839707d20efc1de84a3081e0da40e386d386f20d62250cc551856024c5fe41c798b230b4600809384ce089a032c72f0da61a1c011800b0012001c173849100ee2b24113825d00ca0cdc63a832d07d20efc1de84a1081e071c1b48c0104ce3162032ca3d01260192564c009000e30b41b48367081e0e5c1de83e9065a30ac3a3c3370e8d292e2a18a4a95872e445618ac597d609346454ac384a62f82557c37f05ed2ab62e38e6e955700441b34aa9805e00a45714aa389ae00dc0de4aa18cd20b4c3c985d4953706447164a8195022ae254cc3710a56152a540ca9b150208d45574a978bd216a23c9c7050f252a361c48eb2950f19a416b475b86f61d6a10dc4a904352a065408a9a838b1b4c0e24a85896612ac2924a838016006405a4a819522094c56d82c705923a9253ecd190a8d29de19b8d1c80f701ec53b86570c923b042be82cb058a29ee055821294f313942864a7795463b0474a86570c920b2c1628d430dbb15f410946a78dba1a9c7504a7585960b146a1821294e716246b4407b95463adc03d40638056018c17c4a1580560bdc389874f8d42019a03dcebd00f61d3c26584c915311d3e56184d7154101ee75e807b1545160e19c8b3c8a171a2c285421d88320f1210dc4b90b4d086616382c9059608740e6407b858e0b24165807b15aa086410d821d802608ac25981ce84370b2416581cc84333aec16482cb15562ab454b81cd006e013c53b8ecb0379020600981d480f73aec16382c9059606d410d8ac315922a8456f82e11d2a2a1419a807b151a0dfc3a78709043207340e780110962137c0f386c50a5a2aa203dcebb15920cd4023803705920b2c10e8acd039e0b1c16584b109be01ec554808103cd087675d865703160b2416581cf09620eb45a3421b958a087410d8e9514f1086e10d8e95150d086e50a8a7b1d8a086c2968a728437285453d821b0b0629d253dce9514f929d601b8ebb05920b2c0e681cf1d2a29d400884b114f62a04343836906661c2420c82f706f62a0a10dca1505c2086c0da84a50e2e29d675d82c9059607340e78e95008200442588a7b14fa0d9c19983970e8d285601b82e1043606d41b8852b04321b0c36881bc84373aec16482cb09be13940ea804f14f5086616382c90436086450a4a739d2a29d210ecac51d2a29ca03dc52d05c206d416382c906e201ec17b87090d8a124410f821d14292b167678ac49da337c417b4ac59d762b12767cecd15353b2e0158eca9d9b00a40de8ecb866e011c764c6cf0d3e019a763c0470d32019a762c2c705963b0e29c808d03cd3af655182c905963af425381ce9d833adc5514ebf80161c52568cad1028e2a4275ecebd15451e5e3cb81bc9d7b0b241658715000e073275dc2c905963ae627e805b03a93ade16482cb1a153ad600880b4862313941884eb3883234b2758c05106593abe26e83089d5b16242d24eab86863aa626d83029d4f1dcc2a24ea58b160892751c6a901313a8603a80989d3f14b459a4317866e139402383169d3b13741834e9b89ba3a661a283069d2f0d1c26d83069d2b0b24165804f03993a4e2aa85729d230adc3b54e8f857e17dc3634e5182f606047284e8d85620adc50e4ddd8cda06546ee4df19be206f22c7c5930b1d18962fb86249d172db4631825317693a2633e81a89d0f16d42e84e55832e02f472a84929d0b050430884269c9b19847264e83818603140104e8180da01a40104e358cea38d26decdbd05ad12060d584809cff19842198da29cfb10c41a78cc69cf719bc73b4e79832e38aa73bc19709251bce22681528ddb1bb43794e75889a))) (q (ReplayFast.packedGroup 6 0xf1a77ccefd0a121c2a5cbc5090ae92e0e5cb83d317053b5e33682d69da3135c76842638b6e098a726c66d0ae535de77d85719aee15c2704ce090a61369e3358da69c3b0664249c66f0926349c6dd4dfd82f2061c0744d2381560e3a3d5ce590f5637f237ac2af1a461bd470e4dad824e3be26a3c4491b4524e63338ed71a8d195648189388a6b195c32a853503ce3cec042818c84cb09940b78298992f065c6d64b318b3211147264377966233441bb838106fa325a6d6c097089636b2497c46707292416326864708da18c2481c903120a0acc4974c3b986e31141b88c3a8ddf1b8c3774f49807202d27a3c4371e25240e15682b912053a462cd865d032a0a0c7488f458f2639b27a1c24d17293d060cc84928c431ddc3104f3d9e7a008206bc0d71b450c6607c83ca8093012418c432386460172771c191056a3b8a00dc00d003602d275ac0071d693cfe1998a78943b0abc50e4f3d8cae19540788ef29e7702247974f398cd20b4a676c54319d93cde27a832e9e6b162c1134f33818e0ea251cc6670cd228e2771c6691dc53cc6062805c9e5f14d40f34f2d89ea0c9a795cb8b17260dc45bf496385520ad415b89629e5316d43b54f278a660d9a792c07f00fa0632791c007001203421cfc5b5061a0e7c1f74f218896275a770c34b08060cba76ccd771df536ae23c8ed91cb51bce2268dab0de5095e094859d01fa095c770814c9e3f06ec13c4f1d856a387278dc30d0926394c6f44f19802a0caa71fc4451c7d13ae14184ea8ed7064415c876b0f263c42789c47f1bda1804789464f82520abc3274f17836e06ec1394f158f32188a789c7410ec9347e0148d1f180138b62b28e2c9e2319742cc85d4822f045c7888aac9643167407e809716413c462ca82789def09f477b4f0f8c0204bc20a4f058cc23c12786c2ad0bee3c2e2cc86229e1303440c643bf8cce167422183be9e0f167c07e83e49e0b11242454f038b3a166c4fb4ef9876210aa700cd6908552946528859d149d29862ce8a608e4f37b43938e009c7f0adc76e4e3598be314c1998c48877f0efc2454dcf88ca373a60bc6670925303e60b8339181d364608b8278835706ac71a45059c7e14125f5c10507d912866c88da2847f199c507423d847a3be411f8bea862b12845f2831516a108fe11f8253175d3c0633084451b451a6e34d8be09dff113415c8edc962f2c5c650469b986a2f2a342c69b0d0910a62148423027635a277ec66b09253bee335848a9df308f45ab4ef7856a2f5a1cfc173073d3bd657b8bcb06722f82779c0f503192cd66838b348c2f185c36344eb856a3b7218cc4eb06313bc60a0813907953bbe08b8276838b07143644ed1806e3b42753cea70d99035e67b80d682d3312457f833518a5055e2f6852682ab05540b481569b2703f46c941518cc20542776c9bd05022662775c2890a4d3ba61c583048e9f199c3a7462d88c218b2773c141054d3b9602d81d09dc70b4c3c985d687f301641fc832c9dc31ba435c4edb8cba166c2ea4bd783323b6a57ccaf9066a2f5a76fc5b70ba93b766cd8d270e0d3b6e3378e090e0d3b663008d288e9f1d3c2494ed79b06124a76ac78b0ef53b4e07882269d9f06740ae430186020bda2bfc14912bd0186014806085ff15fc17f4db1885e36c21f4c65d07d11bce0c986f29bbf06546ef415185620542739c0f51ce5396e0c98e5a9bf3065c6fc4da1886a3682707c02f0379346e2648d1a872f0b1c1cb4a99899e2a62700c0c11c1d37b60978dec9ba306547004d95887636523cec43b0f39123e23c848e914f135c4534aa9806e2aa26e1c1911ba12eee2308dc28f0b0b843c2477f85c21dfa383c66f0e0d120e2418bba914f00dc17b489b89ca139c5fd480b914e3b3c44d82ab10153b3e15682b90fd5229e43f88a705661fba0edc0750a5a076a765c41906d13b2626c85e50692361a762c4ed09de1962760c58b0b5509962db82649d7f077c2614ebd88be37ea75dcda31ca60e7a759c24704962be228fc4b5095a147a65ec0590651323e299836a961f13d41954b0780aa06321cdc0bd07351e5e5838797161e0cdc64e47978f2e2c22583cc8f0f2e2c1a647cb0f191d30d61998bd4962f33041998ce28943128411d8253186112862508b94847b08f461a825316cd08f611e823b173d2c3e19c833519791e5e58b8333161d01863cb80609ce706140c1858f0451121e24380c7031939be0db82eb09fa34ea72dc4351b45095e10b82569bc3154c05e87030e021ac4395877d1bc20372724cb8f17be094c66f4e2d8ac21302701c45b06ba391c24c817702f610a432686d69bf302ec72f8d5e9be702f42a9839e9be3022c21083689b9b068c3ca8e81090639226e5c19f1a6d36860958da09b631e34718848c9b43064c0a94d718322380a6a3c6671cd934961e384ab1d7d346e1998da09a3337c417c4cf98cce39ca600c0291801322e01c80e500e531d60148ec898b31e5c0334c55807a340a616c19719f130ae04781ea9803132c0de4bfd8b6e1b1a5edc1990cde0b5c6938d9a877312441dc86c4977f17443c5875e8e9f360c2eb46918e761a42208c52b06ea10441aa46c38e9e1b0a5d0c00b078d2ba61428d3695c7023429c836a95bf162c1144adb8c2a11ca566c01106d52b2601b8df105f52b162c585ac958703047064a778326) (q (ReplayFast.packedGroup 6 0x1bb67298fa68d83065c60b46a78b8e3642252c6a71d3d0ed60d28f78862f0ac410b8e4f0dda392a002c04709ca0b9c01284c5036601d429684a50d821c5c00283b5062d3ebe29b841f06d10a8e1518ec29f572d947d58bac8b5b13742d64fab849a308a614c36d1ff12df620c83ca96d32da411d824d18512da65be823516d11b662e08faa8a970aac6df41cb8a961b640e54fa382520acc0a9467b8cf63eba3a2c193086a355c71884148e5312a425c85ac82db0d3c300812f1bda105c3a2816d0e520e7206fc1ff03a1036606c816d01bd1c0633286ff0e021e2c3be8fa30bad4006331812b08822a6a7ffc431069e105e6d18e31082d0e0e71483829ffb182436a4ff58ae2357a5b5c2b104c91c2e2aa866b0e163e9a20dc41b07892bc65788b6a94c33fd45a446f58dea167c5304ffb86322ab27fcc3451c793fde1748b3a9feb32841bf8ce49fe732741bf8ce088af194422b827699df133c26484d319dd3fc64f0850913bd3fbe1bf8be29f3f12c425485209de712d4256852084eb06e47cf410f8592043c77985c104e93fb6710815c94fb134453e8eee9fd7139c2864fe98bca36ca76dc10b0592196413c829d1ce51e1e296854a892306cc03a84908a0b198428246eb870e00f405a41c5838a06f2132c27f042e16dc2fb82650f0e3b6a132c6eb0de20992693cfa71a4e3b5a0d0c1370342117c0b04e4588721e3239cc43b1c89159e3a0873885970b2c2b386589fcf13c41934fd18cea18e209fc13f1fa13f0e01c8fc29fcb0cec7eb4fe383d2130a7f0c2810ed53f7e0a0861105453f7638282d49fb713c47584fd9895e12fc2d24fd789ba0c0a7eac4dd1a0600342604a4f89b21692525ca4f149628f27e9c28904253f4609d80209f9f14942be4fcd812e2a6a7e5c3a7075219440c383fc9f93181c2154e43874e0ea43268e429bcf05046f34fc78aba1b5a3a6c0c707591c761f884191d9612e41e244598e9a11621abc03106ae1c7417b4fc58cf215f21abc47f08f60d5a7e1c08300410d5623f847b0a560d52188c47f08fa0c421abc07706ad35966b283bd88f611f407683bc9dfb19f459f412d808e0c4a03ccd0700f2077409684908bc311b431943ef9dfa17841f74fc188ba12027dfc5a10b4638b27dec2c90b821962001c08d0005295e02d8a568a33146428a84c09f7716fc2f74cf599ea075252bc4fd0655294625884a90a4929362c7822491ff29442cf859b1499237646e88df0b3a23fa46ec59f0b3623722c6c5910b1a196237aca590b36295a2c3c2170de916162c385850cb13d160ca86691e8a0b5a7dccd2d0c1e14e41524fb7854603ec308860d0789357633084450b3e17dc6ae848a9f6b34f437e82ce9f6719b47044fb18ce23ebe0d282891a6d3eb62a985729f570a1c3d24fa9885a2f6a7d3c66b1ced3e963328e770eaa1d5c3c5877d0ba23e8e31f857487870f0c2154f899f12271a7d0c3271e5a3c0e27c86589d1b3c0c7d04a279d1a289a7d0c9f50b3e284a7cfc1b704093a4674889d29f3b129c6814f9b80aa0ca27ccc555172d3e5e0ca82d49f1f12ac6814a318a1215547c78e86944f28c41548a269bc306543368de105a91b7e2aa81f70dbe2e5a674c0b308d205925cbc665172d1e0621c83b319d10e7e2a986650a1215d43bd87810e760e7a6decdbd01b53de608581248e573de45c8439f8e560e7a7cac4a71f1a0e9a7c9c58907892d665ac8cb29e3312dc78c4f9180e6012c02883ac9d2327244e889191d2226ba7c7ced50ae93e3619680550dad3e2e02880729f1327d428489f29f0f14dc1b14f858c9a190c2be4f838a2e146c69d4ef98cca3be27c0c1a505b938260cc8e089eff181c4914f7d8a32145469d4f7b821609e253bc66b14ed3de65bf833317113dde4a689c10566267a7baca03141a11044ac4b71888e2dc20b5c42f02d52c7626b8b1c9473199451c41178b8e045a6f4c5571bd13bbe2688e0e9b9f181c6e74ee58b8e3bba3d3c4fd1dc90ee617383b885c30b843d34b4b88da2d2a7b9cc6116520dfc6244f71837207aa675c95113460aac4d84be791ce23b41d988da973f14cc1b1474b80a22c3a22bc04f09ed0bee17d84570e961c325accceb07aa2e7a5a9cb5317ce2d625a9c3d307be2d4a7b7c4470876280a7b6ccd519720cdc5894f6b850226526c6c66b1b1a15ca7b4c9af13a20a044c84f619ec226f27b3cd8f13993d964d78bdb13993d8e4f089b10502264a767c9b117b62772658c25d1d9d31964dd89970502282a628c199032625325b8c42f12ad2dbe0838d8a96d72dac5b883d316dd206e40d884f0332208a625c64d0c8e18ba5f4c62f1d5e18c258ec4cf09922fa2586c4cb09a2135c65844f789ee0742585cbe306e22f62578caf107be0f546324af198a20f5c6254aef96162bac57783d315e12c2e58583df07aa2c72585cb0d07ae2c2a5f3c3d517cd2f365e68b4d07ae2f4a7b0c9ab0556256a030c04500c13d7e713840c9e970aac7a54f5d935e271c4e6894f17ee2682776ceed141d3d6e4dd8959055626a27acc8371096207c3f08bf7103122ae33588aa9eaf312457f833918bd303e6078afa9eab2c1463f833918d93d4e1d0856a9e7b06ec79e43198b2a0c625fdc047008a2fea7a8c28117b53d3e15588948d2719b43498dbe9e9b068c6fe81249e9704a454d4f3b81e6) (ReplayFast.packedGroup 6 0x14245df83d319391d0623d905d20721d8437c85738e720db482c82e905da0e321dbc3b317d50a4647b885905220edc82285730aa61554462886702d610bc81985b39ea221d22b9c8f710b20bac17785730b661ade2da85b7204516ce15f8dab0ff611b4445457391ee180423d82bf10b205ac217848b0ea21b1c2db8816876f180423d82bf10b21f440b5842f0f8e16dc1db86c70ea223f21dbc5530aaa1f3c63387c4852304bc300847b057e21640cb8fa70ea20a442da8db1076d0a467d3875108f6216417582ef0522234455688770b6e0ede36385530aaa414c46242919f4e1d4439f819708f60db430a842f082e10541db82910f7215cc2db86c70aa615544638c6710d515ce7d387570efa1d4416f87650d8e15cc39785b30a5616c6283877085233e9c3ae8751032e0bac17782910eca1b1c2d883fd01fe1adc05d80bd0e811d962a985550e8321d4633886085233e9c3a881970b6e1b1c2a98555052240cc1408d2685230bac17682ef1f96219a002c8f7057e216417582ef0522001445b88bf1182219445d87cd02d611e421786011abe2ff445c400590b20bac17682ef1df641e400288db11e623b40b58fcb11cd001677d907918ce23dc15f8859000a11ec3008c8d2072236482e86410eca10dc3be8741172e1e344578c9388062392646c60108f6319c47b82bf10b20bac176843109161d6464690610ec132362da85b710c216bc3e34005857e216417482eb05da0bbc46a88eb10da21e43eb844308f2122c05d870b0aaa065c6fc87510eae36346a286c7188e0de41bf81f50bf60374646800519253bee47b82e91e8e40cc77d855302da2354475886d0fae110c0cb8e551bf236340478d2e9e8f23dc83d816d11aa23ac47687d70886122c0cc8e550eae363462390749df723cc476904910e10a4682290791e8e082414885530aae21c2148c47f11ee0afc42c816d11aa23ac476886d08863bec3a887591a8a21e43b0820d1046363c1488ac290f30bac17785b50b6e21e27a3c47f11ee0afc42c82eb05de22dc45f88c110ca22ec0b5842f0c0222e477d8bfd955a1d445fe887282db3d1c218816c9e8f0afc42c90391e8e236283dc63d0aa623cc4768199025e3ffa83cc8f7057e216446288cb119a232423c816b085e180443a848b0b6e1d643b0855510ce3d44819507785da0bbc21583bb084541d61bc8e78a0e713143b84d2385d20bb4691507185d20bbc64c83df19b141be5ca83d316fd41b61778b8c861b0c3465c4b4987a62d2264ac2e905da10dc1a782f3192941ae3338e5a99f3199c72d87531a7a064c21a812b19f2090c0a74a318cca28c26aac1971aa93c6e2ab8f1a977f40e415e905d0a122efa6e5c8230cfe372a81cc2eb05de16d42db903891c311f423d88e0a0b702f405d905a9fef007400782ed041a02d47fb487585d60bbc43a8aad118d1f1e17582ef0f8d41a6106882290c30bac1778861155a21aa40bc2eb05de21045568816a0630bac17785b50b6e40c282ac20f20a9419e059816490f3238455688788c4318843a9506585d20bac07287969e9f3d3c4025063841a02d2830c54f074d0af615e82c3206621ba82fc30d1bd141762a9855520b7232c633886ea0b3201423688bea0af066c5b05055855a208a829cc6710d1367604b8df88b830a1416690331b3a09c20c2c1850cb109ce2e08272a0a304d414f4c21872610042338c209593135c564504f841e208a379c6610de5413629583710a8d21962aa855310ca319c45a504b80e61e5a824c4310e4d411e230902ea08b0bac1768f329f930bb41778fc8a08702ec820c19701b5397e0cb8e5f1b45409e0cb8d8c88d311a48134e31889a064c3308d951c62368a81fc211016940f617582ed113d0e4e22e902e81530ba417680a908da0e4a81dc1a5050a0b72456c2ed05de22046f388aca07321ec55688e4a06f2ab44394e7d85da3fda3e3c7c7155a1f4a47ec667091523de73e88f70cd623f273ec6650cce23ca47cc2ed119e23bc47c8e7d118540d611c8204998f0dc46635033840e208a818c7e9155a1ff2817c2ed05de008a816d02d08a6113446c502d8ff61114402502b88be4092814c0971859319e2b482eb05da033c1d74b0198ce0ce4580502781660e4a812c13708494086227843711dd37763fd888b9116059244fc55d074d222e80f81811116236409b88d505d20bac17683a9118a39f41c688b69117029c80f808f026a222c0c087d10902227c8108da51bf6237c46d82ad1bb9408617582ed017602f48104635819e18d2811c877155a2342810c8c50c6a21a280fc19b02c13c562fa8d950cba166439f8f14a03b37dc0af501b8a86363280bd01713b940660cd8e689eeb0ab45984b7196e23dd280ac10b050a405413b501792a23bfc4f1501589f2171c7585013850a09c2808c2851dc9403e650900d972a0f5466c500b855a18922dfc4f90b7e3ac2804c449088627da3a5c55d0e953c267928f089a33135c68c5007937e26b41568a1298af0dc462b4bd18b120f2a586cb0d163a2f442628bcea00b16842d184c09a3300dc68c41c78cee071a5a2cff316890cbe19784b106d52ebe5ab8237175d400e06380c306cd3cde0188e4f8992139c1804e4b922e0a044894da998fe338c30d8ce09b23157479b4001860a0004181474582561d1260bc0bd1b52)))) (q (q (ReplayFast.packedGroup 6 0x1941328ddd204a216422084bd095a00142d2828d003e007425d8599088a108c37e90330456079c6198c1b051e3222032c2ed05de00142e0846f00ca216422088b7117e108c411801f0e4e042c14285d88e4f1704383c85908822dac43945c185d20bb4059838e884717dc0cc8f748733110442c8599084617dc25e84ad000a1694175903911d611ec09785c11b8e1c1c479903d11961c9c1cc8cc08e4f19742fb82bf0ebe1b1c3c587991e223c3413d8dca8e0f166432e8bbf080622ba2e0d0390cba17dc15f873f0df21e643b08f0d20ba208c10788f288471bf4220885908461704472903911d621ec1db85671c89170637e85c10847238442c84410cba17dc15f86b711b221dc38388c50e4e1c0c3b0855710d240cc15684228dfb2164220865d0bee0afc17582ef155a238437e86b711b21c1c46287270ec2155c4349033055a363a393c75909151c1e6339045207a21a43e888db1f4e155469446fd85d60bbc55688e110b2110432e85f7097a12b400285a5057e0bb42cc86fd11ca40e44758e4507661be46678cc30ec20e6482e88cb207a23ca37ec2eb05de2ab42e0c5c1088217dc42c82b11662065c0cc90690fa51706470844110b20ac40b585b50b3219742fb8b310c46065c0cc87990fae40cc747904510da155c464446985d20bb42344441800a217a212c42d204a4082211c2810e0d0996002885f02860bb41778265085a40b4220845311aa109421181770c861262132c2b310b219742fb8005051a12f400f86fd0d6e2374114862304ca1e7c43b878b0baa0a0c2e088228dfb12f425680050b4a2164159859905d20bbc6bd429191be23bc2008407052222ca2d9c5b308aa114446f45b39186114c45b40058b660014817842d05de120c1c9828d041a206a2d9c00505de120c2d987e48d7b2164174833105e6147c2848c9c8d0b1a1403345b3800a411c817842d072621642d986bd117e199c0c987b88d7b16cc00e8005208e003c1778483016a3f24093839310b212f425685ab16421f6c1578d928b6700147e48127208e0e4c42c88d9116e1f4433382af192d0a4642c82e905de0bcc64a8ca30766231c81e8be70a3e14246554005800a19d431c80051b4a05b44238859085a0a442d986bd11821fcc827819105561f1c20088b88d7b0a44002884705da0bbc35e8c670dfa2334200834f17ce331237ec20b0d7b0a4421680051b4a211c17482ed0e4e21c43f3903d10ce37b43a486bd0dfa208c6b8808f16751c9e148842d000a369442387c5101240f439387f68f8b16cc148842d000a211c42c86fd1046064415587c5207a10043e38727118d1f1e334878d1fba1d223e2c823055619a409782eb05da1f14799872711991f164118fcd0fb91bf60b68da51fed16ce148842d000a05b442388db116e40f4462820b0e4e21a2148c42d000a05b46d2884710b20bac176866505221adc2d9854f0aa60e9c46246b790b20bac17786b68b6722dc300847b057e0074174800f05d60bb43b086c71e261be43bc88c51bb6319c7998869016a34bc749429190b21994216800502da3694423860108f60afc17582ed05de0a443f990310b661d8478986f90fee1e347e587fc8b670bac176854f0aa60e9c3fb4291800a05b46d2884710b20ba4176829110461bf459d85b28f772ccc5a48b408b6705b4300847b057e16cc35a46fd803a003c83146b58cca0bac17788650ec216d42db903711710a4642c8665000a05b46d288470c020074174800f05da0aac14880b516761f3435a8f9685230aac00288470c020a446df86b58e0616ce37c8c210e710a4617582ed1e660aac0c8842d108e216473e808f1ae21ad469e873f0dfa37b43c68f39050221d20b6c2e905da119c1c64005908e05b40028291209e1d046cd87510e7e1eec6f6903d0b651eee3a0885905d60bbc45b816b11722ab47a888728e8310bc21888b68b672164462816b0b6505b61488005117e1d0442c8669207a232c0b68557041621ba3a0c8bf11b210dc819886f207a1c9c4654291800a2164148836d025e0a3417482ed071a0e3c216905908da023c82786691e9e2a6a148c85905d20bb414885730ff641ac21a87531a7a0e3c0478d71209d15ce17482ed0ae50a4617482ed052215ce236838c852310bc42c816b0cce40f4300847b057e0bac177829120621fdc3fe8aad0fd23d4481987e70aae1b1c3a8848a852310bc0c988590eca41aa002c85905d60bb417788f7000a0a4446d88f311da05ac21788e7155a21f42b9848b0eaa1e2c3a0903310e2155c7e588cc8e8316dc1408edd0baa0aac2cb85e1101117fe20188b08ae70bac177816b11ce2ab443e85b70c0211e421782bf1b561b1c4048751091e065c05487dc852300141b688f70c2a0afc42c82df052223543dd88eb10f211e42b988c918ce411443687d70aaa065c7d3870b0ea2369c28185070d8e17ec2ff87708ae711e443c82bf0aa615cc36385f10bf617fc3a088010326111c3dccd810ecb1d4c69e864e8e83154c3dd836d0c2a1d047a087570efa066416f8da70aea140c2d8474188da1b5441145738ea236047d3880101521f5a148c8f7057e216417582ef08f61804148903911b241743b086f90e8221ec55688e5076615ca3a0c47b11ee417442c90390ec21cf446c83b711ca1d0420188d911ee2164174851f115e) (q (ReplayFast.packedGroup 6 0x411c0b68005003a23543fd843511b1007600e842f088e200200ec805087623aa002c0b500ca411c002816d10b20074054816f057a40e43ed880511d6416c649812b031e11ec148887b076e0414348429182da1f6c05a88592076208c148827b0b3a3d12148c0b52076208c42c84bd095a0ba417785ab05062bc20b7c667091e36040cb87c0815305b442c88d50ff641ac46c401d907202a400e83b302dd02a60548004803b001400e80a98806210200ec7510e7e1d543c587370e7602d40329047000a0cc40b6801d10b20b7c2da83eb015223643de880511d61e7439c852f0c6e17e414885d107ca0f8427284c9006a3532148c16d11b2167442c40a9815205ba146c5531c9905be05a8065208e211a054c0a902de1d5414683df20d90a362cb873720e20f8a0b7c7510e7e1d5439d88590b6a0fb40b784150bf2104c29783eb0f16001419882e905de1fec64c87b710b2199c2da801d05be134c17a87091a121b14272830f0bae0d6403b8cf881531d4439f87550e7621642da83ed02de10542fc84130a5e199c1f5878b000a0cc400e82df0ba2139405487b7051a13246a082f4851b02d430a801d05be0ba41779073194d02a642c85b50eaa1e2c333873b07d6174427287510e7e0fb40b784150bf2104c2978737003a0b7c1f283e1006a132417b87090f661b12032c005003a100c14688b902da22fc032874110b202a43aa88fc8153007442c85b502da22fc03287410cce22dc25e84ad05de1cdc3c585ab0b3a321c2ea824307c900160b6801d000a0bac17682ef01520c34691829081530a4405a80a9052200740028885033a029c5b0430d910a379c238830d021a0ff432280b5003a00147088884861b05b4206429182da1034148851f002e0ba400782eb00e61e5c415429185d60bbc08683fd0ca2191425684b51f9d05b620080b5003a0bac177816d11720a3414888b5080e0c344544291816a05b400e828d207a2304148840711510a4642c82ef0662142428f8cd4851b007445b8c1d00c902d61778839016a12f425685a505d2403a05ac8590b3a20e2032c01d000a0bb417788851bce22ea00fc3b307da05bc6b0401d803a20e417482ed05de324466283d51715007641c800510b212f425682e905da0bbc032801d081e379c1c985a5113a166465082f3080e22b200ec01f207a20e442c84bd095a00742d280b50b320ba4177900e816b23bc1a788ce803b019405a8e7d08d6007c1b6801d001e40fa05ac28d003a0db4007801f1d1237ec05a82ed05d23342146c01f085a38e2032c839051a10b4032902f08490a3600282ed05de0a446f38895051a0e6444482ef05da379c00284830fda2164333848b0eae311c00f8211077e025c3e543bf84220efa146c859000a0bbc17682911bce2254333883906da12f425682e90b4a41dc44e85f10b320a3465043bf9cf21f2a148c01f207a0a421ccd03d003d0a4600f836d000a12f425682910732222446483bf08de16ac21ec60917f10efe42c8667107212f425682e9077e169446785990bea0a3465743bf800a222400f86731c210e661a7801f1072216443c8399209d0a46475834f1195007e41c800505da0bbc00f88991bce23b41488be705d20bac17682ef1f9623341a78c9105e617fa148c8591072167425e84ad0b560bbc66c401f9cfa0efc00f842d10720db40028859003a0ba400782eb011e0a442cb843d016a07a42358e1b0f9622546168fa50d7a017c280834b110110f617580e505d210f2148c005003e0efc41c82e905d60a44072843d9de641941a5882a8523023c216836d003a003c17680b503d2373c2358e1b112a22443e582911bf222246338862877f20e442c84bd095a16941df85990a8633921dfc4bd095a169400f883906da001417582ed05de22746f3847511de39f414888cf074e19340f48e6685230bb4177834f19962e2c1eb8cc4803f20e442c84bd095a0efc2d28425003e001444e8291026a407a148c2ef05da001444e8de710721094174837706da007400782eb016a0a4479988f8884b0db42d9844f084a20321dfc3bf0c120db417482ed06ee18c433a8e17003a0ba400782eb05de3d7c0f48e1b016a0394779834a877f40bc41c8005112210dc1df82e905da0bbc6668ca306e2339a1dfc839000a40bc44882eb05de0ecc4468e171c4d0e6614183be84cb31bc1e98c8480cb110c21b88ea803f1664676400590b20afc13284410cba007c03287fb0d6e001481588d5087a0e642a188db207a2314789855708d10e6600f844100ca099400286b710b219743fd902b11aa10f423d85f7057e0e646ed873f0df21e643b0900b2066208c4348555041e236a1ccc7fb2056235423d85f7057e0d3c4628c67207a21a446d85550a510016032801f10b2110432e84bd095a00142d288dd073111a61058868873323641748399196a0ba42a188db20aa31c21ccc5f705da0a341cc854311b6415463c439985da334a146c44906e21884782406585de110442c8599097a12b400285a505d20ac46bd401f90b2110432e85f7097a12b400285a5057e0bac177801f00ca40ac14688b71176166423d8399155a22e42da87811c8a1d0c37c84950f161ad43b085d11182153c280857c87331c1c146c01f08d2019200fc01f00cb09943f2401f88820194812801f11b223ac21c8398803f) (ReplayFast.packedGroup 6 0x5ba139c37306ad09860cc8d2684bf19bc7a042578b22106a0f8c285076907be04186ea83b304ec1e141ad84fe095a0bac1930941035e0cb80d682a70a0c77141278b120bfa07fc1911e39006e07f82750036369442540ff84ea03fc339801b1a6206e40f5808f041e0844093815302ea10c407f820f024e363c40f417582ea20b20a9c00d11421f543378dde81ff006c0a980fe82eb0c3400d40c7818e1b5a093c01b024e054e0538f70824f0a6c154881f041e03fe14d812701fe0a5440a40ff842e06ec7d540b58cd602d200dc7e101fe1f0c108820d003606ec0dc82751b12206440f88510a961c0c37c8675035210b422e883710861e34200883c829b19d470240ff81a603fa093c00d03da084a07fc01b04ea06e41f581ea803706ec0dc82751b12006c07f8893055e200a07fc12701fe006c0dd81b904ea362444b82af100d049e093820d037200340f5808f029a37e43e1414d824e09d421683590da9049e40f801b0fc20aac14d40ff803606ec0dc82751b12054c3f082ab1031006e00d8815037606e413a8d89103206dc5f9814d001a0764425812708f209d430a82c3037606b40f881ef038603fc5d58175103e19bc6dd86fb04be0f84094829706da1ec43638c270b7213443b8425f9b761bec378800d03860a642fd866f03762eac13a8615035a06e40f58c27011e13443f087b51e96112c3b84175824e11e410788510cd6098207fc00d03de07c423c82c30526097c33780ff02a7083c40f41278332065c0c987ef041a1efa07fc66f0cce19ac452867b11f5006e0dc8295024e228c401801b0fb20844478866d185603fc45e81bb037209d46c488931e96114446b401b824e0a54451880301fe06e4069801b03d503fe0dd81b70d4e238c23e8191037209d46c48893025200340f5808f01561f6405d80ff0e063e5c167866904f609cc47a40ff84ea003416181bb036e1aec0ba815301fe0a7a093c295037606e413a8d89054e049c1f183e103d6023c0558dbb0e061ac421287eb0f7e04bc73c87ff17761fd2212c127037606e413a8d89025204ac3e4888f1cf22eec44343e1837606e413a8d8907c2220c09487f087c721fc09487ee87c30f8409487e087c306ec0dc82751b121fac1f1887e854f06dc006814d054e07bc5f942a7852a06ec0dc82751b120a9c3f5887f0cde0f8c44181eb011e109454d867307c10a9e14a82a687c309d4216863106b3181c24542a7903e19bc62887e108f209d400682c3037606dc0dc8dbb0e0607ac0ba808f01fe3d2c14fc279085a385a0a6c14d041e053413a800d0fc2212c428820d0cd61f0c6ad86e50eb2357c72d842d1086181c36a414d903e0a6c0a682ab0fc1053614d884b033236ec38186bb03722e940dd8c0b03d6023c3f0812902990a6e0dd81b904ea362440c428d85320a3414d427584ea0d6414f821108490a7e1ac829f04ea00340f68213061a09d4405881f10b620643f082a707c2124a1acc275103e0a7c13a800d03da06e4256821303d6029c4058359190112b614f82110372216c256866303d61f0c006808f1bbd12d609b901e895b216c15688188927113422988d6884b00340f681b914f607aa1f0c67d054e10b431c42a78cc604a40dc8c2b15350a7e42d81bb03720a7c09a8275054e207c15c87e0854f09d40dd81b9053e04d4153881f10861f846159000873b02cc1c8c19f1c3d09d625f84af0cf6169c42d88550b3609d41f04295837606dc809428d83b213a213ac1bb03720ac415d881920a21f82006c80f001a08243e14261858206ec0db81b9184630341308bf2801b00344078207103d003600681970926203c14a80bd04ea203c006842505560ab42a9885b0fc20e441ce872d0e4a1acc3a88779095a39e46af828d070220b2256c1b7037211b448280b320690e461a68dcf10860d3c416846d01660e42212c20b10a109d613a880e852b1094418427584ea2062006c00d10950986149825f852a097c1308cf0891712b4474848b100512b625687ff085e1fe2256c435088e234a245c43b11ad0036407820900190a860ca8ed684eb06ec0dc829f05420604326827488d310ec3c6400d901e101c10584af096e148c006444188b60daa006c4251e3212bc0068d0308821e5c4134441802a00342038072884b033c2b48274882b159c3c6414d847605321f6c45b0c710fae6e0801a87c7112c6c743e183762da45e442a782820a9a1dfc2890b5102a60548e7a876f15a479343998bb6178c32c43938abe115a1acc82d10a2150c42d415f82f60604056815e807700ec039430f8cc6189c168430d81663dc217ac0050c1a183c28c42ef8aba19e42f6857c85db2cbc63e814716e90bae0c98191031e24da153c1bb0372184415342e9856e0ad44b642bd93e2254c4da8eff13ed05b63368734816b065c3c1401788862f6a007c66f1c1100160b682bd059a003c1099045000a003e25682bd096a02d41988523002e0ba400782eb0412412a16fc5bb076d0af681e820b000b05b400282bd0cde066420280b51022210478d8834857b0014204884e8523066c0ae416f888e193a0b6c0b50662208c00b800f02da0834039416d895a413c25a80b50662148c17482eb0f2d02d6415840b000902a667b869680cb0ae46c7400580ca348c05a80650ae6001200ec59d05063d12002c0b500ca))) (q (ReplayFast.packedGroup 6 0x218e339863086cb022c1b241d180ae0742430c51b0529217e2c28e3690b71e9c1a548598a7e3fe471a48518c9a18c2427cf850c61212e6408b2f06fe31b2168c66905a103ce07983ca908f1e84045830c827b0b1c09e47f79d0a0f243fb472d80f61cb2421c4150fe921062be8b3f191d20fe19b8af6907b274c4e6844d129d04f609e841a907739d44a9422b853a03d4115483985920a5c010818d01ea09e23d9c13f0f6517be09185ee906f111c222895e904720c441189dc906b11444ac48319062254422189529063111c790482d9376282c4d489590cd23d2a415c34b082a3b82411ca03087e25622d2c5850b49207e80b89b090370b1c0c648198ce615f43268be8902f16644da481592ba2524140894c9023192432b857c82431914090480f806e393a406ce9b0bdd202e2538d9e9013022c09f836a900f32fc64f833319c11dbe4d889dd13aa1dbc4be4805935e38744e64803935e003c4e6427d935e09f44c8480193ba38744d847ff88e212f423b47fd933a27041408a128f9313bc2e447c5945a003c52142498f9208ce3e28249172908c6118823304962d92118cb95046230c23fdc17d031204923fcc6670cba29b23fbc6111dcd016602c83a303191fd6297832c839b015c0e640818102089a3f9c5b71fc11fc62e286588fdf14bc19447418ce21d023f6c193031e24923f5c3db07991fa61e683df1af90fa60cb85190c760fa23f3c945128624b45b589308fcb001425d43fb89620fea3f0c41915c51f760798d688fb7298c532844d12d51f664ba844512e10cae20a832a8b8b17142e182948faf041c0c642cb8ce207b400685dd0596001229bc5370cb10fee25c85c880b301641fd47d580620c023e9cc6d18fe0ccc63947998f3231123e8c6710c5d1f1e0c087c68f9f192c32185ee8f9b056c0ac818c8f97102c2e447c98f8a2d423e1c7c319051f1e0bd816086031324180441b8232047c0c640e788360632070c0e701c206320f2c1e50a751f16123824b17c9187630f861d19c91f0e1298b748f83163c11347bf8a6e0daa3dec6d90f4214942778778839714b40e547b9980e2fcc30f8c048f6f317461e861f18c11ed65f18bdf0c3e2f0217ac2c705ea196209ec13d027200821fdc3fb1c751ece045836885ff0bfc07447b182f637ba3d0c2c9021606323cfc74d1f211e766ba838e8b2b114c393405780ae014c0c640f98302352412285610759024e07c859501251e665bd8247178d0f662f484a70b550f3e1388ee507910f363cc83cd17360f645c043cd879a0f3c5c3479997062e7235ac089031914be35a852e882b1ad420a43998d6a0e623c6c6b514991e0e35a8f088f031ad480c43c18d6a0f02165c6b505951de635a8eda821f1ad408747718d6a3cea3afc6b51e49163635a858c8b0b1ad42c247478d6a3e823a1c6b519e9013635a804c8e831ad47de47398d6a3b121cbc6b5072d163e35a858e8e6b1ad473440f38d6a03ca36dc6b50db51cb635a8d6e85371ad414d454d8d6a153232cc6b50cb1063635a818c82c704dc23281628e4f197478540ff83220ad47da80fe8e0f27144e1897b139a268482489ca8dfb1ad4297832a8df71b2c379c68b14f11bae0fc81ea8a4312ac29046bd896616aa35bc37f1da11ad654f8abd049a2a52359c50912b9010e02186848d6328342cd8a0a8d2308a413c464f860a0c0c00384a7065518b605e8e0c8c4f167c22986228c4310c46ab460f88ba06a2306c7a10df21e7c39d801e8bff16ec5f545e38b7a379a2ecc32d0f2d175e303862c8b83197c2a18e928b7331d460045b38cd615d22b3c0bb09a5152e2258d9c8a5f0164583446b812e34ca0cfc3690a6e18c20cec19f136e10b4235846508da27ec4fc89d9033214bc4fe8d570ea21cfc0ce89831cba16cc2a589a6833b067c4db846b13f6066423689d9085a14bc4fe8d570eba1c1423289f90ace36ec490819d014e2d8415489a68b67067c4db846b13f60664216852f13fa355c3a8873f08ca27e472e89a70b4f38a4731452f8a5e0844490452f885a067c4db846b13f619bc0cc8da30eae311c297827b0416260c34b8dd100be023c2c8c19b1ae60572297c19f0a5e26da2a5cded13cd14be2358fa913f5067e2c889f9033e19dc1038b4b13b2152c2974591833e15ce09b846502c1152e2b981970a9515ce2b986670cf627fa2b9c4311b460834490820f13fa159c10389828acf20ec41f85af0d5e269a2a7c0cd0041152e10689208a5f36944fd451f826e119480f4519832e2cc2088c0ad013e0442289c5891de235aa288c7a70756295a274c12b0326105a269c1971ab113061058ec2897f12dc27984f100ba008225ec6070c5d12ee32886470bdd027604e80e8895b037406d8047004a01dc033874701311286224901a8937144c24d8510882b13d478142df882a0b7a002c0052009124e0028fd4891700147e1413f800a04fa212c0051fd9106e0028e2087d700147be43e3800a37aa1f0c0051f7d0f0e0028f82876b00145b74373800a3cf20f1c00503c50d660028e2c86af00146e6430d800a3a0217fc0051d050b3e0028b36854f00146f2429f800a361214dc0051aa5059e00281668533001469d4297800a307a083c005020d04460028110804300140104295800a1302149c6730af906160c1818484eb064c379416f8326) (q (ReplayFast.packedGroup 6 0x181c5d882710f4a0f3c32881eb0a92379c739842a8737385c31887a50c0e18144fc8f6286fb083c1528115014602bc497837d12ea3da21bec673167e0e547c2881108c220ac00888408647011427388f484eb114c4ac4115815e045413a8322822b0df41078323080e069c08a43238646083c05184770f3626c44ee89e312a2275c15c8d9886fb02bc7ab8323041e028c1be8401080e27244e889d3129e26bc79489c686fb0df440f4323841e203c42780af014611041088121072a0e3c3cb87a5085a0d341858c6511aa20543fe832307361d443ae835d0e7e1c146e48dc31371213e0578f57101f0db4057820f014615b4407840702421e947b48944901f0a94057820f014608440908395071e1e94216834d1ed20d2c239830b06ba0e6e63288d5102a1ff419187510eba1c94382839b1b8626ca152c0af014623c213ac4010cfa14ca051c0af04ea19cc051884e84eb203c6b9820f011e07a40578f8502420a943d2886905021ff440a8f5502523da413a840718c9203e0578d73041e028c0f48f570ada3e1443e82a510d2203a360c9d3111a272a08acf791ed1028e05188db015e0484058c7a51761028e05780a311b602c404181151eae22ec4d78673118e30f208ac083080e11dc33988ba816308445418d7301623d5c44389c28163101c201847708e219cc25e860714e610aa051c0af11b61ec46b9808f0422006c2b6836d014602c41c481151f0a041c7e381e90416049415281a70d823d6a531c6670ba1295e51c8590949b0a643174a4389e23fa24c8cde3136d1fce4d789d11322274c4a787f3138d28ee4d78873107a3d9a49dca2d147a24ec522801d147d258e7b98962947302b404f86b5820e35b2057c57b0af21fec42f8884810b021435a40a1815e028408349759dca1032299c3311f0a2cfc40887470f2d1106198867d071e2cfc090881112ea14cc00884409443335c1ea8b9293f30d8c1bb4583986e2fb457e8c431766139c6008e0b0b05279e2be801b0ab2156c3f249a78cf2006c2d085a3053e15f21bec47706f9268e4e0800f141924b67ef846e822b310c61b8afd067224b2066c115019926366368c7706e23202191c1971bfd033606683229307021c1b449759f0a1e5c59f832a92e715b47ab8f731289258e0b487c491e7344417b46c1801e26fc48b88f30d8123c62b68c5f176a132c4788aa9037922de4d889e31cce22da478c6cb0d1614342738bee86fb23c44b1837d06fe31a24b1cb2d06f62caa4a2cc5f18922fbc79b8b28926f2fe425e8f869263399c2618f86925b310c57e8c3717da00ac727480f9766310c61b880f17d923ee4da8bdb13e123e64cf82b1138101760c0805c91ef082c3d348f59ace1432479ccf7208239e405d897e91e3313c6268381164d23be581825315cd16362c683c491db16145274545899e151417c48eb9f1a3f9a474ca0b050626ea473c4d11a25239675381bc910f221c62448e3986e3b445d948e193a637144e544f994ae13e246fc67d1ba9237668c8c3691b7069433f8d3691b304843d248d7812e29f246ace4b1251234e27887f491a31ce414a42778b8a09da27ccee5064e32f427c82768ad315a406782048f7f020c3df45c98cb210542e448cf80ae374a466c5551b4d232e078822886b30d641d342d79dae0b5c51c8a6a883f0e541c7841f0f7d23267388a0a915f22bc19648c793a60ae44a748c594922f6c51748c394420ac451d48c1984608ec5ba48bf97ba0f545a848bd849e3d0a3e1c7c3178122ee2be8b3f1e4d22e65a98bcc916f0ab44d148b5827e0d92459cd910af9104e39f841291631fe45e248af8c26105243bc00307552106420838e882704ac209417982fe05e22b0c3a90e9a15846f847e9827e10aa1e8c9b5001e27c2078c0f110ed0f363f483cd07ba0f42456c53306c5206e76584b916f903d607a80f110360892454cff113852296299836891472f2c7f78b248a6f001423945338a6614da450c419078d227629f8eb10aca031a44dc3a9074e39940bd81870a69224644889bc8fe30b243f8489998fa2d0c0a28b8e8f3b12c425484b90f39225e25884a90a45225609a80888fc30e3c3f08394888311041ca452189661482174c2e9136905f60be815c8d671acc4ad489386b20eb2448c509137d1fe63fc824d046a2d9a3fccc2504762de20bcc17902b90bd633c82f489d310d4274469188a63c1a313c10b0d21183615d8626884b10e430640c38036109204ec0c30139183e01e8ee88c1719943fc45938cea183a115c59304550d061a08fda83b3182c0ec472d88320e142548369003212ac1e541b3837e1cb203cc1b300f1223e09c8fb6835b0abc0d6488d88763c520f1c2b11ab906ee0dd81e29117226c286488981a20632443cc5718c11106220838e910b09247454883990631b41ef8b74910331245b683df18c521fe43f82b711011fae4d8828313c10f461e887eb1951220615d896690ff25cc15a8a3a87c73c5c1f145459a22151243ecc6118920dec62e487b93ea3dac4da487993ba2f5c4d8487781ea063243ac9a513de27944c0904913e121ce4a789d3057226ba140c99f131a0a044d648718c6612f4238486f8cba166c2e9486d941a0aec4ac486b80360fac2f38bf8811302240f347e99afa1fa46cb83cc90d3258c7bb486796023132432ce0b1545) (ReplayFast.packedGroup 6 0x106c1fd811900d21024202820d034604f41ab87710d360bb41b0835f061a043c0c2879f0aca12ec3f2853710d2216c63e418588121014108830b10fa16fc2dd843b18a21cac70e88690bde06146d7472b936e267c6d889b88b7727c44f689f3132a314408285ba8d3708342048f5d022e0fec202853f05d22384257c72b048e1a6a1fdce9b11090ba64f889e5136a26044f689c718a219bc78d408981121f6c6fa84011002038c08c806d00d20844293820d03460ba41fd81271fb2202c09e83571d6212bc360cb91193a0f5466a44af841a21a4108852709f612bc4e886c1139112be10688690fa50fee6fa80e3041a006c441813d10d10ba67c489b51302254c4f982e907f5022640080e3083601b403480ab1d3212a4257813d0111220646d89c68fb703cc40047839722051463f40f3822e046420680f31162038c00d806d00d204f410682110d4f1f6c43d8f6918ca20547768281088e1a9c5fb878314ed1f6e29387da908f22041e8480181561f8608b8f4c8fb7200c3498c5e8dfb1a541fe82f313e226d44a988c713491ace4f889b512a63bdc4ca46a797ee224234ac9af129e0ad440243fd9002254415a89b086cb27844ef89d9073e2752044c08903d5045e08b85e904a10b461948327000e3e7208bc251022e3f5c091820d05a2084413d85a90b2623642938f55113a3bd2168c211041a09ec16882110a4e0d941fe4493849a2e4208bc251022e37d42d441178156094409181a3041208340f58d510422103412e8a7505161af40e886fd0d4e2ab408b8ec10fc212a424946938d262242291c6750c5d13ee359894e87fb2e441268be085a3149c1688c7e86cb1f6c40142d19f12200c46488911f660b420e9c4b7095e148a0dbc2111b82219c1b28b3b115103ce0718e95036e01a41ab884703a61a5425984fb01e60ff2423ce95036e01c40d18d0f11ba03c4423851091c32db462483d518b503ce0d1835701e523767fd8d0e906b110c41a41858c5618a40c248db93da27d44f9839f13c923664d7894f138e03fc4e5406197962c240308bf491972ddc6428c6f07aa23ea464ca09137a36644ad443b93f625644cb8a03135210ec16f47438422149a03dc1bf00f63de46b9874291633b9436c840c8d7b129c35e44298c0e10a241ccf1f1071227612687db172122663d286451a6d224e50e89648f673ac444e84b1096e1eca444c11b01c11fe63fc8baf11610d962108364840b128c10285691e5921de10b8faa8fd31e040b0818311951f6e44882b50d650b4650589bb14120b44380c5090e011a4e00788c88c2f27144e7894f11c2270a11bc235175a08dc5e0456f98fa2e3c1268bde87f7155434942978ade185a13cc133048a0fec452405d885601743f4405780360a5c02b82788f8322243e042758fb609d45064859810e224a245ceb5091515262a489308a9f12242a7463b86622162146c63b0519211e0d18846833f020c0cf45ef8ce217ba02cc65300b1052e50384351415032618f80c880df052c44c406b90ee15a2010c06f00d6008246ac44b2051231e1558e1c8cab23745d9422381e2088a0c5c655120624cc155890e82f705ec0c548c3866e32ea18ec31d0aca0e9a460c83b13c10bb636b83a90aca0cb201dc04f007500b6176802d00662c92176cb51005e2c7a0a5c14b05d9226e5a88bdd07ae2f92263c925124605ac48a426d84da0a2a1e7c3cf19de2f4c2638bce901306041d68808819303241d6488d96e6094c6384889858e088a43ec4f51d61122e00d8a8309151fbe24387ee90cf19d40d4485b96e20862427cb7f1722210619c8aec8bc7178c11248379d86226a0a5c14902962c7a11ac8c1049a08d45b245bb8b760fba3edc83704311f663ed87d9088e114c5374667928e025c4be45d58cce175241dc95d012e24a2408c1bb0515203e1178aef1a3e22e22e2c2a9129509b62e2854680af015c1368888853b06040bd815c84d309a4135829d030a063211bc23716a11f0e5bf8d1916a11d862aa87608c170e841a5454f8c1619843358a70819303242a747838aaa25e23aec0530759177e15489608b7336246b181391e6916366718ca106722c6a2c1cd7f10b503ee07d82fe8a8f3dec14545338aaa154c4bf44f984ae062c421841d0ee1139e205828a83b3076411144d5849a093c5c344c1808a16e21ddc3bb0521071627381c4853b063414e88ca88830fc42c643cf99de13542658cb287370e6c229845113c50e6e4af844f12a109961328c8886fb081410942f591860adc1548a2a843320ec4f841cd84320732115c6090f1907360e781cd045606ca152c94912aa255c16f894a84fb0c6475f87a881eb03d411342518f8622f45f2825116a109c60df807b02b6056402b811582b605643c140af91e6151a051c0af041e045405186790db21014205853304f908be5ac8ca517320f4c5c24115845e04544b9422f814604542028409041e177c28e8515003607ac2bc82f509820e3c4758962822b02bc05185cb041e160c204840b003628e433c81e913ce0af451d8869098611cc5b88866815f1fec05185e50bbe19e436c801b0af20bd43c6822e8147006c52b80af022a028c10783310ce63d5c3cb8b3f09f22ec20c5c1810316210a051c0af11b2028c1078f690549028e05781150ce62cfc203837d041e0a94051839b08e2))))) (q (q (q (ReplayFast.packedGroup 6 0x18c40b284d90532067c27887c7075d08c6833801b0ce618c41e186331fae066c00d86730c620f0c31984d905320fac6c381150146046c604816502c202b40c08131097d045674b8dd9041e19cc108822b10d60a2c02b82c90336042c604804b031a1de432585c31c6e2fe202bc22b041e084400d86510cae157c09f8c4b0aba15642ad80050516042c0cd823102b202b404f811500ae004c56f81e91ac508c60cd810b0abe07ac5b08534845719cc698820f003636941158657120a157c09f8c4b0aba15642ad8b9f000a08c40f581d716761fac3b742318422056c0ac80ad013e0744051804b0fad08ae149822b09b22212115c2930ce634c46d2822b046219cc00d8da51a620a4c1158a4d047f179471242318ce6006c526800510be149475b8349014508ae10884b30a2a13bc27984f10a2e028c03983cb1ebd086626888e4841317a476041dd9d421aa43c340f584d203d20eac5bd1d0a395a0e9c7010541073e1a78db4836f197c2a18fac8347068c335823e834728243328a0a831314b40ee4185993e32441ba8c9a82970dec663413f8c8e214209ec275043104e632c826b0f19049e0148c58822f11b40b2410f9d721d740ea40738016004c039404b8096034207dc26f039d03ce0c78097029d03c64c8898e81d326f45ed8a0881c701145d140e18c7e1d3a069cc9919ae0dc466240c38ce2312c11587d0814f22345de4081894e12ac040409b89ea3d4a036c3f50fb901a62f285211c6d017604d80e5013601b4034805d0346030a04dc05d014e026a055ce61125902963498802813732c402e4089882a0cb2038cf8901fa13ea031c893056a177a02ec08900e201743fd805d01120b2416284e680bb022402e801b00c60294038809b076902765858bca80c702240d1807101d21ec402ec20d0112100c08d8071003601740d1809d01560bf417f840b04120974074828b00c6074413384b1111e07ec0f5409d80ba027405280c58e2a1374128409d811201c402e81a304ba0824205828b00c6074413386bd0629018e00d825109ba16ac76084b904d901860a5895c80bb083410880890816017408d807100c2038410480630b06342c13384d90629018e044807103460844205805d0a42060419e801b02363cc415380f11c6e0c52030c2110112102c02e8f9f0036046c2018071034603a4062803f03d60bfc0fd8811111d0176106808900e20d2c203840b0806018402e801b04f6068c10880630302097404d80a5013a034c071831f027e0a9c3b88823027221a446540e38d062d1c79384a90b4a0942069c09d011201c4031820906961e9c12e81e9014a026c0478181080e102c201806100ba006c08d827b034618cc70b80d3063e20e409f85b910460f444168bdb18a21caa069c633011201c412e840b1c4a2d1a04ec089080e102c201806100ba09ec04e83d1073615ba04ec08900c60604203840b0806018402e81a30c66049c01188230add018e08d80e10236068c0c68089080e102c2018061090e01c41a5852f1dc212c480184b3094e017413d879b103e006c08d81a30c6610a47608f93007e03ea030c21100e2068c055809d1aa20e3c20f820904ba083403085211f3e0dac08786830e7215ac32c81eb0f9209ac151406180e2068c05580e9018a08346a8809d04220d2c415832f021e1a0a02ec42d0036084408d8089080e01c40d1847108ee1e54106860701e6023c05281170302108420e813b028204fc104804100c20cf425f805d1a6a342c133831480c3082413d80890806102c203807106620d2c3d3813d0b2e038c0698b0d00c234e4031882d002e31444db8939137d04f613d8089080e01c419880d3101e0f4208bc88901e70224203847108ee181c08d81a30f2a0844201840b00e2082412e80e901e63e7c801842b079235ac70940f3811201c40d180e9018a353c12e840708e211dc303820d04f6100c77084b120062cec21583c91ad6038e67588788113045c04480e30312074c1088abf058e0b1455980f308121bf2079c2c9058a06147b482f31ec5038e104813d01c6106c072820d01123fe408c80f308120ff40db835702823d620dbc4710f3504f61068117027a045c04480f308121a541fe8405034609746a78dfd0fde0ba40e982f3106a1e5c64d85e50bd61ffa079c20901e603940798117027b029404d801b076903ce044811701e608342008f4d1ff2046403680690422149c0d180e3031a1ecc0db813d0fe608c471a413d822e022407981b7041a10047a6806900da04640d180e3031a1ecc7fc821108ae006c09e835710d211d43a688b50c2e0ddc1b242318422149c7b48f631dda1ff42a18806836f10047a6806900da04640d180e3031a1ecc7fc821110ce164c2b087711102084429381b70d8103ce07987e083a73fe46c541858a4e0b241628f8910f62ada044c0ab041202246a186490ca6045c0c284050812074c16382c9058a2a441188869157108c66d7810f085a1acc07e82a483a73a5c40641858156082404481170422149c16382c9058a2acc5488a890d4e2b5443d88151ed23bb41408ad1028e1004284845b13fe266c16f8a06821f11846d740899002038c044820d0422043c0e9811708123a5c2f28847080a0d041088897083601b403480ab03460e3c045880906e608c2087c01b022e0224400806d01c6) (q (ReplayFast.packedGroup 6 0xff2224c4d11b7206f214cce1709fe0a62220c00705d910ee29f8eb10962031c6f883a307b109d6540827485032a04140408b9502022a0b3ca8102cd030654080c081872a040614139950204e2044ca81011103d654080f480db2a0403642239502088a0e8ca8103a109e6540827888572a0427c4429950223b2211ca810f99107e54088ae88372a042e44415950222921feca8111590fd6540884287db2a043fa43d99502106a195ca8106550f2e540852e87332a041cc43c395021e321e0ca8107810eee5408770876b2a043af43af950216121ceca810e8d0136540804c872f2a04242439195021ce21beca810db50a6e540829a86ef2a042a64375950219620c6ca8103190dce33e83ec86df2a0433986070e710c960288c8a852f2a1452740b5939a274c4e7837306ea24640cb80b513420dbc1bb8d56816b0a5c4e683751232065c1b989d30a9e02d404783251e02271a192c9d1139a1d4c3bb87590bee273c23c832506fa0ac4656437d885a10cc1c889ca864b17dc4e785cd064a081c4bd429786ea24641b989d1139e274c4e6854f08f213ec41e8e590ea21d4c3bb837713420afc2fb82b30c4a188c2e6829686ef20a441282070d5e25ea1bac20d06e701744d789d113a627346bc84fb06e6023c82b89a10846271a1b9c9cf13a626bc4e689191af213ec41383731eca30b413d82c886e7274c1b7c445138d02d64e980b5135e0ab440240b5939a274c1b784fb139e081c4bd80b505d2272c2198df906e502d64e789cd1152150c05a8373841a24621b7c44d0326396469f8fa286cb16745ca4085950202140f34363877605921b0cf6513a6270c22489cc86bf22444d740e19df2142407041c589960712073ca810336039a1abc3310bb10d3e4c6809d06830934795414b829633241b78cdc865f02540488d20864b0b0c3b043219c320d2a004c38500110c7e2db85d4863b0fc4206430d87e229ca17fc3f105fd0c1e1bc8d1485ff228400c871c851f064454341cb851e072a17ec18716a2009c57b425b8a66369a12cc55503ed085612d825904f6085214cc2990c61002639687150012002c40d41b9866237da0bec1b902f9037e267904c8193132479f4015802a0322029c05301bd0b5e29882d6815f133c05742ef86fe2882064c00701910ba6231839c85bf05c464b42c980be295a06bc08f01ad07961af81e4858f0b0432e85b70c810b161b4885906c50a9e5f0883f17a907860f089c1056a257a13bc4b307b1061e014803315d9031e2b283a70962129c27e86d7030e12dc1538277018e0c742598073044e08b2153c2a30aca031c14483ab05de084a151c2a30aca0e9c190831d08190a965da8ac918910a8e2b283a7064a0c7425383070546322c1c742a3894e0c742b280c7074e0c94183832109e213f41d584b305460a9459d82130d0201cc45490150f8216ac11e42a58aca0e9c192831d19150a8e33e88b2854311dc239838503b316f42f18de703b106ce0c0824505d9043e0d9810e840b128c2b48f9b0409060e2b181828503385c09f829a84eb1914325865102cd087e02e8212835f17ec10f8e4082f7296452a8a2914360c5c52940ab80ba3f4a03bcd1500ee3a8a025c0a1080a102409a819b00ba006c5b08c0902c202ac05683c9020e1e040bd85491bce11bc3048e5d00961f442f487b082f7006c0cd8c0916c202b40838781080a04d40b080a1081202ac1e4840b035e05ec7f1846e82f704d433884650c123ee40bd41af8c8e19341d281af07c218ba050c19b0036394439a80a116c105ee0bd83a684df0d746f340f58b1e03d2136cadf110903ee3258645036603ea134ca47056e28b211cc5271b0e028a118c4cb18020cdc37d422b89963b320feceef14fa1b2c24f850a813301d467d86a50ee63a7c04c82b30f0d022e045841a83c30aec15b894c818313642f280c1149d059e32c83991c4a059a0cfc07715321aa470341838c0a078208acdb71ab5034e4cf800f135102a612880d309ba02a2069c25109ba045c14e81790e2a00243c080d302ca18ac0f581150c52006c0be83990b5505f61678f2e822b162c2c28e6103fa3cba089c33b0c9d04460f4837c80af015c034825081a7060c0be40c18c5618a42c288d0815302cc056871480af0304755801b018202a41e18bf90a361474712820f0ce6006c11580570fe20a2a067c6690ba50306339801b016611b42f089050472385c31884d9072e0a640f584f104163b0c1d7823081533aa406786730ada18540548b7f193e034c49b8c910a562f2c0198218815308446d280cf041619cc698820f0222275c4e1897d13b626c44ee891b13aa155c060842f032e19bc05483351d7504466d280cf041619cc69880d3087a1c1c179887481a7034c067820b0ce613641188115150218a4051873910d61492069c211019e082c2798d0b1ba6044c00880d30c6610f45fc82711c29034e00d84d90a4a0a6402b8740819f15743398d31019e0a740f580030dad033e2ae86731502033c5fc87390a9a36ca067c19f1502056c0ac809f015a10b42ae86731a62083c00d8da50c523ebc067818d075e044446940cf8422013475484cd0aba033c46780a304f60e9c22082691d9e034c47d88b905e641bc1298ca084d713540534269918a2bbc45c8b5f04bb0114093419f8aba19cc698801b0c66) (ReplayFast.packedGroup 6 0x41601a8e8e81f300d435f40f7806a1a32073c0350c81022e01a8766810f00d4363407f8f8e039a03ec035020a0b043aa87510e761a346d685fe80f713641d78294806b00d403d833d148605ea01ac035158e01f4560808b02f600f419d873280fb01fc54e8ad7152601f456783f1079208ec558407f94fe00d4563833f00a2322c045407d87aa35943bf407b806a2b1a024c07d00fe0f6201ac1270222022c0bd8ac1159e00d425484d915b22b5c54e833301f21c6434387210e1201ec4538acb06f62a34569403582f604445678589024e2b0401a833315ae179471b4035810e29fc02486870ed21c2438c8721006a044456781271582067c07b8ad709ca2cf42e5817b1d5a2b640bd8589011601ec0a340f782f6022c2f28ead15b2015c0c04087824e2b04043871b0d420cd40158d1c806b049c560803514fe00ac19a80870d0e1c24096403580921a1c38487190e4205ec0888acf024e2b0404581a106662b5c2f28ead1526185456c803500f62b4c1c48aca8093049c560817b009203e407b41a186da049c560819f914e2a720a3cacb06f6020c569841903420872096c36d05ee133c56c4127824e05ec26e8c550115049e045803d02f61374198812d068e2b5c0938310825b022c01e817b09ba29fc096812799fe33cc38c8ad906da06cc56541118116044401e817b1d361ccc0938a7f06621c7c38b812c82230444560412782f6022c7578ad309ba11fc6798ad908222b2a088c11107aa2a4a088c111077a2a4a088c7310e2e049c07c804902f6044456b8ec9151d049e3988717010e29fc09387310e2e01240bd80f7954a3b2456b408b95262a2c117803108f611e456c837f01162b4c1ed81470eb5022e56c819f15ae022c563817b048a2b3c545822f06fe133c2c482f108fa11e418683f101ee087412b8acb071e09cc52e8331092a125c1fa408b951608bc01883330115067e0bd8245159e2a2c1178ad906fe133c2c4803109b2179475686150c5218ac1c8801b15760a540a281dd033e2a9c29c8aca848b2a2c11783d5077a1a3c387878515b108be560817b09ba2a4c54e8247156a17a47608236806b11ec23c83db006a133c1bd82fa83671c841aa41a187e618ac20a41278666049c68d412d88fe11f4096418186da0dc456580e5091505ee56e8a9d04a62a4a024c47f08fa0122045c1270115051e387814708b1049e68b83108223021c53f40f986660c42045c4cf155d021e23f847d008e0cd4189407b86e20d5203cc087011501b65428e3680d7155405d853d0a8211e46fc84d31abe00943a88d450de2356c12c84a51d42011474786a300f20a3202acaf917a5013669283c480830684020819b00aa048c203806b00ba1d8c02684990f8e191c08840558082048c6748ff900aa101c20084091b4a017403680f90ec601ea07ccce900823fe40368b451b4a10242d4812300aa101c200812702f603e41ec8f7314c2260c47f85cf0b3e092c25c82f314d2299c1e283b3170105ee67480411ff22cea093cce900823fe40368b4500d6101c2048f88808301ac20384090a4e0684200804107923e4c18a40418082369407dc4090b5101060c08ce91b4a1004203805500d605ec089805d00360f3c056809f0d6a041c0d98a4b15de22e41e6825d024e12542118b5f008207fc07d84f704e210541d341b3830233a4200840700aa044c6d2806b02f6271c1ff83cc830333a402a818101f20a420c0cce91b4a1024200840700aa01ac0bd8113167628f451f8a47148229142fa8439076616642da84250e4e164466c83bf04d105ee0898fd7060a000400583c719ae292c44d8b1319aa08ac65c41138f2e04245d0830482131e5c0008f6c80f716a449d86f5162d01ae6748409080e015475e867d00d6083c2008da500ba01b446f811300f63c8c18287971d2101ee089819b0cfa01b42be855911be04242ad84071bf601ec30781ea80f7066c03d811b084607aa03dc07b0145044e0cd867d00da15f41078ce91d7a102420380551bf601ac09083fd0802369402e812302323fe41c9804d16c22cec7b1863b144630f451682ad148d04260f4889502b901b620484071b4a0a5c128406b8aba227c59f83ad14a2260a02ac4070336100402a83ed1b4a1024405825080ab015420084070946117c674819b1b4a1254036806b081201740c08135083e01440848df104f20e8425481f10f7a1b72084c17f0336101c02a84950802369422f8135083e0144092827b19d2001c18284a300da01ac0ac8181085610247e38b3b043e07c41df8eeb115208bc0bd406d88ca0c9c1ce81350c250156203840119d2066c0368055022640741828303030204cc09b800709520da4176406d880e10042048ce9033601b408c80511d6214fc25881b3031a0e8c151405582ca09ec0cd84990c8e191432d84810802101c25184091b4a33a402e808f0212004c1e58055026a04dc1dd83290dae01ac12284b90436189c1e683170fce260405d846e8653042402a84010336046c24c86450902101c2518409064e12cc3f485468213101c2008ce906520cb425881b3203d01b60cd84990c86101c2008ce9024a1ec46b9810907f22ea465e84b109660bb403684271a5911be0ca8dbc809b00e40ac804c8223322c027811088cb0f2c1944317946e28cc51a8a1f062e285a22bc3750c0e))) (q (ReplayFast.packedGroup 6 0x35c14e40d99cda360c24740a18e6a088a036c05d0cf608dc12880190b5100561c5803c8027004c00a406b859a0b5a032c673027101860328a1300c2282c020895d057616a47468c8280cb01ac0328061141636944ae820d1252063c0d589e11076081c4c480bb01b61ab469e89f508a20534079812b140d01ae0308a0b1b4a257407e89f480cb01845058407137e0194507866d00c2282c0368da512ba064405082d50e0603bc4f080d9085a01aa077c0611416370403640d981420184505806d1b4a25744e8836d13ea11441798c6f1fae18ca050c06d00c2282c6d2895d056a26fa036c06500c2282c020828c80d711ac104406580ca2574030804114150196105806b142601944f08211028620ec4df82b90cc624a46ef898880cb050c032406b828601ac03289e080d701845058407137e01ac4f582111252050c41d80611416274410589891ba21aac392905f080227fa035c2111252050c41d8061141619f477e820b131237443568d3d0c720184505842d1ae226b421e840700d9019614b806180d6122403087d91426257405089ad00ca036450780ef041a24a2077c129056615dc0478e330f5503661078065937e01ac24480610fb2284c032895c814301ac24480610fb2284c4ae80a100ca26fa050c0a1131201ac24480610fb2215c429820d125209c41078a0e81430184035820704160a32030c4890142017408b89bf01de01ac0978ebf00c22f6c4ae81a3140e396c3ab8c4704f6388c0bf8177125204940ef805f18560362097c1170142087a08bc05d125203bc30480a1141e215c429820713121abc6af842d0da903be035895d032627d422389ad0142283c02e89290eca357a050c20f137e01ac4ae89f5088e366c3ab8c47041e26fc108892900d612241058989022e23046e8406b8286215c4298199142619840508a0f033e083410389291312065c16180bb0aaa12844f082e9140e10cc73f8df909a622ac81387510d5e0094262806b1a8a1cfc4d68d5b04b204bc78780750132011407b80ef0d11067e0cc8a13137e0adc6c7844513e902861088929032e066450980a113c202a43ab8c47041e26fc0f288550416262416486968333067c0cd81990ae6281a0ccc199052b11b483341999cba26b409786010912082c10389bf0332068c4f082951ffe105c71489ea833f01740cd805713120a7c1098673169634c40cf89e1140e26b48248b3f13d50a7e4c48929032e215c429820f0cee283c5a58d3113c2281c31085af0d5e26b214ac44313e9079613d80a113c2083c4df801713e902a63308d468143122410789bf016627d4050842d088a0e540548a1281430a5405081e514250a5608b8294852f0a5c50541e583ca38bc14b41e593ea282c2228d8e8143045c50982cd0572401c050895c822f282c33782111252065c1518da317b61d443ab827b1a8a311c0f289eb1cf21ebc047805f022e257415589ad1ae6358c71181d70c5a26220f2c673167e0a7c3398b3f0aba215415589ad0c1210f41c881e500f50a8e6c78a0a853f015c4ae429792ba27d41b98dc1140e284c20089ff1b2a1d243828dc3052b083c4df428d94262574146829513a2017450789bf057224a46e18de109b61c0c4f589e10df2380c5038dc91c52084a14ac407051b284c4df895d1af2282a104c05d1251067e7308211003210f20b2c19f171101be0b2806e81cb1374104404981ca01247a44279848e09ce1208b7484e31abc6af4003800607aa134c51710c109162bc807a82f705ec5548af5004a2c8a037c06f12a107f626881fc845f0d140918e9d110908a62f28fe9052e2f441b78526840717941a18ea91fd213c4277880b1b823d7a07cc0f90dc607d2085c10b1da507760ee82031886091c5e24203848609345dc41dd96da2dd41208b56836731441758966818b2c544618cda807b00f406241a1a012283422789f0833f0cdc5c8400786760c0c2538305000e0cb41f880011fca336419d80010606129c1828007065a0fc463d833b00020c0c2538305000e0cb41f8824f17b906767328836830b186463e411382261e5c084830506061cb420e800b095638020c1cb1f16fe0dfc5c941818dce022a0bec4030f9505ee018802b006e2b820bcc179046623ba0bccaf31d662b920b3ccdd0c36337a0b0c6290c560dd20a5ced90b65051e1bd8bde827318e4206413582960612099c3490263179403640d18632144a03fc07f129a0abc4cf407f856a171201fc3d9007d014e1fb841a8033162c03f8133044a08a409880130032002c3d4848309ba136425484a7000a066c14887a102c2023c029846d0c5618a46968ae908da10b405b87a9090636940688ee507c619442be81a3033a04d472f8929098e247a09ac8e9110e2772068c1390406084c2ae80d0826704d470d81e9052104b667b8fa68197213c77a809f849a3d5203fc0051d81013e00d829e801b07b400682ce800b012c33885a30b4200140b2862900360a44099816702fa07aa002c07f000a013c2058c8a800b0014042c01b14ad01fe00286d91d4a08b2002c5e70bba19c4698801b00ba0214056809f0166269c0f48107082a3f4c0c182cb000a18a4065807e810b066c02e85dd02f204b47e9837d010a07aa096c5dd0ce2006c2d085a3059e0dd43148164806b00d41634127806a14a2088c0351a19) (q (ReplayFast.packedGroup 6 0x1e9c2608c0682cb055426b856d1c1e1adc3658ce10de632fa018c1cd024600c20afc4cb03c900c601883fb033102c633c880c806300c419882f1022e1d2c2be8fc50cfa02c47b982a5063a2382058c03106620bc408b874b0afa19fc7e2812104161e9c0584031841615b40aa803102ca0bc458e8fef06fe3fcc55186cb0d16057a0b2c03118520662018c1550ada059401881d51da22f8c057849f060107567688be082cb08bc0cc415f94f23fac10a4155964a2cbc1268b1e81130554044407380ba01ca092c0971c55046e2fb859481f30b0c07c40a182ca2bb2044c33f06ea0fdc044402d814200b42f48314821701fc01440a1845a00b601684090816042c092828702360754111863310b6012c050815f1f1e0892111c02d1c910496442810b81ca162c74d810b024900b6139802d050e09dc02582250956066c1118309053909de2048273005a0a1c15085e9050e030a139c3150bd200b6205802d04d3002c442402d880a00b413487b104ee09cc1d68385000d09de25d8fd70e660e1422042699d3612ec134402d83ba183c016840505a2172c13b8be317aa131428783fb15ed09de265840505a2183c2e5802d04ee314c1fd850f15fd09de20282d107f6091c08342738f621b5a134cff91d320e147ca424587be0f4c5c6423f8b1a0f7c427423986da017c003813104670024084422984a62e4a10dcbc116a22f8c5d38be50c3614b41ef8544842b32fc3d38c0684271664735420d84062732015c02b05f108264ee8fb31361080e2848060830b1314680821882cf059c0c28c8283ef07a460941678c3a059a0f2c4c517c507360058250838b099c16c82db039906060c081f683430cfc192417f9b6a394c6af413799c633541eb8b9082670edc04d4131967232fc1bc8cb6819f0f8414d40c180ca3d9203dc0cf0f262a1a034c62b0b51015e2a981a0801701a409885170036002c25c8136801704c4005807b0036015c13481e90f39002e1a1800a80f701a403d85e50af215ec214801b0a2e04dc1be86050a76015c70b838903d501ee09985e509b23fa413b823880af01ec2f2874300ae01ec7f485e5101601ec2f281c50a4e01ec7f485e509da12dc52884b3018213bc2bd836f08ae18e403d8fe909da12dc2f28a51096603042778a431ebe05fc5418bd0838b01ec7f484b7096617945288a4309b2149c1ac836f0589015e02b85e50436202c00d813700d106ae5fd8066835315540d0c6650ae9067e640824117c501ee00d807b00d106665bf8bcb049a31b203dc5790af6145c11f807a80171ccc101800b0451064600d83eb06ed06366f88983078105fe7eb8b3b00dd05e64258d2d131905be2258e5e82d70c6c1ae8e4282bb18dc31e857482ab19341d08aab0655053647f8b9480532f045828bf318fe00a402281c482732404492844d1255031666d80c514f232ea044c051011104de2bd824480ab09ec0bc823300aa092c5a78335169904360028250820f2d445c48b9104562bb207ac2d901e903a61398b6c81b304cc06bc123110902b61268c3c815327cc06c895b008228240548a0500ba249c05689bd01ae28442fa80e900c20adc28c40e981b2256c02589ab0152281402e8927008228240cb89f31b6210144fe40d7815a26f40548a0500ba249c06c895b008228240cb89f30426015c72e89ab01ae018433880050bc2277c00b8db104f63eec4fe40d781b2256c02e80ad042639744d589f3008228240548a05085e249c0cb85cb091e05ac3a880e913fa1cfc13d8eed11ba398c0428ee5069a0cfc28840ad81b201b44ad40a981b2256c054806d137902a602e892701b2256c0208a09032e066c2b98a11026e407c23189df01521d5c623815d011e19844f98445003637444c38ebf181202b44d58107055a063476e80d704f6017c6b640d993e60174493818f02aa018406c89ab021a2824223848f0ea634f40b7410d82aa018409c89bd050605540308139137a19a40a180d91ec226ac08689fd0b6a27cc02e8927031e0b4c3b5870314221be40a684691409036608689fd02aa01842da89f300ba249c0c7859d01b204e44de82b505062a8206cc15500c227cc2ce80fd021a27f402e8927031e050c50481a3088e123c27580d90eaa1d4c4de827f0e6e1ddc4cc83e520760ec41d98a11140a18340a08611084e379c31e8477069a0d7472a89e882ab27cc2048a09088e19ec0aa410d88020174493818f13e62824223810d1422101403081a3091e16742758755137a1e2c33b81a5207634dc4cc827b1dbd05564de82b51b1d0436504810d02aa05de202806082ab27cc2cf80fd0576111c02e8927031e0fa42478b3104fe1d543a985f30a0a26643748d3d0b8e085446b8154827319ec03089f30b3a03f409c85a9172904e64f9805d124e06ac4ef814d00ca281409580f3080e1ae44e7873705e60f9a097c5530cd6395208bc117095e38d208bc1230f2d03be15d80ee80cb019408b8da5085a04bc4f88431096a27ba097c065022e36942168443086e12d4501411780ca01040d0406586da01941cd895308aa27da032c117025e11444f8842d0cea06a4097843f08a227bc7e0842d025e11442038065123e271c4da89f30812018414181d280cb10242008064825f045c4ac842d1fa1045e1b6883081df198416f87ac81b701044dd40d7816e) (ReplayFast.packedGroup 6 0x3631485a10b4619ec1cc804f001908263578da2832316842d1804f03220a4a0f1c66702cd04960c7812482370acc08d41d18012087a0abc20f1dd5020e198808280a7014c1ba40db822629241308a2e81a700240ab40c1866200240ab8331002b0054060810d0096010413d89a301a60ac463f40c1821a00240cd802d008209ec06080b3021a066c016804b00820e5421689a301a60f4415885f70b3e078c18780da818302a413d8361033208244d18543044500560208009015209ec0e88295002a22a410180c083a30104004827b0b523a340528ce2836731fc19c8b04825b04b4820413983a2314409c81b28393072410f42118a1235da105cd551f4d05c63d181711cbd0036006821e83fb00ac0cc41ef849a320a0cacb3b043a1e6a067cd2d1a9612c42548e250e5207bc06740e981d206545db8243178506561268247188103a60748b54827306540574021827e07f200dc01b0041033e00d80ce80bb017409c41b380ba06ca00cc05d003107f600d829883df006c13a41e580360a020f0c05d1e91076e02e893a831701740c541d580ba1fb20e8c05d05d506e602e8f7e8343017475a419f80ba2a0a0c2c01b0535060602e892082cf0174488416580ba246a0adc05d1225056602e8900828f017448b413180ba2452090c05d1239044e02e893c8213017448c40ed80ba242206fc05d1285032602e8934818b01744a040bf80ba2492058c05d125502be02e890c8147017448540a180ba241a04fc05d1245027602e893e8107044c12b810880ef14ac384870d1a121dcc1ad8a99081e2b6a01dc28300c100e604b8968806f0e343df83948067165c30c863312d900c6136822c805f00e4192879e80570914806400984a2002c004801597c2124c63f400984160054015809f033200c42b6803306da00245768231000e2e22004c02b02aa028c019838106da15b40af8015013e383c3668773060e1b2c34586c91a0e06640178031006e086401d8e9f03b60afc2fb807716222c540048b1305ce03b424880bf00020cc47f5850d09361384271865d030101de0158015013e00cc1b681990ada08c403b8007066200ac0aa80a307020db400a809f0a02057c70786cb0d160664018856d026208cc0624077802a00ac28081d5014500ee1b680150056027c0cc803b006215b457d8231000e304201bc02b02aa028c1c08015013e14040af803b1c1e1b2c3458199006215b424f852d0a1a2bec60a8331046208e2019c0150056055404f815f0076383c3668773033200c4051856d03fa344c24e80770b962bec30a82311822001c1c28c150c3216a460c402b806602cc1b6802b0a02083c01d8015014615b45b18b7511ce1dd436881e1154620640cc403380560054019803916ea093c5ca803719fe066201bc501005600cc00a8049014600ec5b1852d02be08442b682f1006e2a8c04e87c304321b3c36580af089e1c443458b8f05c23fac0ac815b09be07445ae4033805600cc00a815f0ada0bf457681bd04621b2c5c4868b11ee3fac5ae4033908206e40cc402b8a0200ec00a80a30ada02c4090819901060db4126850102be005401981bd0d961a2c2b6819901921b343b980a301be1b3c3888b0518e63d5401588f7030a0f54050412182be005401981bd0076083c36687730242140440c80150146057c7c282110ada01dc47381ef070e22dc60640b1845e02c2090c36d007902c6280815f002a00cc0de86cb0d161b343b980a3042215b40cc80df013a3464768850d030a0f541b684df1bae02860af856d1fd6222c5ff87b905fe300a04ec03906623e2c08b408395461b343b98ed111ce303a03bcd1511ce304a01dc1e90076028c00a850103a900ee01d8015013e066401885010ada01dc00380a1049a059203bc501002a055404f815f0146383c366877303323e142b6836d070a07f424e88630b9616a40b3403b802a15b40af80a302aa383c3668773060e2e2c1268c76802b00540aa803115ee0094051856d00763fbc19c80af093e1f5201dc501178200540aa8b51028a00c457b80250146057c7c2856d033200ec153800706da01dc5ec838520ce1ed4431895e807700540aa803115ee0094105815f0ada00ec3b6869f01060c8c5d14083804a1e9c68e8bd4807729e47f58bd50f4e2e8a00ac0a30a020484108820f002a0cc4041819910320274153803b02463a6c3078bb501621e940b387fc813b0cc40418b5103322f04003860f01662f7c3da857e81070cc428082f1186a0c9477a401596a2005457b80699782048c1218bb4802b14045e08b5100d2066440c8015007a2f7c3da90670afd01a6280805f05fa028c0f48ba70a5a15b4178821b015e0db404e8147010622ec33c806881472f8c051819f18c1028e0518199172608ec1298c2f01ca3392051c21503ca09ec04f82f1044a0684051422591ee079210ac56d18c2085465f812304622c6210acc6117c6057c11188f70429088e19c812316310856603856d10ca3faa0f2ccbf05e22f8c280811702be15b44328a7883ab07540aa8eef0d961a2c2688031041615b45768b9104623fac5c487a716b9075612681cd02aa3bbc365868b09a2082c2b681d50f4e31fc7f58bf283ab00c42b6816598e631fc1188b04813f0734178803102aa059435b809f109d05960e680310416338458c833902ca)))) (q (q (ReplayFast.packedGroup 6 0x20e22389b480fb075c0a380a903be01f44bc401f80be172c0a380a90312007c4e0800113763e94026c05f0b3a26d200fc083011202344db80a900be172c0c489af0cca01044a689b50b32114c74387910f121e3c39e86f90eee1df400f811b1f3226e44cf897908b60132046c40101050226054805f0b96062403a89b10a863382041c9bb0152017c2e58189028e205c7d2405f80c2051c04689af001a27040448177136e020c02f8099129a02a43358e770eaa1cdc60b89b3136a38c44dc814701de054434889b1133e0ec4137409981820212046c40b00c1022603084091375020e0308405135e051c03080a90cd626dc73b8c1704161d544d980bb0e7625e4732830b09461b64078407d822a3e9a03cc2db01e901ce2e5801080d3000407d401f8b6a007a00ec4611c8e0072026c1df0fed00fe13f831e8073140c2a88a7680571d5439d8de306160ea41d380b70c9a01f2011c09702dd00761ae8bbb0bae1184011813b02d629ca009c03d0109001e006887f00960bd2000cdc10cea18e422e8407080200e4009801d1fae0004003804d17ba32e4589822b018e04da00ec6751b4a00742048039080218e422e802b007e000c59d402b8332067c1e388bf00563894067834102f100e6204801d002619d46d280a900d200e41988155080218e422e8073012e25ac28480791d52002c5288b3b031a05ca03ccb45000e020a039c401066202a46d280df01da031428485b502a603243b181570f0500e6034801d1b4a05542038039022501a600e8675006618e422e8251019e0d3a01fc79b1676125c01f8195077612e44c1403f8f760bbc0cc401d801a369401f819f034200cc00e87631f82275c0098da50802101c1e3815700d2030c03c401d9b4a275c4a886751362100431c845d003a1fac07f403f834e00fa00ec09d14b6007452f403f8cea126422e80131b4a10242008407007e00047548007009a3db4034403f80ea275c0398079007e0d945224079847e0662039c9511f2601a47aa884f028a0552034c9d7007e290451f83b31719004e33a8da501b210240d384010c72101c0918e3d0876046408b806900260262034c3b503c1004e33a84071c7a18e459d801300f23ebc291405b83d6077c0e84053811e0e0a01ec123007a014c02cc0ad16d9014e13c803d80d22d42019c0331d360bf402c8033007a0e1c1b6838b00a6039411b405380a62e4c126879880a701cc029805b0f6e091c5c7407396ea091c61e405b8c3e014a02cc03300162f840af803d17c60e1c5ec838b16a20db45e087b504862ed40728bad03963412029c05304823182029c4490a5614b40fb403380662e540f78be4806700f41c5805317c62d445ef83dd07162f040a480b30065014e114803d07160e1c1b68e490c32014c295844901ae061a029c2531715013e027825880a326ec4fd8f45017d006e586819900363b440718af6803706647688a1515ed004610180a88007002c00980051c4a1af4230801b00a601640b0800307ee0cb2001c62b0c52004c23080051c4a006c02980110006014402d80cd081900461b58011065501661d08acd161d014e009846d00b2014c0f6838903d61bac10381df0215014e00d86290c56001404d83af00a640ec0e84059867e006e00d8013071211840f58ae31cca047c09182dd03a100c64d082af129d006e0098385071211841b680030c5218ac0f58ae3033a0344732817b161a0d2c08b80050332103417b8e27155a1c4c328810f0d421b440d581bd15ed004e31581351a62004c0cf81e909862b7c11b4013800a18ac09a84191a62002c21080311ad6162c2d584dd02aa066400d8013022e041c01f88a305de346201fc95101fa275a009c0030026001409a8421006235ac3158629011a04cc0b0803f0b8e103201fc58b00a5006e0018013000a04d421080311ad618ac31484191c4a02240d780731e69004e0028135084200c46b5858b0c5618a4005808d03d638941b380130036001409a86bd084205f41ec83a502c1006e110801a8027162c2d584dd0c160c840098053074600fc0dd4031800a18ac31481351a62002c04681eb1c4a0d9c210819d03ce07ec09981ed03f2081c0b083af00620c6c20d87a1023e042a018c059021604740398030811b02340f541af955a103209ac0051c4a37c46968003052211c2001c46708ba00140018e251a59000e233845d00050026004813480e300240384133801204ca054c009015102d600480b4834700240d140a5801202920c8c00909f50626004835e8137002404d406b801201aa0c2c61b18fd05ce530818304963dca0b6c1c70cee0a141e140ab801202aa09fc19f044d04d675f821e818f002c75581fc81871af41ab40998ec6076a03ac0090a4d01be2098750809f0114012404983da0742012c52d00ea009403386850d321a7468386c5013206bc0c440379c5213a2017c5b507de05cc09640299b060c7a010c63f02d9003600287d1001a1f3c14380c30629003600285ed11090016005867b000a0644017800d0b4619c43188609004239bc10f807f03da00a2010c00d0ce218c430485a303ca04fc0c885e9004207241e1822c805f102c02783990c0e176c74d800d000a19c4017803708ae04d4024806e805f013c1cc86070b46176c0c28e9b001a19c40638079082a00bc1ca404f827e) (q (ReplayFast.packedGroup 6 0xbfc61c4029824609e402c40258152273408489d3129e20944148e5902a200944d04027840e0072012c2070d5e004200ec06d080e0cc400880a9003a009c3358029004a05644af87e30fbe25240cb867b00c200ac4a5813d041100ae2db81970aaa128405d866b058617dc08280350222049c04586ab0dc6141c28186f72086010c06e4025880e00740148027002219ec0c980a90cd6155403681a50586018401280b100ba056c25085b702ca12343a88d45020a021c09885f5013e130c0a081d703ea2b0c05b8121072e0d740158180804b01b401c80a90aaa0cc405d8025089a39640a890271bf2159c3a8853d012a01140338d450d322cd40fa40258152152c05d81b1032619ac2aa8331058621744ce85b70386070401f87510eae35143788087188e1df40fa815d208603747498507004900fe054813d1abd00e60c980a90aaa00e4054866b0aaa0b0c058805d02b616dc24687511a8a041404381f3026217d40eb84c3013d00e62c08db71f4d00a61428038804f01b4436867b0d6216a4641401d80da101c00886771f623e04030827b050a00744cb80bf12b2063c0138a030c0e12f436a89f1000611840ec89dd1fbe025c0d689a8804f3ec403081a313e204ac20780bf031e02ec4cb85b7109a21240548555058616747b780fd0b0e26a40e385b903ae356c07c86e10dca1b8c08081030f161aec07385d3029e17e42fe85070a060cba00ecf81050a09ec2038fb10346018433b80110152155403682c3003a05640ad81930b6e009c24687550ea21e2c04385f10c5e165c67e4027885a10d4013401d9f020a1413d84071f62068c03080a900da004405d86ed007e00a417182e705ca1f8c6f4854b106620bc00e8845086a01bc72d403f815206c40da881304b21bbc13140298152065c7c0828504f6101c7d880610cee0044036803f0052013402388cc809b02a405d812c808f3ec4198808f008e10b436a86330c0638641ca4047817615546af872f0ace1d4426285031a8a1bc4021c04f1ab500a605489d71062264c2ce80291abd00fe054836d00ca152c438827112962524752887680770a1418a85bd03f900e67c081f10072375c33d880b110900e60d28898802300444c2840700222614204801312f500460e8898102ce02a40cb866b00da251c2238da30eaa1e2c39b848901fa05c433d808f012e025404881e300c216747d2803f07ce0f94008850712ee0bc417b83b1207634ac4c585a912fe096c15d826500ee04ba01bc34301a609a2011c9d3015202d47fa81851f49008603080090076003c1e8859d00a1004e03080a900260084000833100ea008c01c8e8d146210045004023804601cc15d8c7e804701cc020800102b2257c10389470352166c05d877b14621b7c3c58955037e40444a485b704fe21ba010c0a903a2004c010827b00461004004827b0082000419887010da60a3c0c580a303be0e7c1028e650141008e0e98008804301cc1988075003e317a009c02f0012004c09c806100e602a40118283004201ea011c597005e0024009813900c209240118a86805f068c01b801300c201cc198807518fe011c16d82850086014c2cb804d005d014e11e8c4b038e0f0a026c0a900e603847d281d502b1010e021886c808f0cc403a806100e631fc054803700263e042d4886d18d603842cd81d512bd010e0548073008601743858fa51cee00e430c8570808702a403988fd029608443aa863f0aaa1e2c53181850073081c4c5403784f60184039833100ea0772017c0a900e6265c10385b7130a174476a8f98802701b40308073066201d400f8012804f06e436a402381521c04030401f80760022009c0c118bd002600489bb080e007a004c00900ca26c4216808320ce2532004c013129a02a40a38d5f0eae1df43a88725001226cc0bf834d004e27040db80a9028e357c0098009136605fc05e80230eae311c0cb801f066212b2013c14701520a546e789b1039e26e2004c0230616004c4a680a9028e357c3a8873f0012074472e8635133e0d34731851f1371008e009894d0152051c6af87510e7e1c946f989b30012074472e899f0046058c2d389b88047051c0cb801f00be02a4047802f0111002600489b10026253405481471abe1d5c3be87530e4612244e085430b8225e402983628013004c4a6819b001202cc14a8b6111f1004e004814300fe02a40a38d5f0eae1df462387531a7a007c198805f0cca2074410807d04e2130c4bc89b9007204ac00989b1024a235401180f3136602e401b80270bf217f40ae85070d85004e054814700be01f401c84c31372357c3ab877d103a20841b680130c7a17d42fc85fd02ba16c481340138152051c02f807d0072130c4dc8821103a09c44bc8d5f0eae1df46238197003e0cc433284e90e8a0d341d589b3017a154c75d80571cf21ebc1a98351008e141c04a83b91d8d0026054814703a2004c4cf81df001226e40218d5f0ea634f4026894d18563682026c0a9028e010c6af87530eee004c4cf80091372074402f8e5d1382084c4da40438026267c00489b903a210d4219894d1cba2702009c013129a020c054805f0cca051c009894d02520afc0cb801f066220744108d5f02ea15dc3a880950122010c01e8b048087035407b80eb0085004e0098147032e007c02f827b009a24e4044c403136d) (ReplayFast.packedGroup 4 0x240e880a518fe0adc15489d31cba0a5406d8a25002e1f12007c5a90299001e00c80070196003c00c827b1005003e00c800110e60052003c00504f62f0401080230026001c0078008804700145e080630066016a010c001034e21cc0168012803300841288a97003208da010c02704f6100c203840b04a2165c09c800900d61c0c00a8759056a097c05789711e8a25ba00ec1c503fe080403c40159782001611a82510b1600542d680051c3100560e6801d040e00ac13d8021051616f4273800d081217a40fe801505790086015801d040e09ec1438013004601a440184030041008e00e803504fa07f200ec023005e074400e800b0075007601f8023005e00e4586801d049a010c0e880450b1600a476881f100da0db409f8182803b07445ba8c7f01fa02ac036801d0321011601181d1007600ba01fc0230156004a017c023005e002c055826b00263462017c02303a20714586803f005e093468c804380522d6c12e8aea805f00a45828d19005d00fe0e8867b002500d601a8d1904d500e60498267010207f4760800d158900d601488bd0366029a011c02300520212017c25d17e1008e442800b03a21d8c33d8f81005e007403089cd107a008c084402b805209e457f8b6d049a30dc63f83390caa238c1ea83db06da08ac61f80e91876))) (q (ReplayFast.packedGroup 3 0x92004c01f001100460008069110900260528008800300040698003839a009c2058002801f08140084005800a0a9a004c0051771001e0ef80108007007c0028bb50003048c00080070512004a000c00700da001c0048001001e000c11b801d01ca0d3c00d400f989605b418a4001800a002400c800705120a1400080a90daa3ff431986071d4a1fe41068191139610d40188bc2801300140038289003216a447f8be48003006400089d3081201a400780711b51001e0028007003209ec06080410152005c0868287009600244e98a270da61bfc06d86e90b3e38fc12a8a25042e286200bc0070182006413d80a90082) (q (ReplayFast.packedGroup 1 0xc01e80850cf600340248405000a00540038868800b003c002803700160042004c00300ea0022008c05502d1002600980110002000c004806d1f02) (ReplayFast.packedGroup 0 0x48409001219ec01e8005001200040018085001a28ea002c0090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21673 : (runProg 6 (evenMask 217) (s21673,get4 s21673 0) p21673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21673 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4172,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1162 88),(R (R Z5302 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7376,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z226 65),Z4476,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,Z6006,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z4751 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1757,Z6825,Z1757,Z1757⟩,Z2647,Z3617⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,(R Z7131 u74 74),Z1944,Z1944⟩,(R u49 Z2927 49),Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4211 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1273,Z5659,Z1273,Z1273⟩,⟨Z2330,Z7577,Z2330,Z2330⟩,Z3198⟩,⟨⟨Z282,Z4534,Z282,Z282⟩,⟨(R Z1495 u94 94),(R Z6222 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2515 49),(R (R Z7753 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4778 u20 20) u84 84),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1808,(R Z6900 u74 74),Z1808,Z1808⟩,(R Z2695 u84 84),Z3665⟩,⟨⟨(R u79 Z788 79),(R (R Z5248 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,(R (R Z7177 u82 82) u94 94),Z2015,Z2015⟩,Z2992,Z3878⟩⟩,⟨⟨⟨Z88,(R (R Z4232 u20 20) u84 84),Z88,Z88⟩,⟨(R u26 Z1299 26),Z5756,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2358,(R Z7639 u94 94),Z2358,Z2358⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z320 15),Z4612,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z7781 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3463⟩,⟨⟨(R u79 Z660 79),(R Z4883 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1854,(R (R Z7016 u40 40) u104 104),Z1854,Z1854⟩,Z2764,Z3735⟩,⟨⟨Z934,(R (R Z5267 u20 20) u84 84),Z934,Z934⟩,⟨Z2108,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2108,Z2108⟩,(R u127 Z3051 127),Z3980⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4320,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1356,Z5816,Z1356,Z1356⟩,⟨Z2382,(R (R (R Z7671 u40 40) u104 104) u118 118),Z2382,Z2382⟩,(R u63 Z3267 63)⟩,⟨⟨(R u88 Z382 88),Z4676,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6714 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3539⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5128,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1901,(R Z7067 u74 74),Z1901,Z1901⟩,(R u127 Z2846 127),Z3767⟩,⟨⟨(R u86 Z1053 86),(R (R Z5283 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2157 u44 44),(R (R (R Z7275 u40 40) u82 82) u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3108,(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4180,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5307 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7387,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z237 65),Z4484,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1439 76),(R (R Z6074 u40 40) u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z7729 u94 94),Z2454,Z2454⟩,Z3319⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4761 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1763 u106 106),(R (R Z6841 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2664,Z3632⟩,⟨⟨(R u79 Z752 79),(R (R Z5220 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1959,(R (R (R Z7138 u40 40) u74 74) u104 104),Z1959,Z1959⟩,(R u113 Z2946 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4215 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1286 u90 90),(R Z5673 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2345,(R Z7587 u94 94),Z2345,Z2345⟩,Z3209⟩,⟨⟨Z288,Z4556,Z288,Z288⟩,⟨(R u26 Z1501 26),Z6338,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2526 113),Z7758,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3380⟩,⟨⟨(R u15 Z621 15),(R (R Z4782 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1813,(R (R Z6975 u40 40) u104 104),Z1813,Z1813⟩,(R Z2699 u84 84),Z3684⟩,⟨⟨(R u79 Z793 79),(R (R Z5254 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),(R Z7215 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3014 u90 90) u106 106),Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4237 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1303 26),(R Z5770 u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2362,(R (R Z7645 u40 40) u104 104),Z2362,Z2362⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z341 79),Z4632,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6590,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3488⟩,⟨⟨Z690,(R (R Z5060 u20 20) u84 84),Z690,Z690⟩,⟨(R u108 Z1864 108),(R (R Z7021 u40 40) u104 104),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2777 u22 22),Z3741⟩,⟨⟨Z961,(R (R Z5271 u20 20) u84 84),Z961,Z961⟩,⟨(R Z2133 u106 106),(R (R Z7247 u82 82) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3068,Z4002⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4344 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1370,Z5868,Z1370,Z1370⟩,⟨Z2389,(R Z7683 u118 118),Z2389,Z2389⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z401 u104 104),Z4694,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6737 u74 74) u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),Z7839,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3566⟩,⟨⟨(R u15 Z726 15),(R Z5150 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1922,(R Z7106 u74 74),Z1922,Z1922⟩,(R u127 Z2852 127),Z3793⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5289 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2189,(R (R Z7290 u82 82) u118 118),Z2189,Z2189⟩,(R u108 Z3113 108),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4196 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5311 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2300,(R (R Z7454 u40 40) u104 104),Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨Z249,Z4496,Z249,Z249⟩,⟨Z1456,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1456,Z1456⟩,⟨(R Z2478 u40 40),(R (R Z7741 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3325⟩,⟨⟨(R u79 Z551 79),(R (R Z4769 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1786,(R (R Z6856 u40 40) u104 104),Z1786,Z1786⟩,(R Z2672 u20 20),Z3639⟩,⟨⟨(R u15 Z761 15),(R (R Z5237 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z7155 u40 40) u74 74) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u113 Z2955 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4222 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1291 26),Z5716,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2350,(R (R Z7617 u40 40) u104 104),Z2350,Z2350⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R u86 Z292 86),Z4580,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u26 Z1507 26),(R (R Z6423 u40 40) u104 104),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2530 113),(R Z7766 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3397⟩,⟨⟨(R u79 Z645 79),(R Z4842 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,Z6993,Z1818,Z1818⟩,(R u49 Z2719 49),Z3699⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5259 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z7226 u82 82),Z2083,Z2083⟩,Z3018,Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4242 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1307 26),Z5788,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2366,Z7651,Z2366,Z2366⟩,(R u127 Z3257 127)⟩,⟨⟨Z349,(R Z4652 u106 106),Z349,Z349⟩,⟨(R Z1628 u24 24),(R (R Z6638 u40 40) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),(R Z7813 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨Z694,(R (R Z5064 u20 20) u84 84),Z694,Z694⟩,⟨Z1885,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z1885,Z1885⟩,(R u63 Z2811 63),Z3758⟩,⟨⟨(R Z966 u84 84),(R (R Z5275 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2143,(R (R Z7255 u82 82) u118 118),Z2143,Z2143⟩,(R Z3092 u44 44),(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4360,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1388,Z5872,Z1388,Z1388⟩,⟨(R Z2396 u106 106),(R Z7696 u94 94),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z446 65),Z4710,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,(R Z6747 u74 74),Z1712,Z1712⟩,(R u113 Z2623 113),Z3589⟩,⟨⟨(R u15 Z732 15),Z5188,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1930,(R Z7117 u74 74),Z1930,Z1930⟩,(R (R Z2882 u24 24) u40 40),Z3810⟩,⟨⟨Z1142,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1142,Z1142⟩,⟨(R u108 Z2217 108),(R Z7343 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3124,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4206 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1239 26),Z5613,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2326,(R (R Z7473 u40 40) u104 104),Z2326,Z2326⟩,Z3194⟩,⟨⟨(R Z272 u22 22),Z4504,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1470,(R Z6194 u82 82),Z1470,Z1470⟩,⟨(R Z2504 u104 104),(R (R Z7748 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4774 u20 20) u84 84),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1791,(R (R (R Z6867 u40 40) u104 104) u118 118),Z1791,Z1791⟩,Z2684,Z3645⟩,⟨⟨(R u15 Z768 15),(R (R Z5244 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,(R Z7160 u74 74),Z1989,Z1989⟩,Z2977,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1295 26),Z5747,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2354,(R Z7634 u94 94),Z2354,Z2354⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z305 15),Z4600,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1516,(R (R (R Z6506 u40 40) u94 94) u104 104),Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R (R Z7776 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3454⟩,⟨⟨(R u79 Z656 79),Z4858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1834,(R (R Z7002 u40 40) u104 104),Z1834,Z1834⟩,(R u113 Z2745 113),Z3718⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5263 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2102,(R Z7235 u82 82),Z2102,Z2102⟩,(R u63 Z3031 63),Z3950⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4248 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1313 26),(R Z5801 u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2370,Z7666,Z2370,Z2370⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4660 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1649 88),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2569 113),(R (R Z7822 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3517⟩,⟨⟨Z706,(R (R Z5069 u20 20) u84 84),Z706,Z706⟩,⟨Z1894,(R (R Z7052 u74 74) u82 82),Z1894,Z1894⟩,(R u127 Z2834 127),Z3762⟩,⟨⟨Z1038,(R (R Z5279 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2153,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2153,Z2153⟩,Z3099,Z4034⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4452,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1393,Z5990,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7711 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z452 65),Z4720,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1736,(R Z6763 u82 82),Z1736,Z1736⟩,(R u113 Z2634 113),Z3613⟩,⟨⟨(R u79 Z743 79),(R (R Z5211 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R (R Z7125 u74 74) u94 94),Z1934,Z1934⟩,(R u88 Z2892 88),Z3826⟩,⟨⟨(R u88 Z1156 88),(R (R Z5298 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2224 108),Z7361,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3136 63),(R Z4162 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4174,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1165 88),(R (R Z5303 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z7377 u40 40) u104 104),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z227 65),Z4478,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1407 26),Z6014,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3316⟩,⟨⟨(R u15 Z529 15),Z4756,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1759 u106 106),Z6828,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2652,Z3618⟩,⟨⟨(R u79 Z749 79),(R (R Z5216 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1948 u40 40),(R Z7133 u74 74),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u49 Z2932 49),Z3832⟩⟩,⟨⟨⟨Z35,(R (R Z4212 u20 20) u84 84),Z35,Z35⟩,⟨(R Z1282 u90 90),Z5663,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2342,Z2342⟩,Z3200⟩,⟨⟨(R u86 Z283 86),Z4538,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1496 u94 94),(R (R Z6266 u40 40) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2518 49),Z7755,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3372⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4779 u20 20) u84 84),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1809,(R Z6907 u82 82),Z1809,Z1809⟩,(R Z2696 u84 84),Z3672⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5249 u20 20) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2016,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2016,Z2016⟩,Z3002,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4234 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1300 26),Z5757,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2359,(R Z7640 u94 94),Z2359,Z2359⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z328 79),Z4620,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6558,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z7786,Z2541,Z2541⟩,Z3464⟩,⟨⟨Z671,(R Z4887 u106 106),Z671,Z671⟩,⟨(R u108 Z1858 108),(R (R Z7018 u40 40) u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2767,Z3737⟩,⟨⟨Z935,(R (R Z5268 u20 20) u84 84),Z935,Z935⟩,⟨Z2128,(R (R Z7244 u82 82) u94 94),Z2128,Z2128⟩,(R u127 Z3057 127),(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4324,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1363,(R Z5848 u106 106),Z1363,Z1363⟩,⟨Z2383,(R (R Z7672 u40 40) u104 104),Z2383,Z2383⟩,(R u63 Z3268 63)⟩,⟨⟨(R u88 Z385 88),Z4678,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6721,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z7831 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3540⟩,⟨⟨(R Z721 u94 94),Z5137,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1918,(R (R (R Z7075 u40 40) u74 74) u104 104),Z1918,Z1918⟩,(R u127 Z2847 127),Z3769⟩,⟨⟨(R u86 Z1057 86),(R (R Z5284 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2158 u44 44),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u108 Z3109 108),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5308 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z7412 u94 94),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z238 65),(R Z4488 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6075 u40 40) u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7731 u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4762,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1765,Z6842,Z1765,Z1765⟩,(R Z2669 u20 20),Z3633⟩,⟨⟨(R u79 Z754 79),(R (R Z5221 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1968,(R (R (R Z7145 u40 40) u74 74) u104 104),Z1968,Z1968⟩,(R u113 Z2947 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4216 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1287,Z5704,Z1287,Z1287⟩,⟨Z2347,Z7604,Z2347,Z2347⟩,Z3215⟩,⟨⟨(R u86 Z289 86),(R Z4561 u106 106),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1503,Z6410,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z7763,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3392⟩,⟨⟨(R u15 Z622 15),(R (R Z4783 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1814,Z6978,Z1814,Z1814⟩,(R u49 Z2706 49),Z3686⟩,⟨⟨(R u79 Z794 79),(R (R Z5255 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2027 u104 104),(R (R Z7216 u82 82) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3015 u90 90) u106 106),Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4238 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1304 26),(R Z5771 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2363,Z7646,Z2363,Z2363⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z343 79),Z4636,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6603 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z7802 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3489⟩,⟨⟨Z691,(R (R Z5061 u20 20) u84 84),Z691,Z691⟩,⟨(R Z1867 u104 104),(R Z7032 u118 118),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2778 u22 22),Z3745⟩,⟨⟨Z962,(R (R Z5272 u20 20) u84 84),Z962,Z962⟩,⟨(R Z2134 u106 106),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3071,Z4004⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4348,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1371,Z5869,Z1371,Z1371⟩,⟨Z2390,Z7686,Z2390,Z2390⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z408 1),Z4696,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6738 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z7841,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R u15 Z727 15),(R Z5176 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z7108 u74 74),Z1923,Z1923⟩,Z2855,Z3794⟩,⟨⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R Z5290 u20 20) u84 84),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨(R Z2210 u44 44),(R Z7291 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u108 Z3114 108),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4201 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5312 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2317,(R (R Z7461 u40 40) u104 104),Z2317,Z2317⟩,Z3175⟩,⟨⟨Z251,Z4498,Z251,Z251⟩,⟨Z1464,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1464,Z1464⟩,⟨(R (R Z2479 u40 40) u44 44),Z7742,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3328⟩,⟨⟨(R u79 Z555 79),(R (R Z4771 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1787,(R (R Z6863 u40 40) u104 104),Z1787,Z1787⟩,(R Z2673 u20 20),Z3641⟩,⟨⟨(R u15 Z762 15),(R (R Z5238 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1975 u118 118),(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u113 Z2956 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4223 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1292 26),(R Z5732 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2351,Z7629,Z2351,Z2351⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R u86 Z293 86),Z4588,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1510,(R (R Z6466 u40 40) u104 104),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z7767,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨(R u79 Z646 79),Z4848,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1821,(R (R Z6994 u40 40) u104 104),Z1821,Z1821⟩,(R u113 Z2738 113),Z3703⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5260 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,(R (R Z7227 u82 82) u94 94),Z2084,Z2084⟩,(R u63 Z3023 63),(R (R Z3906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4245 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1308 26),(R Z5796 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2367,(R (R Z7653 u40 40) u104 104),Z2367,Z2367⟩,(R u127 Z3259 127)⟩,⟨⟨Z353,(R Z4654 u106 106),Z353,Z353⟩,⟨Z1629,(R (R Z6639 u40 40) u104 104),Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R Z7817 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨Z695,(R (R (R Z5066 u20 20) u84 84) u106 106),Z695,Z695⟩,⟨Z1886,(R (R Z7047 u74 74) u82 82),Z1886,Z1886⟩,(R u63 Z2814 63),Z3759⟩,⟨⟨(R Z967 u84 84),(R (R Z5276 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2144,(R Z7256 u82 82),Z2144,Z2144⟩,Z3093,Z4028⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4436,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1389,(R Z5962 u82 82),Z1389,Z1389⟩,⟨(R Z2397 u106 106),(R (R (R Z7698 u40 40) u94 94) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z447 65),Z4712,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1723,(R Z6752 u82 82),Z1723,Z1723⟩,(R u113 Z2624 113),Z3593⟩,⟨⟨(R u15 Z735 15),Z5189,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R (R Z7118 u74 74) u94 94),Z1931,Z1931⟩,(R (R Z2883 u24 24) u40 40),Z3813⟩,⟨⟨(R Z1151 u24 24),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2218 108),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3126 63),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4208 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1242 26),(R Z5618 u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2327,Z7485,Z2327,Z2327⟩,Z3195⟩,⟨⟨(R u86 Z276 86),Z4510,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1471,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R (R Z7750 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4775 u20 20) u84 84),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1796,(R (R Z6868 u40 40) u104 104),Z1796,Z1796⟩,Z2685,Z3651⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5245 u20 20) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1999 u40 40),(R Z7162 u74 74),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u26 Z2978 26),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4229 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1296 26),Z5749,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2355,(R Z7635 u94 94),Z2355,Z2355⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z308 15),Z4604,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1519 26),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),(R (R Z7778 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨(R u79 Z657 79),Z4859,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 Z1846 108),(R (R Z7009 u40 40) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2750 u118 118),Z3719⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5264 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,(R Z7237 u82 82),Z2104,Z2104⟩,(R u63 Z3037 63),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4250 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1314 26),Z5802,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2376,(R (R Z7667 u40 40) u104 104),Z2376,Z2376⟩,Z3264⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4664 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1650 88),(R (R Z6650 u40 40) u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2570 113),(R (R Z7827 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3521⟩,⟨⟨Z712,(R (R Z5070 u20 20) u84 84),Z712,Z712⟩,⟨Z1896,(R Z7058 u74 74),Z1896,Z1896⟩,(R u127 Z2837 127),Z3763⟩,⟨⟨(R Z1046 u22 22),(R (R Z5280 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,(R (R Z7270 u82 82) u118 118),Z2154,Z2154⟩,(R u108 Z3100 108),Z4036⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4456,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z455 u74 74),Z4722,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1737,(R (R Z6786 u40 40) u104 104),Z1737,Z1737⟩,(R u113 Z2635 113),Z3614⟩,⟨⟨(R u79 Z744 79),(R (R Z5212 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1941,(R (R (R Z7126 u74 74) u94 94) u118 118),Z1941,Z1941⟩,(R u88 Z2903 88),Z3828⟩,⟨⟨(R u88 Z1158 88),(R (R Z5299 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,(R (R Z7363 u40 40) u104 104),Z2235,Z2235⟩,(R u63 Z3137 63),(R Z4164 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4176,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R (R Z5304 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z7379 u40 40) u104 104),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z232 65),Z4480,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1426 76),Z6018,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7719 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3317⟩,⟨⟨(R u15 Z531 15),Z4757,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1760 u106 106),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2653,Z3619⟩,⟨⟨(R u79 Z750 79),(R (R Z5218 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1955,(R Z7134 u74 74),Z1955,Z1955⟩,(R u113 Z2940 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4213 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1283 u90 90),Z5668,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2343,(R Z7585 u94 94),Z2343,Z2343⟩,Z3201⟩,⟨⟨(R u86 Z285 86),Z4542,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1497 u94 94),(R (R Z6267 u40 40) u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2524 49),Z7756,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4780 u20 20) u84 84),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1810,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1810,Z1810⟩,(R Z2697 u84 84),Z3680⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2019,(R (R Z7191 u82 82) u94 94),Z2019,Z2019⟩,(R Z3012 u106 106),Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4235 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1301 26),Z5759,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2360,(R (R Z7641 u94 94) u118 118),Z2360,Z2360⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z331 79),(R Z4624 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6574 u40 40) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z7797 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨Z688,(R Z4888 u106 106),Z688,Z688⟩,⟨(R u108 Z1859 108),(R (R Z7019 u40 40) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2775 u22 22),Z3738⟩,⟨⟨(R Z940 u20 20),(R (R Z5269 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),(R (R Z7245 u82 82) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3062 127),Z3992⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4336,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1364,(R Z5852 u106 106),Z1364,Z1364⟩,⟨Z2384,Z7677,Z2384,Z2384⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z391 88),Z4680,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6731 u74 74) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5138,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1919,(R (R (R Z7100 u40 40) u74 74) u104 104),Z1919,Z1919⟩,(R u127 Z2849 127),Z3773⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2159 u44 44),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u108 Z3111 108),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5309 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z239 65),Z4492,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,Z6090,Z1447,Z1447⟩,⟨(R (R Z2476 u40 40) u44 44),Z7733,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3321⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4764,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1770,Z6847,Z1770,Z1770⟩,(R Z2670 u20 20),Z3635⟩,⟨⟨(R u79 Z757 79),(R (R Z5235 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z7152 u40 40) u74 74) u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u113 Z2952 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4218 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1289 26),Z5708,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2348,Z7611,Z2348,Z2348⟩,(R Z3224 u118 118)⟩,⟨⟨(R u86 Z290 86),Z4572,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1504,Z6414,Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z7764 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3393⟩,⟨⟨(R u15 Z630 15),(R Z4831 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1815,(R Z6980 u118 118),Z1815,Z1815⟩,(R u49 Z2707 49),Z3688⟩,⟨⟨Z811,(R (R Z5256 u20 20) u84 84),Z811,Z811⟩,⟨(R Z2028 u104 104),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z3016 u90 90) u106 106),Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4239 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1305 26),(R Z5772 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2364,Z7648,Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z344 79),Z4640,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1606,Z6618,Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z7804,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3491⟩,⟨⟨Z692,(R (R Z5062 u20 20) u84 84),Z692,Z692⟩,⟨Z1871,(R (R Z7043 u74 74) u82 82),Z1871,Z1871⟩,(R Z2779 u22 22),Z3746⟩,⟨⟨(R Z964 u84 84),(R (R Z5273 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2141,(R Z7251 u82 82),Z2141,Z2141⟩,Z3073,Z4016⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4352,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1375,Z5870,Z1375,Z1375⟩,⟨Z2394,(R (R (R Z7690 u40 40) u94 94) u104 104),Z2394,Z2394⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z415 1),Z4700,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z7851 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨(R u15 Z728 15),(R Z5177 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1924,(R (R (R Z7111 u40 40) u74 74) u104 104),Z1924,Z1924⟩,Z2859,Z3799⟩,⟨⟨Z1129,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z7332 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 Z3117 108),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4202 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,Z5589,Z1235,Z1235⟩,⟨Z2318,(R (R Z7470 u40 40) u104 104),Z2318,Z2318⟩,Z3177⟩,⟨⟨Z258,Z4500,Z258,Z258⟩,⟨Z1465,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1465,Z1465⟩,⟨(R u108 Z2492 108),Z7744,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3335⟩,⟨⟨(R u79 Z556 79),(R (R Z4772 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1788,(R (R Z6865 u40 40) u104 104),Z1788,Z1788⟩,Z2678,Z3642⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z7157 u40 40) u74 74) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u113 Z2958 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4224 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1293 26),(R Z5733 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2352,Z7631,Z2352,Z2352⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨Z295,Z4592,Z295,Z295⟩,⟨(R u26 Z1512 26),(R (R Z6467 u40 40) u104 104),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2532 113),(R Z7768 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3451⟩,⟨⟨(R u79 Z647 79),(R Z4852 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1822,Z6997,Z1822,Z1822⟩,(R u113 Z2739 113),Z3706⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2087,(R (R (R Z7231 u40 40) u82 82) u104 104),Z2087,Z2087⟩,(R u63 Z3024 63),(R (R Z3907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4246 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1310 26),(R Z5797 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2368,Z7659,Z2368,Z2368⟩,(R u127 Z3260 127)⟩,⟨⟨Z354,(R Z4656 u106 106),Z354,Z354⟩,⟨(R Z1630 u24 24),(R (R Z6642 u40 40) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z7820 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3501⟩,⟨⟨Z696,(R (R Z5067 u20 20) u84 84),Z696,Z696⟩,⟨Z1892,(R (R Z7049 u74 74) u82 82),Z1892,Z1892⟩,(R u63 Z2815 63),Z3760⟩,⟨⟨Z969,(R (R Z5277 u20 20) u84 84),Z969,Z969⟩,⟨Z2145,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2145,Z2145⟩,(R Z3094 u44 44),Z4030⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4440,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,Z5970,Z1390,Z1390⟩,⟨(R Z2399 u106 106),(R Z7704 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z449 65),Z4714,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1733,(R Z6754 u82 82),Z1733,Z1733⟩,(R u113 Z2632 113),Z3595⟩,⟨⟨(R u15 Z741 15),Z5192,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1932,(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),Z1932,Z1932⟩,(R (R Z2884 u24 24) u40 40),Z3817⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2219 108),(R (R Z7355 u40 40) u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3127 63),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4209 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1251,Z5653,Z1251,Z1251⟩,⟨Z2328,(R Z7567 u94 94),Z2328,Z2328⟩,Z3196⟩,⟨⟨Z277,Z4512,Z277,Z277⟩,⟨Z1492,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1492,Z1492⟩,⟨(R u49 Z2510 49),(R (R Z7751 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3353⟩,⟨⟨(R u76 Z608 76),(R (R Z4776 u20 20) u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1797,Z6873,Z1797,Z1797⟩,Z2690,Z3661⟩,⟨⟨(R u79 Z786 79),(R (R Z5246 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2001 u40 40),(R Z7169 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u26 Z2981 26),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4230 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1297 26),(R Z5754 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2356,(R (R (R Z7636 u40 40) u94 94) u104 104),Z2356,Z2356⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z309 15),Z4606,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z7779 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3458⟩,⟨⟨(R u79 Z658 79),(R Z4861 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 Z1852 108),Z7012,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2755,Z3722⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5265 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2105,(R (R Z7238 u82 82) u94 94),Z2105,Z2105⟩,(R u127 Z3049 127),Z3958⟩⟩,⟨⟨⟨Z139,(R (R Z4251 u20 20) u84 84),Z139,Z139⟩,⟨Z1341,Z5803,Z1341,Z1341⟩,⟨Z2377,(R (R Z7669 u40 40) u104 104),Z2377,Z2377⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4668 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1655 u94 94),(R (R Z6651 u40 40) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2575 113),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3524⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z5071 u20 20) u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1899,(R (R (R Z7061 u40 40) u74 74) u104 104),Z1899,Z1899⟩,(R u127 Z2840 127),Z3764⟩,⟨⟨(R Z1048 u22 22),(R (R Z5281 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2155,Z2155⟩,Z3101,Z4040⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4460,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1395 26),Z5998,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u26 Z478 26),Z4724,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1751,(R Z6818 u94 94),Z1751,Z1751⟩,(R u113 Z2636 113),Z3615⟩,⟨⟨(R u79 Z745 79),(R (R Z5213 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1942,(R (R Z7127 u74 74) u94 94),Z1942,Z1942⟩,(R (R Z2906 u104 104) u118 118),Z3829⟩,⟨⟨(R u88 Z1159 88),(R (R Z5300 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z7369,Z2241,Z2241⟩,(R u63 Z3138 63),Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4178,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5305 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z233 65),Z4482,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z1430 76),(R Z6022 u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7722 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3318⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4760,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1762 u106 106),Z6839,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2658,Z3620⟩,⟨⟨(R u79 Z751 79),(R (R Z5219 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,(R Z7136 u74 74),Z1957,Z1957⟩,(R u113 Z2943 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4214 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1285 u90 90),Z5671,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2344,(R (R Z7586 u94 94) u118 118),Z2344,Z2344⟩,Z3203⟩,⟨⟨(R u86 Z287 86),Z4550,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1499,(R (R Z6323 u40 40) u104 104),Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z7757 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3378⟩,⟨⟨Z618,(R (R Z4781 u20 20) u84 84),Z618,Z618⟩,⟨Z1812,Z6972,Z1812,Z1812⟩,(R Z2698 u84 84),Z3682⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5252 u20 20) u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3013 u90 90),Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4236 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1302 26),Z5760,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2361,(R Z7642 u94 94),Z2361,Z2361⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z335 79),Z4628,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6575 u40 40) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z7799 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨Z689,(R (R Z5058 u20 20) u84 84),Z689,Z689⟩,⟨Z1860,(R (R (R Z7020 u40 40) u104 104) u118 118),Z1860,Z1860⟩,(R Z2776 u22 22),Z3739⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5270 u20 20) u84 84) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),(R (R (R Z7246 u82 82) u94 94) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3063 127),Z4000⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4340,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1369,Z5862,Z1369,Z1369⟩,⟨Z2388,Z7682,Z2388,Z2388⟩,(R u63 Z3270 63)⟩,⟨⟨(R u88 Z393 88),Z4684,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6736 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z7838 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3543⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5144,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1920,(R Z7104 u74 74),Z1920,Z1920⟩,(R u127 Z2850 127),Z3774⟩,⟨⟨Z1075,(R (R Z5286 u20 20) u84 84),Z1075,Z1075⟩,⟨(R Z2162 u44 44),(R Z7282 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3112,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4194 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5310 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2295,(R (R Z7446 u40 40) u104 104),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨Z247,Z4494,Z247,Z247⟩,⟨Z1452,(R Z6107 u74 74),Z1452,Z1452⟩,⟨(R Z2477 u44 44),(R (R Z7734 u40 40) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),Z4767,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1782,(R (R Z6849 u40 40) u104 104),Z1782,Z1782⟩,(R Z2671 u20 20),Z3637⟩,⟨⟨(R u15 Z760 15),(R (R Z5236 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R (R Z7154 u40 40) u74 74) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u113 Z2953 113),Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4219 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1290 26),(R Z5710 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2349,(R (R (R Z7616 u40 40) u104 104) u118 118),Z2349,Z2349⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨Z291,Z4576,Z291,Z291⟩,⟨(R u26 Z1506 26),(R (R Z6422 u40 40) u104 104),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2529 113),Z7765,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3395⟩,⟨⟨(R u15 Z634 15),Z4838,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R (R (R Z6985 u40 40) u94 94) u104 104),Z1817,Z1817⟩,(R u49 Z2717 49),Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5258 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z7224 u82 82),Z2029,Z2029⟩,(R (R Z3017 u90 90) u106 106),Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4240 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1306 26),(R Z5773 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2365,(R Z7650 u118 118),Z2365,Z2365⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z346 79),Z4648,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1627 u24 24),(R (R Z6631 u40 40) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z7807,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3495⟩,⟨⟨Z693,(R (R Z5063 u20 20) u84 84),Z693,Z693⟩,⟨Z1873,(R (R Z7044 u74 74) u82 82),Z1873,Z1873⟩,Z2806,Z3756⟩,⟨⟨(R Z965 u84 84),(R (R Z5274 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2142,(R Z7254 u82 82),Z2142,Z2142⟩,Z3086,Z4020⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4356,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1376,Z5871,Z1376,Z1376⟩,⟨(R Z2395 u106 106),(R Z7693 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z421 1),Z4708,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6742 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z7852 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3577⟩,⟨⟨(R u15 Z731 15),Z5179,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1929,(R Z7112 u74 74),Z1929,Z1929⟩,Z2860,Z3800⟩,⟨⟨Z1141,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1141,Z1141⟩,⟨(R Z2214 u44 44),(R (R Z7336 u40 40) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3119,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4204 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1236 26),(R Z5601 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2319,(R (R Z7471 u40 40) u104 104),Z2319,Z2319⟩,Z3182⟩,⟨⟨Z262,Z4502,Z262,Z262⟩,⟨Z1467,(R Z6182 u82 82),Z1467,Z1467⟩,⟨(R u108 Z2493 108),(R Z7746 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3341⟩,⟨⟨(R u79 Z557 79),(R (R Z4773 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,(R (R Z6866 u40 40) u104 104),Z1789,Z1789⟩,Z2679,Z3644⟩,⟨⟨(R u15 Z767 15),(R (R Z5243 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R Z7159 u74 74),Z1977,Z1977⟩,Z2965,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1294 26),(R Z5737 u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2353,(R Z7633 u94 94),Z2353,Z2353⟩,(R u63 Z3232 63)⟩,⟨⟨Z300,(R Z4596 u106 106),Z300,Z300⟩,⟨(R u26 Z1513 26),Z6482,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2533 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩,⟨⟨(R u79 Z648 79),Z4855,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1828,(R Z6999 u118 118),Z1828,Z1828⟩,(R u113 Z2743 113),Z3710⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5262 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2089,(R Z7234 u82 82),Z2089,Z2089⟩,(R u63 Z3025 63),(R Z3946 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4247 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1311 26),(R Z5800 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2369,(R (R Z7660 u40 40) u104 104),Z2369,Z2369⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z375 u40 40),(R Z4658 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1631 u24 24),(R (R Z6643 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3506⟩,⟨⟨Z697,(R (R Z5068 u20 20) u84 84),Z697,Z697⟩,⟨Z1893,(R (R Z7050 u74 74) u82 82),Z1893,Z1893⟩,(R u63 Z2826 63),Z3761⟩,⟨⟨Z1023,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨Z2146,(R Z7264 u82 82),Z2146,Z2146⟩,(R Z3096 u44 44),Z4032⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4444 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1392,Z5978,Z1392,Z1392⟩,⟨(R Z2400 u106 106),(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z450 65),Z4716,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1735,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1735,Z1735⟩,(R u113 Z2633 113),Z3596⟩,⟨⟨(R u79 Z742 79),(R (R Z5209 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R (R Z7124 u74 74) u94 94),Z1933,Z1933⟩,(R (R Z2885 u24 24) u40 40),Z3823⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2223 108),Z7356,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3128 63),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4210 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R Z5656 u106 106),Z1254,Z1254⟩,⟨Z2329,(R (R Z7571 u40 40) u104 104),Z2329,Z2329⟩,Z3197⟩,⟨⟨(R u86 Z281 86),(R Z4528 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1494 u94 94),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2514 49),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1798,(R (R (R Z6894 u40 40) u74 74) u104 104),Z1798,Z1798⟩,Z2694,Z3663⟩,⟨⟨(R u79 Z787 79),(R (R Z5247 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2002 u40 40),(R Z7171 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u26 Z2984 26),Z3876⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4231 u20 20) u84 84),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u26 Z1298 26),Z5755,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2357,(R Z7637 u94 94),Z2357,Z2357⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z317 15),Z4608,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6542 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩,⟨⟨(R u79 Z659 79),Z4871,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 Z1853 108),(R Z7014 u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2756,Z3733⟩,⟨⟨Z917,(R (R Z5266 u20 20) u84 84),Z917,Z917⟩,⟨Z2107,(R (R Z7239 u82 82) u94 94),Z2107,Z2107⟩,(R u127 Z3050 127),Z3978⟩⟩,⟨⟨⟨Z141,(R (R Z4252 u20 20) u84 84),Z141,Z141⟩,⟨Z1355,Z5809,Z1355,Z1355⟩,⟨Z2378,(R (R Z7670 u40 40) u104 104),Z2378,Z2378⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4672 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1659,(R Z6702 u118 118),Z1659,Z1659⟩,⟨Z2594,(R (R Z7829 u40 40) u104 104),Z2594,Z2594⟩,Z3536⟩,⟨⟨(R Z719 u74 74),(R (R Z5072 u20 20) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1900,(R Z7062 u74 74),Z1900,Z1900⟩,(R u127 Z2841 127),Z3765⟩,⟨⟨(R u86 Z1051 86),(R (R Z5282 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2156,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2156,Z2156⟩,(R u108 Z3105 108),(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4470,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1398 26),(R (R Z6003 u40 40) u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨Z1754,(R (R Z6822 u40 40) u104 104),Z1754,Z1754⟩,Z2645,Z3616⟩,⟨⟨(R u79 Z747 79),(R (R Z5214 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,(R (R (R Z7130 u40 40) u74 74) u104 104),Z1943,Z1943⟩,(R u49 Z2920 49),Z3830⟩,⟨⟨(R u88 Z1161 88),(R (R Z5301 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2273 108),(R (R Z7370 u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u63 Z3139 63),Z4170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21673 ok21673)
