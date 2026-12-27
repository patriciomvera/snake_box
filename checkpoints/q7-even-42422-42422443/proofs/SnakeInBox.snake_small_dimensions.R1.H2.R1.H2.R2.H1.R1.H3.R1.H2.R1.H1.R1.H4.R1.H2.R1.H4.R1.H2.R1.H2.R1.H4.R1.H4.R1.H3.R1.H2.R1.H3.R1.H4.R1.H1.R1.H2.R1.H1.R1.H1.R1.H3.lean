import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326265) (lf 747678905762365460) (lf 57349)) (node (lf 270363) (lf 783705503489703952) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 100062001020980) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 122610043371558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3195235) (lf 90166933258276) (lf 1138699)) (node (lf 15503581351) (lf 83569326587928) (lf 15503581351) (lf 15503581351)) (node (lf 16040714383) (lf 981890278326222912) (lf 16040714383) (lf 16040714383)) (node (lf 138555110080740) (lf 118759873044540) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 3422724115) (lf 83568521142296) (lf 846774593460338738) (lf 3422724115)) (node (lf 33538661834773) (lf 7084387479601361141788) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354006221000) (lf 105015977410568) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050813) (lf 129756869156972) (lf 17249050813) (lf 17249050813))) (node (node (lf 10330428900450345582600) (lf 1080971125167358006) (lf 8707854103567829532742) (lf 10330428900450345582600)) (node (lf 68723570860085) (lf 12482936890) (lf 68723570860085) (lf 68723570860085)) (node (lf 843843) (lf 122605479067668) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 1062952873400696840) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3293509) (lf 882786895388934164) (lf 1597575)) (node (lf 1269903) (lf 864770298930003984) (lf 1269903) (lf 1269903)) (node (lf 14564270279) (lf 109957605818420) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 122607492333618) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3441009) (lf 7748524313849688014884) (lf 13624369291)) (node (lf 129205167055019) (lf 864774697781821464) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026200147) (lf 963883575726997582) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 990899682979577924) (lf 16577880279) (lf 16577880279))) (node (node (lf 29138736029715) (lf 12214255651) (lf 990899676335603768) (lf 29138736029715)) (node (lf 135801968418983) (lf 9298059818845317169180) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 14967046152) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 891789696731021320) (lf 974943) (lf 974943))) (node (node (lf 6107127819) (lf 119852807913507) (lf 6107127819) (lf 6107127819)) (node (lf 1564735) (lf 13422461000) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 105013293416468) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6051198665889813790732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 882786897804951572) (lf 4630814725)) (node (lf 4362346513) (lf 7379400274593406222360) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 864791190456238134) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1004423675128807474) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3441021) (lf 846767996390572070) (lf 10537246853)) (node (lf 16040452263) (lf 981868288093667352) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970752647314) (lf 981902372954128470) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 1004423676470984774) (lf 2056315) (lf 2056315))) (node (node (lf 85772108734610) (lf 1597524) (lf 129749620686904) (lf 85772108734610)) (node (lf 66524279119897) (lf 109962840309806) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 1004393985764278284) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 882795691481792520) (lf 1958079) (lf 1958079))) (node (node (lf 51129505521685) (lf 7084234350616960499728) (lf 51129505521685) (lf 51129505521685)) (node (lf 17248559265) (lf 16643981396) (lf 17248559265) (lf 17248559265)) (node (lf 6912794663) (lf 891817740586237988) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 990868890009927692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 6936723459416915230756) (lf 13355835527)) (node (lf 1400995) (lf 119856968712216) (lf 1400995) (lf 1400995)) (node (lf 1941645) (lf 9298059835337991585850) (lf 1941645) (lf 1941645)) (node (lf 1990771) (lf 14496292920) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 13087408144) (lf 8117477213021594533930) (lf 13892968591)) (node (lf 63225878470707) (lf 138548935098396) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415315) (lf 122604941836296) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 122609103339594) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 107214597963828) (lf 7453376426261984362564) (lf 14429659287)) (node (lf 103916399583387) (lf 14630469684) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 118760074739724) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 103358120001544) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 8855139796094808195088) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 7379517380278345973806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 90166933577764) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 909804097522712588) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 765693304271880212) (lf 90119)) (node (lf 221199) (lf 927820693310439440) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 900822184887795764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408036) (lf 1062972118746890278) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3178857) (lf 7453331372673524531236) (lf 2885804043)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974479) (lf 9150666030031676768320) (lf 1974479) (lf 1974479)) (node (lf 16913465572) (lf 122608163815484) (lf 16913465572) (lf 16913465572))) (node (node (lf 5570256915) (lf 10940022812) (lf 909824988243640370) (lf 5570256915)) (node (lf 31339638464533) (lf 9297996768450533867548) (lf 31339638464533) (lf 31339638464533)) (node (lf 136354006106264) (lf 107758515421192) (lf 136354006106264) (lf 136354006106264)) (node (lf 16980484285) (lf 120953259155548) (lf 16980484285) (lf 16980484285))) (node (node (lf 972865490711134356) (lf 963877535526600768) (lf 990902975675990090) (lf 972865490711134356)) (node (lf 68723839311901) (lf 136351925076026) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 882786897200971796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 1062957271447273480) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3227975) (lf 81370840236052) (lf 1597587)) (node (lf 1564823) (lf 8855301925681393827856) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 119852807913524) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 882803389875388466) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559947) (lf 3539313) (lf 909817291662245924) (lf 15944059559947)) (node (lf 1053944579064422562) (lf 900803493995544600) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757748243) (lf 963883576398102606) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577650871) (lf 107759119622212) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 12482797626) (lf 118760543928376) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 85768350105628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 12818645000) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 1062926485121237000) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 131954818023496) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1062972117538930708) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 972858892767887372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3195219) (lf 891794097059708948) (lf 11074183301)) (node (lf 10805813393) (lf 8043483061248158040088) (lf 10805813393) (lf 10805813393)) (node (lf 1941707) (lf 900819987475267638) (lf 1941707) (lf 1941707)) (node (lf 13577380161132323242088) (lf 1062972119552196658) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3359103) (lf 909820588183715882) (lf 5301739535)) (node (lf 131403384938639) (lf 10469408796) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1117012562409160794) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 1062958376529264710) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1335392) (lf 882808888037507132) (lf 1237015)) (node (lf 11511308765289750364184) (lf 119858445107246) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492374438441861204) (lf 76972189745164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067569) (lf 990882084149297160) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 8043465042451602014224) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 138552827412566) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 909817291058266148) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 8117414146134136815628) (lf 3260709) (lf 3260709)))) (node (node (node (lf 891803995751956615) (lf 3244381) (lf 8117333094534983532580) (lf 891803995751956615)) (node (lf 1315106070263537698) (lf 138548666662936) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15906611341) (lf 1135009369001033786) (lf 15906611341) (lf 15906611341)) (node (lf 2023667) (lf 6980100152) (lf 2023667) (lf 2023667))) (node (node (lf 18143082815497) (lf 981891930814890000) (lf 990910676686569514) (lf 18143082815497)) (node (lf 92487031319406406267060242) (lf 9150368772665060474908) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804116164807) (lf 105014366601224) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889492573) (lf 118761349439570) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 113262784528436) (lf 8707755023276515573828) (lf 14429642887)) (node (lf 138001260109995) (lf 16912449588) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 1004423672578670604) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 115454224302088) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 100065222246416) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 7600923345159537033262) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 1062972118612672548) (lf 8255266891) (lf 8255266891)) (node (lf 3440943) (lf 990868890815528972) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 765693307493105684) (lf 77978150488493595035746308)) (node (lf 778255) (lf 79171280076816) (lf 778255) (lf 778255)) (node (lf 1646665) (lf 927847081589604404) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 1004411579963850794) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033517067) (lf 3506539) (lf 846766896878944292) (lf 5033517067)) (node (lf 1400875) (lf 9150404799263056248856) (lf 1400875) (lf 1400875)) (node (lf 1974473) (lf 927851480844189768) (lf 1974473) (lf 1974473)) (node (lf 8121147447) (lf 1004411581708681284) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 900805692213190684) (lf 945859281344233528) (lf 12013707411)) (node (lf 1499191) (lf 864776896805077020) (lf 1499191) (lf 1499191)) (node (lf 51133398278171) (lf 122608834625544) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056891) (lf 129755190755432) (lf 1056891) (lf 1056891))) (node (node (lf 118757994471572) (lf 109962102210632) (lf 120960775422044) (lf 118757994471572)) (node (lf 139100906021021) (lf 12885590080) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 909808494965243924) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 118760812396552) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 972880883537641492) (lf 1409359877)) (node (lf 1318945) (lf 79171280338960) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 981902372551442484) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1004411580500721714) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 118758262505508) (lf 1206973497100812292)) (node (lf 1433647) (lf 927825092565123096) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 981902372551442516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693423836756623464) (lf 1062972120760156228) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 83417800140907063963435012) (lf 13422362659) (lf 1062960569982206008) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 963856088607408156) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 129749620613128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 846758097832804360) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 131954482479200) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 117661569302606) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 1004396186398179364) (lf 15906676901) (lf 15906676901)) (node (lf 3473693) (lf 7231862344203410636812) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3342675) (lf 972892978165727252) (lf 1105927)) (node (lf 12953329809) (lf 10200973336) (lf 12953329809) (lf 12953329809)) (node (lf 15906611403) (lf 100062001266742) (lf 15906611403) (lf 15906611403)) (node (lf 1657395039200706664) (lf 122608700391480) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 3506559) (lf 8117414162626811232298) (lf 5301985295)) (node (lf 1974447) (lf 109961632350236) (lf 1974447) (lf 1974447)) (node (lf 1531274456545656852) (lf 122608700391487) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 16107044931) (lf 891816087292264508) (lf 5838675991)) (node (lf 33539064487979) (lf 138550143057966) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 882782499154460684) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 882798990016725000) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663780156267462668) (lf 6420169578360718196752) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 16107044960) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 1004418176631062564) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211559) (lf 7748515293456293724172) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133315338245) (lf 3375457) (lf 7305712384087305895972) (lf 40133315338245)) (node (lf 125355399856260) (lf 8855220865286147522584) (lf 125355399856260) (lf 125355399856260)) (node (lf 43435743043599) (lf 927847081992372288) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 882808887433527356) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 10939990040) (lf 846774590507515954) (lf 9731956877)) (node (lf 1089973376620322978) (lf 900805692213329948) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191327264458147414166) (lf 122606686879752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 122609640210514) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 119859854393396) (lf 990910678431400004) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 12214501430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 1062926485121916940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 129749620293640) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730837) (lf 113259361976336) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768226848834) (lf 8855301942174068244526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 105014500982822) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 738671706507608084) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 972875385979420692) (lf 1335429)) (node (lf 1319055) (lf 7896026197850478526480) (lf 1319055) (lf 1319055)) (node (lf 57729259970569) (lf 105559559241780) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 1004423674591936554) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3309933) (lf 972885282657959972) (lf 13624254603)) (node (lf 10994736881380318601250) (lf 9297996766251510611992) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 963880277863219272) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 945863680263340100) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 13087653934) (lf 1062952873400696888) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 900805693018800156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 115455096930312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 738667307118723080) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 113255335444515) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 131954281152576) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 118757188689940) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 129756868476936) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 7305793440084505690132) (lf 2483134469)) (node (lf 6509830173) (lf 6420169582758764707864) (lf 6509830173) (lf 6509830173)) (node (lf 13893197963) (lf 837769592691966006) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 1004418177570586674) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3219847) (lf 7453250308979743342630) (lf 86321394720907)) (node (lf 11745452199) (lf 1080947480969510936) (lf 11745452199) (lf 11745452199)) (node (lf 133605361344659) (lf 1080983764853276756) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756508728) (lf 1004418178912763974) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 86321931657363) (lf 13825065027) (lf 14496366648) (lf 86321931657363)) (node (lf 66524816023607) (lf 11677368366) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 860277698176778252) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 81370839941128) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 83572547584016) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 14362001492) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 1004406082002976804) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 801717706465624076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 118757188763668) (lf 4764852231)) (node (lf 352291) (lf 109961363914776) (lf 352291) (lf 352291)) (node (lf 1941701) (lf 9150666024534118629430) (lf 1941701) (lf 1941701)) (node (lf 17248952557) (lf 122609103093816) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 107215269134371) (lf 7453376411968333201450) (lf 11745222795)) (node (lf 131954281660560) (lf 119857237147676) (lf 131954281660560) (lf 131954281660560)) (node (lf 12617996332616565440534) (lf 122610311200831) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 16913031292) (lf 118759873118268) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 13422362676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944732) (lf 1004411577950584844) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 846774590507466760) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230805) (lf 7379400270195359711248) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 138554572243056) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960349040712) (lf 990896932388569124) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 972886380558991372) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 891802890870915108) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 900803493190074392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 105559559405632) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 909830485197799484) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319057) (lf 837753098071392280) (lf 97863514652722) (lf 1319057)) (node (lf 33538930286643) (lf 1080949679992504348) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043081) (lf 4228317192) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980598973) (lf 120960775348316) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330320810210796666888) (lf 138546787147828) (lf 972888583474593862) (lf 10330320810210796666888)) (node (lf 35738222026805) (lf 138550679928886) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 1004393986301149204) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 945859281344233480) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 9664462864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 927837187193028654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 1004410480183771174) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 972867689397911572) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 6936723450620822208532) (lf 90117)) (node (lf 270359) (lf 7084333429808762830864) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 1080963973643681844) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1004423674323501094) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3228003) (lf 1062939679261130788) (lf 1812045835)) (node (lf 12282290311) (lf 1080947480969248792) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 9298140903429819285568) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913465586) (lf 990895278490615868) (lf 16913465586) (lf 16913465586))) (node (node (lf 5570207763) (lf 107212585041944) (lf 7305793456577180106802) (lf 5570207763)) (node (lf 29140480991253) (lf 7379535384781250838556) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311374549144) (lf 103360468844552) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224653501) (lf 129756868477023) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119307280507029) (lf 1080971125435793466) (lf 1062958370959196230) (lf 119307280507029)) (node (lf 68723570860061) (lf 117660227125306) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 846758100181942292) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 945863679390810120) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3342661) (lf 909808493555810324) (lf 1204363)) (node (lf 1564827) (lf 7896071233846752313360) (lf 1564827) (lf 1564827)) (node (lf 14564270277) (lf 1135017065582231604) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 860290894866645042) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 3457393) (lf 972886382169604132) (lf 13624500363)) (node (lf 129204361715851) (lf 8855301930079440338968) (lf 129204361715851) (lf 129204361715851)) (node (lf 63227623530515) (lf 981897974504915022) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880247) (lf 990899676537126980) (lf 16577880247) (lf 16577880247))) (node (node (lf 46730922074131) (lf 12214362166) (lf 107759119401016) (lf 46730922074131)) (node (lf 135801968418967) (lf 927827291588378652) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 120959097602056) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 118756651139080) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 6443139107) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 117661166649416) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 81370840555540) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 666609714423037964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 8707745989688981749780) (lf 10000375941)) (node (lf 6509830161) (lf 7600761203478323494936) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 8855301946572114755638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 97863514972210) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3473789) (lf 7453286339975785627690) (lf 702640716170477700)) (node (lf 16040452239) (lf 1080947480969609240) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 9150566962934502342742) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 108864469794886) (lf 8389615731) (lf 8389615731))) (node (node (lf 83572884127876) (lf 14362894422) (lf 7305793462074738245692) (lf 83572884127876)) (node (lf 66524816023577) (lf 113261375242286) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 860285394758287372) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445859000902036996286) (lf 891802890870751240) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521677) (lf 7600743184681767469072) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027620231151776) (lf 16912449620) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 891802892548751396) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 76972793724940) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 765702100364902436) (lf 11208417415)) (node (lf 1466531) (lf 10201333784) (lf 1466531) (lf 1466531)) (node (lf 15906611397) (lf 927843784262795322) (lf 15906611397) (lf 15906611397)) (node (lf 7986896947) (lf 14967046200) (lf 7986896947) (lf 7986896947))) (node (node (lf 7600842263877932630150) (lf 107212047810576) (lf 909820590197129258) (lf 7600842263877932630150)) (node (lf 63225610002451) (lf 783712100559470620) (lf 63225610002451) (lf 63225610002451)) (node (lf 119311441748119) (lf 105013292728328) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 1062960569982378058) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 107214866432052) (lf 7748524331441874059332) (lf 12282159251)) (node (lf 138001394393259) (lf 786484) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 118756651819020) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 107756703383560) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638229) (lf 9297861653864642740240) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940565910645915652) (lf 7084387489496965791790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 122606553202724) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 990910674673303564) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 7231889370199221420052) (lf 155655)) (node (lf 778267) (lf 79170474770448) (lf 778267) (lf 778267)) (node (lf 8486430125394151096454) (lf 102260219002932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 882810541734133802) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033287691) (lf 3211625) (lf 7748479277853414228004) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 819738700702728216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695889) (lf 9298239982621621616704) (lf 1695889) (lf 1695889)) (node (lf 2023543) (lf 1062972120223285308) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 10469531676) (lf 118759202029618) (lf 5570453523)) (node (lf 33538661720085) (lf 7600923335263932383260) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 122608700391432) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 122610311299164) (lf 16980353213) (lf 16980353213))) (node (node (lf 972865490711134356) (lf 107215269396544) (lf 1062960569982451786) (lf 972865490711134356)) (node (lf 68723570810909) (lf 138550948364346) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 1004410478975811604) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 118760543928328) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1062930883168108564) (lf 7158066364012550996100)) (node (lf 1826967) (lf 9150449830861283524624) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 6443139124) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960495) (lf 1004410480989077554) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559941) (lf 3252619) (lf 972892979239469092) (lf 15944059559941)) (node (lf 1053937981793255562) (lf 900803494800850968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222141603906) (lf 981897974907617358) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 122608700686404) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 13087752250) (lf 108858631045176) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 1080949679992766492) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 6980100104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 738671705165299720) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 117660831187030) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 136352864600136) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 860278799299035172) (lf 7315693605) (lf 7315693605)) (node (lf 3473689) (lf 666609717644263436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 8707754996888236507156) (lf 13221666949)) (node (lf 12953329821) (lf 702645111196188696) (lf 12953329821) (lf 12953329821)) (node (lf 1663117) (lf 927841585239539766) (lf 1663117) (lf 1663117)) (node (lf 1657386792662171752) (lf 122608163455032) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154239499) (lf 3383707) (lf 118758664765482) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 122605479125012) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332443) (lf 1062958370959122502) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910035) (lf 786499) (lf 8707746011679214305340) (lf 1677910035)) (node (lf 11511308769138242404376) (lf 11677728814) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 12839366271999406669852) (lf 122604942196748) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067553) (lf 90166933094408) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 684626314640162832) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 14630518874) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1004413778584485924) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 846753702739410956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271623) (lf 3277149) (lf 801730897383931940) (lf 13745036271623)) (node (lf 1315106069256880132) (lf 783709901536215064) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062970471896088716) (lf 900825484228100160) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056435) (lf 14966128696) (lf 2056435) (lf 2056435))) (node (node (lf 1224996691971784716) (lf 107212048171024) (lf 118758665158698) (lf 1224996691971784716)) (node (lf 102816619585683) (lf 819740897712701468) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 90166329114632) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 122610043732050) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 13086916660) (lf 909834883848290372) (lf 14429905047)) (node (lf 138001260044443) (lf 105565330604086) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585337444088922204) (lf 105012756545548) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195139) (lf 14495973384) (lf 3195139) (lf 3195139))) (node (node (lf 121508719763613) (lf 102264245534736) (lf 121508719763613) (lf 121508719763613)) (node (lf 47834058006599) (lf 7896071250339426730030) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 1004396186532397094) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 8707854071681992327180) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 801722101290909716) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 1080943082922737680) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 105558753935412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868452) (lf 909832139498405930) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9597722763) (lf 3178861) (lf 8707709969688055742500) (lf 9597722763)) (node (lf 32438747488267) (lf 7084387477402337886232) (lf 32438747488267) (lf 32438747488267)) (node (lf 1646737) (lf 963880277192114248) (lf 1646737) (lf 1646737)) (node (lf 7986896983) (lf 909834889686761540) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 85768349704220) (lf 118759872757816) (lf 14161191059)) (node (lf 31339772796967) (lf 8855301932278463594524) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 111063492804616) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 129749620686943) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 109962102308936) (lf 129756868477032) (lf 1269787)) (node (lf 139101174472861) (lf 117660629778496) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 118761349333000) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 8117414150532183326740) (lf 2483101701)) (node (lf 2214830105) (lf 981863890047156240) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 117654187327540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 909832140035276850) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206980094371930122) (lf 3506553) (lf 1062968270321975332) (lf 1206980094371930122)) (node (lf 11142112669538808283150) (lf 8855364980474223640600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 117654187327572) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1693423836756623416) (lf 909835989198389318) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 83418980732527781374738436) (lf 13423108168) (lf 118761349333048) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 1080949679992864796) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 129757338238984) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 882786895388639240) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 138551552344160) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 13825212494) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 1004400584444756004) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 8117306059743079727116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 8117513229723985657876) (lf 1543577607)) (node (lf 864779649611399312) (lf 100065759117336) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14832722061) (lf 963870382258569270) (lf 14832722061) (lf 14832722061)) (node (lf 16175194349) (lf 108858027065400) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 3539327) (lf 7305793452179133595690) (lf 9731956875)) (node (lf 1581201) (lf 113260167282716) (lf 1581201) (lf 1581201)) (node (lf 1761367) (lf 107764958093380) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 118760813355082) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 16107724912) (lf 909830485801779260) (lf 3691175955)) (node (lf 33539064422427) (lf 12214255668) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853149) (lf 1004410478438940684) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 891806189405683720) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 702640710196887568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 16643981408) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 118760074936356) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 972885281047347212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852209157) (lf 3408225) (lf 801730900605157412) (lf 40133852209157)) (node (lf 1368103) (lf 9150368770466037219352) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 927847082797678656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1004410481660166204) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187983) (lf 10201096216) (lf 882803388063350834) (lf 1187983)) (node (lf 1089971177395601554) (lf 85767544537116) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571222) (lf 105015306240008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498287898684) (lf 1062964968028889170) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 31337759301641) (lf 13087014964) (lf 118760409989188) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 12214599734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585337444088922144) (lf 738671709124853780) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3285391) (lf 882808885621522440) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 9664364560) (lf 121508719730829) (lf 121508719730829)) (node (lf 98530627489893313900199942) (lf 9150449847353957941294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 122606687027238) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 6936714443421567451156) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8117369114535909539860) (lf 1597573)) (node (lf 1564833) (lf 9150404794865009737744) (lf 1564833) (lf 1564833)) (node (lf 1477220814650114056) (lf 1080969471201902644) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16980517101) (lf 105014769811498) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 3342701) (lf 8117450188125295378468) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 7600923333064909127704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 981894676372734024) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1004418178778546244) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 426019) (lf 891820483057057848) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 8043681221830785957916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 122609640030216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 76969572139016) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 113256140750883) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 136352327729216) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 122610043224084) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 120953259130888) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 2214797329) (lf 702645108243398680) (lf 2214797329) (lf 2214797329)) (node (lf 15772377291) (lf 7600923349557583544374) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 118760075051058) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 3375485) (lf 846767993437749286) (lf 10537246859)) (node (lf 11745452175) (lf 8043744270026546003992) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130777) (lf 122610043633734) (lf 16712130777) (lf 16712130777))) (node (node (lf 86321931657349) (lf 13826023502) (lf 129756868476984) (lf 86321931657349)) (node (lf 66524279136281) (lf 100067235512366) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 738667311078342668) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 1062930883167813640) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 6420151563962208682000) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 14630469716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 882810541331480612) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 846753699786588172) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3473751) (lf 990873288862040084) (lf 4764917767)) (node (lf 417827) (lf 113259898847256) (lf 417827) (lf 417827)) (node (lf 1613965) (lf 7379562422871689527354) (lf 1613965) (lf 1613965)) (node (lf 17248952557) (lf 122609640030264) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706443) (lf 878287698908119056) (lf 891806191687614506) (lf 13892706443)) (node (lf 1466419) (lf 10469769244) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 14966128703) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 107214061076526) (lf 990895279094595644) (lf 10268893331)) (node (lf 103916399648939) (lf 13825065012) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 909804096918732812) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 882803388063301640) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186381) (lf 702640712344371216) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910847266882) (lf 138555109113976) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13282196222757368004680) (lf 990882084351082532) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162411) (lf 8117459182130410602508) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 945846087204667428) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 927825091356950552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893197967) (lf 1135012667535818816) (lf 13893197967) (lf 13893197967)) (node (lf 16980582643) (lf 1004413780195098684) (lf 16980582643) (lf 16980582643))) (node (node (lf 1204243) (lf 878307490654584856) (lf 7231970451485188653106) (lf 1204243)) (node (lf 31339638579237) (lf 1134992876326256668) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441666201) (lf 12818251784) (lf 119311441666201) (lf 119311441666201)) (node (lf 139105067049149) (lf 122610312216668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345598996) (lf 138551552344116) (lf 990910678565617734) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 105565599039546) (lf 35738222026781) (lf 35738222026781)) (node (lf 827427) (lf 1004396185324437524) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 118759872757768) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 131951059927056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393167559) (lf 9298276001523035996206) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1004411579695415334) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 8117306064141126238228) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 7231871355800711905300) (lf 155653)) (node (lf 778273) (lf 819734300642934800) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 1116992771199516724) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 91266445205542) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885787659) (lf 3309923) (lf 7231970443788607258660) (lf 2885787659)) (node (lf 15503646887) (lf 1116976278525083672) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 1080969471202164800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16644980964) (lf 1004423675799896124) (lf 16644980964) (lf 16644980964))) (node (node (lf 5570224147) (lf 1080971123154092056) (lf 882803390479368242) (lf 5570224147)) (node (lf 33538930286629) (lf 837755298235498524) (lf 33538930286629) (lf 33538930286629)) (node (lf 136354006220952) (lf 122608163454984) (lf 136354006220952) (lf 136354006220952)) (node (lf 141304224522429) (lf 129757339123820) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 119307817394325) (lf 927848738507571264) (lf 118760812642378) (lf 119307817394325)) (node (lf 35738221977629) (lf 12483035194) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 1004406080929234964) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 118760409694216) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3162439) (lf 118757188370452) (lf 1597579)) (node (lf 1826971) (lf 8043645186436697161744) (lf 1826971) (lf 1826971)) (node (lf 118760746303684) (lf 113256140750900) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211023) (lf 1004406082942500914) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 8117459195324550135844) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 9150449835259330035736) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026216531) (lf 113256140800078) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 1004423676336767044) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 13087719478) (lf 1062957271447273528) (lf 29139004465171)) (node (lf 135801968320663) (lf 963856087936303132) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855771) (lf 120952655151112) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 990868890009567240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 13087014996) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 119860189937736) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 122605479460884) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 6936642381429482881036) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 972886381095862292) (lf 11074117765)) (node (lf 6510092321) (lf 702645110390882328) (lf 6510092321) (lf 6510092321)) (node (lf 1663173) (lf 9150449851752004452406) (lf 1663173) (lf 1663173)) (node (lf 62129856946281) (lf 122607492726834) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973579) (lf 3506557) (lf 846770192461004842) (lf 1140973579)) (node (lf 96218744414351) (lf 9150666008041444212760) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 9298140915524447191126) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615723) (lf 108858631249990) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771907383428) (lf 14630469699) (lf 7748515319844572790844) (lf 85771907383428)) (node (lf 11511056563710617616408) (lf 11677630510) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725987057693) (lf 801717705861644300) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 945846087204503560) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 684626313834856464) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 14362083414) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1004411579561197604) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 1062926485121597452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 7231889378995314442276) (lf 13355901063)) (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (node (lf 14832672909) (lf 102261024522298) (lf 14832672909) (lf 14832672909)) (node (lf 8255332435) (lf 122610311200824) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187857) (lf 878307490117713936) (lf 8707773023381373927466) (lf 1187857)) (node (lf 63225878437907) (lf 7084333436405832597532) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804250415303) (lf 81370235961352) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1062972121162809418) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 105557613084724) (lf 972886384317087812) (lf 14429642899)) (node (lf 138001394393243) (lf 16107044916) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 122610043158540) (lf 1827035) (lf 1827035)) (node (lf 1157563659344281792) (lf 108856349229064) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506840682645) (lf 95667175669776) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369543813) (lf 8855274920576303972398) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 1062954526426628132) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 118756651892748) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 7453250299084138692628) (lf 286727)) (node (lf 188431) (lf 963849490866274320) (lf 188431) (lf 188431)) (node (lf 8486466154191170060422) (lf 1135009369000722484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639371844329750628) (lf 882798991828877354) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885902347) (lf 3309929) (lf 972880884611383332) (lf 2885902347)) (node (lf 1368229) (lf 819738701508034584) (lf 1368229) (lf 1368229)) (node (lf 16174932169) (lf 9298276011418640646208) (lf 16174932169) (lf 16174932169)) (node (lf 8121147507) (lf 891820491177246788) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 13087506460) (lf 882808885621522488) (lf 10134659219)) (node (lf 11363446580124630417428) (lf 864776895999770652) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 51133398278219) (lf 108864469516296) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 1062970465587028060) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 118757524684948) (lf 1080971125838446656) (lf 990907373722501202) (lf 118757524684948)) (node (lf 106115557187741) (lf 109964048269376) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 891794096455729172) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 990900775847247880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7231970434992514236436) (lf 1089541)) (node (lf 1826959) (lf 9298023783451228373008) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 131948912214068) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 891817741525762098) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 8117513238520078680100) (lf 9887580933094851559428)) (node (lf 1053944578863022218) (lf 927825091759816728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102157552558725185994768402) (lf 1080977167783559246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 1062957277017636932) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 12886237248) (lf 118760812396600) (lf 46732801155093)) (node (lf 1107989974220062870) (lf 1134992876326518812) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675162) (lf 14966128648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 801722100888010760) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 1080981571400237142) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 138551887888456) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1004393987374891044) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 8707529812508821061644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 8117477200926966628372) (lf 13221798021)) (node (lf 10805780625) (lf 8855139800492854706200) (lf 10805780625) (lf 10805780625)) (node (lf 14832722117) (lf 963870381587464246) (lf 14832722117) (lf 14832722117)) (node (lf 1657395039200723052) (lf 107764957872184) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301723147) (lf 3441023) (lf 93465468141610) (lf 5301723147)) (node (lf 1581231) (lf 102265050841116) (lf 1581231) (lf 1581231)) (node (lf 12544200348022960848916) (lf 122606687084582) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8255332411) (lf 1062972120894373958) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910023) (lf 1597536) (lf 972886383780216892) (lf 1677910023)) (node (lf 11511308769138242387992) (lf 131953073193006) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 12839492374438441861148) (lf 1004406080392364044) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067521) (lf 91263223513096) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 8855121781696298680336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 131956025983066) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 945860936114782244) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326245) (lf 8707709956493916209164) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852209159) (lf 3293533) (lf 6936777502612443775012) (lf 40133852209159)) (node (lf 10773348927598900822020) (lf 7084333434206809341976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 900825485033406528) (lf 1695823) (lf 1695823)) (node (lf 1990867) (lf 129755190755384) (lf 1990867) (lf 1990867))) (node (node (lf 1224996691971784712) (lf 1080971122617221136) (lf 990885383489945642) (lf 1224996691971784712)) (node (lf 133603213631667) (lf 837755296490618908) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 122606552645640) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227553852) (lf 1004423677276291154) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 7896026202252887867526) (lf 117660831105076) (lf 8707773037675025088580) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 109963377180726) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348640) (lf 76972794044428) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 120952453529608) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 105562780467216) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687948871) (lf 8043645202929371578414) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133265261412394) (lf 860285396503117862) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506479) (lf 1062926485121990668) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7231925398996240449556) (lf 1138821)) (node (lf 1319067) (lf 1134986279256490000) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 963875879145439284) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 1004418177033715754) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3195245) (lf 7305793448880598712356) (lf 10403029131)) (node (lf 58827831894059) (lf 7600896311467144855576) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174882961) (lf 981894675970031688) (lf 16174882961) (lf 16174882961)) (node (lf 7986896951) (lf 909834883244310596) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 11677319203) (lf 990895278289027128) (lf 12013723795)) (node (lf 31339772698647) (lf 9150449837458353291292) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 111057050353672) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 129757338239080) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 109964249792584) (lf 1062970465587101788) (lf 1946378259)) (node (lf 105565801365660) (lf 119859653066816) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 120960775323656) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 846758100785922068) (lf 4630585349)) (node (lf 2214830097) (lf 1134986279256850448) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 1135026961187029044) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 909824987639660594) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 990882084955062308) (lf 1206980094170578948)) (node (lf 11142328850567594852366) (lf 981868287690965016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 1135024762163740756) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693419988264484920) (lf 909835982755938374) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 83418980840614172431630340) (lf 13422362691) (lf 990907372917112888) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 1134992876326617116) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817045) (lf 666609717040283660) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 891794094777597960) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 1135039060579942512) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 136353267253326) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876133) (lf 105014366765092) (lf 1876133) (lf 1876133)) (node (lf 3522845) (lf 738667311682322444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 945837292588253204) (lf 2617319431)) (node (lf 303139) (lf 102264782405656) (lf 303139) (lf 303139)) (node (lf 15906463885) (lf 981884780768084022) (lf 15906463885) (lf 15906463885)) (node (lf 16175194349) (lf 122608834625592) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 1597475) (lf 7453367404769078444074) (lf 9731956871)) (node (lf 1974465) (lf 10469670940) (lf 1974465) (lf 1974465)) (node (lf 65426781003847) (lf 122608834625599) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 118760812568650) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 16912449571) (lf 945859282820808764) (lf 5838659603)) (node (lf 67623924883483) (lf 12482723892) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766813) (lf 891817738975625228) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 909820588183601160) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 6715317483540607893520) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 16912449632) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 118758262431780) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260711) (lf 8117450174931155845132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 846766893926121508) (lf 40133852274697)) (node (lf 30239724199943) (lf 819738698689445912) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339913230) (lf 9298086860234290741312) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 891816086688284732) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 13087473688) (lf 891810587452309554) (lf 10805715085)) (node (lf 1089973376418857106) (lf 981870486713958428) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061472918) (lf 97862910623752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599021) (lf 1062972121699680338) (lf 16980599021) (lf 16980599021))) (node (node (lf 18143619751945) (lf 131954482479156) (lf 990899677141106756) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 131953610063926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1004392886789505044) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 891816085010481160) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 117657408552976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 7600959373956556062766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 860290894061338662) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 7231862348601457147924) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 801722104512135188) (lf 1138823)) (node (lf 1826977) (lf 7084387473004291375120) (lf 1826977) (lf 1826977)) (node (lf 13490512069) (lf 1116998268757737524) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 122606955855914) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 3285391) (lf 882795693897973796) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 864774696976515096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63227757764691) (lf 1080973869248675912) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 118760409915460) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 548916) (lf 945863679390810168) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 900805693824106524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 14497079304) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 846753699786227720) (lf 1007711) (lf 1007711))) (node (node (lf 3959644179) (lf 113262784675918) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198940) (lf 138551351017536) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 990873288258060308) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 1062970465587003400) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 972885281584218132) (lf 2483200005)) (node (lf 4362346521) (lf 6715317487938654404632) (lf 4362346521) (lf 4362346521)) (node (lf 14698504331) (lf 864791189650931766) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 118759201955890) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 3391869) (lf 118758396330022) (lf 86321394720901)) (node (lf 16040452267) (lf 963853889584152600) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 131948912312404) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018073) (lf 990900782491205702) (lf 17249018073) (lf 17249018073))) (node (node (lf 702645114753925252) (lf 688163) (lf 120953259130936) (lf 702645114753925252)) (node (lf 35737953542169) (lf 102266258800686) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398294557) (lf 1004392886252634124) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 90163711868936) (lf 2023615) (lf 2023615))) (node (node (lf 33537051025421) (lf 684626311687372816) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559201) (lf 786516) (lf 12953559201) (lf 12953559201)) (node (lf 7047274535) (lf 882795693293994020) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 882782497342423052) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 8707854076080038838292) (lf 4765048839)) (node (lf 1351843) (lf 10201235480) (lf 1351843) (lf 1351843)) (node (lf 1941725) (lf 864793388674187322) (lf 1941725) (lf 1941725)) (node (lf 1974509) (lf 14496030776) (lf 1974509) (lf 1974509))) (node (node (lf 11745222791) (lf 9663963152) (lf 7748542331546732412970) (lf 11745222791)) (node (lf 32439284441139) (lf 131951865233436) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248573974) (lf 105012755791880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 111063493050442) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 107214061436974) (lf 8707854098070271393852) (lf 10268893319)) (node (lf 103916399648923) (lf 688180) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 891810587452260360) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230797) (lf 7895909104260166680592) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868501719538221060) (lf 864786790262145070) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196226605860044872) (lf 1004423674189283364) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3195179) (lf 891789699013197836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143287027277830) (lf 3539297) (lf 118758262112292) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 83568521281560) (lf 12282355879) (lf 12282355879)) (node (lf 16040714439) (lf 8043744292016778559552) (lf 16040714439) (lf 16040714439)) (node (lf 16980582629) (lf 1004418178241675324) (lf 16980582629) (lf 16980582629))) (node (node (lf 1543675923) (lf 927825091356811288) (lf 972880885550907442) (lf 1543675923)) (node (lf 31339638579221) (lf 7084369465202851627036) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762043033) (lf 6375800840) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249050861) (lf 14496366687) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330428896601853558792) (lf 878307492667850806) (lf 118760544206918) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 109963645616186) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 801722103908155412) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 990895278289027080) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 136349106503696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 864791188308672564) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 1004413778718703654) (lf 16846250155) (lf 16846250155)) (node (lf 3211577) (lf 738671709728833556) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 972868788909555732) (lf 286725)) (node (lf 221207) (lf 864770297587728400) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 864793387331960884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 122606687420454) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3342691) (lf 7305757420083579682852) (lf 5033271307)) (node (lf 15503515783) (lf 1134990677303001112) (lf 15503515783) (lf 15503515783)) (node (lf 1695945) (lf 1135012667535917120) (lf 1695945) (lf 1695945)) (node (lf 16913416420) (lf 105015977771068) (lf 16913416420) (lf 16913416420))) (node (node (lf 3422773267) (lf 10469269532) (lf 891810589734125618) (lf 3422773267)) (node (lf 33538930286613) (lf 837755299040804892) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 107764957872136) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980484317) (lf 120959097700444) (lf 16980484317) (lf 16980484317))) (node (node (lf 87971199107220) (lf 107215269298240) (lf 1062968272872112202) (lf 87971199107220)) (node (lf 68723839311925) (lf 131953878499386) (lf 68723839311925) (lf 68723839311925)) (node (lf 942115) (lf 882810540257738772) (lf 942115) (lf 942115)) (node (lf 3326217) (lf 990899676335603720) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3211591) (lf 990873288056438804) (lf 1335443)) (node (lf 1237135) (lf 864770299735310352) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 117653516222516) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3506545) (lf 891802893152731172) (lf 1155085)) (node (lf 837765199679471754) (lf 9298023787849274884120) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 1080977167783460942) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 107764958167108) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509587) (lf 12482723875) (lf 945864778902454328) (lf 46731190509587)) (node (lf 855784546461073558) (lf 981870486714220572) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003407790235) (lf 122610311200776) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 76972793364488) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 131954482479188) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 13422559304) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 1062930883168428052) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 7231790286609372577804) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 8117459186528457113620) (lf 13221601413)) (node (lf 10805813401) (lf 7895909108658213191704) (lf 10805813401) (lf 10805813401)) (node (lf 1810635) (lf 900819986669961270) (lf 1810635) (lf 1810635)) (node (lf 70926084186217) (lf 1062954527366152242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 3539325) (lf 882798990016839722) (lf 3154255887)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 1080983764853325914) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 122608834904134) (lf 8389615707) (lf 8389615707))) (node (node (lf 85772108734596) (lf 786467) (lf 972885284268572732) (lf 85772108734596)) (node (lf 11511308769138242404404) (lf 117659421818926) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725718556701) (lf 1004400582834143244) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 118758261948424) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 7895891089861657165840) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 131955757547606) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 909832139095752740) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 972880883000770572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3178845) (lf 7453250307880231714852) (lf 13356032135)) (node (lf 1315079680977813508) (lf 136349643374616) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15906414733) (lf 1135009369000935482) (lf 15906414733) (lf 15906414733)) (node (lf 7718199347) (lf 12818645048) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 107212048072720) (lf 945849387216158762) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 783712103512260636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441649815) (lf 122605478772744) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019293) (lf 118761350226002) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159239) (lf 109964249595956) (lf 8117459212916736180292) (lf 12282159239)) (node (lf 102816351084699) (lf 16643981364) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 990868890211549196) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 111055640920072) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 9664102416) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026930679425286276) (lf 7379562416274619760686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960523) (lf 1062939679261450276) (lf 7449960523) (lf 7449960523)) (node (lf 3408175) (lf 1062968268711362572) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 972870987932844052) (lf 155659)) (node (lf 778263) (lf 981863889644191760) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 900825483422728244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 1004410480452206634) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033385995) (lf 3342697) (lf 8117414159328276348964) (lf 5033385995)) (node (lf 1360036) (lf 8855256894083166552088) (lf 1360036) (lf 1360036)) (node (lf 13893181585) (lf 927851480038883400) (lf 13893181585) (lf 13893181585)) (node (lf 8121147479) (lf 891820484734795844) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 107212853116956) (lf 909830483788398648) (lf 10403094675)) (node (lf 11363464594523139899412) (lf 8043645193033766928412) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 67626206978131) (lf 108858027065352) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445872513899808129212) (lf 129749620686911) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118757994471574) (lf 1116999922857476160) (lf 1062964968028962898) (lf 118757994471574)) (node (lf 139101174472891) (lf 113262583201856) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 1004411578487455764) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 1062958370958917640) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3424585) (lf 7453331363877431509012) (lf 872488965)) (node (lf 8191210140627507527822) (lf 981863889644453904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 138546787287092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 891810589130145842) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 990910676283916324) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 7896134288639582126104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 1135020364117311566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621024313) (lf 1062957271447494724) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 46732801187861) (lf 13087801408) (lf 111057654333496) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 129755190755336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 81367618715656) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 1080983770423492698) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 13825114190) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 860280998322323492) (lf 1941733) (lf 1941733)) (node (lf 3391773) (lf 6936714439023520940044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882795696851353733) (lf 3293523) (lf 909808495569223700) (lf 882795696851353733)) (node (lf 12953329817) (lf 95667712540696) (lf 12953329817) (lf 12953329817)) (node (lf 15906463941) (lf 981884780365381686) (lf 15906463941) (lf 15906463941)) (node (lf 1657395039200723048) (lf 107758515421240) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723143) (lf 3473791) (lf 7453331375972059414570) (lf 5301723143)) (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (node (lf 1531274456545771540) (lf 122607492390962) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8255135803) (lf 945866978798223434) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 16107044899) (lf 8117459208518689669180) (lf 3691192343)) (node (lf 1531963) (lf 136351119769646) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 882810539720867852) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034801) (lf 93462246801416) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 85771570872336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 138553095848026) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 945846088077295652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 7231925407792333471780) (lf 13745036271621)) (node (lf 10773348927598900822020) (lf 7600842268271616311320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197556295) (lf 9298059838636526469184) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990835) (lf 129757338239032) (lf 1990835) (lf 1990835))) (node (node (lf 1224996691971768328) (lf 10200834072) (lf 1062942977796407338) (lf 1224996691971768328)) (node (lf 837769598262853778) (lf 864776894657495068) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571270) (lf 105014500835336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227422780) (lf 115455701016658) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1253401) (lf 119852807651363) (lf 945863680867319876) (lf 1253401)) (node (lf 9224227824150620029098) (lf 113261912113206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 122604942589964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 6979780616) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 109960827043856) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 864786792409727022) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 6567779561946705330196) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7305712375291212873748) (lf 1204357)) (node (lf 1319063) (lf 7084369458605781860368) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 981890277923356724) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484331) (lf 118760074985514) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3244397) (lf 7748515306650433257508) (lf 11476770955)) (node (lf 10994520702000933650442) (lf 837753099212242968) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131955221397648) (lf 109957605916744) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986667575) (lf 1004413780731969604) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 11677491246) (lf 103361072824376) (lf 14161207443)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 122609103093768) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056863) (lf 666609712007053320) (lf 1056863) (lf 1056863))) (node (node (lf 1946378251) (lf 1080973874818842696) (lf 1946378251) (lf 1946378251)) (node (lf 138551351550138) (lf 12885688384) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892547) (lf 118760074805268) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 14496366600) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 8707709960891962720276) (lf 1409392645)) (node (lf 4362346525) (lf 85772107743256) (lf 4362346525) (lf 4362346525)) (node (lf 15772278987) (lf 138546787385396) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 1004413779524010034) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094371930116) (lf 3187075) (lf 1062939679261524004) (lf 1206980094371930116)) (node (lf 11142328850567594819598) (lf 83569326850072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 119853210615892) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259417144) (lf 1004413780866187334) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980840616371454885892) (lf 13423370312) (lf 120960775323704) (lf 83418980840616371454885892)) (node (lf 35737953558553) (lf 9298275991627431346204) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 1004384090159480844) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 990873288056143880) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 5756068777307456864272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 138552290541646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 122606552809508) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 7453250294686092181516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 990910675210174484) (lf 4764803079)) (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 1810629) (lf 1080963973644025910) (lf 1810629) (lf 1810629)) (node (lf 1974511) (lf 111057050353720) (lf 1974511) (lf 1974511))) (node (node (lf 13892722831) (lf 13086654499) (lf 882798992432857130) (lf 13892722831)) (node (lf 1974417) (lf 117658213859356) (lf 1974417) (lf 1974417)) (node (lf 47834326425623) (lf 14967046207) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 122610043666506) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659591) (lf 16912449603) (lf 990910677894529084) (lf 5838659591)) (node (lf 94905178124558541550665754) (lf 12885426228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 891789698409218060) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 93465468026888) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186389) (lf 7084252365015470014480) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 122610043355172) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 882782499758440460) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 882795691481956388) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 864774695634239512) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 981890277923520576) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 1004411581171810364) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187981) (lf 837753097467224088) (lf 118759201636402) (lf 1187981)) (node (lf 8929061901273685835922) (lf 85768349843484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 122607492284424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 120960776134748) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 138546787024931) (lf 1062957271447568452) (lf 31337759285257)) (node (lf 1548349) (lf 136351656640566) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 860278798225293332) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 909830483788398600) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 119856431841296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 900815589428756526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 882796792805621798) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 7748371182666264117268) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 846758097833099284) (lf 1204359)) (node (lf 1269911) (lf 7600923328666862616592) (lf 1269911) (lf 1269911)) (node (lf 119310502125765) (lf 109956800512052) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135039063399416036) (lf 1062972119015325738) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3375473) (lf 8707745998485074772004) (lf 11476885643)) (node (lf 102816082649227) (lf 8043645190834743672856) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834460741651) (lf 1117002666804510792) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 122610043617348) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1597492) (lf 118760409694264) (lf 1220629)) (node (lf 100617327796375) (lf 8855337961075482624028) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 14496292872) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 882782497342062600) (lf 974959) (lf 974959))) (node (node (lf 6107127827) (lf 1080977173353726030) (lf 6107127827) (lf 6107127827)) (node (lf 138551351550108) (lf 113263120072776) (lf 138551351550108) (lf 138551351550108)) (node (lf 8929278100447367282850) (lf 1004423673115541524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 129749620686856) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 8117450179329202356244) (lf 4630683653)) (node (lf 6509830169) (lf 7084252369413516525592) (lf 6509830169) (lf 6509830169)) (node (lf 15772246155) (lf 8043645207327418089526) (lf 15772246155) (lf 15772246155)) (node (lf 16040714415) (lf 990896933328093234) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 3416479) (lf 972880884745601062) (lf 10537279629)) (node (lf 11745419407) (lf 8855401009271242670104) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771729391762) (lf 138546787385428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200477912) (lf 990900776048754758) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 702645114753925252) (lf 688195) (lf 1062970465587003448) (lf 702645114753925252)) (node (lf 66524816023605) (lf 105564793733166) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 747674510333100044) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 846766893925957640) (lf 1958111) (lf 1958111))) (node (node (lf 18143888187405) (lf 6862873421732043227152) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559293) (lf 16107044948) (lf 17248559293) (lf 17248559293)) (node (lf 7986798631) (lf 1004410480049553444) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 118756651499532) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 1062930883168501780) (lf 11208351879)) (node (lf 1368227) (lf 117657945423896) (lf 1368227) (lf 1368227)) (node (lf 1810573) (lf 864793389479493690) (lf 1810573) (lf 1810573)) (node (lf 2105585) (lf 14497079352) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 9664225296) (lf 972888581595545642) (lf 13892706439)) (node (lf 32439284424723) (lf 136349911810076) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748167) (lf 76972189384712) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 111057654505546) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 1080971124630487086) (lf 1062952873401057340) (lf 12282175639)) (node (lf 138001394393267) (lf 14362001460) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 97863514603528) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730843) (lf 702640713149677584) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940559313576148996) (lf 7084369475098456277038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860028488) (lf 105014367158308) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3244331) (lf 8707754992490189996044) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143287027277828) (lf 3162467) (lf 990882084149461028) (lf 9740205143287027277828)) (node (lf 11745419399) (lf 981868287690702872) (lf 11745419399) (lf 11745419399)) (node (lf 13893165199) (lf 963875879816708160) (lf 13893165199) (lf 13893165199)) (node (lf 138555110080740) (lf 118760075132988) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1812111379) (lf 927825091357073432) (lf 8117414167024857743410) (lf 1812111379)) (node (lf 33538661834789) (lf 819740899725983772) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903761928345) (lf 14965735432) (lf 136903761928345) (lf 136903761928345)) (node (lf 17249050845) (lf 14967046248) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330428900450345598984) (lf 107214598307894) (lf 990900776652734534) (lf 10330428900450345598984)) (node (lf 33539064504349) (lf 113262180548666) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 81368088772628) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 103361072824328) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615890572) (lf 138548129792016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023060679) (lf 100061195714612) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 1004418176765280294) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 8707601874500905631764) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p33532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18642cf52c580ce1092164c743059208ba961c0670b96103a06cc0dd01b200aa1f0c3c707c14b061d7869f02be0caa95fc55d0eb215ba95dc7590a8604ac9509237257512fe1ea84bea57b150c95752bb846e0dec95cc199039d4ade3a88561255a126c4308863119622fc43888570ade080c26d52b58ea24ace2a192a1256308e443e81cf0f6b205c3da52af848a4a6a956c1a30d9e126c28c52ab849a061a856c6d706dd426e85690971fea131c84d45738aba15ca954c5670a014a9e318862f0b3d4a961d7815f064d4a8e43a88af916222ba950c55d0472150c2b7529f878e00fc09a925107c112fe33c84bea5334a6456f44bf823a12fa94ec42508ee103a94dc55d0eb215bc91583b8a5332e6c1bd8b88a52f010c3094371875a0dc294ac215043e061a3f1c8090fc54a4e10e822b030d4a469438247043e07e2947c11309814a362b38504a51715942b384baa51317242e28742a50f091c0c3528587aa044c25f52838dae0dc27c9cf95098e3e4a856d0ad1fee13147fd50ad8996132485652238eba488a940c75f078549fe1ea84bea4fb16ec02b85db00f649ee446878590de1e128edc24d031d1f963278663a3b61f922dfc0c7056d0c5e2df8663062e162413d877b110d49e612483910aae49d21b9c3ad06e549de1d686d706e549d60d481faa4e717fc05182aca4e31d1c377427184ba16d41384a85950a45f2937c5a50bb50a5e12c8085052d45b62f285eb22d918e631e86390b3d0f761e383dca2fb0964042829ca2e7109423e840ea2cb45f48b9841722c949b68d48424a2fb106420a917c983b10642d283e0980b11e42214a85a3aa1e2253aca9114ea2a145fe834318092a1619b833b183929d65488a8514ea0ce453b526b809204f2934c7310e4e1afa933c7490ddd49961d6866b0cde0dd2931c03b24b949861d6866b0cde0dba92fc25901220a7292bc25d24ad49762d483e28fb716a42f283c704b2021401d829d0fb60f8a410c86f1041496e10a821f031d49662da86808f4721bc3d15257808a09c292ac5af0e121a02929c70b0d05494641187a590121e92927c58d0b1e1b8a3efc12f039d1e663af870e8d2b090c3aa855d0c4e0ea4063834f10e221dc46588a50f6e1f9446487991146493415b80eb01da193432782910b7a0154042802f0bca168c14e87e10fbe21bc455877511061f4c008858904f6054c34a82130e4a064c3608372a49b189c1d480c70569492e3a683b6a49315743aa8570a48f16ac2f28259010a481c14d91d50f854916918875b0e85490e1e885690ace103a3f8c0910535064645b87f0831b063410b8190a48304742614319874e0c6291fc77f103548a61d19228a47b00d41ef523b87a20184070840ea473232c3f241cd8aba15c40e6923790e61ebe45f87aea46b05840c752338c9e476c41e52318da61b442cf522f8bee1902916c6d50aaa1c3a915c81310f321ec43c5229848a0eea913c15f049e063a912c6cf03460d5a911c62f0e8548862b283ad0dc21d0a90fc679023a0bca0ffc6690b3e1a6c34241fd83fa08540ff52098b124824308426d8b4e09b290ec5c100ba0fda90dc07924331f143bfc8b90efd485e0889215808607b40a247778eee44e2909c6d70e854846222911ea41f225c3e3520d88963efa905c7691031482644988b710fd09a612a8268a40f095401c826ea40b178c30652038bca18328fdc3df0c2247d640e88979156225a3bbc5a10b6a16cc83e911f078e010490191f50f961ddc41083dea3eb16d483e85b3223e01048fd47dba3ea1f6a901c5b32403447c20c8f6aa3ff20843bb91fd8f96467a8fdc5a1233d47e614690bca3ef1aa40b5832a906320c48fac8b7103147ce41888b70f8509ae01d82590b5a09aa8f8c6a902d613ca8f7c239042615bc3db88cb10e147b6377879581da22f445f8794a3d71f243d0c89d0f41146e28d821310c622fc3dc51e9816a479e41888b70f1147963d6887b1165051e36a852c8283051c00b81408c27025c061460f8c2615dc30751e38bc618428f0c09705720aaa8efc10f021a08ba8ebc5db0f9f475c3e751a78ad218fc24247d984c6469a3bdc77b0fb147763eb882b90de20aa8e4d1c90fb5476e465889e904b22dc41847698ed220928ecc82523af22dc44451d5916e1f6a8e9c6eb0c2147460118144a00b209c4194007800e000c2f2829a91170584117484d851a4012400c77b10011dce3b9884c8edb1db444548278eda209a8e7c5b72375473641a88ab10950f9e1e783e6a397184441891c9916e224a8e3c7490c9d1f4645c87d0a38b04440a248398eee20e28e1c7d111721f728e0c3cf08420f9a8dfc8b70f9d46f645587dea377097413851b9822605128dbc877236b22943cc51b382ca05a401551b182ce058c01551af82ba056c0154c458daa06ac2964aa5818e03b21dcc3a307711a2608882f28d071a242c7868295232a445528341066a2a22552ca91188a0ccc5524a91867e0cc419e8a90a35b097c16282a6a357447c2629132a3531034243840ea34f044433782f2a34b085c10f81faa347091c0af818ea343086411081fa9f17104c20c8f8aa33f0954135519d84be1654176828aa337017c031822ea333057c0c64f198086051278bcf191e2e00bc0198fa09e2f3c6479580391e2d3c660188037007a3c628cbc245076d) (ReplayFast.packedGroup 6 0x5fa9c4c66d25094e1e18f82f2a70b46d43de538384e60cb29c0c89f0c994dfe0d49276a6fb090c2b9537b8e520cb29bcc46b26ef16cc34253758e521cc43875373816a4dc6308936f8f22226a9b6c6a10e854dae31684728ce719cc3a153698c5a0ad29b3c24b24e94d9602491baa6c7176c9b0c76d0f894d7e41c87bea6bb00ec05a535b8bfa0aba9acc6df06e54c761c4931ca6af031c07553558e720b2a9a9c74b25b54cbe1c4932ea6a317d4154534f8b660f9a445c56711154d3609d813900554d2e42c84dca69301d4076478b8eda1e2a9a3c6d503564c52977d2ef0c994d161218075268715cc969817ea683189c98548958eda225299fc42708e54c2e3ab930aa67b1ea43cb533b8f9a208a077c07501de4ce68db8572a66f48e43c95335844e061a999d1b106594cc60688474a65f08dc2a2929aa65b1b84298532b825605ea994c195039d4c9e1f593258d2e056426e52f98c4a4be2991c0c707724c1c075530ba61622a43265321836a14ba3dac7b5118d4c7e0af832ca63b1d341dc531b835614ba98cc62508e54c5e2e5840ca62b10d429753138b564c46903930fa41e1842986d23905691c5621a8651836a1b84297464b8ca21c54325530b846e4c263ab83b8a60f1e6c4095305848a4c0e3ac83b92603204c97fc8790ae54bf63ac83b8a5f721e43f652f9819211ca97bd1b501d94bd6451864ea5e71b5429752f18c4a0fac23a48a9902a22a2977d2e50ae54bb63d68812a5d7066c36392e989361462973d2db25cb21e4453479d8f3a03b2971c62d056d4b863b9881ea5bf1b1c28c52b7844e063a378d2db0de24ab644e8872a53b4b6493ed1b701d9497600b927ea49702fc0fb523d90421efa911c88310e147ee3bc8870a3df1dd43df51e18426221a3cec79d115146a61fd84f4a32f03240764c1d8e96151496d4c05823a19e417a48d38026007c0a24695875a1a52164c3b1059123461e9929c919f0f4c60248cd8aba47ba465c3c723f5232634792b6862f095c18b48bf882e49f20e6c239039915be3a8856e917b157c95648b9806a307245bc6d3244516fe1d485be91630e8c92548ab878e4972452c3c724791fc62f587f084db0954136487b84c24782133c25504cd0eee1d183ba856b0ea415a429984b20a6214ec25905390a6e12c829a88670f2c219486f84822a921f8c3c907e10fde1e483f686370e9c18d427b84ae09ea13cc25704f10ade1d482b685670ea4159442f879610ba18ec3a7063909be12a826e85d3096c17442e784b60b9a432c3a3232d0ede1d183b6876b0e8c1da481787a246a21efc3c707bd0f6e1e383da87c70f1c1f144af879a12ba1f9c3c907e50fd61e483f487f30f241fc44ab879a12aa259c3cd096512b61e684ac88e7158c23947bb902e1eea40ac81710291fee40b87fa8fdf205c3f7479d902e1e72109c87b04251ece43d87b2908721ec421480990f621923cdc87b0f351eb643d87ac8023202400847cd90121f323c8c8090f211e1e40487868eeb21bc3ba486d90de21b23c7c86f0f1d213e437884e914722944514841914a21023f5c8a50fd5215645888548fe722c43f9485991622162417c8b1105d227645f88bc90c722fc4314853917e214a402c8bf1009220e46588828ef3232c3bc48619196218241ec8cb1079200e46588028feb232c3fa486b913a21aa3ffc89d0ffd21a64558868906b22ac41a478d91561e323fec8b90ff921fe45b887e8ecf22dc3b34847916e211a392c8cf0e4922464698724910f23443924885919a1c92441c8c90e4917b644885ec8b13220c2c448819102162243fc87f0b111f0644385888f7f22142c442138f7e084a3dec7bd04251eee3e082128f6f1eec10947798f6e084a008c77900211dd63ba80108ee31dc4008476f8ede00423b5c76b00211d9e3b380108ae308e42ae857110e622fc45e86c90ddd4b7623b844286af0e941ab4359874a0d6228cc55f0a31136e2b084da89b3158426c44dd8ac2137223ac56308e910b61e5842c88630f2c218442b879610aa258c3cd09614b6e2ae856e8ad715742b5456d8aba15b2964c26125914afe12292bea15b0eb485641478aca051a940c3ab25014a0e1d69282a4f302fc93c528f87aa4a3a96cc243249148a63ac9228a4bf17ac92f52418cf24902903c5ab240d48961d29224a43b0f2490e4c458aaa3112165c3b1059512162b48484854f098415342ab84c20aaa154c261055114a62b2852888870f4c221468984c61a22194c3af06510cb61d7832c865f0ebc19744bb87aa12ea1bac3ad06e90dbe1d6836e86db0eb41b6428b84be0a2a156c261055946b604d91ac85df098c17742f384c60bca261c3d5098512f61ea84bc881b0f4420644f78ace13da27ac56709e913ce2b384f2864f0ebc193432b875e0caa17bc26305ed0bc613182f085eb098c17a42af84c20aba207c3d1081d102e1e8840a880f0f44203440987a21022260c3d5098113be2b384ee89e3159c27843c387560f0a298c5650a6114b62b2852c8a571594295452f8aca14ba961c3d125854a2e1ea928aa4e7098493951f18ace47c290fc263243d47de1d791f6a5af07c40a052d582f64b4e43a87a991621ea23dcc7b904254b460eb822ea59f00fc1f052cd8b2a1a0242ec87b10b91fde45887f6a59706a40fa52c98576026c15552c78c2a)) (q (ReplayFast.packedGroup 6 0x225c21880b50c2214fc78384571d4e371e76183de9b7730fc2d58d398066467a3f2cce9187e35ac2d58d290066520c70d919f010a1f0c3e587c723aa1e3c44b829b0162183430886270e921f942df4ce98bca178c70d94831db930fe6dd8c3f299633a40178d389b77532c61f94b71b7537066e08035005e353a6e0cd070076337261fcc3f297e532c6ddc45b1b7530fe677828d187d36d621183e69b5f16ec2ec4c3fa98e34e46f294bf1b76377c67794771b8253346d785e5088a371c111873708ae14bc6ec808504b2168c2dd83af075633a46da8057082e37343be87891112224ca5294550bb6478c1a1833b0a7e30fa6e6c3c90ed221fc3b383f70cc212a407d84d309863732a66d4ab19dd532e1468ceea98f33bc14694c6a993341c02b8e8ca98f52fc22c8dbaa00b401421754c59a0e105c74654c380260f9aa29d45329831f843c79454a97f33bca5f828d1bbd52fe2d28cef28ee34341ef881b0eda208c3c388190ed20a346e08ce900ae16eca1c94a507ee1ab40b784d30a0a374a761ccef28ee106420a8ec2a97b19b493f54bb866e27a2a5cc26f26760f7aa5bc041006a33a2a5ad23f07c1382e04280871c16520c74954b3806a0f8491f8078a96320ac3df54af806a208c40d87870eda01ec19d926ea95b1ab453a54ab875a0ebc1d89473855251cc15354a9a952169c2d28dbaa9533a9c2d68ddea94f1fdc3db51e5a3ca05ea331d4290cc616fa28ec51d09755276020949d04dd529602b807aa84300f40bb9420a947166434054458e125112a50c013003e050aa4fc7090d0d52763e2949b8eda50e2a4cd38f04dd525ea43826ea92b015c0bb807aa927521c8cf5491875a0ebc1d8948f85e20bbc2ca948d803e0a2a686c41308323432a45c085016152263e6919ea90f105c3e588211149521601985bb082e015c3be87c3111201ec13685db068239b2a41c3ad076252062ff80a3055d4ece9d985daa5ff179443f47f9a5fe1fe2a3fc5a726c609b2a3ed219233d51ee413876aa8f3213c3e55477875e0ec4a3ac5cb00ce0a2aa20c03d061205dca2054738b26007414553fb810e4fec05a54718c1a226c3e68268a72b4e540e7546f810e51b63e5878f01690fc62dd83f0a8d702442f58430a8d3021c05a54598cc212c2a27c70b07351eb63fc87ad02f51e6e3f6879b01d919fe336867e9beb225c3084df1912e182a6f6d44f016136ae1d683b1288535de1d683b126a133bea2c8d771b5637d46f68229043633bc0c38df102ee29426d5d459286236aca33c3ad0436088c1d5944528c60e54a32c70b03ed518e2da92569bdb0eb41d78301285a37b2a30c5b124ad517e1bd8b54981b0dec606545d875a0eac1ca545ba6de02d2a2cd4311b56515e0248270a8ab021405a545386a251462f2917ca89f1e343e3544d8e121a0aa25c1ef1e3151263838682a88f07dc1ca4afb95de2bb41be8afaa88b0eb41d58396a887025c1535441826a47ac136543f882e16ec02b83f6a87b00f409a943ba3d609baa1cc4130b7649baa1bc3b107560b62a1ac4df250950ce089814294ff2a0453f8537150d50c6132828ea85f0eb41d7942d8cde0bc2a15c66d251d50a6313864c91630e1c4584c5b874a1b244414c0998b6303c1be8c0898b70e041c38c5aa84f2bc46118383181119ce33b8672a84b1a3c358536b81a24daa9e7c24301924f3c2b95423817e09240fd542180f64864137541f80aa00d403d923f07b9507611f941b82f61ea443a8572a83306d4370852ca7831d2c9e0541781a603540155307a60e0eeaa0ac19928271b241ab54118eb24df29c9c2432725503e0a8868f09b5503695686f28f63228c3d8431b8676053c348831aa81707240e58fa8a813501c5e7853915c1501e29b854515b150160b584f6a8071a3c35954018236045c11753ff83f649d40d382aca7fb1d449a1c23f26854fee29f8430a4cf1b1c29d9266a7f30eb40d4822ea7ef06a41b953f5835610ec297538780ea4e2a8ced19d270d4fce13e82caa7e3078c8ef53ef8096050a406c3b9100b201440653eda7520f7a9f5c5f505554dfe1c8937ea5fb091497e53478aa24d1a9f4c1a92505286e1988a1aa7cf19bc34253e5848249343ab923910160eea9f1c22125920dca9c0c883270130760648235183a4f868db80eaa70b4e1407553df84864ce407651fb8aba05448fd8572a7a34f440d782eea7bb16bc34053db80aa09ea9ecc07502fd4f4690f93d105e14f5e2fe82aca7ab04a411981cea7a708e460e53d18cee14b29e7c4731083210443b53cd85ba48929e5c2dd06ad4f262a0823f27814f1e08882eea78b05ac27a53c382c213d29e0d2db277f4ab4377489186321fec44846f18e961bc29dec3d507a614aa21ec43d277706cc29753b9803e04f29a5d34b107d47be02a85bd23dd4cfe312933ea76f010c06145718a8a15c28d4c16123514ed60cd8518a7671db4440535f88ea11cc2dd935f08614ec60ce8356a75f02c49d6c79110454ca614e80550eea1f82092c12526514eae1999344a753176c9d3c76d10354e9695692daa7471ea440783baa743171c20653158daa4c529cfc15f03154e762c685990d094c8615582a70bfe4c829cdc5b123754e6642c8874a72f218c43953958f66204a9c9c0c901d54e462da8684a71f4cec1f0538d834a069c015538b829e) (ReplayFast.packedGroup 6 0x2094a5b843107da126c25289010f7d540622b8b2ea9ff117c59740cd819a033c3b354fd86b60e5aa79c5670aca53aa9b4c5670aca15a420384090b264aa600e8442a4d70d6c1ca4cc58222050a661c66f0d0d31f618382f9060a3694722926b1bc52cbe7858abf8aca298c530853514b92abe10e82251b4a07dc92b8aae957703449b44aaf8612378a4e3ce6b0ace1594a7e89c71e162abc55d8cc1252653dc778850d098a3b8455ec4451d552aee78587350e5a159c2b294f30a6a150c6628b2f1576116c2308eab0e1e53b40f68da49577159c78585350aca150c59794f3198a087411281f703f653dc09d83931de230c463e84c5067e3aac77f8cc30b6613fc1f34aaf8ace159455d85351579271e2b385331dfe4aa428184910ace2af42b48aaf157e189424994e5138d4aa622b8eab29fa53b46d28eff1cd61594223845f08ba3b846b78f150bc600ec2d4950129fe156495486e50822232aa7fc5670aca54042ac870b0cfa3a249b294feaa03159c0f8813b1d1209c4a7fcde3060a2d7aa7ec567177153ee11c94f9a9c64b6aa79c5670aca14dc2a08cb0998b159c2b28cb50a6a3312928d251026553b626494f11de14bd697a83baa9cb1d5496c94e3a5ca193aa26c78d0edd4bd697a8810a893104407284969a8f35946b794e30b4a51346a694491a6e00fca7983e110361db4a7286ad007e53cc1f088230f4a16bc34186850e0e19b43378d691abe351c0e48103060204daa24cd6f0b5e512402093651a795126a7b8d5f29c61694a7c94ed0f0e208c44783e129ca131435694491ad153e6a7185a50ace141435694e5111a20841ef54f78ace1594a77526b822249aaa7ac16f251953ce2648d5f29e319b494554ef822612f2a75c3d5248153a60f88558a89b53a4a7185a507be206c3b694e50d5a51326acd4eb1ab153b62b3856902de3384a52807b1ab20154a75d2c31a8153a6020803f1a7a34dca73c5b126c953962d285670ad250e46ac92c31a8216f42ed94e388323382379c74b0de5538637081b506e534e62d48d38a62f019c98b456f8aba15042b794dfa5461acaa6ec7610d7d484e3ae9212a9b7169424b864307b653669d385d8a9af500493f489180ba09e2315c27904f618ac34888909a47021c69154d58b0a12c28fec78f23f9534e36a8528a9a3169c8cf54cf8616071476454cd88da52daa65c0870161532628494c70ec21d0aa63c5090d3a140aa62c5bd00aa09e2a5fc35b05e952de0439490a95316ec20b805707e952462f1842ea90b16f49ed54838b76105c2ed54778fa21daaa02c6a92809472e04385e3239610ba783c10b05fe0b9c783826ea89f4b841f1543b875a0eac0f8944ea7f716b4020826e9e231d4c1db88b50d653c1e0c887c29dbb122416c47e580821f92764d43b026d3af60858ebc9d8716b4020919e987f16b40208c3e9d7b199c2584eb38e0e3ab62d786869d430eb41d58e9396aa2d5c1bd8ac89d1b0c4c1a44e6d8bca1842723c37d16ad22d640a88b49c7f1ab42ed4e338ea61acc45a8815077538b60dc83949c3704dc3d0881f07c537961d683ab0735377e2c694a29bb314342584dcd8b1e46ea6e3c33916f1350e0bb8d429aab46fc13c4d4388324a7a69cc3e323ea1832697c04106121f963f2826e9a5301540bb807699e7015403d4cef8742334e139828e987f467c3f2c7cb10420f8a1d0ccd3187e33cc01983a10fca169c67794771a5238b4a498e2699a730fc679803307421f942d3845908b6111422b8d291c8e350c7198e3f0bc6021c8cf87c30f961f1c412878f112e334a694d49119dd33ce677949119e5348e286843099e70e846794d1388320f7a686d20f0c19198e20b94a487430e8422d866299d318345f0d4891135198e33183a11a5230fc3f285a719de51dc2228457233e2f843e187cb0f8e35547598ebd104a1e3c5f3c89717cd334e21880b50a7e478a5f0c6631a5230fc3f285a7233e2f846698cdc97c330fc69487e50b4e467c3e2876d0f961e142dd841700ae17643218be100f1334e3e388970f961e3c3e188250742115c2228d29187e1f942d38d231a262f9e8f185e327f52f8607294368cc7334c1d08d29187e1f942d38cef28ee0ebc1d883ab1d9216ec697841700ae52148cf87690f961f141fa87850eda01e42ed85d90e9e1894780866308462f845f383391cd9334e22c83a19a7234a461f87e50b4e09546779477074234348cf87c30f961f143b4878510421db46748cd31d1a353ca6494c5079216eca528e0b07ee01e42ed823b02a21d9c073810702161eec42f940e9a1b34a461f87e50b4e467c6948c3f0fca169c67794770f9620846868d069a7334a469c8d070fca33bca3b8e8d0b76334c0538c3f0b4e0e8420b8057233e1f0c3e58769104a1e141fb83f5294a01e411d815101921184225845f1d5a3a4c75093850bc6145404784309a7334a461f87e50b4e467c61f87e50b4e33bca3b87cb1042343668683de9a5330fc01980390082341c22d8cdc8fcb34a43f28dc71b9a3a9c67488230f9a34e461f4dcd88b61f926e3cc3f04ca52a42d584671e211f963f28f111b8e30fc13284592951371e3f28f11187e34a4019919f0f96208467484591d4d36ee043842e99d330fc0198dc68fcb35ac61f8d29006616ac67487e51dba021c6dd87c30f961f1c412878f1042))) (q (q (ReplayFast.packedGroup 6 0x106468b4be79db616bc29b8539164a539c6e58c2f0d0e19bc71b82fb1cb12c96053821d044a1c240fd8ad4945f029c301846a89ab01642d9804b07ce104422c8423083a124c2488ed729e20f2c0438efb1dd613547828d211d76168c2f1802f00ae16ec6918a2f107620a41fb849f164a0042517c8350f1a2f9a26ac0870ace15942b4850d196e328c4d08cb1145e32e412180c90c4a1d5475d83cb0ab6135466b8f050ae6168c2f18871107a220c332935e964b0954a2b8dd68a37159428d4aaf85720a2a442d4f1014e08741128d9f1b2607dc4428d9493334a4c8f448858a1a15945dd8ad90a37150c5e545178072467a288c50d1d7912be08882f48853169c8ff426b8cba187a09ad455275a22aa045c81d112e207c43580890a96152411986e909ad022611f808909ad016e35888af1109016677f80592a223aaa02cd4f11de2159402c94ed098a3694785805b1d121c2ca74405b80b6378c2d680411cd6546418294b880b70164a7694571b49016602d8059007e01046d294571bc5016e2d085a90b5a3c546f1822b0e7639ac02d8e450656022c17e94e71b49022e7358bff06260a34703405b826a05bc10e82250cde1a1c75994610e123c2c6b78e8903f6072c63e8af280b35464a788ef1026a05bc1f088230f9a39ac02c80fb0206042c6d28e450cde0bd40a18043009235bc6f1826f04d60c1470e835b1d11016677f95192a2e0f8440c951d2a3e3b1c2b394f11de20f342b2856900b2328c4d08cb1019a0fbc3b3805b011a023c8e9405b8aca159c6588135047e336c8fd8755092232e202cceff2a320f8440c951f1d8e53c47788059011604d4a8e823f0ace05bc2828e6b29e23bc466d855b00b61434238856d10e234b40b9877880b704d411f88470ed253c477883cd19b6156c77095091c3a09640668429095e15fc330866707ee3914288866500b6146a288c5670a6614dc29c8cb5164a19f49bf8c2705ea04445574429879a12942144059826a39ac02c8da502ee34b2044c7550e96182202cd4f11de215a42b38ca1026a054477f951907c22064a8e951f1d8e08fc66d855b023e022402c805702f21e9c3bc808b8a22145c7854089823e04d42b48567194205444cc951907c22064a8e823f29e23bc41e68cdb0ab61d9c0d08ca702f21e9c3bc808b0112474e8e98ee0994f15a42b38ca1026a08fca8c8cdb296603148fd87550eb2329c16a8c70aa4301742e083f4aa3f1084a8b551d8ace04d473594f11de20f34115873b0aca15a465b8cb3194a268c25384a508523b1c961832d18a20ccc61544298aca15a41f783ed0ece21fc04084290bc2110c7705517826a05bc2b39516aa3304d40b785670822545e2818efeaa2304d40b791e98ace47a2a87c5670aca12f4945801f0b2a490a8f4c4230a05145e28b81a31dc2542422884531c3a3c543ed8d6ea3a7542470e4abda5461ada4e3d2d525b5240641888aa826b47a477889c71e162af4770850d2a2e3aac262951124823af472281351b4a1f6448091d31bc549062f1884b0ee620d440f8431000622aa480c5b52a2e3aac4e38f0b23d23bc42628abd1dc21434480822b0ace087439d8569065a4b0c7638d2d031e105401a950ea3a704d46d295171d56271c78591e91de2131455e8ee10a1a54442d485e3008222ac40c881d104a211c44b84311d7a02447228e1d0cde044417a835b23a63a2209ad5171d56271c78591e91de2131455e8ee12a22178c01f81031156206441188250f4a348c09a8d6f28c6378c1848e6aa3d3271c78595112a2e3aac2b3856507aa490472294f71b4a00fc26581011156208c3d28133026a071c1818d6f28c6378a4e3d511157a3b84a8b8eab0bc6271c2b2845f1ade021c01d95190ab206e4a8e94ed1b4a53dc778849b23d210c2a8ec5652a3215640dc95171d56117c6b7803b157a3b8404395111156546e41187910169546622f8d6f0dca545c755803b157a3b8404395110b52178c4e394f10c223bc44498899104a2084218849b1155545e4808eff252654562d98db5809636d2a89c41d07cd5446a888d6f08c23c52a88cf15157a3b84480822b0ace1cec2b285690b5e117478584591d5600eca788ef10a1a54042628da51dfe39ac696950f082a3b1c9618e07065a1f6462783131c89543ea788ef10aca0f7464a881909fe211c9f38ebd1c895406053821d044a159408f81c703ee14342638b26997716541794abd8ace159455e8ef10ad232ec2218023097932ee55e8ef10b324a2a55ecabd089635ba596c565165a32ec29c8cbe957b54046d29457157954360f8870b0aca156255ec4491bc62af42238e891e2a029c39a872d043a0894785870f03f6542e37581cb15c12af601c84491e2a16aca848e1d010a2af40dc91fd01692af6a848abd1c3954262b285692a07028c2ff8442957b54046d284491e2a2af41e685652a121314a818f0aaa13498c3ed8823069e1f349038e6b05f63914a83c1112a0b19bc17a5501aa02112478a5501aa022af4928c03702060f34264925124c5540e3858558aa03071c2238f0aa9ff1b942ac44d789ae1354238846f23c12cbe00e80c292033bfc2b38503165e3b8448084211d8d2cbe2238b2e9203271ca788ef12a023aaca7f8d6f0ace3bfc2818411165e240422e8f149203021c01d83cd0b52178c1ef88191042) (ReplayFast.packedGroup 6 0x35be2f185e51b2654246bd4d47882218ac6c58d2d808e0f9a673cce7165a35d40678d3700b234b422d8d8a9a5b09542d385ed079a01041ef881910fe198440d876d24de1ab43424cdb99ae0f6a667c2590b464bfa596d4571659328e179837499430cf40bd92ed076d2f86772850d1de92cb606794631a6d04166a384591aa5033e0678449019e01645f08cdb165a54246bd85a3089a362c01d862b020a0f7a596c05917c2336c06795091af62cb46ba8d9f194216d42f285ed0b4600ec3158ca3199d339ea788d949947232c3308ca299b72f8459680cf2a120164a2b8db119b6377467384451b7d339e2f280850b460f1c01d94f71ba2131493187db1032208c40e834f108e1e4444b9507016a18446d9853f1d79336ea848db1089a36fc01d85a3020a0f7c208841308324da468841058bca021401d810499af4e9c9374ccf80760f1c2f282590b1221fc904878d103251542a39262999700bc45f4ca78b1a4d925f0cb2d1b52515c6f44b2d819e01645968be10b4e329c01c919f0f9620841ef84451d6132d6011813c994f10449b48ecd082e34ca650c4451b152f86650803900b2169c5f081b9194d2f86650803900b2169c5f08ca7a3fa51525f0c0cf19421794042803900b2169c5f08cb3233d2f862f280390b4e15a45f0860d0c22190c65384451d4a467c3e5878f1042522ca2483de97c300e42d38be0994f159429f9407179532860679509165a32846bd4ca38dca1a1a650d50900b2111c2228e191c3e00e42d38e0f19421f2c41083e3098a53dc70a4ca18072333a596c449019d2c962d78709198528be2b28ca0820b159465a40cf820a033c5178ca7165a01642d18b251996021c2f18cb319ae115c6df8ca319d932ce2b287cb0f8e1e3c6594cd780b22cb45928ccf8b46467a665cb2500b22cb42d18dcb233e016468b87cb1042168c22b8e97197310644524cb5904620743c88cb3912e02d43088cb1837253fa653d457019d328e02c8105019e28bc59685e3010e2c942d185650832229446588230dca1e44650c0b503721562596cb2d005e34ca596cd3319423b9404383cb00b22cb440c88230f221f34a688de90092329c07d81110ece096c7244b2d9a663b9402c8ca1010e0f2c115873b165a46fc6518de900920a34737832d1c12095ca428767062603ec7248dcd05e5328e6508087079609542d38767233e03ec3e5878f194e012c6898eb0965b1f0c6518ca100920a347378e0904ae32c407d81110eea39243eb8b2c99631e24653c145037202d2651d4d11bd132862b3856900ae015476692c31c1131f620c94ae97cf0cb41794b2588ae2c92596c31329092c9601d802f1a1528be22e81049347169ca4449a18b7a16ec442cdad25863712428c66f1d651bb61228759077648ac95f40cf820a364c06784571b1600ec02c85a508260f7c22e8da9010e207444b85650dda06e42ac86e523c51bb66c5803b00b216942098629aa360f7a067c105019e115c6c540cf820a364c31485690ace363c9618d7904ae0f2c02c85ed0b4a00ec31583df104211746d485e30f7e19849458d95094204146c986290ad2159c6c792c31af2095c02c85ed007616941f1882107961efc36580cf0c57106467340cf8ad2159c6c792c31af2095c2f6803b0b4a0f8c41083cb0f7e20644128087085e206c3b685d90ad2159c6c792c31af217b4665855b0c8a191c40d876d103246fc2ed868d110e210c23a80cf01a209e2314c4571b160164673803b0b4a15a42b38d8f258635e412b8087079617b4665855b00aa10641ef8819103653c48df88250ece1db46ca827b0862054c08585db0bb252bc2f4874f0c5517b62b385690b7a16ec6bc92c31b1d179e3569438838700ec0e180e9015d146e06493de8a2b159c2b485bd0b76144e6fc92c31d21135628a851323c1129e69080570b76104c2d2856929b60394a5943ef8ace15a470092c31d7509ae70192c31d81041602c888509aa041475285a50076349c20c83df10461f34a2b919f1bb904162538087020a0fbc13584c50a36342c0178087016a13143c4878f104a1f2c691857728ae467c6df426ba9e23a6c2d2803b0a3609aa1f7c08729e2143429e8e9b0b4a00ec135c0b50f22208c1ef84191a350416053846b094e021ca7881050a1a3a6c2d2803b07c6208c3c880b50372072c29f8e7d0e122cb2084c5f50c3d0416053846b0b5e129c04394f1020a3a6c2d2803b07c6206440f882510d610c42f085e70a9e1b941354105814e11ac253821d044a1594082810903f639cc0e58b26821315942b38cb1134215a465185af010e0f2ca7387091b7e1a1c01c85950cde38ac288810b10a2004402883ef24863a42082c5690aca328c65b80a708d616bc30184a7010e0874112855b0b4a00ec1f188191046207c41288470f2221ac69185110b0a17a425881050212179c593854f015e07ec372874b0192090c1bb86ed0d0e23143378ccf0425179e25385e70aca32dc053846b0c0606e40e18545165a186c65c850f8eaa4bba253d4f11da23b6c74b85a5007613141f18819108e28bc77285af094e3af471b866f0d0e1c2459281cb1cf5129e76d94f11da21314772803b0b4a0f8c40c83cd0ace15a42878be7196632944d184a5094e033476b8c7d1d6e16ec1f7887f0ece18a40428473108617b263ec421192e)) (q (ReplayFast.packedGroup 6 0x1ab43c2850502de529469944d7801a033420985a5165a144c01f83e110461e1ca308d33292a39ba258cddd039236e2250c4a11b660c2c71244a186060c046dc43db8f0e5292006c08b051a033400684130b4a0f6c6d284a1006a33b2250c4130b4a00241f0882310361e1c3b685db0d5a4a340b794a519d90f6e20985a5001212846db83db1046206c3c3876d0bb60d0467680352949128620985a508a301040e0d1ff07c100360668513098a18ac02181c1001a11442508e6505f60c147208ab51d091286021950d03de47146a34451808636dc6ee950d03de36e40a282f9022236ca0e0c035008233b2006c4130b4a0f240048565038211443b484a110fe00341fb849b12dd12862b38565093a1284618445190320f7a0e0c5a50bc2178c6bc8dcb04de521c68b408b81162cb4147408b819a144c6788d111bf21694209808b0cc2114494f81c10d5a1a142da8dad061237ca0e0cd111bf2169428980cd082633541f0949b1035022e28980cd1a2237e42098cd50b4a0f8467888230f4a159422881330372022c0e085591c05114628980cd1a2237e42098cd50b4a0f8440d876d1c0205bc2f3928c83831b9428980cd1a2237e42098cd50b4a0f8440c881d112e022c70181c10e0e37f48f18e08838303341e480092a1211446f58ccf1c11022e28980cd1a2237e42098cd50b4a0f8440e889710461e443d28819108e2094a788dff19e233342ad8d411a8637f428684ad0962161433284310856023c2308e09011604cc0e084d70c8e1ba43044d438a2653c46ff8d111bf2335406684130b4a0f8440c8825108e208c3c8844b1a8333c46a081c71ab2350c6fe4d598a1a53546914d43aa1251546f54d11823e26647004cf18ace159408181011bfe53ac6f74cd5807e01045968dac910b132472d451399aa144c06694f11d36169401f8eeb1cb6047c68d92931109335628980cd0992131c7528e9f19aa168c22e8eb099ab342c018811f25263944442d28d02ee1ab445f451388ae047c4cc85128b0720ac3e54513a9e23bec2638eea88533994693803129290fbea78811f098e266477540cd87de37ec066828d08510fbe0668429165a3444a878cf1079a16d42c183ef0026013492185130b2a22e440d876d110a1a121f7c0cd08522cb42da85832a1e33c41e68d110062544c28988b91046206c3c3876d07de2214946816f0d0a16546f148859a22106400486ad24dd160ea878cf109920fbc289804d238110a62b3856911090336066862b085253dc6784429879a03340678d590852116c2894429819a160c6888033085222e2659c0f7252d144e2b385690a252ad60f691c48b07033c6ac862b0ace15a4a7b8cf10b064b0c55a8e91098a117c7604ab5819e116c6ac45838c5653dc67880cf1ab2010c2c18df9098a117c70145839bf616cc1f3841f07dd033668880330b4e159c2b483ef019a53c467884c9098e160c9618df9083e16cca6184088b073a447608465089a118c6ac8eb71d9a467c04385e31965033655a81030202160c678867901992ad668894411b512ab620885009343169c1849441001650822c1c5670aca03ec08184c319e11606384861e8a2b07b40a040098b7a16ec0048d108693007c17940cd8ace15a41a440098b7616f4004822b0ace1cec2b48da9019a2cb431589a105f63714961832d0fb237ba066c5bb0b7a36a408f929302ee16ec2de83ef1a86145420c803519aa15d42c085830aca15a4a78928d19e21ab4264810307c22adc5568ab51032208c40d80cd0f4a1e1c3b6813300f6177c0cd853900a61d544664d438b7616f42dc8d431b5237146e6c11f1331371600485bb0b7a033c596862b1ab2268417d83051c62485c73b4d438ace15a420f840699ab159c2b48cd525863332004c5bb0b7a00241f743499c624b0c6f740098b7a16ec6d48575001253cc6888349023e4a4c6788d4323d214526a1c1030992350a678c5670ad237fc9618eb8869316f42dd8da91a2200242ba87350e5a033c596862b1ab226846e281110fb2010c019816f0622051413781ed03de1f243ff83490d5a1a0c082870e8bdb159c281400980124a4c2b385030b7a16ec6d480090bda34440bb929319e229f42dd94f11d721324211851499e316f42ba85b90ace15942b492c3080e490c6f78cf10822107c00f810102ee145494f84c9097a37fa004c22b0e760cac2de85bb0aea16e408f8b2d019e26846ac8dc502de3444019826f0f861f2c8ea87851bc637ec0048e0708323732703c56900f601fc02880e505160b4424b40098b7a16ec2dc811f165a26840b78d110066378c6fd857d082201ec004805105160ac415c829b1c21378e2b38569080e490c208805100f534462b385691a224b0c6784dc58b7a16ec08f8b2d1342033c6ac85670a06371402080330a2a107c6884dc5882215d413787cb104237146e6c45b0a2937162ba83de9b53159c2b48e55258637ca6acc5670ad235626d2c041293126862b385691341364e04b82aa9b1f16bca4f4d7ba9ee396c17d83051c72485c73e4d6f898a3a7a6a3cd4705f60c147124d479c960bfc7104d378f0e20b2082c0cf08c20412315c0cf1a6e18ac2308da899cf01041ef462b819e34dc02c8ce70c56351c2d98d8a99cf35bc02c8b2d1aea169c67385b31b16010421483de9af315942b480990885) (q (ReplayFast.packedGroup 6 0x15c277aca17066a281a778cef116ce300c19d8a829de33bc41a08335151d3bc662c833315893b96551834119113b868a08f710832449255ec75115793b5e0da83748f9f015471845d98b7a53143e785d89da31a442b74ecd9f2e3e2c7c24ec980ca139c2064ec786ba0bd275dc23f1d753b060a793aa9d771a4475cc75129be15ca75bc7470d653ace3e7827a9d631a440a791e09d571d44744c23f0ae52cbe0098b2e96ef3a245bb833117353a5e3c287e09d23470c13c482b8fae20ac90e4e8d97560d0c5c64e8b80623d02744c335067e2daa742c129283539ee096817a9cdf09147374e77a3be04f2739c417083245a2432d2bf24562192737c75926022192735c6cf2445399601180c2957b2af42b94e5984fa0cb2722c27d263d38e60968ad49c6f1e343e940b78d221ada059c0b7000602ca718c03500f2387e91f88a49c3b4a8c2b94e15915e2282708c2c70c81383e707838706f22e2a707cb7b07022e72704c11505e50b9e08082e69c0f53641ef4e03915a1aca700c09f055537fe2d594709bfb199c7834dfba9e2535a6fcc23f23f503be11d80ee919f17dc46748cb8b52232a2a7c4c50a9d0fde29a83f68adf1d1c2b74df380c646726f7c74b279137ae11d93869bc709049914571870215c2332c2390cc912c612184b0894300f425045818b5e1602082c4c70209022e2d2808a9bb30eb49094dcd80760f8a6e5c5a923c5371612093569b5b090c94d4da98a7a4baa673c5ad19cd21a60b388689af700cca684d79870650526b7c55327e9359611b931c9ab3154498a4d4d878e498a45cc3c711711fc612c87f090cb1d644324d43823e2cb2622c565188935061cb8d33873e06a41ba4cb98b4a32e23f2c5ad09961f9268bc0850bca0a6a688d1df0289341635493c499e30bec7464cd58d220c62668d2db108211d2666c1ab0a5912d636c84b4986301942044ab5843e085c0fb44b5835612d42a9852c953b17dc2214a2f80c208ba434c2830659212e0a181f6903f16f413c47a38ce60bd206bc56901ae08ba374c23d02f51a0612f83d10b9648c2332c53925b5153e28685110a9e21a442545e78bce1994609812915391996097812b14ed179e51f8aef025a2c32289c49b0a7a414a26bc6370b3d12c606393e125b1129e064862508e9129604b82ac88d3092c1e144558c4a53921fbc8bd272e15b20e0c239039d04de3a894028117104c967400d801a022ca7881371aca3bac22b80cf1df654042228ed6826f116c045410582063762045c0cd07d200340458105019e18aca7b84251aca3bac22f8efb1ade129a082c08b001a03341f484250a26003425380cc8117003474f4089820650f2006c00d085202247588105085200340448eb1038236fc2d394f11d36144c081803d0116354ca678e730e1204dc1fb83091ca10fde01e8ec8826f15940dc81c70ab23a92045c00d085202242308eb0811300340e084291b7e169c12a94f11d36022c06683c9001202242898103007a467c3e181371c1e11546a9844b1d2e02441fb4455801a10a400480cd0792022c0e08dbf0b4e022428981371c1e00f4a788e9b233e1f0c0818255010a0fde3b380571a1504de01e94f11d36467c3e388970f961e3c3d187c3108e209408182552a123a5c2f1887f0cc2199c71581371aa6356404386111d4a1b945174137807a53c474d810307ee39cc18581370392117c75243f7812e0d6c178827d054d02262d3825529e23a6c66880cf1aa6112c74b8d0b0066534402b84170bc60f24004855b0aca1f0c3e587c70ed221fc3c2889729520fdc24e866509521294a528775196e023c04444299b9a16cc6da862a83830a34045400d8852070422a800d019a104c2d28469165a144c01f810309620f8441187a51a0a135c67044698852070422a800d019a16942f380cf1a7a35342348041060a525a2f3c0cd08261694289803f02060f8441187a50f9a12846dc8d3d09af0c1c26b4429838200342148469019a169401a84b1019e524c69e44b1806a033420985a50a2652d4a4a4469819a104c2d28ce119da033c01b84a10a264e3a214c1c108aa003406684130b4a00245968513007e040c1f0882310361e943c3876d292a176c67086ad24a610a40e38133068204da0e0c00d019a104c2d284690082352c0678513038111a600680cd082616942588d3d165a144c01f8ce107c2208c40d87870eda11a2258c0cd019e144c25844d7838a04da258c41300121694067803707c2206c3b685db0d5a047c949928c88d300242ed86ad29ea529222ac00d29e2357c72d80cf006e033420985a50a260f844118787006e525468d400d819a104c2d294f10116003422a8513007e0f8441187cd08d20a346e884a1861209ba234c00d29e2396a22ac5a5165a18aca7b8dd1008235ec13794871a350036066800d09ae115431581051bd239bc2f382fb060a392490b8e8a88ab135c006803f019a104c2d2851307c2206c3b6881f10d6208c3e687a51032211c00485db0bb21ab432186e908aa16bc2348609094219bc34086e50e0e12c44b7c3090616392a374c0cd0826169401f851307c2208c3e68de904de0c2473744b19b963774258850d0a9d18262d792550e12166430f446988aa040c09b826f1b9611a46ee84b10a1a516492a45e7882616942b381051bd20104137949d0f96) (ReplayFast.packedGroup 6 0x3c8679084131e4d54f65c886ed177922a6454953ca53f040c264929ea6774fec99d8ce6aac316a42d290b6aabf169c2d585ad22ed49069208ebcaabb1424280816109ed556e2d585a321610b1e16394eaaab33fe40bb907ca43700cc90d826eaaaf120c9175555a07a05dc88f5553a35e063a50dc6791435554601e8f32a6e316ac13740b18bca02149b880b0aa974abc52b5513aa962e32634cc692a25553e3aa94e2a9f31d54a7c554d90824daaaa5cad106f62df2aa4c187031a058428051e586764792a91c23d06865512a89d5232a2512f6a0084bcaa8f490c2eb94e29e2b175c327473f8e821cfc78a4e8d9d1a29620e0c19b0a720702100c5a7040155163ab83ba98a71a3c62952e58b5a080a911d22325ca192a62bcc57066e2b0a7eec4151fb9550e12f825d051d55063ac9301a60248a2a9fcadb06f62e12a59d0ad29664a0aa9ec7570c9938761e883cf084931a6a91823d046e292a583cc6906fa0e245834c6998d20dec59a41378ea2387409b4cd599aa54ee1038356a55b4ab49384a2d945a0e2c5035539980a501202ec05d04f554de1a08f0487f70fec27b4b1786fe0e0458b55358192031c5fc553389364142a98d4b92a221a1245ac8b5280554be29b8b0ea353407c878830320e93bd61228572945713ec8d44a1b823a1302502ca051dea28aa502ca1b067e0ce45024a1b94362d9aa96d16509ed467602e919caa571d2c66849e393c60e1c1c489d293c7278c1c28a14a8fb101403452eba8fa01ea50cc68f14312c0e1c08b029e0f3c1c9754daf882636ba62fcb1118be0e0c6434665874a1992a94c66f05e5549e3a887531909035606a8068aa470914a91552582021d9aa91c239047e28faa8fca750eed32361c58c8caa3b45648a384191ef5546e29c85431929546629e8c809dcb3b9460d55178b86101aa88c58b2a21320e58b853919055056a24941496130de41c283871611544e5508233162145ce8b985c308493bfe11c8efeaa2316343204c538d22314a59bc385070e2cdaa6fc7410e661cfc39594deaa1f175c7cd917fa2fe10548ba5501812a024c11754f58026005407154ed82320d74177516580c2102a1f5c68f07d6459426e54eb8bf20aaaa74c09f045d4f0e27d93c2a9bf4a2414554db899222e298ac23926295366347863aa9af292c0978a809cd7007420546658aba39ac33254d58a72066c46646b59c2a1ad2a44c5f905514cae0a8868f06825222783c129025a2bfa4e3c2332655184e0228612907f150c783441b847601d420d482f86662daa26cc74b138d106e1f58151266220fc3d4882f10b205e420d84c909b1533e1f5857310824cc2a25c11128954f162a093c4a3830cfc8e054c3818e2d0aa5cc5950b32190245dc129070a08cc1db880f10261ea43d988baa3cb053c34891e4a96b0cf45b3545fa96a517c564490d870a2432a5ac38506f22b32700c36f1c020dc2a59c1b105553c163a581290a8a3c1a3dbcf050f6d1ed62a387b4a95f108427b549f83320dfc3ef49c7847e04b42a089c6a93b08fc2b7549b8bde187aa4cc25f04c60ca2a4bc5f91b254a8e95186b49e0f08cc96d887510e61ea43d788bb9e0e05ea31dcc5b0d920e0c45d86ee89af18ec26b54958a8604ac2b692d3a5a605e2a49c38b159d522609691e4a90f09fc0344e85829e08fc1998e84827f010c09f54718e561ce4a2cc4ff0d7d51365c6833716d951261ea83d109dd23c647888f50b3d25364a4894d0b3d02de19c80b6a883429c20a909ca84338e45288a5d025e28daa0ad1b309e91ae633686848d6b1ae438986b4a81b06ac0fb540781c608ba9fac12f099d416627a905909dd4f2610f84f695c704b40958ae2a5ab08fc0a792d4a56b03440ac92b48f6b1bbc3da81cea56b0fac34b92b4a78b0e1c43253aba7560d0c19f8a50a757295c1a08b56a74f0e2456d53a58256060298dc55526354e3ea2680b4a3cb4794359538786b60aa29b4c7510ae54d5e43a8855099d4d2e011801f01c54d0e91b856ca5ab4b542b6532382d60cba98ec12907164f4c2a2887510e61ea43d78179040e070298ac38b1dfd1bce9d286f2a5ff1d445954c2d82b2136a595c54527a60e2ca064af9985a2cac57c4c2d825204ac6164b2b825a2caa71cd2ff1c722b2297fc12902562d72958d2b125b54bae575812b17fd34de02b943f1a6e01e2967c38f05e94afe4158890a56b4d2c23a529b8936136a94bc5450712219282cc1650981411681e904508264162425c023034e212a92ac15124a94a360a78cd48ed71dfc3b5528b8a5e14a40d7927ea4c74bb4374525587d61a3c26e52438eaa15ca91fc14f02f5488e3aa856aa4272b2c1c48b78a2cb083423a47f98ff20c6a766d1651d9947fe20c8417212947ee02083e2a3e7477c0b651e39b2643ba8f0c2b10515474e3ac9342a3870cf419b8b52a3830e14432519d8b820fe28c1c1b5035a1302829c16b065935566aa87c29fbf3fb479484171fbd412e7cf9177082a460a7cbc7330e563e2e1c8870e840701041014df19be21f1a003c893113647543e68007233d22462e088909d8f04647634f15a8021302101d1ff19cd080601c91fd2915074e825841720bd07468f984308303074410081d282fb0604101817c9e17066409792b49e0f081c0e74f058fee335277fc54527a648dc0e945718e96))))) (q (q (q (ReplayFast.packedGroup 6 0x3bdca158ee70a1a13149204efb8ace4db2776d1df028605140c192d09db7108c9a74811898a16b46e646b78e9e203c40888af1146562435b4eb7874e053c3dd4853a5b6134442988729d4f11843874ea588764a2a748c62d2a55393636b87989c83162c2ca86868feb0e043fa4e278ec611a270cc24b07264a02705c2a7013653a23cdc0c70c4e1e6c2df4ddd8d3e1afa6e0c6271b3f1d54a71958a9b0f147c25d4d69943650120bec17d1a9f08f49d14d27a3e608ba059d3ad0165341e88f91330992409266cc69f06552bb634f931e84f351dc13c4999933233ba0bdd2ed02f52666a3183a11d4e16f4a178e271c9a0c4c683805504f61f5c12b83af1a9e3704705899912461dd24ccd42f1c4e0404a2b8d86915b0c040e28aec8ab700dc0e280b484d716ac686954e840708f412089ca82eb18b495a408f93323a940478e911a4d023e04782031bba2cb44cc8ea50992367a047cd2713323a9402c85a504063774596803f07be206445683c704d6023c76d9509089638646b48259010a1d9a047c26b13323a9402c85a504063774596803f07be20648df88ad00120f1c66c855b29f6095ca0f82790ece38c40b88175018e021c04793849b3f53c477645b7809a16da4ccc2031bba350c4cc8efa8407367c101845b1d49080e1018d269b3f349c6cf826b8ace15a402a805704d5367e6b48735044a3adc76d95091c3202141018ea50b6653c477683cd26c203ec456810b1c82367a75bcd690796021c9b088ad1d6d3906720804b2a0e19bc0a2837307221a1a9b0c03904aa1dd43e58d7b00b13ade0678d68840716b41018e91883201626aac0f7276d22b608181011c8253cc77646f38e961bca14dc085115a15dc2ba8e91053522b68cf88ad0f8615f48ea829a99ab169c6bd9361290522b66aa919e8feb0cd416e86910d921fd44568eb68feb1fd44018cd4abaf151411c93c0a457562c9159544abab14ec45e53b58a7a4ed2389c69d09dd1c4638987110936136c28c885790c6215aae1c3b10c7a1d0a0d9c1b32b85360e7418e710996360aae9c6dd0be614baae8c4c51ddd573e0948c2a88831b742cf84410a5d5736335866d199957260da932d097e5722ae5c1b52b931b841b855c7849e0f0a642cef309923aba62bcc57190957162d983e70032167a2f9c3d30b5e17caae1c1af00554cb60da932c8dbb1b6436e859eab83012c1f34cb5802a32d2adfc5630aba3292001c5630abe000aaded5a9038e20dc435854a8be717cc2cf55bb904e0fc2adcc03b2b5220c41ef55b789be3ad232ac6550e8556d62b1855f012217ac21955b38f9a553aad8c55f0aba154c64d55af8bca4c3a216c58307e1000e4148769106a2064216800307bd56a62b1855f2b5156b600f927eab57158c2af85e308550fc62b1856107e156a6043842ca5c34b84ad255a7838e152aad2c55f0ac2040c25655a3885a2094433419d80ae0fca046d1d5011a0a740ce8766ab43178c2185399805e01e263ec5bd00aa206463e91bf27b5473e02691ce914313f403f44dda4864e6426e47b781a2228207fc0ff01fa04043db559f8cf619f426b559d875e1a7c3a1544180ce56728cdd19b051547fe86990d7082e3d427e9cfd31fb2104c7f24f439e8647fca20559d8b96102a7a1cf4b1e82104c7a1559b8d4a13d29ebc36327ad19c633a86710e85566633586690e8522d61208753116a0eeaacbc5b50d0d4efe36b8374a5c71d2c2a086c9277e15aa731c0d125c5397e7318e5f045d4c063ac9300ab2b1d5c98046998d361a642cf559384820cdc9d18deaa58f19ec963530784824c1aac8d4cb23ce52da983d30701d9563e34f8e44a7b308ec9ec558da5da55121ffc6d50da21cc427c867d20b20ffc918558b8eaa4df2ac4c71f0c9d1c3638681f680ff1a7427a407d897214c2000c07f000201f2ac3c4072a2e56162e3874298df30246374bf58c4a189c5fa45b78b6e0f9aac1c63f2a2d560609d81390762036411781a7269955fe0fd81a708853ef61208fbc8d6b175c35a8f14aafb4d54197557b80c21022ab6c381070e31720c5cab50315509612083b89c2b175c3138e15284931be637837918c13c563a78f14914318b49b5956d056d0fae312874f0bae193c45088a710b20faaabcd30701d51ac62eb86b0a3d7057c0c35175807a09bc8f58130a2df45d4263916e87d7210c1f554a38b5e528c30f55778cda12eaabacb9116ba0de45c0557396b22e341c38bac926724cc49b802a8d631ac43274e159c2a193a723cb551c8e2da2a9dc80f10161fdc401953b0631551e3a79546aae31d4c980c245260155be55d936b2adb210c3f654fb801a0162044c5ad09920222251c3cd085e20ec41c801109461efa62fc75529f52c1e5838c5e961f150c29a8b0eaad7321c29f8c808d6338543584d29806234a26f9c1151be5232629a88c89c2317e470855618b5a5582a93c74f2a4d4a3619d928ca66318b49985569806609b2aa7c5ab0a2d4c6e36a931aa0a71aa48294d6f8dba35ba9f4c39127d113562af84d4a4db387493651739c3a45ca969d54f248543a611f92d2935f26b44d7849b134d080610090e8aacf31e4586853918ed4b9e3aa92e70c9922a645495449c2317147085565a55e2e3290dc5a7082e015c90d55638b8611f4320553faa7e2e5a7dec8a926113c9e78d84191f79) (ReplayFast.packedGroup 6 0x38563a78e14abbf0e1c48f55dd8c4e551aa67c62d299d26a62b0855f1351267606480c713394ae61c192b8abb70db41b782150e4e0f0aaecd2cf250126ce3ac874d1365571e3a69306933b2674a71895ca76b0e3c286539583364ed26bcd395284920164028d78ab1308943a1544f8b3a16443424511808216b4a278510aac31a7c194555f83520db28a6d14d08264562a9cc5610abe12ca1a2c3a707460d12678c6ad19e15426008883b08652c268b8917b08264642486c90d123d119e2338b08a89316742c88686a7c3190c2368496853700e414d4ce9806616ac6744e1d879e0f447668e1ca77b475492f53978b76335a977cc7d197124ce0148021004a006c4994e1f8d3e537270ece1d126d36a62d488a4931f387c03d405d8b8201724c6c2d5125d262e169892e9313031c4c3c24301d5261612193e125b525f62a282390e9636a49cb92da91f7140ca6384f682470b3c09148e98aae11aa473c24325cd23963a8856a91b7239c2a1853511b64ef447448d98486143a091c2cd02451fe6312850e8f6b13e434e944882470b44091449f825e1ed21f6d15522b613148a44123931a538c4c288e50562542424b898b0eaa090c31288d9078a0f3c1e984110ff21ab470e84f909fe15cc97793cf131223ec4c3887510e221dc301806b00de215441e91b51146129c9c9864f07da029c04385a30bb6335c23588890a661d9c091849f09991fe6208898b0eaa090c31288d9078a263c3fc816f12fa26243478573279e21d4438887710b220f48da84a72726015c043802f00f61df44c395378ece055424f84da92fb0f441ea816109f613c23fcc98f0822262c3aa8243079e0f441ea88fb1d5621c441e84a7084a14142699405257e1fe44be550991ca2634a7189850192262ca79c24301da53a68da88772b15538e31f83d107a60384242518da31a132482d513da27a10647b654c187a20f4c3198484a94f16742c8859b0b2e2532a40c4c7098a3cca9dec1ab2779459e20b9166a34f03848d3547785a20aaaa2ed505180a04640a354538cea12ea606c24727f1119e1c484669613119c5848c0ca81b091ca0654458daa1302a1dce2d180a4b02a17c7430a462c02a03c577085d4ed611c853925614ebe3ad85030d7d4eb60508442a74717bc2f88742a70b5404a035373871654da228c5ad08a14db631280c919a147ce2d791f2a6d31504379536195f229340978a82a6471d6c35f5311907a4cc2946c11d23e12a3e547928d066e0ccc60d50aba13242ac2648ff8a5e3059477352ed8cda1302968c7390e561afa95ad55f2ac2427c2d1909c9bbb19ec33e859e954f1d8c6ee4a93954e0e04549528d95060cc45514a8f98062a3c19e8c429e031c2cacb4ef79a9a00ec9d74ee78d3a13ca769c03f07bd3a8601d8e078b4a16f47034e7f9f6a071c7fe4da58b5a369271dcc0523ed38b60b0869d09fa13ca70bc0c925e237f6420958a9bcb090c9b44dd38d524c8a66bc41919ae32e26cbd4c128a1358612791ea9a3b015c1e687690ece12a4a1f4c3780ae16ec1e6802f0b46096404285e511021efc4138775093e50fa61ac5cb23ee0a2a617c47728812c5e05185ff05552c0633884c095f716cc34348ad89361c6c9da473789fe0632397c5430dd91c360a794a72519182e30891c924bd14363b195c688c754e48fb444f8b1a166434340ad88c61cbc7808dd3089e39fc0568d610b5614341d683ab072a0e5c0f686e51b2e00f4987919e815b0eac1d887371c2e02142318dd300721cbc780870d115a1f2c3c780ad01ca0eb42278e7f0a1a16ac3e3889705b2190c6f2860a915b118c6e9872f2a9e3c0239bc72f1e02118c6e980390b561434386844f1cfe0eb41d883ab29023b4c1cb80870dca4dca397c44f288a39fa386c44f1cfe0eb41d58e2c8a1b0eb41d885e50bc6385ca408ed2889f1c344cc821b04460ddc227850d03f211940fa450d9d42113c6cb83011159119e57d8b09162e2c02231c70d239e2662227c70d1332113c8e78dd2889f0eb41d793c71c761c344cc844f1dee118c232844d1e02358476985ab007237f2227c70d133216cc1d683af278e38ec17f83770e6e086c11185330e5e1a1c617866d0dd63b9c2968f0108ce113c6b081fb1da6072c2868af48e5f1c344cc83ad075e4f1c71d82ff06ee1cdc397821b04461c3c23381fb1d4130be2998687185e30dc33685350a5a30d2386c70d115b50bc71d470d9a3a3c0495a80a725a21c3473f8d771c2e0d44456470d875a086c11183ab072a1c341cb48ada5a2365c95a80a7075a086c1118e7f03ea22b2968cd1d1e02539c67752b59a3a3c0467794611ac147ce33686869a3b0eb41d78d1d285a38ea68ecd1d23e6518c6e951f384ca33ba68ecd610076347470b85a90452086c8f981b928ba39fc0e28d97031e05028f9c3ad07565154a2987911cfe226c7368de58dca0e5a68ecd1d007636ac6b04d1d9bca39fc1d883ad29023b4c2d48d1d1b5635846fe94571ba537f604385e305fe481c98887c30f9620943c78431016a142c1c1942b1bfa3b9a68ecde51cfe0ec41d694811da6365c0808dab078e0e8412b8d61010e071405a87890ece015468e4de587620eb4a40860307ae36ac8f98de524831c2c23551f387620eb4a408dab23e6086c11183ab03ee1c2c1cb51f39da61cdc111943b0a5e)) (q (ReplayFast.packedGroup 6 0x550c06c4919874e3ac2487c239256124361199494920b08e498e48bb867a22ea481c38b1e0923d63a58b2a91e3105c69b40078b56001a476c66d1bf523a619d8dea816f1d4c05b48e386823aea470c34326010946128928086b314fc9ea431786ae0c5c1ac48db8076515218bc295062d235e12792809163374c28248a182c22282407c42311d11ed69df83948cb30904aa24653844e0b2a30dc8571179175607b80c283430684a08459d87261e622cdc4df262d165e1b8836d0b2317f46c944958d761af43a143d58ca61964acc43d18996132489a43cf8d3617321e2c035119508de11c8237046a289a0c9c75725e905ee0bd8f73082e45220bdc41508263dfa00dc01b123d009611e958d0dd100863aa941c803716742c8859b0b2e253470e944f004a064c27f801b0eaa00844a1894111ea0544096941c804b24dc00d86430822009424b94e3003600841e783d1123223840638dc12b16090c43b91b501da186c014c41722350096478898a803700842ce85910b360f3c2cb801b07a200940bd83c52376175411e8f43005224940a7894d1cde1d64185941a805305ec1ea8029078a01d416b88e2805317541e28025004200a44b0814f23a625ca014c025124a0f1411e859d004a00a4179802112a61ea440788b111ae0f1411e89530f52203c01083b487ab00944c083c502f600841ea88ed047601d46f587ab236a2a944af94e3232e267a1eac2d3121e24ba1e2c5d502f60094a2783d511ea38b4487849512820f143ac82450ae6236c43a89610f6a25b21e2c17b004a25fc4d581750789236e2ce802500520bcc0108e6f278a235e486837912b24fa44954495891224ea0bdc9331c3a513c27f8193004a00842ce802900360bcc0a1817b130226b44d389b1120a25d40ac812d11ae13644da95ef20260b744c1417ba89e13fc0c980250042125416a892f11e225fc4d58903040626944b9815911b604b40bd495380424e2a487c9b111e3008498048eba5f615b246dc0210b3a16442cd85972452253246bc021134e26c40969263245100962ea802512a60b5c46b88eb00421bb429988da91af00841209541289e1a7c1e883d5280a1244010944f120626744ca93af00ea26cc98348d59eca104c7b7461b80420f441e9c415083244aa012c61b289e563c960815f11aa00842ce8591004a166c1e7859700360f4c16b82ab0cba235c94380c308d614cc376894c91af1674014859100360514a83937f0d0d2356a27859d00521644497850d259e1a1a30dd44f25820f441ea94050b3a00a41e98e1d09fe265c30d89af265a0bd230dc021079e0f441ea9127223a10547b441238d2e5792010c021024616742c8859b0b2e25044a689590a82577c95743c585a22572010c02112a60f1416b88e0878b00844a982d10c36048c12083cf07a6529c98188d508d6155c4864021878a008246ac123282221dc8da80a71b8a24621e2c0e50c86048c1d983c5082257ac16c402182461d5c1e28021289e16742c8859b0b2e0f5447088f1129a38b4167824512862464a67848b1275048e49782d3024623822eac98d12a5067e2a1949e8247513c0cf83d51c5a263409183c50b3a16442cd83cf0b2e0f441e9891912a623544a18627018e25044a68dc10486562c2878e170ba217544388877247246d42df924d01da03ac02a85e5010a01c420c841722c6128c8b047b590b24c9a1e2c937289e067c27f8e1c833f23d4010c02111ae262a0c9c7b5289d00860c980210b2e0f14145819e878b064c1e28122832716742c888d70d0e513c4978763032616740148025079e006c1e98e1901860bd466c821707861c2492048d791ae513c70e84f903260cf44b1896b12d225cc95d890e92d325b411e897326060fdc1be895907a64c6c4b8480d901a48924b3c86f266e16fa3fec7fd0f89256e20c90da91af0f441ea88d7280a05bc2818e1c91af57cc49243c5866e0cf44b04193a8920cdc19e819312c106868db886e8327512419e819311c6122c47182cf12d20f441ea940512da238c11e895b12e61d64a67849312cd064e0c9827d033f164400d95e28327064cafb9449067a256caff83d507a64cb41e89405135225b40a889712982067c0d083c515761fb443c897a878b0d3c1e2887712f50f1631688d7078a46d44b993cf24be21bc3f0806b00de1dd2a60c23d07461de4438897ba6fa25ca0c9d5f728920cf4afc83d507a64cb41e89405135208f41d1895b12da25a40a895ff12f6064c3bc88712bf525eeaff944f2982089cafa827312f657f440955ff8eb225ca4bdd42512f657f43f6497b86ee0acc14892772bbe25eaa60c3d107a6530424289750c421ccc3ab95ff0fda204c15a942505220ddc1b955ffa98225d43ab95fd90f257ee77a8972abf3538c4b455f7a8920cf4afb94e32bf203244b455f9a8920cf4afb82cf11c557deafc895b2bee238aafcc0c712b557de068848b12d157d634f832cabe70ccc48f55f1871a11a2a24d4492bdf24bc1c7875f02461b5c012859b078608541558372916b0cfc45a55ed849e57824c7c035131d57aea718496a5bf175c6e0420789b6081c96f549d8d225272af4d4050a01527619d949cabcf0d3c1ce54d98ac253623b5c76b00f5271e0a789c6abcb126c6164f9b90e215aa7c6cf871f1a104c7cd55e3a3760a3aaf0c38f2501) (ReplayFast.packedGroup 6 0x162065c5670822140c0664059801a15a499d800d0012362c0bb80ca801b00346eb800d19da0024115821d068a047c0bb818723d208b402c4345801a35d40068ced00120624047811f019e34f42328bbb1b7d0c560c4845f011d08b62b48dbf0b4a106494f94f11ba108962b4933a819b34840c4808f00b2106422b8e9e801308741158009023e061c1168225019a17b472f40cd843a08ac004822d044a397c2118e51023e0f8402c4009801a36dc67f822d0456159c10e82251cbe00242808505082205bc065c56900b253ec4b7956880131ab401985690312023c02c80cf0012352ca3f846508323942006c059165a350c1f08189011e18ac10e822b1a86061c59683e1062a22140c4808f29e2003422b8e9a801b00345968177019a00c403d877d237e521418987830f4209cc2b48189011e15940818131019606e42d185590e0e336c72443158ace10442db85031d3d032e08183cd02ee0034066803104ae00242b48189011e1cb410e856500f61df43c18787237e1d9c3d087ff111e5214a6280cb02620d142ed8315067206e40cb86af0ab2233438583c3154122165968d4307c2062404784571a150f8610e822b030e003400494f10ace00fc2d288851a36348426485030a0a10441f04885807e087411581870012159c066841919ee1414356926f111a1e14410807b117205dc4424cf7845a08ac10e82251cbe3bac63e94da99e716543424be18312115c047496fa43225ba1f0c6ad27520f824b7c03319e51cee3c488da8c57115c72845698c562f847108189011e08ac2b3873b0ad219bc02c94fb04e60cb43ec82f3003e33dc4b78db70e16330c2c585b3081e394472a841325c933de3158be11c4219bc39d822b29f609cc19682f3002e09c25f0c62b17c20c0417f8b2d1b6d2f863158e4b17c2016431583031b6e062404792530d5a00243158cff19ae473c7284be18c562f8467b8d809a5f004c9dc4cf7831254340474be19c9618aea7d862b165a0bf418385b500b209cc5f086ad19b600248e78e2b19ae33da66dc5b50e7608ac196866f18830bcc00b91ba97c3062404792530d0a19bc712462ba9f61cec1158273065a2f844b78189011e1c2ca7885650ab218ac0dc81f306120bf469e8dd11b6600dc33786871d5a0bc42d98de906b636fc6d884c902692f8639d822b04e60cb40c4808f0fb254346a38db305f236e24b7cbe112de36041828d8497c336dc6ba83071b712f3e2d68d2e957f0ccc620480daa0e07da1f7cb6116c614dc5b44189a9f609cc0c48d43051d06269498188876f2bfc627853918a106260c494fb04e61cec115832d07de0edc55f880d02820ccc783862a83132f3c02c800903120fbc2b38e510b4a2f8428285030d5a104466d4be183123944a7d805907de05bc67f8419283d2f3e0c4822d045608741128e9f1cbe2eec6904189845610a410e8bcf03122afc11682251a42366c0bb8e5e979f2f3c214822b043a063a5e7c3b702810fbe1f784c729f62cb466943efa9e20fbc74d8e5b1a362eee02c92ef29f50fbea7883ef08b62eea406c3b70aca30ac614853915e51cd6029876a876f1cd41db880d0a66087411281f71cfa53c46ca84cb08b63a6a39ac80d0e6a047c0f694f71cfa2eee0678d5e901b0edc39a85650a8214d44068bcf07262e52406cbfd0e690ede2b28bbb17c22f0c39a837707262e442b38bb916ba2ef43ac839117021b3c12283b716e208ac39d832b05b620325f0c53717791cd62b2873517c23a9c88dcbc30a6e2eea753c5410a6a2f3a5f0cbe11cfb159c2b28bc51796126c5de4be18e6a14cc10e822503f253dc0fd8e7d1d4e112c2308be10dd62f52753c56517951cd6299821d044a07ec39a872d1d4d0ede34b833105ba54ec1db50db85a20a9a782c2d5072d3bd60a8941c826f08fc1a08136819b015402b80cc9d77151c3774c2d8e964d1232dc6971859195632d865489df185c30e869887bb00fc1ee416589de05942784eb1a43e4cb270ec78928a937aead7954e86b3066c1ac4ddd8d3a1afa6e9c7550c9d371606389a69b0f051c2214d3790f2562a61ac14f02a217725fec37726092cae982892c945f0b541cf49af8aa606ac4d749b580ca28ba4d9c1b50dc2506425f8370936313fca6e49af8492492a4d6c247252a07d24d5c0df005526a6385866d23064a0a4d3c2432539269670c82d889df13bc68286a105e5267ea5883f4933b213c44c499797ba303c6088bfd02ea30524cac4632882414a4c6c30504d120ae11d80750f3b1e7478a45df809650ca2eec82b00b915d62ef85750bb9262e2e195848c37186c091401b803637724c1c01b2b89260600d95d28883006c22046dd80361b720d9c01b036525fe00d938c87ff006c1ff497b80364b1a34cc01b0d3125d600d958092e7006c99949718036567a4b6c01b2aa5135e00d84d692d7006ca0b496980364d3231cc01b0c71258e00d92a692c3006c92241ff803607fa4afc01b2461257600d91b092b3006c8d74953803646ca015c01b0055167e00d859e804f009c00c8142929b1504377494380760f724a0c2232b110eee12083ba833f08e40cf4511898a1442233c3b308cd24ee0338c34926f091491540dd81ba521a499c7591de924be33a8d869257169c250492582ba476a101c245040501f60d7807c923f025c9eb40d98036))) (q (q (ReplayFast.packedGroup 6 0x2afc546cc0115020cc45464c01866e0cf4600546d823208724b5d54312d5328e01181b11945453e8a78f7ca453254c27942af92c648a204fc09f055d453e8ad908f19aa453a1a2c3451199513e5c68bab067e2d62a24cbab171a0ce45b6542f8d3a4c8aa0fd3ab14ce52d45cd541b92c608929d4ca6317a60d0c5cb513da27a4482966cb8d27524b3277dcefb04494e8e5b493a316ad391e7078e46a6c34d8452b5333a666524c5ce529795a22eb45d392971719505e3ae870ea69b4d345cb54019e863ccc1858e50a7f32e9c9808b8ca7e31a6437a8224a7730d7c1785345a68a295a6a3c39f1a8e0e5a9d4cad1070a2d629d3cadf07122f6a9d1c38915914e8636a8224a71b4c045e9538ba0a62e4a9c2d30114c54da6399870ea6c329a41be8a54a69b4e9c5ea534594d20e2451b5337975a0e245685333870e0e1457047b58f6a0e7a993c12d17214c765cd92af17a54c1e5c69305174d4c0ea0c84bf1dad08be1d0822ea5eb2d8c9808b56a59b2e34963ce6f174d4aee33d86f90cfa258c7e752b196964a9e5b98bc502ea2eca6eccdd9072d14ee29d8bcaa53f1d2c5ce529d9ee644340bb902c836706cc2955293961e559a946c21f014a2572944c6190c2a1a6437a8654a4e30bcc6a042e982160ba27d0c03f1f4112e625c8146a4c70eb410e524baa86006a922c58b259949062fe82a89c4b17f411240098012389410e514ba2963e0420c915ea46314cc9574e6b85520a9c2c98e6aa45708ec4ef47ad8d4e0caa18dc14f0f5a0c6a274c4e9044948a6300859ea3ff086c114818695c72b8c51c812f14d51b7e1ba86db0dbd239643c88e4811305dc04451fda51a47da8efc73123bd0d861b087a2a3f71514a9751e992de187a1b1c5fd06c5477e30086a69daf1b8476b43d58b5e0f5434351db8ec62cb28e9c61d0c2e1a9a1b1c36305512be615382a9002a16348dd4ab995f24d8455c51b388424b0c8d8ce3b23e146be004840c9977008c07146ab8ce61a142c586aa86930d248dd8013002e32ec20543498b16163c1a4840aa33709240fb5163845e17b2382d48d05e51bee37d8704a2c34a2c25d4fdd8d4e0892790c73106be0caa78fcf1f1e4210647ee4fcf8eb6170278fcfcf1fae105c78f4165a43e059255fcc19157e2a822f8c5f10db6167a77dcefb0d4a167a8a1c691066a3ae264fc23f26d12aae5558c9e891b12349615135847e270236fc6df0b3d44ae2728500a24f19c46fd47058e0a0892824c1eb04a53ce612381f69e6b262c2054f339e66410479c841520913cce799841908263cd2799cf33082e40e2353c6a70d46167a2fdc5fb044943a68748e88a1ef1d3c3a88c9ca1333d1c85884192131395621481e303ae39521b0c3610439412ea208e729cef39dc7bd4d8180ca36027c7c09b01c53e2612381f49eaf266468084191d0d3d4e8ab84cb206139ce8258e731f12104c7c7495ba3fe3d5c4ad8f529eaf104c20a8f56a18f325ca8d8b189e4f060c0c2821c9ca305ec72891429ddb3c9c7e14eeba01605dc8634e9f812a030a74dc5b1021139f6a2b87369cef05dc8184e5f84e60e8410e895d0bd9396e8529095098a428272ac16d043939468a884191ee9392e123888a9c931bf43394e2b8ce6167a712c4e7081138863b092691c3e382e117828a9bdb53742d786989bd325fc10e49db822200aa4e9c0f501e208724e2c9c513a626f409789b693a704ac09689d2938b2714505812913b52a16542948a9bb309240d481f69baf2ddc5a98b571ba30ce45b34dbf92a613da6dcc1b30a5936dea3682669b6700e48fe8039299536c62f1826a83a3178c0e84da588ca0bca293c527128317ec22145258a4a25026cdc6eb0c1d182e2f2860a9b2b1b74297408f810e023a6c5c1b100553616181830921ed06b60d881ad0055360627693a09aeb55349e94d5f84324cd26a9c3af02be0872699cd3306dd352e34f84ff2645034e06d80d3092d351e12483e09a870584123872d030d20fe096833d0eb20e1441f4d3d883e166a693c35b180934862a392709a3716b48fd4d1181b20b2a685c4210b3533fe031805f043933de20c8da499db108c2db44c38a16130a670c023028531260ea821c9557312419d8aaa99b7027c10e4c0d8d920e0caeb4be1849606a41c681f4960308744bf8b00977716bc756844f0cd219ac32a861e965b1a7427c86be936b55647a342698b5609a2004c0091369262e004898a8cab002432a43d580120f5224ac00909292c060048e7692eb00249c2496f80124e8a4b0c009285d23360048b00916f0024606488d8012349a442c0091dd91e8e0048e0a8f070024ae144bd801212f23a1c0090f451cb600489748d5f0024a804671801219c2339c0092b3118ae00495868bdb00248cd45c1801256722b4c0091a21159e0048dd88acb0024a644465801219ca214c00927e10f8600493f8868b0024a0042c980120b2218ac009116d08be0049288845b00244b0422b8012477a112c0090e850876004822e8317091c0c54189801226d420540cf8012097c37a86fd0c2e4a242cf40cd962e1942065c66f297d023e9038059807237b2006c5c110fd00260048d21001210a46858059044a003202cc00901964a4c08f80cf062a3382004c189011e117c004805917c2047c5dd80cf1aa501660c4808f045608740c380cb08ae) (ReplayFast.packedGroup 6 0x4e9c19c92129dc33944ae1958f260a57ba748c2d71d212e7e1e98d7508d6109c244849105a22e7a6bac53300120b5c24884891aea0b541688e919d223b849d3833924264c4682995c30a023b32770d33316ad3a461cf8e5102f6570c98e958f140a37949578871167e4c445c74d7585aa2e9c99b9564973f2e9c5a08b9f15a235d45d6400985a20a3c16a84910912515c321857505ae063494a8d5f23fe4a5c0148ee107d20024afc929f046257fc9a686eb1d2157fe1cf81689d234c045c78b3f01923a42afed457051d46de8db8de4abf72e745c78c1d159d57963ac9394abbf026c793418988fe0622ac7cb9717a60ce45b95589959e4c0456d40b7816e2b2a353c6a7263d56161688d92a9870b546eb547d96e22f0419c8b90a41f25649434cdb8136336a134c60f241e09a2732c0171cc9511e06080bb12b14ede0c18f578d5e4eda329c6532be92356ae18ecc87a7518c147402980520f4c46a4c018a063cd427b45758aea3004ac787612ac257d40b194c32a092a369828a8c99f7007c071946c9803563c67d82d5051e195c2ba946304e2515c0098491289a56146008397075a3d5a600c6bb0e163a842b382230436511a2bad58f0aea1a7ca3e95608aeb19741478cfb2b1e0b54a318657180219f4a2b91bb0026005400b95290cf61d843568643092212244a0944d0e1e56142ab85510d76125428184c10ace08a44cc857509ee517c20585e70b72368466b8ce29eaf563c32b8f56ab0b5374766869b2b113006ac78cfb051e195c2da91bb002e54a46008f56a9870d7c32b85c0a8fb57d40b19505251250463379597051d4a2671185669d431be424a4cfbab1e1ab4aa18643051e33eca088e232512518c33e8ea123761aec24a8015045a0f3c1fe8940a8230a3c32b958f0d5a33ec7abc7611d6533ee67d89989d6719ccacb4e23aa8631f63178631003515d61d08d011eae3a1c71180550aea16f41898eb2980331f41d883ab1801399e0fc845f03e931f64cc83a11d0e3d5c63e4cfb874233ecac28e6687fb0ff42018502a4fb49f4744530da8fa26e294fcb9d26022f52600c2d709221224a26930d28fa300411d8075268a46d443b937d28224a7a9a2d197298603b2986ca631372295c9a29361149e296ca08955f018e18b44388291261952ee531930514ad30066008b96a8fb52ec4f6544da89a29620b4d117221a3d8420c95e481bf05a406f4e2589be545a6d5c24326a534368298502945b179468640df81be51f24f1c9e3145a275a252cdab1c4a1292ac7c4910a1257ec76682d52bbe124453a84892b1d57eeaef849105aa3a32aefc4912bbe142490055f993da4c044fc4029a24600a47b155df8922142432195de9a7300ec69c51f5a3ea0f7a946c227251931f663e8d008c33392437a898b0c3157de1688b16abe7414c28255ef959e2e3c5ce8d75167d57ae0248cc4abbf44e47b590bd2bbe447aaf2d1171ec2443485d95df806a381aaebc2351395574e1218239136d480690091389a1b16ac686826e9be337c48cf55c5a23e4b9483e47fda21a4b9483a41b7803e06da1a6c34d0ffa09baae1d4412b1d56bea3682f2ab3f012c2b4559d8df21aae3558224ab33086c114818ea56f1794135440184324ada034c40100d10d161a2821cab1f414c2038c310b8e0cb263ec5a518fa22928d6c63f2359562634e840c9d433dac89c911f083242f489c8fbf1d42447a8d6c0e1059512362468424836f00740db8cfe996b085c9404363827e32d4087810d13a64eda192c3bf077a0d8ca399489235a08941928360ab0f386434155858b7a335aac0c5991d5953ae15e94eaaab314dc95754b58c4e143aa3fd46d05e940f6179921f25e13d4e81e9051098a415a637cf53228d308ea0c94b48b331664a3f4c09981231bc6115145898e4512aa9c74b0a35553631c82caaa83053c626553b95b606645c2552f89f201faa86c7550e9232faa84d5091faa07247d355098396071481f5501a90e09ba9fac21f27e9077e0f581df043953ee0f381db0439477e39c91dea9ef35a428254f185ea52e43a1546d822a51b2a71c22b0285536e8149081060643e2a64c5af12de1bd430f53638b4e4d8c8cf49418dee1b544a0846aa9831be43434679a0a647dca2085258cf250121a2c525068952fea94866f24c7046408a926305e152d6666839895532aa460f8129163152c600d8558a7431d7c9d054a78d0e5266a5c86728bf717dc2fd549592822a742e04a858bca2a12a49c3432969523633e822c95cb2c2c9b58ae4a90f0104a435337a66e2e327eec21909090ebe1d78fdca9173f8c0e290569f4300ec7d05487807200f47d35385a70a295a9f8c75b27e151fe2c7861ea3b34764a1c54458e621ccc2e64b5595922da41c18b54a7eb085c0fa40cf8c3a033a9dcc54727e93aee1c58eba883718b420d494d8e96253273dc23f1cf51b4636894448e5b091c39652e38b5639b21eec4cb07b904d601d81348cef19dc9dc46d98ea24a8206ec15d01b901f636c807c8c33186430a8d79aa86167a117c273045d34761e59508994308d46bc427984ae09e224fc38b093d1c361d3870c8b0f161c68e408d84b20232646c23d194103fe1d380fe87030e0497142afaa860aba4aec32b293225723d6c7ad04be0c9a58acc8d162919e633c9183180925cea4c8972957f)) (q (ReplayFast.packedGroup 6 0x26546eb944900525844147461ba4ee42b433c87d886a303cc16982cf036209348f59549297e1af412695490cf619f4356929506da061c0b0815d02b647fc8f586e501ca122c618861b239e46ec01683511ba24c1a30dc28f1c161bdc36a90f72aea517ca9f8b0f0c3543de983961b229e4ac49828b0e8363093416b848b036125ee370961883630e541cf83ad0e161c04a4c897b0306545479390f708d606c40da88cf1d4125ee8f5929512f61ed2b0fc6d52515587619c8b8eac372ef49828b90965739445cf45258a4a47da4a4cb2b12915126a2493f8a1ef140408f8377072a0eb4442821d0092012c0da835d051e47dca3a90f6ac3350642238530a3eb1a0c16b85af091647d2a8cd51916211cf639e84f6ab5f19bc08c53a3a8da56ba99bd33327454a0e568838517193746a899283266d3166198833f18b1300e6e88c02ac2f4d440845615891630c2b09d301159d56bead794b91b4943de87b8dd70051584603385cb092657ee245840aa84f2dec1bf8acea1ef2b445d58ba7174a43dc9ca4a85a62e0b2c8d6951686a3256c7288e73150a02c41a783510b52168c17a9104950b3c7c799803712b63c7c5428e72816339cc78f80b112b54a9e3988727299105d696694272bf64a9c9808b8f02ea2e4ab07cb592c072d6c5af8b5302ea2ce27d9c5951f65502698b828e8d6f175c35b52a7a54e57ea89ad4092c05080e1019134a4c7080c931823b144d28663488a18abaf08ccaeb5263840644d455051fb8e9615ca641d1fb1905428656d8bd507062e12838d0711d7a42820b2cd0502c9186e5c98b6b172a186c5bd5135848644d26d2d2631b49222e4b7888a827b075c09e560d818e03444f840938126038a88ec4c72239582e4b7851e995315742b085631951582600d86990f05581e117828aac0b13fc3414fdb9fb630629d0c2250b9a1b72162c2c51f1d43fe84790ff05f6445225cc661097506be0d784b8a6cf0e349b3452787564e82050c0a10a4d276e13189da862f1c6418b499f8792267a6f5c5ab1bd546ce8d995c29cbf097c72f49818b5e2602b01cbd5179614fc56d4e379c6e163c94256018a8a2ef2affd4ef039607247d14db7807236daafdcb3f2bdf4c045a555d392fe07eaaccc2d92b130a04165556d9cb2089c9f95565a9d60892a85c5b1188153be80f9115038e3eeaa76c10d0f59530e5678adb15ba24dc4e7546ba34e0b629a8c5f529664d4218dd42706364e12a13cb6b26022dca276c4ed043907360e6820913094f2611f95d282330bcc178811924ed4efe13e82d8a74f0b0c16c44af895e1a240af88b6a7232d9c5288b6311c22d5a954c27d20a53fa69548b668e7b1ca439e4fdb8486281a2f8c5f106e53ece145828e9e4b3f6c7f48fb319aa3c929a6c4012b324c760248568a6230a1419652a98c320d0c5354a9395262d9a91dd23b25860b2a33bc67729da458a71bd4ef035638da94cc54110a545368a69146868b138c2708344a4c70eb41774f5d88263d72909c53d28d5050e0a181fc9d633ac4178406180c2038a900c7510d6532ee469856919760512274c67109d1050e0a1810f03f53cae01a803f1e5523c64788f48a3eb1bf4852d4990d093f5698b91f128e923c685288f1216939be6098c5d06fe2c3271bd28529de16546ca4c61a90a00bc59bce3728a92c86110821903e92c5623f8424960739bc6354a99a84e2a645818b2095330e2c1bf8c6095272cdc58a49ab95260de41c38a988a3f147c11240db81b626aa7e8c96f2ac608927d3cfd51f4e131c7e84e338d2238ca670c73d09e501f603e82ee83cb07940ec821c98f70054670451f845e1902274d28f0a3e13a463d51dd8daa514a8c1c1c51fd144f69e4852a98f719c49424c67aada31ec1bc8c66a257091c7764675a9c2286c1b7836d0cea460a782c1ab0a553bb60fe9275095d35d620c92e496ff477402e473d8e621ce439e8efa92f7498c179488b9316167a3a0d08f1fe6071c7d7437d976e2e3c1be8b7e8c332f745f9834114d915d68fa860c8013550c2ba80090ec21d04711888b12f60f3c30c95fd23fd222e00487411c460a3c2ba888b09fe13f4aa186bb0cfa515ca3191ff092a0c5411686d50dee0f3c244846b255210223a0c5751aea1d04782828f28ae518c4d64ee183ae4a52748d573260d303e6109305181d1d0600487610aea222c27f84fd1aea0e742868e910e661d04319862b173e3ace7238e509d2300242ba8761051e3acca2b91fe9aeb15d4004888b1aea388c35d85669aeb00243b083ad051e195c7594b9fa66e4c1a445c28f0df7515c0c64009abfa0022351c55703ed1996a239286801315d40048247031a4a546af91ff1116124428040098cba1a8c24484112622530c0044169967e4cc45c7400982d21a8c90080090cae00a41e982d5082215d424495c3051e0b4433286fb08d6515c58b9295072a0d249df4665875a0e520b4c2d10d46480432b802907a63bb416a84110012190c24481692b86199489e81cb2b1119962a8850109ca159ca9f929926021d4459f8acf171e2dac5ca8b7b0c5a1a4433246fba2561bea351c2d5173e15d4248828f28924c7c3519390973f0b5424893f88013197400483d305ae35d423584910912109c5cf82d505a23a441cf8ee1269a278c98e92132b8639cca858f1ea63b57ec0e58acea427) (q (ReplayFast.packedGroup 6 0x1c416fcb2b15a901c607f8a370162273c121805d15a2188448482df15ba4924973887124724b4427e8ad515ae385c569863f12e22b1c57080c709620ad456489a7070201c46cb42df85be388c57042df81fe28dc05889cf0c662b4c0648635158e090c02e8ad10c421d2ca9594cf07d2228456b405d95b6193c31882df15a602c44e780c9048646dc02e80ea8c9f2b7c395873928b218c607f8a368c5f18c4a1440ff95b603fc3178ade81ff2b6c07f93a115b903fe11f86212a8e2b449de89cf2b1621dc07f91b500ba4e4a16fc46d0c662b6c16f80ff139e02c49de8a3685bf2b7c16f89cf016228dc317c62f15a90b7e56f8add0c9e51c451b40ff81fe08ec569863f158e031c3198add0c42242c483855d1d56143c6e0887110ee173c91c91b5249a16fc4c380ed010a17940178055016a365c3c491bf0ece023413d82df0e1903fe569863f158e031c56d80ff07eb46dc4c340ff946e2b4c31f8ac7018e18cc56e86210e72090caa38ad114562b5c6f28dc110ea21c443b85cf10b248e48da85bf01da09cc02a802f00f64c7c3be8acb0ed20fd4992405d848646dc8cb802f01921d442ae86211216241c6f293cf10e2021c91c883d08ea0fa402b873b146e238456780b50f1246fc3b3814b00ba0cec07f941c80bb188402e82cd0b7e2b1a39dcde510ea2164043802f0e72242c48393c315ae2b5434780b52a6e1e22317c6ad0e762b449de89cf0c9e01d456e86330c5e2b4caa98ae08e77104411f855d0c42242c9eb8add05ae18cc31a862f139e2b4c5638ae1165603241d4874b1b5654ac4c2851b279e21c402b802f247216fc55d8c350bd61de471c808d0e76214a9ebc6ad0c9e273c9dec2d3159e4c043c5c33d1591193e11f87550c42242c483958b0a1e21c443b887d247220f48da88a30c9e168c3188ac70c7e2b4c28d93cf094e4e4c037808729061e2c05a46318b4608fc2ae83a9018e16fc926898701da01542de85e5005e021403a85db111246fc3b3808d27b6054c3dd462f95b6242431786312742006c56f53a191c24e3616a8acea6d30b5456e530fa7ae5592985c5e5053918a601d86289f43521c7d04805900a359262bc0b105ae315a6dfc69d1b7d4bae0e38db6a35746ac89b52cd8e564da295ed40909094ac6a8890a4a4f7131468d495980664baa130c26112b249ea955c13b02720984015897f2bbd49ee15682ab01b222da8ffc0db092d47d6146800880cb139c03251e98aae07f227ac40309e9474603a9384a2af1424a578504a243199c9044fc780f249eca414e938ea23a4a35ac6270d6917f62fe82aa9daf3b5ca05948a9daf40c47e381c722ad3a4e3aa8bd6957b1c7c55e4b0f8b16163c38245c3961e54620b6c5c32aad0196032816c9bf72b6c9828ace819b033476b4d81a71a2e6a4b5d3bd11112496a2f94271d2509362718dfa845316f413d40b18452515c67780b0845302c411492aa831f0ddc98340b181ee474424985f1092609344b580b1124a063c91a840d1b0244840ba40b18162474409d813912d603cc79381a7186257f24b5d1d112d6496c05891a3049a0b3ca2b828f0bda162c2ca81750b9245124b5c0b123a204ec09c818312d6124c12682cf01e6515c7938885051e06aca1591e90d0647d4280937509ed47a605881ab05ae1aec35e848b293247a423585fb275947a60678bba92d725ac0f251d1831a474405892952336122c2ab824d05ae0b3c35e94992b2e390430d828ea3a3124c12695489cd716ac987954e816339ac05880ac9cd702c4126818f02be496c0c684012b3e4c7414782cf05a617b42c585950b9245141479475084a39aa8a2d3230d0d39ae6eb8e6aa2434c8c72050f7892616da7d9c98b081939ae76692cc9c1701547b04e01810e5682581cb03192d35a66b491f69ba30e145ae4b2b9656150c2a08ae0816303dc0584d8b89964512679c28f1863097c033802a96572f542a38ada8be316ccae04531aa8617c21b6ce9316ba2d8c56492bd16ad0dae3da836c86cf00548e840d5a2420f4481340b186ce0b3c05880d527d616c400a91ba81ab0d9ca2b80b1059e2c5c1b384930b6e11ac079828d01aa13f40d8848b04c209340c3929523fe30c42da86bb0d7a23b42988559297e0daa298c5310e664e821b5c70b0dee0dc457c40d5849a5524024818309160dac06a8b2b075a2be2595c18304c208ac7938d8b0f450dae1269549009239ac1d6856886cf02c416780f305ae0a3c2458e11092652ac1268367092a49041b586d71aa619e672085ec86cf52acaa481831e4e1e8c1b0836706d64e74700461b84e60e848f592950bd90d46312930a8363414c57685008163124c05841758b1633ca058c2cf05a60b5c058954302ea515c2d7958111a61bf437a81b1051e08bc35d827300360e844b741b18a024f9c34291f71f6505d616b81b12a8616bc12691eb030e4a548ff954902c2585435e86bb299247a424a837308b225c40ba83512a264c1a1a8d6031e660c1c72841b18e125602058c0f305a60b3c0d880b1266e390434184fd06a2234ca8a840d16550d4634186bd1c82093416b91eb252a47fc2f6828f2b2e122ca4c40b181e60b4c16783510362515ca8a88d30dca0934072848b0c3613f4204828f256a09cc1d08569005a02c45ac8b8d15a20e14983461b8916515ca8a85010c36) (ReplayFast.packedGroup 6 0x6a4123954303ee511c6af88b68f8b06a41d682470162550c222844b088e07dc09c813b1e4e036406d809d01c6125c02f80088eff04e409d882a89db0b6c960413d89da0892087c10f027916b670590ba88534b449f843a3874e0e8c5b5425f9d4239020f7c1ef01af2b641b14079a40e1f2c3c787c3104a00e42f1808708624c4c05a850b196101de2d58039060a2b4c3e3826e80033d5403c80772172015400090670162039487185bd21920b4c8e790d5006a223a03cc00120ce438c20c91cf21a901de000828d20cd000687190c901ae4034184803d00f242e4072892b0f961e147aa81772436000403b90d9082201442e595fa81af4324871825f01ae3d52086c93b262d035e2d690d521be012c03c90b90162039470993ef02823314087810d049210a486180d705f6486c86c85cb083e459212fcf552192433c18290e300f242e4072921b21b20b3ca3a80792172019c2d690d50096097c0588e1301ee03cc07c928d160116b63bf90d90b5a104c87145ad9eaa1dfc86c80570b5a0394718477f8efe108486f477f80f242e4245944081130c240444001925605dc000407984e602c40728e131eaa00cc8648b3721aa16b403c87870efe208c3e293fb09420c1417d900d01ee03cc07c90cf21863edc11592d72a52438482988112712437203cc05501ca01e420c90e2966f305c3e587851a522cdc8064c17982e108c86f4c178b6634b47db954f08b2439260ac1c500b9000690c8000966f545486f4ae18842510256cc18515b12b7e2108c2e95bb169c20b805712b12b6e05881391cc92b6605893b695af172c033893b0842103256ac9e713720ccc4f4488f80f21df43c391bf111e5214937831129592b4e04291bd0f1a225ca2880b5070639b20c4c1e7031253ea568c225092a4e740ff4583a952160c6bd4acf810e372c9b7935c959b108428446199fd2186419f833d14e52b2e97d924c95933fc483b84c920f512be33784af198912f625e82470a092b1e9518eaa954b03ac4c39262946f189c96943f79832301c7ed8c1707ee3052515c03d0b5637c245acba313de2e3445a8baa939f1b5c7c5417582ea16d4715494d85021732485c27f05b124263c582d8920f097416c828d2a9923a631c82d8917b093410e482b81b63c9a1d8c2ad054e164c2fc83b104591e5eae194048f170afc147473b807251bc28b4007800e4b8a386d45526de39b2359ceeb1ea1193e190828a8c633b3474687768c5f07f476b805c8757487ca0c93d0873b066c974434384e60e8412f948c83270b345274071907a4be202ecadb00e2193c02e936880e3017456e82d5159e24cc4388861260201c456f834315920cc4565407180ba2b7416a8acf073a4c0202ec05d15be064c51b80b10c8601c456794c3073b0cfc5644071859a064c51b80b1139e090c921839d10ee46d44389239158e01c4313924d018e37042df8c6101d50e7602e8adf032628dc05889cf0486450c564405d832628dc05889cf0486490c43e881510e22184321862f1596017456794c306622b2202ec193146e02c44e78243248621c4401886110fa20543178acb074e48e43aa855d00ba14341bb839d071e2b2456693cd15b2149c345869d15ae05641668ac70c4e4934063888306aa1de21cec193146e02c44e78243248621c4430887d102a18bc5658873113a21d442c8ae107561a7456b865b09320e740c98a37016214341bb883d139e18c43638ad9265a109c21a92f915a50eae5708193146e14341bb8763075602c44e78243248621cc44e805d044a1b04318c94d15a90e760c98a37073a1432317c755032628dc02e815f068618bc28687630b823c841ce462f832628dc05886b3139d0d0e0c98a37258201747e786d70daa2b545668ad9143614d445e8e2d15ad064e56d823f06862b843a5863115ba064c4e792430c5e21f416688150d672b3c99b94248c5f2b6c11f863115ba064c4e7924310ee228c8da8871247221f4359834315c21d2c4858907158e189c3178dc08d672b6c1a18ae10e963aac43a88af0e1a2b2c19d86910d651c3656d863115ba064c4e78eab10fa2054a918acf10ee46d44389239047e0c441668ac700e2189c92685bf018e37040379485166e03aa327d3371bf508f63a5823d185918c656d863105aa584a318cac9067a4e321ddc877041a4bda1a1c19315b60d0c567893310fa20543ac89cf0f160eea1a1c2d50326273c56d86e5047e2b743aa958b10e221dc91c91b511460d0c1668ac700e2189ca1485bf1b8249342d194850bca37d43e9434395b6064c4e78ad52b1621d43d48ac905bf053c1998e7a847b08349ef419385a62b6c16b8add159e1e2caca40ffab3a1a0a05bc0c70c4e20aa038caa5158d0176310805d15a201c456f80ff15ba0b5c3198635139e2b4c56380b7146e01d411d91970f2e1e4c3d48859247223a492a85bf15962b5c1399052816f2b6c07f8add0c6a2b1c3198ad305ae273c0388adf00ba2b4431087390ea24df428d887510e222bc91c883d0b7e4cc416a8273082e2b3c98f80b681ff01c456f805d15a2188478a88a710f203fc4e7958b15b503fe0388adf00ba2b442eb8621016228dc1698acf047a0d0c0c9407195b6242403880ff15ba31f416f40ff81fe28dc05889cf00ba2b443958739121218c435f84fd12e22b5c70b8ad28c63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b445e4f93a8c60b142278d9281eb02b414585ed01ea2cba78fcf531a0e05dc7c94deb9e863c7c4ad8deb1ce53c8693f8671815a52e43384e7b94ce175c5324cfb9e660c240144bbb85f60c2480e43eb96ce2d645b28b5b07d62d7a4d8cbab068229620d7c023273a1a140d78442901b02b4a78802319f52016113952c8f8b2e845d1851317491a9e11d9348879f046485642ad815a19f43ad80b12a864c8c27f84fd0f8a1a9c112822d1d421b5c36983cf0a1a0b6454282ad002a578a353c6a726451f1699184ff0162550c18a80ad26460d0c750850d05021f12353c4ff0162550c18ac971092d006e00d850d1fde02b4402869f0cfa4b043379543062a1a9a402d2c1101a541400b801f2a0e19bc00d850d1c8e50ec16d815f15da1a7caa18bbb13624c5c720844f13063fcc6f48e5116fa01745c6880517592eee00d850d1fdd203696082ed0d0e20342da858d0b16006c28680e1266e2bb434f80b12a861ab49df87611362537491084fd29624c5c801480d8036143457680b10cae4efa31bc709059302b45dd401ba582006c16495071ac10b26056801b049e1d8c0af8aed25821a7c1ae8f212bda087416485c105aa113c240851e8037057c57692c10d3e02c400d80e105da3c841cf8fcf1a96550c33e89711cf6125a00dc15f15da4b040588397072a155c123901f0442017c37c80ad0eb61a7caa185c1045e0b2400d863712ea203280fc0ad0cf651fa806c39f01c20e5a801cc7d229d3fce10c81869fdf2bb405893be9fd702b4a5080e329c520ae0568139027607644154fa5857a585a798c233247d2af6aa385d7157937a605682471bd13b7600b82eb12b93a1e05694a6916f040417e88b69c9b2d745b185430a6a01746228b6085cf0d3c1734e31a38a44ac6624da19b423fcc6b5902d1a9e40dc22d844508ae3e9481781d1206536867188d6b1b4240b2718cd6b0b6e40b26b5cf31206a35ac6ba90349b43108c8184d4f9e6240d422c902d1a9e35ae7f9828d203e4bbc8014d4f88b240d46ba902c9a030cf45c64cefa5062d62671c48b1db92a1e18282f9060e3fba1c4ca87071228ea66ec23b2b1a4f62618d14725ca423250ec6572ac51b362de86cc940b47f461841f585e6487c00f8e4d22e502b667780ad0b6e07d2374cd4f0dd102b60fa842301592666348920087430dfc50e41f583ea33ba111c5a527d907d60fa945728cd086e53a80b1140907d610d82231ad633bc8fa9437074234044cc80a728ae07d460a8ce293330e8407b8cdc874303941d089990b4a38c26b5ccef1d0e086c11191f5286e03dc6b5945703ea30546d04fe98cda50d27e6c6f70dfe08ba7e0c4df29793eb67e090371f5a072c82e4f9d838e3e72305c5a90c153f1e20c8e069f833f040e481c51fd53f067e681c722b93ede7db81c9038e3f2a7dbd18322b53e860a895409f1f11ac24395029f17105c02b8fc6801b0f240064e3180aa10647184f57976e1edc5a84f558c4e0ada7a8c59f12be25bc3874ed786220a2a758c5551435393697891f105e534a60bb8a3a95b31c2469441d18b56074249dc93b15b107be49d81ee9b5f16946d7439d8a7a0e722fec5fd2641385e2a08e168d4b0e3c72644f58d4a13d2753c3d71f41080e10192629cff08e4aeb4e7baa8609cc1d0875d2835030e02180c31893078449d8c489803531c60045758b5215d24a0c6f5128139ae49d8f5686c724ec1b14b7f96fe548242bc51910ae503a715c871247221f41d487bb056e05249c14e1bab86341270bc23f26a5384e1d387470d221c92705c3bb27f937eeaa182472ba537d602591b89be32afc2878a8e9b5757fca778fc1038a409a6bbd39b051d354e24985029a5335dc724866f057a4d42658c75b2c11328e30e895f1df517be2f7864098fb0174595960117852a9612193391549268e4d194b698c316bc30f4c35a4d24b44300453f80aa00d42d48cb9083216f440c8e071c62263c66b91bf0c8e08ec8f2948483a3021caa781d10bc61cec29f8e6a9347268c41d407da43e3ac4996807c985b015ca3d943e983339fc85a4c17844208640fb4b3783fa0172126c66d04992a1698b91ad2af62a12193c733199a2a720b3c167064d153e88a9111221a43c42a7910e96034dd4966822c94631ca4398873915a124eea2b8cee8a773a9c29d8bd48d9b475ca4242e58d9a0b949d846a78b3e0a1435348b7899600fc70d40e181c20a940c64679aa86511a12fc1a904bd0eb651892af14410dc6902808728b50a9615282470352038409d877f234649a49328ca2854b091c1d681a901c204ec3bf8371012e026c14f82a527fe354c1c886792bf91dfeaa1896c86e303840d481f10efe0dc23e2c0b105b11dfe09d813901c206a41d682470162550c5768d5319fe036406d8f8f24d24fda1b8d2690fb20dc230dc2d9058b0ae4147425fa97e0dd2070c1a9075a550c162877f058a122405882470352399c1c682d9058a13fc3e284fd03520eb412395430c7e03848d38f2707c246bca23825f1f110b1627f87c509fa06a41d682470162125c3b095f10c36060c09c813b1e4e036424b82c5111f00241ead1cf051d0b1624b81a9075a4c5c67f82c512ea4dfc1ea85f124ca11acacb81f11d223d0c78f8e730052256c03b8e508c3713fc0588497048e223c22b855700123904168861a911f) (ReplayFast.packedGroup 6 0x16f468e83110b1203ec33082e304de38a437f8da484df09bc7808e7084df158c74a94b710761f34acb8dbd007216ac13784e10716472a03fd1b70ac2157464c842d0aba01fc16e8d89163a325c0978c20885b56c403f85630abe15742168c9b1922264cae681ab08ee100c4c0846a885b01fc74782dd156a022c2b1855f0aba326c64889932b9a06aca0681f7043206742d785b51d5e3aa46de842d2a9d067622084d70b2613d4242873d0a12148c24a407f85ba158c2af85610aba16cc0ce85490a66111403f8c9b192232644c995cd0356110426b81f708063f7203fc533156a1074211807f090e32a203fc5b309e201fc35c454985ba115c0ce81b90116367401b84451db21386ad491e728d106760458459088a115c270854907e2071c7868ed92b5220ec41987cd104e067475f91cf083a376c946812f240d0fc62b1855d07e2121c591454989c2115c22284590ac636746d38d912b5220cc413819d1b1a10741f8928d0b6e151c6b985ab2395138667284571a4a071c1f884231a3d0fc62ae8b1c85bb0b7419dc55d174d0b7604582dd0676108474e433b883a17c216ec5630abe157419d8e8f2a2a17c42228457090e32ac65486511a0a541c6318c4b1c5e0b74612433b89c2158c75485bb07e220b43b487870f9a22242a48eaf0b4634240178d7b1b7a0a34a5285db1bee393c19d8b7e8a93138475483f10a92112474a4549905220d4ad444e1aa2a11141fc8829106a475a1fcc3f1033a34aa045c08b1a6a0fe46a884590be235c42228411083a356c6ab8d6d254656aa085c667021654e21fcccdf1ac6022c6b683f91ae232e429f88191a7e1da441283f32b56355c56f8d5a87f3022c69a85af07f2152438386f50e121bf46b39543098a35749c4866d286a13846ab8f51045e35b469f85a50826467400184491ab515261fc85af011634d46b6845d1ace13146ae866d0cfe50d435691c91aad0fe62d783f90a92022c69a938909be355c2ae867f1ada13e42098c968a930fe40458d352712137c6ab855f0aba1b943838d670a92337c953886687f316bc0458d350ac6157c2b08d5d125620643b48825108e12ac75e84ad0b0a15fc3308d45001610ac13193e72a0e0fe46ad85f30d0e1af436b898b1aad24ae0458d351a36515c69d408b9ada46f46b3892b1aae35246a884cb011535262b18cdf08b21114a548d711ab620a441a95aa9257358c8de8d67084224ac26384cb1aba354433684df24ba4d3a495ccdf1ac610849558d51088a16dc22c8d5b1a7635c4ad5883b0f9a24ac6a452ab88324a328ded1bd08ae35428decd6d08ba111c6b88d5b2b56209440c8cb919bd022e20991bd011506762b18561033938366d194571bc1026604c80971c194a9e3b483f292032404ad552a3ab7620ca946c55d192d46762b1856123394a0e2b1855f0aba32bc2a88caaa4c7158ca548ea8a3fb021c2b1855f2b4647f292ac4df08ee32a291fc28d1bed486e8de91829c1b3834ada8e94a4330fc4754520b9d52105c68451fd8abe1574ad351d98abe157468a95bd1a4920c6ad488311b99475ead48ed4a393104c8ec83f0a37b482c1f851b988260fc28dbc4870ac615745d951af8076460e2d483de87e7158c2b08057082a0fca8b9c3090fc945962b194b72b6620ea8b1c8312b55451e03a86a7267a05e28a1c627018e1814303855d0962269c96c802f10e248e4401924d1eaa365ca2a805518b61e240468316800302140438000a1cb154c872512b9ec64b9479e512783520e340fc5111848255e2855c0e11c8d341e68390ab05f6361480c43a193ae0e84503417f80ea08ec43a88770f5246d40bf820d0d4d43c622d8424a1cb35a42814db9956e573c5944bff805612dc6dc4069851201a253ecbff15160cc453e4bff867a0cdc5ff50e1847e490c43a88af0e9e500a2e6d3750b9a3d4286fc2c105b1437611796070b3e18e430050d9875e36927ced0d505b13cee6bd90629e533cec7ce8f2886af06641ab50d58c7a5622867d22506ae066459350c9a39239b211bc23700b9328e0948da0815b02b46514f51815a3d42126c0ad049928c60568a30827b02b409e50c3815a538a214c0ad08512c060568b0081af02b406b4189815a062266dc0ad19b505d6056817481ff02b407f4ad1815a2b4225ec0ad09790c960568324a17702b49874677815a19da7d9c0ad1f6542e605692b0a14b02b4b05507b815a4aaa833c0ad21491aae05686aaa06f02b49d15035815a4c72445c0ad11150d1605683448a3f02b428f44e9815a13a20f2c0ad03c932ee0568cba9fa302b47e84ea1815a3a82600c0ad180140ce056947e836f02b40db5031815a51b20efc0ad03bd40be05692a6a05b02b4a7d45fb815a17ea80fc0ad29313bee0568efa86c302b41b05003815a46ba72ac0ad1ca93c9e0568f269e6b02b479a4ff3815a458a724c0ad1c91392e0568e4a9c4302b47104cff815a33fa4e9c0ad13a5033e05680ce931702b44c54655815a195224ac0ad092925d6056897492df02b44b74961815a2582466c0ad11992236056888c910b02b444247a3815a1e8a3a1c0ad0e851abe05686ae8ce702b4339462b815a18aa2f6c0ad0bd915a6056856891db02b44764565815a1592232c0ad08c908b6056822c845702b41154225815a089210ec0ad04393fbe0569126917b)) (q (ReplayFast.packedGroup 6 0x19b42a8845d088e067404582051b22369c8b295971ae5081603f812f0116071410583d9041e19b42a8845d088e565c2998205033a01fc1eb808b2a021f0c41295a91dbe106468a4205811601fc01d871d0ac6081410887171b92379cac891cb1bc21bbc20c879484170cec336820f0aa2117422381f7033a01fc045871d0ac6082c10287170aba104424383f1194a32bc24f933b095e12dc0e28e811e02375225bc19d00fe022c6c88da70b5256e2257c55d0ac6329465484fb09f22ac433f812b0b6a35ca107c20f0ac615742448bb2886b16bc37e86171316167a107c20f0ac615742458bb2841f07dc03f83d70ac2157410791b7092e10d423585af00ba2f1481784af0a5212dc336870927ba187c34e876312dd12de0ce807f07ae022c73c8d4f1b0647f474144af833a022c0e281cb1b39083e0fb807f07ae1c8c2b1855d17662f445cb89f90e2a10d4a9f846b0c063ef20fbc19d041e12240fb845d03fa12bc6b78580895f157c2ae8bca83ef083c24381b900fe0f5c2af85610aba07dc22385532b62330465b83c1099211e416e8f13190a104c26f8eca85bb022c03f803b09c23b7c76782dd2b6d11e6045807f0076138476a43c1833a022c03f803b09c236420fbc20f090e01fc1eb855f0aba11ac23b843519363b342af820f0aba10d42448cc7090e326c257847708f611e40ce8ab50e461c8438b81f7034a0f043588cc887831a7435e896109ed07de2af820f0916157451984871936067438b81f71c96092c5608c812b2635a462a42e3833a01fc1eb8da7190a12dc7818fc11d96104c789420f8aba158c2af8cab03560674171844703ee092c639940d156207f41bb820f0e2e0f046468c24878315742b18ca50abe32ac0ce940d156204b461242e38abe15742b18cab035601fc1eb931b0aa617cc295419d89ea13c408f807f07ae1c7410582050e2e15742a4866d250a15342e884870916550c0ce82e308d614cc1e0837725ae494c450847d09d21d8c29186ef118a231c3d98815039e0ee4588452384161c5c2ae8b35146a328464343c189e201fc1eb82e308d613d42a4866d250a17442439543033a15341e086b92b96148c02e46b98fb23414341852189fa05021e0c4f50a9213c403f83d70cda4a142e884872a8606742a683c12b961f640a084eb80361a0a1e0c4f50a9213c403f83d705c611ac29085d108fe19b494284eb043a11f427484872a8606742a6855d0a461ae41e08b068d73022c03f803b09c239e2171c5490a9a47ca0cec1130cda154c0d5854b08d616bc1718981234a4684201819c8ba315342a484f100fe0f5c2b1855d195e17442f9d1f308d517462ae8563194a13d438e820b040a1c5c2a98b23093e30922a6c5490cda4a1427a84f100fe0f5c2b1855d0daa154423585af0dfa185caa18efb09ae2eca2a5ce4b0276036a2a4c4f109ea01fc1eb854929a614a4235866b1d59152627a84f1265a022c03f803b0ac6157422e85510aa6148c59483f112262c8c59a84891666138403f83d909ea13c49969507078e3b3c7718e350216199c302884f0f7e174476f452389ea1544299811f0e3a082c10287170aba148c0e787b3118a1bbc5ea452389ea154c2ae8551214113d627a855f0aba158c2438caa89eb157c2ae84f51582158c655811f040a083c1088c9b0916451c51944f58abe15742b18cab0ac23304a1587230e421c5c7168cc909ea13ec64d84890d62331a27ac55d0abe1584660942b09e2022c8f887d91daa3ba471e95a9239a042a278c55d09e2158c5d944f189e210d4a1544f1886a11dc22384af023e01fc2af8205041e08442ae84870916122464d8a33198e13c427b8161228e2b02278c55f0aba326c65b83d70d3a33242eb95d12a1d12be2af85610aba32a421a8cc08947125434144418b5e3c4c20c8d308693541c33791c51c6233141c880e10d050c4e25791c485c719b46c742dd811601fc01d8413243509be4978fb280ff022c03f826f088a116416e84110be20b8c6c88da722ca16dc6b942e38822115c17191d906920c4c2db8ddb23fa37221a4cf0d23fa3b8a189c55f0aba45946bd8ed90f96071c436854a85c716cc20885b707ce005c1718ed91bb6459478642e3898e0b8c1a4866d24fe110426f8313082e34c48b28d1488833b548b28f0286933b3c8b28ef286273b2c8b28eb485c733ac6ea8dcf082e19b493f84df1b850b762088edf1e2645942db8de084df3aa41898e9500fe09bc68487d50f92104420b8d7b1d1e36f423b8c2f1bee5214188834905ba393a137c77306263a5474e826f1d4601fc6848411082e3a3c61792551d320b8cafe8d888627022c1378ea306263abc74e807f0ac652dc8b288371b7a1dcc13894571a12005c6c4841705c63a3c7e08e9886273a741378ea3011616bc2248e952b5220dc32e886b062610b6817949b092a528a189c55f0aba1b94384854d039639c2171c4c72b490b761898e2884df09bc22e8eae84df022c137844705c647d46de426f80fe022c16e8d0904de36f422382e3a2ca3a52137c02f0822158c2ae8ea90b46105c74e8e8f15c2111c6fb8ca504de4a0c4cd8cad1d2a01542de8e250c0a021c2518e9885bb01fc04584471d2a45946de8d091d52105c747847d247e09be2d1802f0ac63a54a5b883b0ef620d42f180870796157c12b8055290a) (ReplayFast.packedGroup 6 0x19ec33e875b0d76125471182dd134a035c12480bd017203c4a3181db20660a3c4ae8ff285bb550c31c40d7850e1be424a86bb1c460ab4385867b134a09241d880d7004e25c4a8a81d7049211ac07988bd064d035eaa182870df2125471189a504920b7433d870b233606ac39f80d70d760ab41d8875b12e20f04009849318010f06385919b034a035c138802b051e019c27b8d528763005442542e3857a5222143c75b050e155c4e7428785c60a1c8f4433b858a51ca143d45705c6550c33d867d0eb60cec1d880b102760a1c37b82250c72258c4d24287aa862c046fd8287051d0ec619d82e31c321d6caa1867d18f60ec42ab92cd0e1e2c048d083c10be2124c248959887832504ac48ce28677155c9ba42e3a8c60a3c07b8e192a8619f400782d90502155c58042dd8442519459040038006384a157c0031c550a96001938084c3000c75b405b8006016a109c00312310846001863a841f000c62d420b80061ee2102c0030f7907de001821283df000c3bc41d580061eea0d9c0030e49067600188868313000c441411b8e021be4112411988961802085ceb11f2e301206bd3f50e162ad204cc24719b60982045c9db12b9022609d8de8808f02c416b8c010ce24a3a007c67d2a86003c22d895f00120a1433e87610cba550c33d8963001e1be437b845b24ae1b5c39884a512be00242e58119008e386436a86e50c86124406080bb00fe02240f0942b03aa33fc6df8969275d0226948944d12b63d0c7998e730bca28aa03fc02927f1011e93486d50dae0b5c06b8e6509224bb416a804716b233bc87f8da11b16431a023d40106d9003e32e87610cfa0b5caa1867b12c608942e0869b0d32011c225860108b62cbc00740478ec2550c4b182250d361974023844b055d011e32e8761012e117c4e790da801f2abc004400b83b60622002cbad13fe01d45344003800601fc002800b08b63a3a005c003000a01fc1088003000a394c762819d0832083c6e1800b1b1a132c4d0400b800600140058e531d8a067420c820f1b86044c99d820f000600146e1807f060a485473a400b80060014762819d041e002c6e14005833a083c03f8005008e003c77e8dd5040a002e03f844b0015003e0238005041e10841058099001e3c24777808b0112046c76f408980fe067473480891b46010c26280350a22240472184412a0e471466282a527cd022e00780471dde00141058f09098a1084946400f8132082c2108047000a0674107807f0832046c0058ed901161184786400b883200d42b1855f0ac2042c26288b919ee2064411881b104a211c3c3876d095a12ac007800b0b0a15fc03d843324de0d0472b411b985e0a3a085cecf011607da04cc20b0842011c002819d041e01fc2b1855f0ac237846e78ddb083207bc2628d730086323c4c88c93192a101423b81b2808f083c023810b1ba9011e107804702163982023c005033a01fc0238fc11dfa106499d830905f60c146cc8e3d242e3a02023c005033a044c08e804727f64cec3e484190ffe3bf46d18e431a16046c0bb8cf11c09011e18482fb1af900161078005008e082c75180991d32042e685828e813300140238ea9033a083c6de85a71c9e0b746c48099022238a417d810b28f255a204cc005008e3624727820f1b7a01fc04c8305242a39c204cc005008e362403f80431d5206741078dbd2ad21f0c412809919e50b7618481770206131ca1e411b8416108433684df1f82495425d801f02364bcc922840c808f01fc023841f269d067667e819d1a56169410780031a3e343c675820b1a4a0b743e588211a3649ec2658d191fd2339216ec07f27f6128417d830519ca33d490b8d028423117c75f419d800601fc687819d1a11083ea31807e83df132497088b8833b16cc20e8d2c8117458c6d4400583de3a72001c003000a104c20a8d2a800b07bc9054003800a07bc0458e99033a3b3c0fb85a900060fcc68c41f780fe1184779419d889601fa045c08b03de01fc230844b1d5e3a54ad58833104e4862045c1f70cda022c2d285bb23721da44448e3f0d09022e0ce88290ed220d440c8ce71c1a158c2af8ed30aee16a4215808b00fe112c77141f78b4216d41fc807f0ed2000c40c8ce7089637220f7c45b00fd001603f845b000a07dc0f78d8883ef07dc002820f2b4907de002807f03de07dc263845f1d45082e22f807e83df001474e849907d201fc0f7820b0216083e424882724c63422105c55f0ac2157471487d92a0e5014a0c8cc083ef01fc22d8d88800b01fc00284c503ee081622f8ef883ef001426284c9040a0fcc3b48819197201fc0fb81ef1e1107de0fb807e840b01fc67281ef1a4907de22f8d9c800b001440c8769033900162af856103ee12b425580050af20f8a0fbc849104e06761f991b91a55022e230807f8aba157c5e5855d177a083c22e8447033a01fc04584b71b461064672408b8116081410785510ac21574095812f0d0630cc7168a8081170814107844703ee022c03f803b0aba2ca41e084e109923b3a102c20f08ba111c0fb85610aba12641028b3107e22ca417182dd08f10816336820f0aa211742238533011601fc01d87230e3a1c5c2ae82052b7e32fc2448cbd187e082c0e286ef1186228c10889011062169432442119cf23c046e4420b833a022c03f803b1b2224046d34205841e))) (q (q (ReplayFast.packedGroup 6 0x38247738263084a262c2cf81f511a218020b1c67d00d2058a0b2c0510e12124c1d741638cde059434240518cde014433e816300d2059634f914482c7014433e80270e161be4034866f0e021f6470482f3243e0eac7738017003e3ecc1f3816300ba508482287c482c7014433e870b0df21c2433782f3002e0f9c1388701003e01a490f8e091dce3ecc3ec802701620c9c02e81a502c50146034870b0e021c243378051285a0bcc1d5838f00461a149ce85b32a3e02c4193846b25ba233c0b280fe80a3014408d832127ce0a6e2da828e834b3f4c5849045038e01720b1cba1174e150c8b892e5215d01463848163075e0c9c0a1805100d219bc763870b097e051c0d282f50046233c23541a58e720d6c1c7865721be0b6498f863f150a05041f59421208a22d20b1c16300d20b4c058866f0d0a16cc318416380a2042e23e951680a301a438587010df219bc35491f11a0a046c08e8c0513164e7426086510906014416b82cf0c810146354811b00d234148f88c050e1619bc08e84c10ca2120c37c87011e6a1c2408588d300a2510434285b5273a349c1938a1d23320ac4a108fa9201e401c14d8ff880d301a40d2866f1d8e03e4079821d0646124c0b580b1275e141a065cf8729023e0a034c709075e0c9c0d2866f1d8e1c2c034846b002a005c06592cf0576006c151811b0d520c84a5e814702c646b467142bb8cde1c240348017259e050c0a080cb064e0ebc38086f904c6013c2da91f5120e4e9c56842a38e72195c86f931e835f274c19341a58cde0bcc0d280f901e640c20d2c66f05e6005c3848069875e0c9c337870b0dca11ac0d2858d0cfa16d4034942d05e60eac1ad838f00464b7422184871bd65122034c1a50cfa0ebc193870b08d619bc76380691ab2121c23b8a1b2bd101a60d285b500d20a8c08d40698e160c9c1d7846b034a06bc175835b0cfa19bc76386f904c61ce415d84910842544406c83c1028e10f49818bff09c601a21e0ce4529ed06be38587010cde0bd4a2e81ae8577195c24b41a5875e0c9c385846b0e021be4337826307820aec9f3869f0b8217ec31c89630a3e06921e0c3af064e1c2c235866f0e021be413182f30756008c4678ad0875f19bc1d782f5002e3b6c380866f075e0bc437c85b30782170434243c1878219bc1d782f5002e0bc42d987010286098c31c84d7101a0f9c3428aa71a96094a1ecd07d226e44ec7df81d122590f0633783af05ea005c1ec43af875e005c1e083d98b6612441f343d3851e0b44b0343c186b616cc37c82630782046c0ff84450c010f06337838f0b66098c47443af871e16cc3378263075e23a433782f306b616cc131811b088a477a1d7c66f05e616cc38086f904c6258c2e0939d075d0c9e193838f067619bc0a18e6505e64efc1e9433b8676195c08d433b8286399433782f306420cbe22d8008864f19bc0a18e6505e906be0118443292a16340d742bb89ae10dc1d74163a73a110a0a1c143072219bc385945d05ea008c0b188cf05e20aec08d41a584e20a3a0b1c66f02860e4417882f502c6007c0118393034a40b4193811b065a0b049d3848901c50c9e0a183910cde0bd417882bb802e09c4151c321051d078e15d82a6834b050c337870b004e4de20a1c0270cde050c2d981e3180a0bd417881a50546155c0b19375065a4efc8ab8491091246cc31842a384964a020d2c66f03c60bd40d29507048e155c0fc42878dae155ca0b41e38dae4dfc0a185b51c320b1414782d9161e1d7419086570449062e0638aa48287009c9f341198e0e1bf437a87090b5e011c112865508c207f408c866f2a0e0b749b3927905b10466013804702321c24383846103fa46940f182870316050a143c7092a8616bc37a86fd0e0e19b428492851116566c7a8418b804e1bd437e8047059e089432a848b2171050e37a86fd008e1c2432a81430315078e38486f50dfa011c11286550b5e124c0c582dd0cda19bc0a1418b88d20b620a1cc450dea1bf402382250e1216bc32a8fa527d21c1c23081fd2342469408c80270dca06e4160863f2afa31ec54e82cd14ea11648ab854f235655d208cc4610dea1bf402382250caa035c16087090e0e57f40fe40d781622692023c6690b5e1a14013c67d004e1bd4aa180470c2a1a6432a40478eb6009c37a80472a8602f62778224808f009c38495430dea1c1c33d867d0eb60b744b889a50e720b748529543111602c412480bf23d2508c8d281431dda52840d5832f0926012c0238ecd05a651349fc40b9aa86258a013c67d0cf6009c39c80b92289009e05e80b9050e1c2c37c839306ee19f43ad811b0b821a7434d80270316035c8e782710026005ca5e846b11a23ecc766944d23562c0a06bc2870df219f408d875b0b820e4406b828f2a861a6419d860081af02e414386f90cfa046c3ad802707221704a16869d07260ddc4a486992c36111421d95771a0e035a013c75b0b820e449b281e303ae009c09d877f2a861a641478ff3054610fc300402781e21a7463d888d004e03cc23d878b01c5009e34e8027111a1a64113860105761e8a078c013003a1dfca5040d796ae2d8c72692ae817b0a1c37c867d0cf602f416e811b2a861a64a3182c5023102f614381db03ce518c37c875b017a17047f9828e817b0a1c1c9867b0cfa03dcaa1896305b102e614386f90722) (ReplayFast.packedGroup 6 0xc2417e906c88e301240c6446f8a1a235c3414439892e10e4242441d8cde01443434205840a1fac15a43f18c3a550c37e8709090e11241f8841d09ae121410c83c2883b118438481190e0e19ec334866d2aba235c0a0862e87e31124a3540cf8ce6033a1ecc6f509490f560098d7687a32a3c1678df10c4a189c5a1427987e22aa212ac509001908a60a085e701d1070ea10814101d1054e34a958a801b3dac89c8153001a42f4146907d03864b941e8911e82a7003485e828d20fa00cc11481c322761ddc20b841902a644a488f912d288234b423689a31f7d08a6114912d001a42f41468411088a5712114c1c32276178c1e585a3001a42f4146907d04aa00cc1149129084a16ec22d8fbf1af6021c3e183d910fd08a6208841d2b89070e0e1800d23f1070e22c911f08325712006c273051e08a4006913b04f20f54114800d227651847df8e5d0386117489b43d58452003489d841904f3116488f4229a25a08a4224913a845344b4114920c801b178c0064229805e44b40a9822904f220648c1921084f344b42de91bf298a0ac490883c7199e0f52114c02f1cba1614114911f1c0e191413c43d5962e432a114c4452259054e20c9210801b0f2c2d185bd00aa095c72e83d50b121efc440878d106a225c41087d10c1a32e41148645223e116c7df802f010e0034a5b94690eea532cad080c908ea08d40cd815303aa21121eac5a308de19143068899104232e41ea446f9cba09e41ead11f04e60f5213cc5bd0832335c10983c4801b168c12b84171cba00bc0438279095e0344316800d07b222244499483042618421ecc66100ae0f243b488250ece161ca1f95a101f644cc26984c284271a3436187470312380a006c087005e168c12b85bb00ae105c1e4800d0b1247bc44093b324121df43c488350fa21d1c331939928d25684114823b032a1b1c1094279810e12bc2378471005e095c2dd80570792168c2ec94c5257e09e432387d70fa646fc3e881550f0a1e3c41c889711122204331939928d2568430894830d2612a411d81950d8e135442b43d188ae111422d83d881ab03541e8911c89d3111421244e380823caa270c03f007a3a2a260ca7501d112de59c8b6313ce37045b244ad93ca27e451b89fa89572ad494344839bb207f202cc0592a9d0c66112835f0e850bde2f6828e85c340bc37e867308690a964c58424842314ec88d8bbc820f16ac39d40e9854a03a422b902081d303a4815845d054903a607484c11f4503a67979029007616a41e38d7f083232e4972881910463fc48df8787095a0a3407480e72002095c2de8fc700aa5214a628cd700f6053c34882b104220a4458b924d20461fa43f680870fee07dc3b3810706310846814841925ca3fc414690010b7a335c65c8819237e5214348803b1f8e191432385a9103a225c411879123aa0a9429990090bca021414e88db042239b2152cf2f054a40ac2608fa30906408401d82f7205212dc8c1881b0eda20648df85a9078e47d414684ad2002039412b85bd290a53142ed82b10d5a0b6413880170d060b843528af920110a9681482f70892408c797860309823e8c2419021204e35fc25b84ab0387021c65c88230f22070c40c8825237e169401d85bd00aa3f1c3e79485103e335c4c7874f01ce053c3488627054a13542f484308907120c2db82f785ee40847f884e120510bde2608fa31fe2409c22c902b03a2111481142e1862247542f2945110fe0d3c170866105ee404a260c461098240a47f8845b204213866ba8f2e8983116c810902b20520a34800853f1e5d12de20c8f2e895f4014a5444ad851a1f3c80044ab851a4002252c6fd0449127e12591268907108c81244798372579a1f9c11b24890fc61f883f31481002e764800a88830cc4529443f82a24a6a21dcc1115360ccc61d4433804e3864a0f442ba39e47d2023c04726e9104e14695f2880b1bdc37f822482cf0a0c0b343f3825604bc53c43f1825604b4578432f9f9a39020a3c52d028e390436e42bb809619bc8e2855715f5094e5e89305173103d619e8b648187030405d83f28127090478840638e2619b482c400f88b6003c004405f80be024a007c45b23ea0b5432b82d10cbe0cbc24882d72a86003c3398f9301ea49a47668e1f1c42004c00e801f00c6017c59792710186483cab9944d0ff903d600782d105ae550c35d825307e20aec94a86651c8203d21f8c4910d76094c00782d105ae0fc45978e410515094e16a865705a21244244832f0cbe0b5c434801b0126140c1f8940504a60d121fccb591a0229621f9cedd00550fc632b80bb0182122422d85090a06159419780090b22003caa18dbf12a60fc48168e270cea01fc2318eb328990fc616b805f057e024a197c4910912510419743e3806655421e0c2472a910ebe982899687572674306432789ee11fc40242f592fe25d2171c27f0e590aee0c181850d5e550c49d80c300be25a2131c9b116b107d67918f911e8e3e640e88f9483c70b8c3a1802303c640c20d7ca1b135106963d7820a82cb04a41c28da080d337445c840518cde058c0b2805100d210940d286850b6a4e74147827d0642287408d41a58e161c240b1939d02ca0144034866f1d8e38240d7866f05e6008c1d5842525ba11aa0b1c66f0e0201a4028816502c61be4384867d285a0d6c179801f243e)) (q (ReplayFast.packedGroup 6 0x2f4421f8bd71d5621c491c88e1173215dc4fd823f062a38645ec85e9177e52742b78b750d161c7c0b5832d255209cc1a145e9887e2f5c1a08b648aef15dc1698b988aef2f4421f88e117ad10fe21f82d301eb2e6407a930117a110fe21f8ba913f601d45e883150aee4c0411e8b991c322f622bbc43f17a22ea418a816f08662f640368b64887f2cb43ad876317b210f65cc8253070e2d921a1c5bf16990c565e88bbf00ba0c545ec8e1710ea1ea442a8b6526e601b416f93b917ae2ea45ba849909f247c218acb6500ba10f421f833316ea414c142805d17a22efc41f8b9905a60d045eb875f2a862cb418a8342887f05bc0e1443d97a204a411986a90d3a2dd45eb8e9323c910e65cc858716c90fde1de82d887df0b345a243af8d321afa1cecae3168907e6044824703f10bd62df9329056907ee486820d134d07761ce8719087d076637b8558827702c410a821f1cd64a5209cd54305e903c604482472522077473340dd81121cda04cce371e0902260448e1901321a0a06cc667186d026604482d5027204ec12380b12a86143404c84ff075d0266044801b0a1a0b3412384ad03b1022609c808901ba026412380270162038409d92d1072e036491a925b01e2515c162954312da12b416883ef102e1094878845703f50fbe542843885c70b8c72843afa3fe2212171cf43060a00a20ecc1d70bda57f206ec089004e037407082471c8e006c1cb93c71c82515c14785ed03b206ac10890fe81bb0ebc044802716d1026609c813b030613fc27e82e301ba026454243af827204ec1f78183075e0fdc1718d1101330a3c653809887ef10f45b1874b037202c41fb93051826281c7ed896517ba306c2a0914329690fde1d7843d01120fbc27e84ff0dca038409c813b048e1d843a192c11c820fdc2c683e70aee0e5c7288c0e87ef1d8424a85f10ce6002437181ab0bd90ebe21e808907de13f427f818316c61b940708139089e541c72094bd258217a41fb8633075d17a6ac180dc87ef1ccc05895430c824c144158c13199a0fda21ec6e5215602221f7cb630dca022407080b124d20fbc723843d0d924abc603443d8e961bbc4628879087a3f6c96d443d918e205412283b887df04ec123853307de10f43bf45d9a4b617b22a5c38726090a0e2d1898e81bf11dc23540898d06550c06f815f0bb20a0c2a580888bb302c40a192a48a9702c409c813b01b2037c8d185d9027204ecaa181b10a020a0c4bf907b0a964dfc4ca40df827204ec05895430bd2174428085f3051e10ac06f854b092d037e280954312fe037c24b45f38a02060c17194750be607640eb81ab008e50acaae45f3a8ea060c12395431e4e33fc2f689690b16164c2ca809d0e7a4c6c94745e9816217440c19457051e1764171d54305c5176624882d88ba3375c00640ddaa860374396459f86ee4fdc707458983aa21f22c3c38500b913c6278939c89870dfc26144af814e12ba1acc38b06b1033e37e80ce87c716ac901415d82ba061a01ac0351f8d0e4634d86be864b0ae4192428787220a1a01bcea7006d050e08c8142808301041f14581a03e167a056c617015909761e48c2c82eb09740ba457f836a25ea1a2c3451fdd0936113824c86470c8c10e457d8afa416c82084c520a915f68b784cb231915de98b80088acb27f419a89e88ac701d4ae3820d19b91586166828a8abf0c241828d6a8abb311c6358331183d153606385368a931a5496c4537ab1614dc438453f818e1d5ca128537101514ee3c98537a472334c7aa452b9dca524c541833f158914a62948c4318360cd4644452998b2300a291c6731d591446a7a8cba817b1d6c05e44f5804e0512012c025172d13c60a08027089d12b62c585950d364512216c0b102820924861440f8cda458201bd4871f6200dc7fa440b8b76088a15bc40b09f2103a13dd053140a50520bfc3c7006e1dbc3b887670f1a1e8440c80af026601d44a140ef8b6240bc304870929361252039c5af085901b63a5823f09de01b4481817f00ba0b4c16682d5095a27ec2eb807280db13bc3a5816f066601b41698ad526fa21dc8da86a7059a031c59d406d89de0b4c277806d00ba0d04077807393fa1d8caf889eb070227ca036c74b1d1221cc3d78871247213bc1a080ef059a0ccc11f838b02520d6477f8545120a15c4487812500e601b4104819709e227f446e88df13ca27dc4f587630d3e1dd491087d70fc2188415b82b504f615f48be44f185a613ba077c4ef0e9601d49be80ef120a21c443b80a700ba200c8da86a70412083406390e9023e0bf41838be128260b3459e44ef8e961b940b784ef00ea3b049be80ef02fe146c4828877014e507c19e8b8f00ba46d45b586a70d3e083406390e9167e047c31f8e5904fa55b49fa94fd2ac113be3a5823f09de0ccc19e8b6b13da13c4921887124720b3c59f84f509162e3a27ace63299e09cc9c544ef89de57e411f924310e220f4aca890300ba1d2c372841109ea2e5429b93271dea4b545c98b6b0916570c6b444f58356154c4d79423023e0e5ca0e87150ca2083499f8b8e89df13bc278cb9905ae27b2277d3c509dd05fe0bf937c89df27cc16b8bbe89ab2f045de8b5d16e2238c52e44c383324f2a257c11f0a66071c59b44a983a242421a4cda10e820c24a7742bb85760d22252c6bd0dfe19fa23acda12352) (q (ReplayFast.packedGroup 6 0x19566c093f9157a2e5caa286b71b01193633995968c9315049ab8e16883f107c0c0463ba4462d8a31cc44f1bda5602319c65f0ec918c6b03828e8c3f10dc24243378c3e2bbc51d833715d5187e30f8a3f066228f230fc33d06662bf229fca77137a29ac29f8a828c2b0bec80c45f38282094a2f4c9710459177ea6b812b025a2bda2edc08915b63c622c4c0890f6915de33d82dd045915be120824513f1138637f868281ab035407444798c4a48cc98c43ef89c23fd209ac1351e9d0abe4b8811a832f1b342df416393e611e452e856f008e05045de819715e6562c4389239284203a41998aff059a058c5a2419788f215bc52e843d13e60abc5de81412842011c1f780e90eaa297435683a90c4e031c69b87ed114e16fc92681630c9a374c7d085e50b4616f42bb8df9228e065c0cc829d0bb61db43ee4577989a0ccc61341638c4e1d8c2df82732bea558410b83c302c60d5ea089560855f15bc23c814113e6297421e8047055e2ca4615812901d20ccc62891db20a60b3464b8273168a01d43cd42af8ade01741668b45055e15bc23c814113e629740238b5d025236841bf893d127e054c5c042af93e611e452e856f087a0abc1c78b5d178601b48ed8ba0855f050402e8377008e1a743b185772362118c8fb84f92b860b6cac5887110062e040cc83570d821c6c112863f168a031c157457796ba2dc452e8129066603a22b7c9f308f215bc5de80471c4e0e341c987550822297411d86ad059a476c5a283a90c4e031ca5a8dc12b16168c5e18b81177221c443b86c9247206248da85bf0d2e1b34076456f977a011c013950d08f2297411d82cd168a2e84063807524f911e6023847901c23864a8689f317862e045de86c904860b345a286270756006c5b883a709fa47ec5dc88710d2e062223cc05d08f2011c00d82cd168a0ea45e1856f276a2ef43aa823916e227cc5dc8b81018e05649be81990b1111e65de80470a1a0b345a2847904721514313850d06ee24f449f89f3018e239c96c84b1134e18144388873015202ac5ae92390f5e049609282f488f31b9423c4575828210fa2b7c4fd285d0eee1218e89077643a22aac8eb1575153e044928687630ec47f5454795ee2bcc29a8af48a6302248e245138bbe02246fa418189be060226dc5bd044508068c890af04023f8a259c9250dae4cda238c6e50d0510fe1c58ca2887b39fc9e4922a887302244d640a38d3e4a2204dc09b0146121220ad25b200510261a0800c875f1d8c1d74407880e3d747af4407882a106488343ab81120632144c5b519850076009801d051225ca1accb6f2c3a2ed21a1cb5716ce55c45b1432da1a23f24847915d21fe491a18acef10019094e73b911284130b04a3a4207a55e1bc463a87f9191507e61b994450a610696281800c8303101c20485952b5905e6238939a82c336ac2a741578112051207ad2372571011e5df8bd101ea1d440ab8a65047e011c5e3932b16c903d60238bc702ae29945e8815117ae03d40b0805d02f22f640c08b87071e06942998551177e2f340cd8711254221d4438885910c207720d2c05d02ae29940238bc70cf62efc71c8141136612ec2898bcc83032d945eb816100ba06641d280f5008e2f1c0ab8a6517a208fc0a8837f05a60b344fd8b4d177e031c2a181a50fbd05e65eb816100ba03d45e88c0d16ca2e1c0238bc702ae29949e988730f5e21c491c88750f5215143b1823f02a225444a7812906b20e2c48193d502f206045e68125066608240cb802f0dc22dd42e082d3059a18844fd8b4d056a0bd42f286f282c303d43b181612be22e1a0b0c15714ca2f440fc8bd902c21b246f78bbe83f3386407a416181ea0ddc71340f582ae03d45324157977e011c5e3815700ba02241238bd102c22e64129893306ee21d442c81f917b24a442aa8bcd024647ac5ba41f9887a05865df815700ba2f440b0838d07262d945c3838117b105860238bc7177e055c02e8bd1016227ec2868bd70d1e379443a887110b221840b08553179a07e42ab8bd883f3126c2a0820682c314345eb8bd101122efc0238bc7093e07e45c381ab11922f320abc15717b202c44fd8235177e2f442a1856d10e61ebc0b0824f16ca527caf08b8682c306e421c825282af02c44fd823502de011c5e38951129e2f449e9887510ee21f442c91b5102a35945cc831517ae0584106815902aa055c4c380ed16ea02ac0549227155a1daa18ad3d310fa20546b28b9910ee46d4439889d0f5e21d442a88590e96011c5e38bbf0a8e02c44fd8235003614345ba837716ca4c940978ebb0fbe23d498a84d10d8a08240558575082a03b20b0c047178e2efc5e8897d179a1a3c26d8c0d093215fc5c3404797a22efc023805d0a8605845cc86ed062a2f5c19f8b64862b0c54532801b16ea0cc45b24161865a058418a8a6506860ab45eb434382c20c545328b650a8602c44fd82430db221cc3d7949f2bda2e1a196c68b0d521a745ba8bd70db221d44578b65066a4802023c1610aae05840238e19062a29940b080d7173239141568b7517ae0ce4980404782c2011c1bb839304a505865ec81610a822efa0b0cbbf17b2058402e831514ca02c44fd84d316ca1d2c121857310e622743d7887510aa0e2c75d812f2772049437993950d861b1442984b30b520eaa0b0c31514ca02240b09286862b) (ReplayFast.packedGroup 6 0x2c62f8818d09fa02c42db9408816305340588497088a357c2db92c1234e1214395873302964d3a0a6c547266a05349cf94be829b4cd4058954309fa13fc2db8497088a16cc33784d72579052e00986308227052c0a68774821f140400640f98d22067207bc001296e4f8490240f3a54a558445840b384f2368203fc013021d00861cc8e471b4100668ab84f2800303e407980210162080421981690916124c05982d305ae0b3c000930506ee2494259807f0eb619ec24a8503003240dc1e785f9296501fe2c3939080030b3c07b8169016601fc000811308d62c5c982802101620804219848b09260b4c0008377124a33bc93088d5079d044e01080b1040210cc0b4848b092602cc16980010a664abc2c38cef14a2524c3ad942f02250806059930102d107d60a0820701d105a624980b103ea140c16981690916008416b80270282080410380e9157e570c4ca905323ee35a4708805129c1081e2ef8db88403124c0fa80b100420b4c0b480270282531c3ad82251d4212cc0ffd4211b4107d601080b105a605a4a17800d157e1a7c9d74169a752095209ac507001902ce1698b9705a602c452b82d301662d5a05fc70f09663682059c2d305ae011c3aa80b316d60ccc0a79327283902ce16b8047047e008416980b1017e490c43a887110e6215491c883d0f5e0b3c59f862725a602cc013822881672cfc356892d0866017433e867b02522e442a184d1033e2dec36b80b309ae2e3c0b48abb26d625aca1c40bf86220b5c023823f05a602c4a0f8b9b157a2e3424782cf047e2e3c7558871107a48e455e8b3f02d2398c87085dc8167507c1998fcf16d5008601082d3016207fc05f8a5114d20e1c05940bf816200840ff81f5026a092416980012386124c24580bf07f2570c98283771c8e49d48728ecc83ff0b4c05881fe826b008416980b1026a07fe5ab8b9714ae2e7424984ef07f104d60588021026a07d65b1833d14c504d6169808fa66e4c12010c08f0a66124c1698021266e07d405882d7008e017494b813510ca1d5c45d8a62826b2e5c09a8b9c811f124c1698021266e07d4058808f00ba4a5c5cb8b9d0a8a04d2047c00100fe03dc235842705a602c40108c69266e0ed4409884309164c145d9936b059e2d2a010c1f505a602c401089af042254f41039384804303cc07b807f0002047c010846b03fe0792010c49304020b4c9838427023e0b5c023848b040206e407980f703ea0b4c00080b1270a4a7c010806d0e9208340a48b97176605f423c8d47011d081e09680e8840303e407980f705a60ddc72392cb07c2047c0ffc14905a602c401041f585a64bd20e9cb9d067a29a209ac4ef2a95039614f90ba80ff0b24aa186170c3a122c07280f901e60b4c2498603000202c421485030dea046433d843500320f4403f40e5892602c4284800d00020b5c34185af0e121bd437e939d2a8609440ff8e8d059e3f4476640d3a35e229478d40b3816252ea052cf711ec604d478d408fa21a3eec07280b31971016606980a48003000402580f30859000687b80008033570c0b5852504390006167800103ea115c22d84450916124c05882d70b664d3c009801700321424281828f0d7a5104743802700ba070c02c82851ad214946ca4059aa52537c5438ea10691000622d8f1703ea074c22b84450916124c05880e5011e03cc07c82cf0b664d3c20e8013002a1424a638503051e1ab435e84d323ee510431890bb29be1be41a2913d04223c94478800100b1023e22d845703fa07d40e9844508b2122c24980b101ca03cc07c85090a061ab435e84d3051e51040478c7d259a0d14726408f83fa3c5c8a78f2511e23054047904c83eb00341698337040e0b3c07c80f3066e074c22b845b088a1164245849301ca49a42f890f7051e510478b86ad03ea556c1008351043e2ad47c5852f1fe646443ad9134840351041468f170c5e07d41a8955b06c23e2c10091851fca074485843519fb245e48bd81d121450cde19b869f0926122c70d84930be202c49d782d308ae116c33f862e866f0b4c058941e840f02c453a41d383a6116c2228459092602c407285b70a1242cc8c991871fce169c6d941d38d5e115c22d84590916124c058835105a617c410392d124d210cc3ad942f1f9e18aca2681d3066d0d46241835101620f9407980f92186081a241c6af08ae11142458493016210cc28183d12b86118c3288d6887a302c41698c6905ae0f421a8c4932b82081e1698351040d0e6ea5a87f917d10d4622d84570905081e02e82d3016231a4357845708b6111422c848b05ae3ca47d68377059e0e6c3288351260a320c103905d0e3605dc2878aa286a3116c22b84591e520b4c35780b106a255ac33a8aa086a3115c22d84591f5a0ddc24982d706a232749a08bf686a3115c22d84591f5a0ddc16986af0916124c0e995c318ae4d041a88bf88ceb05dc82e41d39fbe3ca433a81c703a51abe22b845b088a116424985f101ca3dc48988fc5227e03a4043802f038e02bc3c787cb1ee216dc349d1411af6420a33fc483073d19d68ca8417230119c63ab95271735044e76692690c5500960898f2080430b5c0239385004200921ddc07507750aee02582ba8ccf0224219416385a6058a298c5311989151e0258530839307242a3466581c210ca330d55f00b9197e97c884125b1))))) (q (q (q (ReplayFast.packedGroup 6 0x451143b18002289a1ccc00113b90e1e0008a0e86d700044e4435180022892137d33709661c3a114c12b0dd107d611486ed03e904f62c9840d0c3d007e00f8f73027a11647c0413d803e3dcc09e8ced1ef504f600f8f73088a3ddc09e8f1d04de3df40e88f3e84df007c22b8f7281ef05bc2f940a3809214c200fcf7b06d636847b080f71e7e550c2da801f16ba0bf48dd8a311eb2005c33795292a0a0a2434280a30cca0ab4a10401f81ee3cfc2da813d1e3a12bc7be803b007e16941eb835109923e047bc84a5003e3b4c4118791088e3ddc043946903720e1a00fc4111ca23f0426f801f04dd0e1e2f18819103a209444b84311b96142ca7f436b81ee515c79f4351899611747be433b88420b5e000849682f740bc56c843481ef0f5c09e8f1d007e0b5c3e587cd10424b9461f8e512a3a05ec7be845d088e3e0407b8f7682f704f478e8811099636847f48f78827b04f4a318f3e827b0cec7b0817b08be116c7be8f732a3a04f461f8fe9098a3de21a2c0010c350cee22d92e51ee50cde066804686030f1c91e91ae82f73dd422d817a85af169c6bd85171e3904f66d083090fca116c7b940619ef60f5ca8e816f0b46263c02a90bf051a0f5ca8e8c30801f1244244845b0856003c0309441051d018621580cd0dca197432182e31e8609a4739400f8cba195c215845b019a1d7424482d10dca0b5c19d811b0df2003c05d81ed03ce076c180862b00c204f2180c65d0c863d0c73982871e660c0c134400f8df20b5c3ae8b2f1e6a003a143c407220a440c20b8f5a801f003c16b8b2f085603343ae82d11d9a1404354863084bb382c755410782be153a066c42b05a2033412e83b3289e041c1bb92c6820f09741438107014e033412e82d713de2eac1808b40820f033412e83b3289e19743218107050e3eec83a9119256e4312143cb5907661974ab98cef06f20a1c5be4107962e041c12e83b319de0334a27865d0c863eec83a91191b62443a083c0cd020e4e74154410783722c5c066825d0766513c32e82872ae63eec83a9119020e443a180c7531bc50ade9569352819b033416a8e908167050405940cd819a097616a8b8c819b0b5401380cd056e2c7458c8b1b0a6a097495742b785aa009c066825d174e546c957425d804e33ba066c65d05a21b542a8867d282e10740668394839f1d8c27e8ddc82af050c9f4413394fa297461e8333182504462e1956680cf019c2e582b68207022494840af91ae513a008d08d0022116c7d74011aa2a116484984452112178c04383cb08ae423c2118f3f005e029c6d081fd0e82055c088908b0f121e7c0818d23098e02bc099883b00ea01ac488801082af424c8448faf039e055c01f41cf86023ebc8448087005e20cc41a882704ba040483684bf09a6137c0e790868603015402b90611a7a421a12ed08907961dbc12b825b20c241b469e84bf210e134c0e7d43f007d055e2f180870796168c01794b72b4211b4285841f1436421c83680570b76096c080877504ba1efc26984b88223178c04383cb005e209469194b72b42422c236850b083e286c843906d00ae096ca9240798ca217f492093ba807f445c8ac830122b6055c08891490072368401f84cb1156208c3d285a9039e3edc45b910103fa01e47e585b50cde0d14928813322aa03ec7e094bd0d0a22845224301839e3f2c0ab80391b4204448a4803f088e454c043833711562064411881d104a1e9444b95a10a160c041a28133037215643728dca868b00e46d081771efd0c0608181010602455219bc0391b4204448a481cf1f96111c8a9808702ae00fc07b879128d2049c03c80391b4204448a4803f078e0a348608f7f04ae015400840f78b52208c41d889b235e104407b4079839e3f2c0ab8111229200e46d0909106121f948ad844700f2454a0e7c45f22b6518c01c8da10222452426581ce82af45648af865d007236840889149007e000422e844908c2456c8a98fcb1f6e07f42658157066e125c2368f7f1ca205dc1a287a5026603ec0818fc122a90d1604388231076501c6e641cf8222452401c81cf1b410cde58f89d90c96229c43c958b1639055e22e80391b42456c0889149007e104421083dd1efe4544411817707b50446088845922bd044622d845722b645642118fcb088a454c2db84a88073515c84881570072180c32e83370a66044488082fb0c76011a19bc459229230fc19b92e482af117c0ab845b2291055e1eb9091187e055c19bc3ed2a3a3fa472841cf979e42420abd2e52121044608881cf0092055caf541cf90a2512c01ccfcb023e42448af8039088a452461f92e51ca254742238fe907d900e6aa787c7112e1f2c3c787c3104a16ac01c915303a2021c2f194cb28d252dc90286112b4208d40cd8625039e1ec48e3432d899630fa180ca1b22010b4e5cb8b9b1da22e420f1c35b03c50b3e0288682853f334c3db4175a73a05d212ac6c91a4108161d4820484a305ac2a74249811212aa106cf8d22fe10648b3420185a251d20b4c2c121490536282800c829711d454380e906160c04835414781120ec206ec04b0162091c8e292c1030a093c10a845728ae12b493492d1088a116c22c85b32a86144c0a388d300964714147828b05620b141b586010f6a24946589135065902c605887370296012c05880dd0ad1052e05884ff0801) (ReplayFast.packedGroup 6 0x466a0f91eb1bad03be32e82d7051a4e6c00a85b1017a1974210811905b24fac077813503f2085410f928107864dec1374135a736005ca824119817a108422e939b002e54149cd80170b62046409a866f05b904d61468135059a4e6c00b94e728c216c41658da50442305c14d81f8826b1ca4395956d059609bc110870324ed04662d8865d0bea3a6c15e83690dfa1cb2077c0bd0cba03ba067c18b023201ce32e902f0b5e02f403987210dfa05a40674119882202f432e85af08b240bc230845d089201cc079872102321bf438483d91f4a0a3c6bb836f28ae005c0168135124a0b342f790670b721ab427c8163297a15f4111950900b904d605e80730b5e1c841ec86210e12046437284590cba180c6d0813509fe13ec46b94bd02c251f410d958f0a52362c47341358cba180c103867f11b22ae203fc28b00fe17b2084d25b0b1102f631b80af0b5e02f432e815702121d7c30b9281042e0b343d681350b2a3924336901f0dfe0fc4206820907a904d62d780bd015e042430b9281042e1eb40ab82cd046210a422c86f508de19743018d79086a566c1f88ecd062a04d45fa850f1555042622c8109015e19743b194a2821302f405785af0cba0424aed815708de11a40bc82531d9a11f42914253953202ca0bcc65d05ae055e05784590592121c166865d205e16bc3af8617054a1602057c459059204640578157124a1c24383865d084a0b8439b80f7051e515c0bc8c6f14b9055e2d782c9015e185c21486f50e121bf405e90ad15b235e49bb82a4815f0b243848119017a197422c80af124a33bc85681571d9902be16480af02f2515c384825305da2962057c2c90e1202f422c81190b5e185c2148389124a0e74a8e80af1d190e761648709023202f41c4892522250e2630b90ad058a52ca176c4592a3909be32e85992a1502f632e826f205e4b4405e863885370e541cf82ed0dae187430b86b10e061e0c6bc426f8b5e4f9a0c5c65d05ad01ce32e8072817f197433d86f5086a0fc2008c011210901e658b8078811f1d8c35f40218d761af427f8141017e14cc047818b0a5e113c72085590042121c24886412441023e05f86bb084213fc27c808f0cfa0e22047c141088e15640478021073e572205fc6bb0d7a108413780bf0712113c34386730c6a3184160829a871319ec2bb82dd129902fe13784ff02821af421184210d5a0e241ce8759092202fc24a864b053619ec0a086bb0d7a02fc24a870f045e48bc708841d0f6a11ac10f86c706561cf205fc6f90daa12cc05f8111260a081a3acc65d05b10e762e6818b840619fc10385e7073a15b43ac8877260a4c040c591b5060e0714694886e8b9b1ab42e6438982821a1c1c4866d004215fc89a85cda08e40fc79b939720b509be27f81410d7a16bc33e826e871319fc10385e7073a24cc43b9305260246d4183886f02ee0e22137c4ff04de023e103808f0bcd09be1cf826f1b410a6e14d849105b21aec35e85cd0eca1e0c2bb839e8ecb19aca6045cd8d7a10843b287330cd61734343476589fe050435e84950e1e330c15e836f0ec914be35d867d0cf6124420282dd05b10ffe84d93630af9018e34e952f07fe13e410f852f00c51d967238021040e4c142f34761831a037421241d58752031c0ea455f849e48d2271c4e30abe41fc183908e8abf0c2c184911489c740fc7fd855f01d10fbe96685cc8083138c02083ee8e8f179c7378da082f72d8c2588b3882af550c0bd40018002055a157d543055d1d060008f9c828f00040a3456f800215ba2bbd5430aed14fe000853e8bd3550c2f44639aa8618e21d7d543075d10f6000843c8b03550c2c04099aa8602621fbc00107ed04e6000813884f7550c13d40bdaa8602f2288c0010a21159600085648e7f00049a544b7800212da170d54305c10fc600083f08187550c061405f8002017a0a1c00102850016000800485470004151418b8002062a39ed54321b908de0008236874300041d047378002437a2e6d5430b991cb6aa190d8886b550c21a472580022032391d543241d02b6aa180ac835b550c0d64721aa8628c238ec001277d0eb600083ac8853550c21447198002242238bc00112151c560008ad4840700041014713800239fa388c0012c191c060008a1881b7550c06d46ffaa863382379c00119751bc60008e648dbf550c36f46e98002278a371c00126191b7600095f88d8f000459746c5aa8652c235cd54324511adeaa192ba8d63550c8e946af80024122309c0010c251a66aa18d428d0b000474f467f8002271233ac00112e91996aa186dc87ff550c1ff4651aa861a62325d54312e1135eaa184d6845b550c116463baa86257a071c00101c50b6600082d88c5f00044e6462b8002282a30fc0011429186e0008a0c8c03000450845fd800226f2015d543005517ce00089f28bbf00044ff45dd8002279a2e1c00113f116ee00089b88b4b00044f64547800227f2292c00113d1144e00089ea8a0f00044df44f380022742277c00113c9131e0008a008973000450144ab800227c2254c001138512960008a1e892f00044f7449380022882247c0011451122e0008a08890700045094479800227da23ac001137510c600089f4885b00044e5441f8002285a203c00113ad0fb600089e087cb00044db43dd800227521edc00113bd0f4600089c08797)) (q (ReplayFast.packedGroup 6 0x133c24c816517e22f8c5ef8be90cbe129c21383e9265a50145f681dd17d50596063856d10ee46d443892390b7e261c35380ab09b653e4023416182221b9401380630a6602bc310867d0cf6135c16e80b9006a033c0a9838517de54fc639812d028215440d781f5157e058463f91f109f21e5a0b0c5511902018c24d841b20a214bc636415384a604b40a98b1115ce54d45998379067a1d5c0be93e5115244440378d9682a704b42b6887510e221dc42a883d236a13440b08b0b16260e6c5728acf2725033e01a81110cf619f405780b905ba135c310853300c6009c0a980cf080e0f6c0b0c33d0dd9033e129812d070a0ec424783a1097212943aa856d1d0a034443a8871083e334442a883d07d2133c2398499084e4cb4a0280cf06a1054e33d867d015e135c2558035004e094c088867b0cfa02bc05c82dd0c4214cc0a98513074a0dfc1f684f307b605842b680d10eaa0d4c43e8cd11bf209841f4839908c60f720a9c0af0e1603b42fc81532495058612984f30aaa0f6a0a9c02703864a0438a8217054903b637b870b0cf60f3c1b7927705d60854aec4035822219ec33e80af01720b7426b86210a66018c01386e5006a19fc1f28475095218bc1bf80d1085a1c4c2b687550a1e21c44299239107a2aec3058472806b19ec33e80af01720b7426b86210a66009c35680351496293451c8a4304861d546e284b11b82031c0b04035822219ec33e80af01720b7426b870b06fe00d455888fd11fe29bc54a8153156500d611a811106fe018c097867b0cfa02bc05c802702820b7431087070a661b94064816514e22b0c2b6887510e221dc42a9239107a46d42688abb1cc611cc076860b006a417a0b2c67b0cfa02bc16e8a4f0a6602bc31086ad14c6032411a8164822319ec33e80af01720b7426b86210a66009c3568111147617f45418a6b14f608d40638a8102cb1d54a728dc5096205862878cd10b46332a088c1110257009c02e41118cf619f405780b905ba135c31087390a66018c09582330222120c24584c707520344300856d0eaa21d44388cd110b2215443083e9099e12642a8838729aa07740a484f70c35044633d867d015e02e4023867d0cf602bc031812b004e050416e853301d22d8c119812b0ada1d540fd887d039a05cc0de81d5167102be37b8495001a1544013870b015e14340a0875b0dee089434e84950b8219ec33e8111060e0c1417c901918823fe2088d577004e1c2c286806302822d84a10953316bd02be37b875b044a1c2c088867d0ca2170433d83cf054202bc37b875b044a1a742e08ce305b21244b074111804e2492057c0270b0e19f437b875b044a194434e85c10e16018c33d8027124a0f3c14885ff0542572402e8b3f0746169411b8b6b17262e5406381590336082c10288631159018e013816316ba018c2c380691619018e057870b02ca1d6c031822502c612542e080270d361a74006845702c2234c088926d0ab90446208811082c3063409941119f664532057c1650eb6018c1128163092a02bc34e85c116ba19ec013870f06ee0da4099818d0266047c94281610382044419883b6838308dc1bd8c79268607021bdc33118a2313caf28afe86d3059403184950019058692d852c80c719f433d84d700e605943ad81610a661c3c5de8bfd0cf619f405c8047177a1d540b0853302c6135c0138493252631c46fe92f9094e109c1f4961f1142018c2f38a5d077631aa0b0c1630cf619f416e80b9008e2d1426b8621004e1ab43728161046e2ef495783ad1bfa3714a7292e718e24be425385a30bc6520c44a861082c32d740b1802702c2161c58643498d2a4b6a0b0c67b0cfa02e45ae838502c10c9e34e8ea50ca105960b28c2b02c60594609802715e61b5c605837b0daa30a431585391b59059636b8163004e05941c48e6e82cb058c013823702ca200c40588070f661b5436b86f9064e36840a095072582070497e83b5066231420e0cc7918ee0704586432782c6009c11b81651006202c40388790daa0c9c0238bbd2612124c94992d8864f058c5c8800f004e1be40b288031016047c37b92fd165210ac1a441658daa1b5c37c8163004e0c9c0b2416385aa058a193c6d70df2009c193836902821d1a1b4c027064e19f431d86d50dae1be43608731071205046d083cb219e0da41ce8f0715150f2e54b812916090e7616d828506510c9e36a86d70d82009c1938e6f18ba31dc1b4922509da30f20b2cc79196e3194a9f8b29279a489462882db258205040b28ab687130de41c28b0486d3130c9e68b26864f009c1d989252609077e81681df08d50c8e10c8510847b022472a4179847a05e212ac38304a90c660968648862b190c33842ed8cfa17a2170c0512b5d0b2627d855e854b1a6c988429b8d7a1382145c089127509ee0448f8884df02b42ce425382de10f2126c217049908f632e902e845702b41c9875f2459089e3ad83c28413089c193420780ea08f20fcc6a904f5062e044872281f30e9c07c40bf847208d42e140ad817e197403982c903161d7c1f8840308fa02b20c5c2c900e6338c22491a70c7e197417040bf817e0b220bcc0bd0cba12543044169a9d2261a05fc073017e02f40ab850082c3058c5c84157890e01ca09ac22b0d1203bc763832281df0efc18c40cf89360f2a039c0cf00e60a3a067c0ef019d) (q (ReplayFast.packedGroup 6 0x3a47b180a5007630fa052cf3d1ec603a422f832d1ed9010e05284cb098a03a40068f6900860a2ca194009851e518c00440a588be3db2004c28f001200eca2b80e880133d8c7b78f4d1e36029414885bd04ae16a467c8d4d1032206c3b491bf104a1db40048f6500524874a908daf2872224434786250c8e2aecab787eb010e178cad081b30d960c02004cf631e3635340048819104a3c6c006833b08da11dca5b8f6680773c6c7b1803b0b521324265800d1ed23db433680d907be20643b48825019a134c26f8f65243a3d3405c828d1e79033625d851d0a1638047b340a59e363d8c2d48f4f019a029426484cb001a3da47b680cf01a60366208802909be043c497810b0929033e2648f690cda132c7b6803b0b52208c40e87910f9a2b4c46d801f025e3c049fd8f3c814b03347b18f1b1e9e17947b780850b52180c6a68d390fb6029477b8819103a191c0e281bf038e475444b8d171cda031c36491ec819b03a4a2b80bd9e7a0a3c05ccf1b1ec64b94aa787c3104a10440148c2f288253347b340b399da0032031c27500c502be17d8286813f10542e386be813714ec353406b8c4e031c1d48243248653cca5a8dc102d221c443e806b00de48e492685bf0bca021404d808d811a019c70e409b84c207bca4281130fad019e063806680e7015403140678332065417a40638bca0214017807b0ed61df43c091d510fe2b4c172930a809b0614379403585ae11148d34021806a19f4026802100ce02f455386a500c649a41d78799051e0b34192947509d230d2031c067006a018c36a867b0cfa1d6c19386be80c700840338aa7009a1d6c031934f002649a4166863080c7027c026804100ce02f495a8021006a1a94553942d0766018c356818d285e0694abb909b1a0e3c7c1a640678042027c02680350cfa009c35d80670a4e3a84116850d044e085c10c807307fa121404d93af11f611146b4921f029602bc7288f3303920832057c04d013e019c75086bb0042149c286867d045a01cc1fe809b275e35a401a8227042e23ec90f814b04321214222802704f23084578951b0b99026e24380738d76019c01a867d045a16e424a809f009a018c3568073082213e48ee842300820ffa039c0af05ad019e057867d0cf6135c16e875b0e66008401a8073259a0134013809f0d760ab4028828f045e48bc1fb86a500c6508416b806707661ab48ed928b081e06dc76b80e9013602cc17d8f2d203a335480b409b80e60d1c3ff87c90166026c78b845b008102ce211909a813709b49b8905e8043027c02680af006a018c33d867d0eb602b404d802105ae02cc1bb80510df20634256942f0d7e4b449258327068a55dc61a844509d23c7c683923b0a7d02ce01080ad006a1d6c05c4021813602bc013802105ad026e056804d006a19ec33e875b0c9602cc75084950dae033406783ef01360ae49ad40cf8d020a3a066c0b3009a02bc35d82ed01971c643a040b38c9602b402680af0cfa1d6c93482250ca20d1421b8c34813f009c0a080af013e1cc4156409f809a009c0a0828f006a02b4469867b0cfa1d6c38780512582581c16e82cd058a1254084404d8cfa46ec01a8063004e004c00b804d0092027c34d869d0d7652f40c68f53102e49b47668278813f1d6c35f867b0cfa02cc08d82dd055e1be40288709008a0124026802d002e0054057803500c6009c3ad86ad08d648bc2fd816d119e16e406694bd0afa14b4a0c9295013e0b5c208822301963e9ca10903b208640e480a80d92015033627c82d681670114024804d002e005433d867d01661aec06683d909ae01ca066c035009a19ec3ad870f002a011433e846b128211dc14683ee816700d403180270eb602f438786d70da231bc7a9846b128211dc2438ecd2a26143413c40af806a1d6c32e80af016602e6934870e816712443ad86f90d6e02cc8e7934f00260f4a059c0af0cf619f405c811b0d6e1a740048201091a3b3406640af8cf619f405c86bb0ace3a8401382d500421d6c0598db5239e0f9c00b8743015d02ce3ad867b0cfa02e424484950d76159c750800f05aa009c0048941002a008c27a8743051a02be0a5836c806b19ec33e80270eb61c2c37b8035015e02e42e08225092a03dc34d82d108560a3c1e9870511a6052c0c68a50815f00d43858027015e02cc27f814103fd02ce96880af0dee19f43ad82250d361a742438457084a49b496180132bc502be01a86f70e1619f4013875b05ae192c24a8457044a1a74a8e80b30ca2063420088d3027900d601a867b0cfa02bc05c84d728e20b5a01ac12b02220dfc0578153019e00d4013825300c604b433d867d0172188429986ad02fa03b42b6887510aa059426840ed819e02bc088803502a60dfc0be8063025a19ec33e80b909ae1c2c0cd81bd16e6058470880ed170906f61998f308337031c1d4802704a602bc310870b0f4e1eac91c91b5056a16fc075829104e606f4076816103de053c61c417d804e094c33d867d05ba2d2c031812d0cf619f405c82dd09ae188439c86f70e1614cc3ad86e50ada21d43d4885505be134459d81610a3e38442f080ed17ca1d5428781fb07760f120b0ccb52be9054e0678035004e094c0888063025a19ec33e80af01720b7426b86210a661ab43728153070a0dfc0b0856d10ea21c43d4885910aa20f443082df09a2) (ReplayFast.packedGroup 6 0x4e621981110272047c147827301a2008409541398222027408781310596111c60b4131886603440748021022f13549c88113825a4e12085c111021e02b408b811304f6155c0858021013a07f48d0811f05964fcc139812b84060c6c6c04117888e4b32089c4390356121c8f484f12759044612583930456111c13786d30896121cabf410f800249ca085c4390865041e158809c819701cc7aa400f801e032a082c00f0ec100d6007803480b3003c02c40dd801e0372058c00f016100960078024808f003c0234101801e14aa07dc00f096d035e00780d681ef003c39b40ed801e39ea06cc00f0e49034e00783ea81a3003c38e40cf801e1c62066c00f0e2d032600795308183003c83340bd801e407a05dc00f151d02d60079510814b003c320409d801e0b62048c00f05ad021e0078a4c80f3003c551405fa4ca4962026c47b0e7d00f6044804c806f19cc0ba80212b2d00ce0c585d480570274071400f8c86003c2488336801f1224168802b001e13bc255888f04e6398c3f688791266170a007c2d1006600acaf7848905a200cc5a180c90056003c52786a7236a21dc4998b4a801f003c16880330056006c59d83311671003e24482d100662d0c064802b04820b540078b4f0c321d4c19c8b3b020e01745a5930507ea146c0e581c50832214c5a2403380561224019803703422eca01bc489006600dc5db807514b6003c20b802b0482104416a888f04e6510401e8b6f00be2ec44508bb306b24c0202fcbb70e9a1c44992869702b2216c42f87eb0ff62054159831d0772359414882db06ee19841be403d820e01749978bb2806f00cc244802b00422ed401b833f16b500de2449301176500ce0078037082e4cc442287ef0066398a01bc62d0056259c019c273111d00ae24482d105aa003c5c78b3f0b4a2e5c1218033268a46d443b802a806716941218417266220f4438802ba3f62e746f280211735003e24884890056190c19b800f111e51042158fb508b63d0a015c88f2882003c015842b216100ae0158643066e003c21582d5214e3d2c7a183c900ae00bc22290a9010e115c85a80a7006615ec2d08db51ffa3064257938f083a04048394033a152021c85a864306e248140e58893104a586c29e95a08057003c32e842b216d003e01b865d007a003c7f68087228200cc87782d50056464c22b919501ee417c6da85a10e76145c0e587c32c3620949094033806600ac01e865d05a2115c8ca8079042100ce01582d1111e124432b802100660a9c00a934e80671d7436b8567045e19a49ce898280570994447865d007a029424484912095003e16a802b0066003c1cf4033807e0b54015800f266d00ae007865d007a3c3c8a0803705aa02ec060888f05a23e7c0c5827301a6080c015803f060a00cc877887b288635bc0d4805f03d207848ca905f02ee29fa019c3050066024413387c323aa209492f87f1085e0d3c1a980d11cc64d843f6817303ed00ae01e865d1f3e00cc01b82d101a6223c06080bb037245040f981ed03b6079c8ca905f19fe017c1848177005643bc07d809122ea04c42bc879f104a211c217810508da463c08b8138807b00dc32185e3007a37fa02fc0c1017621ec2c98e5f0912017a03bd26b06b6199c1cb403d8c8600dc01e803f1b6216ac03b830905f6481444d87cd1d8602d47d58fb905763f5a05ac309016a116c82040b583da003c51740778bc633a4004403d8bc633a46ff8305001100de32180b5007e033401b803d017a44bc7f0830504d601dc16882690bc2438c15482ab0dca1bac9648015010246246db81b90626572c2ac40bd807a033405a803f0c8657dc05e83051f864adc86640bdabee02d401f80cd0c8637fc13485e50dd602f422690ec807b112c05a803f019a16ac897898d0f8e225c0674037816a00fc06685ab0c8600dc897904f060a263401e8dff0f961f1c51685e10f1e225c87180cf007e3f8406c855a819b02d401f865d23161974066844b1fd9033632e95f721de450418280851b6e072c06640b58cba02d48c5844501d903de18492ea81db02d432e917704ca462c16a95f721de112c7f68ec3187e1f0c3e591d50f1e236c0768297088e12248ca8543053e2eca076c1b9069e0e5205ac643016a111422580bd07c6179444d826b0f9a3b0c7eb40bdabee16ac32190d725ca104424480bc806f0994afb85ab0c86111c222844b006e467c3e3889724064334876901122e6435a05ad12f0b56190c05a904f061200f42508dff145a1f0c2c285e121c60644168938705520b9c88440b5816a46240f8864308be3f84aa787c7112e183c3728a2e816b197429980b5209e03b48b5846b187e003c0f68b2a81db02d482784910be102d689785ab0c860c2401e84a11bfe28b43e585e121c61e3cac28fe1038e02d406cc08128ed034e2f085eb23c5033e3219203240a18346cd85e1019e114cac290e2819f561487640cd888e465205ecec30f8e225c61f9203088e43b44ad90eb098a060487340b980424cda052c65d22ee4b9485b4043a2464b94840403b846e0eac101400980123d8c01d84591ee100ee0048f63007602cc79e403b80123d8c01d845b1e3500ee0048f6308ae3db40e884451ecd002600480ad1ee1002601d83d7001100ee1eb80bd0076515c79e8043187d0026146800880770f5c004828d1e7a)))) (q (q (ReplayFast.packedGroup 6 0x368204ac58b0b2617142e483af07e5021e0a5801c80030004a47407983ce52fa039c5f70b8a0292038c5db0a2a0d8c7139586800300041c6838f0de21b1c038807324d201e47c98375154e54a203cc763043e01e2039c001071a01c43b186c700e6087c1b28079835a0d741668cd9008a18c2039c00128c6116c1c686f100e604fc038838f00f21ccc370835f0ec600740b188cd0ab244d4a1080d521360bec80d40798002518c1de82cd051e0e3403880790d8e0dd424a8df30cea120410e4079923e184c04b828f058e1252039c07100020e3c1c6801b049e0b3409d9463051e39042f6400180e60b340d495f10e4e0dcc6c98e270002377a039c0731aaa32cc04a83730e4e0f0c127836280e71bc40398613008a576c34283730e621c9c36d83c3051a085c5f34073859a1bc403887630786085410b8597003a54a455395f5050a116c03994970b221252039c02129c24d64362913509c501c63418001871e1b5c056879900020e3c36382cd250208542cb9277292e184c6c98405051e164c327402394ba007400cc6ad0032008c0a684330d05008ea1080c48033028c356807900320f94043958b10ea21c4457883d00e628f4354816b280a47c41f48509094e0fec521401980f21ab4069802323ee1ab4062811f020601e4219930100e21a2c34880191512087c10b83931ccd01c62198751240222cc43c80710a6a15aa011c0c305e20bbc3508017004604548ab86b881a7000408140798206049c0008103024e12646028e1900f2034c0a9850b00e1034e069958b10ea22bc03991f7151101e621980790dda14d403841538ea2141c1b581a30a6a1b3c28c88611f35049e08180c501460f94043958b01a621d42f388af00e628f471d80ad0d4a15440d741038d5a1a0a07dc49f08be2f82062c6ad018a1a0a069c33f126d031605180c50a6a0174038ce1908664c041e88079153e379498d934710e2109c0388a9a818b1ab405187510ad621d442a84cf093222bc03980c508661bb40698e191511034e21986ad01860532062c499028228f40618505148e415c24d85511491030e8f88acd2809028e2a182390db221cc3d7949f14aa011c2a18751047204bc42983c70d5a1a0c8e08a57071e16ec4778349032501ce19a899880cf0ecc04e40638c0a03ec3aa87c10f7e1e1c41c8063183a2614062949080c74b6443b91b510e220f412180ab1b7611542538663232d00765ae8067167217740398b63003a0ddc6d68152803b019c59c815316c601cc02385dd25b221f440a80671672018c02e83b31b5a19640698b670042040c7238a5123861a7c13e80a300ce2ce400e806301860172069c6ad27560224123811880e72d8c29a854100ce018c02e8b3916d22d840b0822b268e009c1a18dd72552034a033c06316c6019c29a8073024e01741158b60824f2d8c033854116d101ce5b180670a82018c0238b570bba031c1228627126653cc6cf94b502d221c401785a324721c349264067820e0ac45b1806716ce1774121807280cf018c2ee80470c4e2d8c12192d90962371443894e525ce168c0238627247216fc02a924d0bca0964401802f00421d8c5b1875500ba24745b48d97011a11a41078377062d018e0b2816d16c6150c02385dd1b8a018c11c92490c4e21dc4518dd310e248e42df85bd19ae049c5b3817303722d542a18dc50472492443b91b5131202ac4518755285221c491c924d0bca021412c862710ea215443e81b900ce047c0dd81d5029250840bac24f030d049e2ee834f16c6150c031816d008e189c11c924910ee228c8da8871247221d442a8755249a031c4c48dc50b7e50a46e9825928a202142f2802f0b7a168c8ea8cd7112618440ba8067024e247417a40678a86243c26683cd00cd05d611c81c5253105ce5b18239008e49240dc8b57255e4cbc1bb80210dd225e44bb869508cd05b659c8165059a2d5c0318b6716c608e40238543249221f440a81b902da02e46d6416d96ae359430f416580c600845b340fb8b9e188c62f406382ca018c5b182390a862d4c3568073059a09f4a0f931f0e521ce401b828e80e7246c48e85dd16c6011c9248871100648e40b680fb167205ec20885cf0ba6189c92694b51b8a16fc035807282cb2d8c11c80470a86492443e881510e2200c91c81b90bba247448d865916ae0b340e1816d01f62ce40bd816f082200242e785d30c4e4934a5a80730b7d018e0b28b630472150c166891b123a17745b18047249221c4401923902da03ec59c817b0822173c2e980c7249a52d47aa8dc500d6018a0b2c16516c505b60238b590bae03ea0b2cb5706721cba081c02101c2391c918810282c3042c98d40a3abea558414780a327e9056698f828f0e521ce40ba408d8b7e0154042802f0119054e1668b56828723b425f824d0442336417b40a585820292057c0af1e8504e67a08f45098a3d22003d077000e4492098c823103a1f3444b81311cda1a4a098cf3b2199045e09792b282034e746c3868281770404ab080ba822317cc5d7851b1779043ea3a828e8217112c088809d021e042c08b8221034e075c0d588cf05963b84098411782220274087813905860b0422385f70c7a492c0a1813d086657f404e8ab52afa045c260413d81123ce209cc1390112091c3514139822202740878139051a0b2c2239457182d) (ReplayFast.packedGroup 6 0x19e2a2834880c716ec31380c70c0a4f4c2a2857110e221cc2588dc511ee23e491c87af015202ac0924019813a018c00c838f16a22d2c05080670032018c0e78b4700362cec1c6805d27a621d442c865b09322d142bf80ae80cf019c5274097803613fc73e810f0209019e00c8063003a0e341a783771696094c0608b45082205bc3a5801d0a8204b470b8319193e0504074887510e64f0442983330fe61ebc3618067274a0172033d1af25ca2064187819105d1018e5a5809700c6028c033809d0d3e1d8c71386bf003a0094527843f00b9019e0518b4b012e018c00e80671c4e01742ba8a4e818301b45a040679696025c00e80a300ce29b45ef8333029e13645a240af968e25f45a440a39696025c031850d0139025e04e8097014302845a54019967a00640518b4b015e2d42051ca4f1c32235c02e801d06ee2d2c02381990eaa045c5a24019969605bc00c80c1012f00845a840198032025c05140c1967a2d2c057c01d07022d12051c06317f5025e04b8619014300645a740978142019c5f980971c322ba204bca73012e0072050c0190139026600e8129068201ca00cc01900c62d4200cc01d00320d0470c805d012f04a4039c00d004a03a200cc0730032035c02e407380e6235caf68377168a3c2c59e407381462d12031c4ef169e02740318073012e022407d8b3d16761fd400e409781123582039c243008e007400c8eab068204dc4718ac71d7221d412e85d30b9e1a2c38f868d0fe6143c3028b471676245c48a816b10fe0cac3e182db1af60c340968b44803300645a2406380ba00740238b4f048615141c582b70e36551c5a086c325fe181c9b98917122a018c32f84871685015e6b08025244d0136121823f0b75012ea0f800c805b29541c18a68804b515c013808911a60094016828f0b964c5c023805d0a4202fc02585611bae1952025c027005a00941479317030a0344954818108dd00f62b08dd71b0100b6016804b004a009c00e804d17564b0401e8b6c809b00940138ba7011201745d0801d008e1d5424b82350ae621cc3d7819f16fa150c35691c10d0657b45c6404b851e009401687d9008e125c13e80499682031c29b8ba6805b009c016804b003a0b8c014805109d61f6201ec08900ba125c11a8ba1066e13f45d18ba70eaa15cc43a887310b21ebc091865b033e2e9424c857f16f900a60578028805b0a3c0138089030a15a429888d3004a0afc04e802d2b8203742c5856123ee1402016c027030a02242b482bf013a0514469828b009a02b4235832f053615841e1801b24a5009601384ff005a494c0168487004a009c0448367015a13fc27d828b012e4e749c48101088606d41668394805b121c2118025004e02b427f84fb08220a2c01680972c0a02241b388d726ea515c9ce93891c8a110ca0c8dd7124a1ff2016c025004e13fc27d8089005a235c2a89457051e0a6c0ec80d105821aaa016d605004d00960138185013a00949409604804b009c24380ad09fe0a2c0129253012d009601384fb013a0efc012818501120d9c46980e303060d8421180ad02764ad41478f27007a00b421083b3008e13fc208816f003a111c05080732c0e04d418880c10b1a110cb02850b0dca012404c805720de419484a909f213a425c12d85e5079222fc2e7912080af467c4ac87c700ae225c86992e322d102660048f4105f63d6a024c0ad256a011c1ef92e51032208c42388010f0e01241a5874f0132529409c81108133396c838404982620022013c02708220074a50814100920274a2b828f019e0b1413980f701a21f6404c84f900421af411e86732abe2bec723808b0ff9026608f812a81172a3409f4071957e152c09f40498282386434181411c3201c40dc94a118f6009c356815709f21d8c0b18e272be20ddc96b80490d3e022ca2b844f1c82541c85d8329026612543608765249e0264166842700964ad413980470822047c2438ae11eae1d240a3854116961edc5d941479e4a1bbc460885509a24b94314808520d104ce24380a48093050471392d7004e092c038813300920b3424381468267050470c94a102a5009e28494a10282009c09987632be2140ca2b950723ee054e7208561051d04ce28486bb28ae0a3c07b86bd044a1b0404e827d0282009c2f8801d0406062c1fc81d302662afc0a98541060a4f020c5c0470dba4e149fc929f0ac6081c5cb4181a88211fc23e8135021905f60238203283e195209ac3bf08ca04d20bdc42101bd054e84c84110a0642642088f43012211fc2738521189207940a9417396ee19520b8c04717b62f542ef92df16a105b617d910a82cb2f4c121854682a702b406f40fd874e1a5c0ce40e781ce07bc0b880fd0e690536565958a800f0084003413f905e295a003c007027e011c18a805d270a1b740a6815316e62ef45cb814f0451054e023958b126e21d45c88b6b0f52271a0a6c28d20a6053209fc41314e9001e2118141000d04ae53a812a800f0a3c04e82b9056203442088007004229d2003c0ad256a1b948958131270a22940038eea81e70a24079413b864640d2085c10b101d014e3b5805300ae137204bc42308d5011602894fc8067011404b8032824f00fc20c85b72219045607282a10ca1037e06f8090820700747208ec90189034e24a81d907fa1992062cf3300520bf414340c38612)) (q (ReplayFast.packedGroup 6 0x1a2c6c086dd01263ae45cb4041808a0a341cb839f013a473c1bb83ab084a0fa402482710b6a518c009801700760104a7e81152ac21d140068abf0dc602ec24384ad2b2e205c25a8f8f0a664abc9b6843a80834b4402086532a5101261cf83ab00950116000801d06ee02741cb80cf051e0b141a790d504fa0b040228025007a403427c961b08461aec35e84952442514c0458ac8807b000404e827d0746011c13f82b116ee420484190630b46191412c85e508464a7c01e829920ee084c2e787e3078e1f02022c001072e033c1cf837707560114934804104be1f6490f81eb136a308c5318a5714d25564530404595220032021c001211900a61628018801708dc32a4001803a00040228097003a011403d802500160b34000826500920a3c014816d0085012600583bd003a011403d8025059a0004132804f051d011600e800104ca0204132828f00160b3400e8001077a0114014804900a2025402c816723ee015c553800d24da098a02cc5d900fd012600e80290002009403c80a300b201241a080a0809301e400080e9009243ca02cc0a300f200040118add021a0162022c3bf077a0074000804500a2013e2d985f1012a008c0b793ef00fe13c4a764045803a009403c80a3008a19cc05e846d08fa160c02c400b803a00040058097003a002c03d80250002099404e804f051d01ee000807a8017007400082650102099414780010016009404e804f81a20b142e88041804249a46a0402980020994208810d0051002e132828f009e007402094d10f96208404e828100a20074000826501ee05e406880a300f201042d380a90d5a008466a8397073e01640d484210016029a054cdd71a2643ca051c079000200241848f2c8143335456b8058812f00fc18282ff21f1013e027801d00020994040c087004a0004006830505f643f203cc2fb060603a202cc001202e0c2487a40518002361430a800c809f0994000828f013a03dc16280450cd219ac08d8d40809304b422840018cde0004022cafb00424dda016c047008a00b45b54045808e00b41698b9c800301240008265051e09f43ec8044809301240008265013a11a4713824b1c321c9c022828f2a0e1f646ef831f27c60f82024c0490fb20124012809d244e0502024c001008b007404b800901d20c2c886803f083209943fe402b8b7615345314001859e00040128265051e1f6455380d0800300ac1328045051e01e41668001154e0b3a022c045077e0ef4132804f005606343378ec7051e0b3433b8aa7063e0c849f3821d00a2047439f8b150091014607780db016901267ea8ecd04c60032022c0510d060994147802b008a19bc21285cb258a49b4068903c808b0114015866f1d8e01443418265051e013c0c6866f0092296497280a280933b3498b8c2f207a01640fc402b80921044972802a80f309941478051073e033c068807880572c9413292b50cde3b1c02880410092467c14787c323aa02841de83bf059a33fc33b81e300060c7c359821d090e036401580e3069e45b4040829c81430144132828f01ee0e5c1af84a28093028419b826501520b3402484968153063c050c66f1d8e00740288b25082233eca18859b262e172c05384e709ca082400580a10439029e2cd93170b963b242728209043a0ef406f925309fa1aba051d5551f0902861de839e812f0c14061407b84ca2eeca6d405b8caa011a02ac2cd0005014e1668018809b008c04e402f8b4a170c10d872f0be500b62b7893717a638cc5b940238006008c02b875f0592025c46b80ff090e0322011c0030046008453340238046298a001c4110032000c2dd8047005a298c53488ef11e6299c02a862711ce0284258402d8032000c8ed802d06ee1ab402385bb0822297c5318a6911de23cc026802f00ba0e3452a86c900a601562a08a5c80a71d5431388e71b8a4b64a7c860710e221e491c80fd032d00be3aa80c7075215149e9802f1b8a014c4c2402d8ec6011c00c85bb018e10441d483c308d208c402e8a6314d223bc47987550a8a1524924802f1b8a2614016805390e2066405580a901ce243a001c097008e000c029805b00aa017202dc08901f501565e9801d00ae2dcc19a8073025e2ef2029c003003211c4029402f8c4e031c4738dc509624b64302802f10e248e47aa82b500aa45f474b807a80a70d3c2ef80c7048637040b4814d296a168c2f290c922f9000e00c8627059210441d480030eaa016c5c58bc912aa2f6c4ab85df0d1e031c121958b02d20534a798871052600bc0c4805306aa05540f7405b8032000c3aa8627059210441d4805b124e2e0c49485131712562c063824302d21a3c43894b503121b9c050405b8032016c1648c0d00ba02242a79295014614cc33c813c81471b243aa86270146090c0b2852511ca03e2051c54f02921d54313935310e221f491c820f0146031c0b4814d1b8a07540538259052a02340d182490aa62512051c7010a8d016e127815f23d6153c08f805d18fa4f4c11c80f48007189c164800302be153c02e8c7d17aa2f4c5c28bc50e925362001c2c9170a2f542e18b73018e1b243a4862708220ea45e9894712962f1462980f90006217440488430fd63d549268bbd04ee09d414a805b264a196c14995d50ba612749af899e8143031c31392d929ca371443885a30b9e48e440180cb2499) (q (ReplayFast.packedGroup 6 0x7bc0088e19071e01740cc89290119004604e8bac8017000406380470c4e0ea45e98bd5174e3c5470c838f113e0174a9d80bf03de05240c340098002002c002c00100a6031c0018047000a0004004876300a6000c1de80130d3a004404f80b100423b345d64013811e0002004c00100a6031c001804700120016010850d00090026000802500a6000c1de8009239e00440c380210512040c5d64011818e011c010800597aa0014a7940098002014c00180470a9a001e0108bd4800711c400080070ec60024713805d0a1a1b9400e8053000610fc0138d2f24d22a9c04595fc8013000400e80071c4e01741c5850d00a600448e780132a3a0022009c001003a00448e78053000e02b4713805d07161d8c1e182310a1a011c3a48025001210fc8a58a6311e623bc03380628023000400e80071c4e01741c580430002014c0038e2700ba1434023801d004a153421f8a62800f1b9400386828017011c02980110012370400580ec800f00040098163003a001c372804700a6000c146812d06ae01cc1998b731242248c0354013800e004c37d8015800200748e783bf0dca00940ba929502c609c42da82890c9a390400a810329d61b7c5d3838116f9004e000801d000e473c1df8053003249a49688aa70d7e09c4a2b86730d3a004c00b82f31f66031400440198002001c1468053003a473c37280ad004a0024a3182710b6a005c1ab9529018a02440bd844708fa019423f81df01a5002600c8046800f1b94003800902de015400040098002001c1df86e500122a9c1c88001077a014c001828f00fe01ea004c001003a001c0b18025077e2cb41de8377008e1b9405680530006153414783a90c4e031c004823b025a252c4a38bc504e6390402881510b7e181c30287ed0fce121c29d8035108607dc44e8bb301d600e40419267093a4d7a003c001003e0efc1c88007077a006c0298097051d007e003801b00021b940128e41077a014c0ae91e1051d001e000804700a6001c00ccba7126224d40358a58800f000402980c7008e026c0034011808e2e9c53180b717a5003e023958b10e220f40a6825900d60f2425384871271002e11d8075008e189c00585c32a8e151a005c0470c4e031ca79879d17a5002602c804902ee0112003c02b008d00060568009000e00040c69457000e0eac92d8031020e0074147802901a2002c5bb804f266649dc492400b800e041c0c683ab0062007401092690172004400740018012001c0c69457001200ec0038047003a0a3c0688173075601740c6802101ba000401f4009801202b400e8007001600c400c828d02b22ddc039801f005e017200fc01d025e01a4b0d4019804a041c1478029010e0344170802c8017002400e8025000e002c1468019046e016c0d88b7680330f04003400b801200f4003801d008e041c147801901a203340408b77001500260108009000e13fc27e810700320a3400f8033006d007e00380ad003a403421c80b9003e021200cc0290031002600384ff0042002201fcb8d174e4cbc5d6402f81e210e2016c00709f613fc01680890a9e021c0ad9528805b011c18a823700ba00bc016958f28fa4a8443a887310fa216444e8815007e2dac5cd8b93173a048c12a8b9529c22dea01fc05d260a35946e38a92807b513c9fc403781260242004d307173e03846044007800e012c004828d000e0034010801d06ae0182007c04f0052167c9994009800e003400e806101a20a3a003c00f006e002405694630d06042c0034037803a003c8e7828d004e041c0568009082200c401094630d7a0a24acb8357006e19ac03080771a660102004c00f051a00740048d0d00c1002600486dd23a24fe2007c01d004e041c01f805f00520a3c00780ad01a200c40a582e1285a0d3c01e405f82fa00fe00e805f051e00fc0688061827e470c220405f803a00840c581d300e20344686403f80b200243568411084610849c286dd00be0184037840a803f007c01f841915da16dc728951d02f6009422385591b4201f417e90fa810b049c0044079851e4c5c03c4019812a006403c404181d201040968084808303a46338040810b26ac0504041801243142d680411f764a7412c8129024202140bf40a181660102011c2b10045000e1588002813b0ac40b8404d8562013201ac2b10285006601a801880ff0ac403f40978562176204aca850031024e8d680188003000484c408b8562581a040c699003101ee00089b480f300047a14077857a0062030c00120f1017e000907680b30004840405180023ffa027c00120e901260008f4a808b00047fe403980023fda008c0010072004403090928083002401f9119221a16b41414031808200c41468045004a473c024804f0866001a027c09d0042357c08c8dd7048e4a9498f926b26a90126012801d06ee01cc024804f2c3501261bb802109f6357cb0d812f00ba058425e870b01a90116018804100420034a0f801d051a06349b2858f008a01dc9528b76808b10040c6809d02120b2c151868880630104372809d051e0b1413e8049003a00c40108b7680630024039803100890126147809d04fa010401085d0808b0004208908320c6179421188cb20ed01061bb801d008a0a3402080491cfa03ccb0d808b009f044c0394049808a010404e8397073e06a41bb86332c0a080ca0f805f01ca) (ReplayFast.packedGroup 4 0x2000c2e18047003a014c00280070a8e10240268497001657742ef80bf0011002e000801d0006002c003c001000a014c001800d001e001a006c001004605bc55387150019003e00080050ec60e4400185c3003a125c03685bb049e073c05884151d99001600080530006170c02380050a8e003c2ef8e1900ba02fc04c95dd009a125a007c00508e1002e2a380530b86011c24b806d2bba1ad470a85bb017e1594218825100b900160018005000f00842ef400580021d8c00e80530006170c37280050046476c27f843102c605441c0831909b21aec720844f0a26126c38a847906ae121c0529220800b000400e80030b86125c03685bb049e073c058850d002a01e2001c001000e001402980230006003c0008bd317aa0264004ce1900b9001e000800500a6008c001801d000e2a9c0108b7906660032003c001000a1ab402980230476031c2088003008e00740128163025a03a419980071b820534a5a94f30b461b342f2806f119615348e7884c800b00040018053000a002c00488d70021002e000800b00120ef400280530006011c008800d1c32004c2a6934d0319004e000801d17a60cd402b8b728017000400483bd000a014c06380470c4e0ea400180250016090cac594f3029a05a4287887104b217940c392390292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33532 : (runProg 6 (evenMask 217) (s33532,get4 s33532 0) p33532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h68 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3587,(R Z7056 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z726 15),(R Z4799 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R (R Z5517 u90 90) u112 112),Z1800,Z1800⟩,⟨Z2750,(R Z6276 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z194,Z3767,(R (R Z7235 u92 92) u116 116),Z194⟩,⟨(R u84 Z950 84),(R (R Z4975 u90 90) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2013 104),(R Z5743 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6515 u44 44),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4093 u106 106),(R Z7585 u116 116),(R u1 Z414 1)⟩,⟨Z1294,Z5127,Z1294,Z1294⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5986 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u122 Z3216 122),(R Z6682 u44 44),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R Z591 u44 44),Z4460,Z7792,(R Z591 u44 44)⟩,⟨Z1507,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2516 49),(R Z6124 u92 92),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3353,(R Z6837 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7108 u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R Z4852 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1849 104),(R (R Z5547 u90 90) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2806,(R Z6404 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3828,Z7259,(R u65 Z238 65)⟩,⟨Z1064,(R Z5008 u112 112),Z1064,Z1064⟩,⟨Z2089,(R Z5817 u106 106),Z2089,Z2089⟩,⟨(R u127 Z3056 127),Z6554,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z462,(R (R Z4261 u22 22) u86 86),(R Z7648 u92 92),Z462⟩,⟨Z1382,Z5156,Z1382,Z1382⟩,⟨Z2328,(R (R Z6012 u44 44) u68 68),Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R Z6722 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4653 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1553,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1553,Z1553⟩,⟨Z2541,(R Z6158 u116 116),Z2541,Z2541⟩,⟨Z3417,Z6884,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7134 u116 116),(R u1 Z45 1)⟩,⟨(R u15 Z766 15),Z4911,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z5604 u112 112),Z1911,Z1911⟩,⟨Z2855,Z6436,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z291 102),Z3876,(R Z7350 u116 116),(R u102 Z291 102)⟩,⟨(R u88 Z1162 88),(R Z5047 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),(R Z5853 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,Z6588,Z3124,Z3124⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4288 u22 22) u86 86) u106 106),(R (R Z7685 u92 92) u116 116),(R (R Z508 u90 90) u106 106)⟩,⟨Z1410,(R (R Z5317 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2360,Z6040,Z2360,Z2360⟩,⟨(R u127 Z3261 127),(R Z6754 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z684,Z4740,Z684,Z684⟩,⟨(R u88 Z1652 88),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2610 49),Z6198,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z6978 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7177,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4947 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5671,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2912,(R (R Z6475 u44 44) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3988 u22 22) u86 86),Z7464,(R u79 Z346 79)⟩,⟨Z1248,(R (R Z5087 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2218,(R Z5956 u68 68),Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R Z6620 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4372 u90 90),Z7733,(R u79 Z545 79)⟩,⟨Z1481,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6082 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z708,Z4765,Z708,Z708⟩,⟨Z1736,Z5433,Z1736,Z1736⟩,⟨Z2700,(R Z6223 u116 116),Z2700,Z2700⟩,⟨Z3524,(R Z7013 u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7070 u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R Z4818 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,(R Z5522 u90 90),Z1813,Z1813⟩,⟨(R Z2774 u38 38),Z6288,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3793,Z7240,(R u1 Z206 1)⟩,⟨Z960,Z4980,Z960,Z960⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5750,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),(R Z6524 u116 116),(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4126 u22 22) u86 86),(R Z7609 u116 116),(R u1 Z424 1)⟩,⟨Z1302,Z5137,Z1302,Z1302⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5991 u68 68),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u122 Z3221 122),(R Z6691 u116 116),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z613 u68 68),Z4532,(R Z7812 u116 116),(R Z613 u68 68)⟩,⟨Z1516,(R (R Z5361 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6131,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z6846 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R (R Z7115 u92 92) u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),Z4856,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,(R (R Z5567 u90 90) u106 106),Z1886,Z1886⟩,⟨(R u63 Z2820 63),Z6411,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z249,Z3832,(R Z7269 u116 116),Z249⟩,⟨(R Z1071 u86 86),(R Z5014 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2099,(R Z5824 u112 112),Z2099,Z2099⟩,⟨(R u127 Z3063 127),(R Z6559 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R (R Z4267 u22 22) u86 86),(R (R Z7655 u44 44) u92 92),Z471⟩,⟨(R Z1389 u92 92),(R (R Z5174 u106 106) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2342,(R (R Z6018 u68 68) u116 116),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6729 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5379 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6164,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z6896 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3699,(R Z7142 u116 116),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4916,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5613 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2880 u40 40),Z6444,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7426 u92 92),(R u15 Z309 15)⟩,⟨Z1174,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1174,Z1174⟩,⟨Z2145,(R Z5864 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z6594,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z7694 u116 116),Z512⟩,⟨(R Z1418 u20 20),(R (R Z5322 u22 22) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2369 u38 38),(R Z6055 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3266 63),(R Z6760 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,Z4746,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5407 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6203,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,Z6988,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3745,Z7198,(R Z139 u68 68)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4951 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u102 Z1970 102),(R Z5704 u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z6483 u92 92) u116 116),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z364,Z4032,(R Z7479 u44 44),Z364⟩,⟨Z1261,Z5100,Z1261,Z1261⟩,⟨Z2229,(R Z5962 u68 68),Z2229,Z2229⟩,⟨Z3191,(R Z6655 u44 44),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z556 79),(R Z4392 u90 90),Z7739,(R u79 Z556 79)⟩,⟨Z1491,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6088,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R (R Z6823 u68 68) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z712,(R (R Z4786 u22 22) u86 86),Z712,Z712⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z6228,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3539,(R Z7031 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7079 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z739 15),(R (R Z4822 u90 90) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1818,(R Z5534 u90 90),Z1818,Z1818⟩,⟨(R (R Z2778 u22 22) u38 38),Z6316,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3808,(R Z7245 u116 116),(R u1 Z213 1)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5764 u112 112),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3025 63),Z6536,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4149,(R Z7637 u92 92),(R u65 Z440 65)⟩,⟨Z1341,(R Z5144 u112 112),Z1341,Z1341⟩,⟨Z2302,(R Z5996 u68 68),Z2302,Z2302⟩,⟨(R u63 Z3232 63),(R Z6702 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4562 u106 106),(R (R Z7843 u44 44) u116 116),(R (R Z617 u68 68) u92 92)⟩,⟨Z1536,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2528 113),Z6139,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z6858 u44 44) u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z7123 u44 44),(R u1 Z37 1)⟩,⟨Z758,(R (R Z4885 u106 106) u112 112),Z758,Z758⟩,⟨(R Z1896 u38 38),(R Z5572 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6416,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3861,(R (R Z7284 u44 44) u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1129,(R Z5032 u112 112),Z1129,Z1129⟩,⟨Z2108,(R Z5838 u106 106),Z2108,Z2108⟩,⟨(R (R Z3092 u44 44) u58 58),Z6564,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z480,(R (R Z4273 u22 22) u86 86),(R Z7665 u92 92),Z480⟩,⟨Z1395,(R Z5179 u112 112),Z1395,Z1395⟩,⟨Z2347,(R Z6023 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z6737 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4712 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5391 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2574 113),Z6176,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3455,Z6907,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R Z7158 u44 44),Z88⟩,⟨(R u79 Z792 79),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1958 102),(R (R Z5634 u106 106) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6456 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,Z7440,(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5078 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2162 u44 44) u58 58),Z5914,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4303 u22 22) u86 86),(R Z7702 u116 116),(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5326 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u102 Z2382 102),Z6063,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3270 63),(R Z6783 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z696,Z4753,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2653,Z6212,Z2653,Z2653⟩,⟨Z3500,Z6995,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z154,Z3758,Z7218,Z154⟩,⟨(R (R Z915 u86 86) u90 90),Z4963,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1990,(R Z5725 u106 106),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6495,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4058 u22 22) u86 86),(R Z7567 u92 92),(R u88 Z382 88)⟩,⟨(R Z1283 u90 90),(R Z5105 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2237,(R Z5968 u68 68),Z2237,Z2237⟩,⟨Z3201,(R Z6664 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z567,(R Z4404 u90 90),(R Z7759 u44 44),Z567⟩,⟨Z1496,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1496,Z1496⟩,⟨(R Z2478 u40 40),Z6095,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3323,(R (R Z6827 u68 68) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z716,(R (R Z4791 u22 22) u86 86),Z716,Z716⟩,⟨Z1786,Z5461,Z1786,Z1786⟩,⟨(R u113 Z2731 113),(R Z6246 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7041 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7102 u44 44),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),Z4832,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1834,(R (R Z5538 u90 90) u112 112),Z1834,Z1834⟩,⟨Z2790,Z6336,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R Z7252 u44 44),(R u65 Z227 65)⟩,⟨(R Z1045 u22 22),Z5001,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,(R Z5775 u112 112),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6547,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4256 u22 22) u86 86),(R Z7641 u92 92),(R u65 Z449 65)⟩,⟨Z1364,(R Z5150 u106 106),Z1364,Z1364⟩,⟨Z2318,(R Z6007 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R Z6714 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4621 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u90 90),(R (R Z5370 u22 22) u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6151 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R (R Z6876 u44 44) u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7128,(R u1 Z41 1)⟩,⟨(R u15 Z762 15),Z4906,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),(R Z5594 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),Z6428,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3868,Z7299,Z275⟩,⟨(R u88 Z1156 88),(R Z5039 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2128,(R Z5844 u106 106),Z2128,Z2128⟩,⟨(R (R Z3097 u44 44) u58 58),Z6580,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z486,(R (R Z4283 u22 22) u86 86),(R (R (R Z7679 u44 44) u92 92) u116 116),Z486⟩,⟨Z1401,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1401,Z1401⟩,⟨Z2352,Z6034,Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R (R Z4735 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1630 u24 24),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z6192,Z2594,Z2594⟩,⟨Z3462,(R Z6968 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R (R Z7164 u44 44) u116 116),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4942 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5650,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 Z2899 104),(R Z6464 u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3930,Z7453,(R u79 Z340 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5083 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2211 u44 44),Z5938,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4312 u22 22) u86 86),(R (R Z7724 u44 44) u116 116),(R u15 Z531 15)⟩,⟨Z1471,(R (R (R Z5330 u22 22) u86 86) u90 90),Z1471,Z1471⟩,⟨(R (R Z2397 u106 106) u112 112),Z6068,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3274 63),(R Z6807 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z704,Z4758,Z704,Z704⟩,⟨Z1726,(R (R Z5416 u22 22) u86 86),Z1726,Z1726⟩,⟨(R Z2670 u20 20),Z6218,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3506,(R Z7004 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3762,(R Z7229 u92 92),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),(R Z4969 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2006 104),(R (R Z5734 u106 106) u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6503,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4075,(R (R Z7575 u92 92) u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1289,(R Z5112 u90 90),Z1289,Z1289⟩,⟨Z2276,(R (R Z5981 u68 68) u92 92),Z2276,Z2276⟩,⟨(R u122 Z3210 122),(R Z6675 u44 44),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4419 u90 90),(R Z7771 u44 44),(R Z587 u44 44)⟩,⟨Z1501,(R (R Z5351 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6108,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z6833 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z720,(R (R (R Z4795 u22 22) u86 86) u112 112),Z720,Z720⟩,⟨Z1791,(R Z5484 u112 112),Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6256,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R Z7048 u44 44),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7057,(R u1 Z4 1)⟩,⟨(R u15 Z727 15),Z4802,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z5518 u90 90),Z1808,Z1808⟩,⟨Z2753,Z6280,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3769,(R Z7236 u92 92),(R u1 Z199 1)⟩,⟨(R u84 Z951 84),(R Z4976 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,Z5746,Z2015,Z2015⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6519,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4108 u112 112),Z7588,(R u1 Z415 1)⟩,⟨Z1296,Z5128,Z1296,Z1296⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5987 u68 68),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3218,(R Z6683 u44 44),Z3218,Z3218⟩⟩,⟨⟨Z595,Z4504,(R Z7794 u116 116),Z595⟩,⟨Z1510,(R (R Z5357 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2517 49),Z6127,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3355,(R Z6842 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7110 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z4853,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1855 104),(R Z5550 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2811 63),Z6406,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R Z7260 u44 44),(R u65 Z239 65)⟩,⟨Z1065,Z5009,Z1065,Z1065⟩,⟨Z2093,(R Z5818 u106 106),Z2093,Z2093⟩,⟨(R u127 Z3057 127),Z6555,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z463,(R (R Z4263 u22 22) u86 86),(R (R Z7649 u92 92) u116 116),Z463⟩,⟨Z1383,(R Z5168 u112 112),Z1383,Z1383⟩,⟨Z2338,(R Z6014 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R (R Z6726 u44 44) u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4657 u106 106) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5376 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6159 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z6889 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7135,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),Z4913,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z5605,Z1923,Z1923⟩,⟨Z2859,(R Z6439 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z294 u86 86),Z3877,Z7415,(R Z294 u86 86)⟩,⟨(R u88 Z1165 88),(R Z5051 u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2135,Z5855,Z2135,Z2135⟩,⟨(R u63 Z3125 63),(R Z6590 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4292 u22 22) u86 86),Z7688,(R (R Z509 u90 90) u106 106)⟩,⟨Z1413,(R (R Z5319 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2361,Z6050,Z2361,Z2361⟩,⟨(R u127 Z3263 127),(R Z6755 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z686,Z4743,Z686,Z686⟩,⟨(R Z1655 u92 92),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2632 113),Z6199,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R (R Z6979 u92 92) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z7190 u92 92),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1967 102),(R Z5683 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2927 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z349,(R Z3996 u90 90),(R Z7465 u116 116),Z349⟩,⟨Z1251,(R Z5088 u90 90),Z1251,Z1251⟩,⟨Z2219,(R Z5958 u68 68),Z2219,Z2219⟩,⟨Z3175,Z6623,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R Z4376 u90 90),Z7735,(R u79 Z550 79)⟩,⟨Z1482,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6083 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z709,Z4767,Z709,Z709⟩,⟨(R Z1737 u38 38),Z5443,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6224 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R Z7027 u44 44),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z7072,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R Z4819 u90 90) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1814,(R (R Z5525 u90 90) u106 106),Z1814,Z1814⟩,⟨(R Z2775 u22 22),Z6310,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3794,Z7242,(R u1 Z207 1)⟩,⟨Z969,(R Z4984 u106 106),Z969,Z969⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5751,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3018,Z6528,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4127 u22 22) u86 86),(R (R Z7624 u44 44) u116 116),(R u1 Z426 1)⟩,⟨Z1305,Z5140,Z1305,Z1305⟩,⟨Z2295,(R Z5992 u68 68),Z2295,Z2295⟩,⟨(R u122 Z3222 122),(R Z6692 u116 116),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4540 u112 112),(R Z7815 u116 116),(R Z614 u92 92)⟩,⟨Z1519,(R (R Z5362 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6132,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,(R (R Z6851 u44 44) u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7116 u92 92),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),Z4857,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z5568 u90 90) u106 106) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2821 63),Z6412,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z258,Z3854,(R Z7278 u44 44),Z258⟩,⟨(R Z1072 u86 86),(R Z5017 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2104,(R Z5828 u112 112),Z2104,Z2104⟩,⟨Z3068,(R Z6560 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z472,(R (R Z4268 u22 22) u86 86),(R (R Z7657 u92 92) u116 116),Z472⟩,⟨(R Z1390 u92 92),(R Z5175 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2343,(R (R Z6019 u68 68) u116 116),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z6731 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4680 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5380 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6170,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3436,(R Z6898 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7143,(R u65 Z70 65)⟩,⟨(R u79 Z787 79),(R Z4917 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5628 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6452 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3881,(R (R Z7429 u44 44) u92 92),(R u15 Z314 15)⟩,⟨Z1181,(R (R Z5075 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2154,Z5882,Z2154,Z2154⟩,⟨(R u63 Z3136 63),Z6595,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4299 u22 22) u86 86) u112 112),Z7695,(R u15 Z513 15)⟩,⟨(R Z1419 u20 20),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2370 u38 38),(R Z6056 u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3267 63),(R (R Z6761 u68 68) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R Z4747 u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6204,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z6989 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z146,Z3746,(R Z7215 u92 92),Z146⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4952 u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1975 102),(R Z5710 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z6484 u92 92) u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4036 u112 112),(R (R Z7480 u44 44) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1273,(R Z5102 u90 90),Z1273,Z1273⟩,⟨Z2230,(R Z5963 u68 68),Z2230,Z2230⟩,⟨Z3197,(R Z6656 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4396 u90 90) u106 106),(R Z7745 u116 116),(R u79 Z557 79)⟩,⟨Z1493,(R (R Z5341 u22 22) u86 86),Z1493,Z1493⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6090 u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3319,(R (R (R Z6824 u44 44) u68 68) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z713,(R (R Z4787 u22 22) u86 86),Z713,Z713⟩,⟨Z1770,Z5458,Z1770,Z1770⟩,⟨(R u49 Z2719 49),Z6236,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z7032,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7095 u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4823 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,(R (R Z5535 u90 90) u106 106),Z1821,Z1821⟩,⟨(R (R Z2779 u22 22) u38 38),Z6318,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,Z7246,(R u65 Z221 65)⟩,⟨Z1037,Z4991,Z1037,Z1037⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5768 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3030 63),Z6538,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4173 u112 112),(R (R Z7638 u44 44) u92 92),(R u65 Z441 65)⟩,⟨Z1343,Z5145,Z1343,Z1343⟩,⟨Z2303,(R Z5998 u68 68),Z2303,Z2303⟩,⟨(R u63 Z3233 63),(R Z6703 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R Z4574 u112 112),(R (R Z7846 u44 44) u116 116),Z618⟩,⟨Z1542,(R (R Z5367 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R (R Z6869 u44 44) u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7124,(R u1 Z38 1)⟩,⟨(R u15 Z759 15),(R Z4894 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R (R Z5573 u90 90) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6418,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3863,(R Z7285 u44 44),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1150 u24 24),Z5033,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,(R (R Z5839 u106 106) u112 112),Z2109,Z2109⟩,⟨(R (R Z3094 u44 44) u58 58),Z6570,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z481,(R (R Z4274 u22 22) u86 86),(R (R Z7673 u44 44) u92 92),Z481⟩,⟨Z1397,(R Z5187 u112 112),Z1397,Z1397⟩,⟨Z2348,(R Z6024 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z6738 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4720 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1606,Z1606⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6184,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3456,Z6913,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,Z7159,(R u1 Z90 1)⟩,⟨(R Z810 u112 112),(R (R Z4939 u22 22) u86 86),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u102 Z1959 102),(R Z5639 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u104 Z2888 104),(R Z6459 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,Z7444,(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2189,Z5915,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6610 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4304 u22 22) u86 86),(R Z7709 u116 116),(R u15 Z524 15)⟩,⟨Z1455,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1455,Z1455⟩,⟨(R u102 Z2383 102),Z6064,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3271 63),(R Z6784 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,(R Z4754 u90 90),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R Z6214 u44 44),Z2658,Z2658⟩,⟨Z3501,(R Z6996 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z156,Z3759,(R Z7224 u116 116),Z156⟩,⟨Z917,Z4964,Z917,Z917⟩,⟨(R Z2001 u40 40),(R Z5728 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6496,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4059 u22 22) u86 86),(R Z7568 u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1285 u90 90),(R (R Z5108 u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2238,(R Z5978 u68 68),Z2238,Z2238⟩,⟨(R Z3203 u58 58),Z6667,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z573,(R (R Z4408 u90 90) u112 112),(R (R Z7760 u44 44) u116 116),Z573⟩,⟨Z1497,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1497,Z1497⟩,⟨(R (R Z2479 u40 40) u44 44),Z6103,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3324,(R Z6829 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z717,(R (R (R Z4792 u22 22) u86 86) u106 106),Z717,Z717⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨(R u113 Z2732 113),(R Z6248 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,Z7042,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7103,(R u65 Z23 65)⟩,⟨(R u79 Z745 79),Z4836,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5539 u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u102 Z2793 102),(R Z6338 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,Z7253,(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),Z5004,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,(R Z5779 u112 112),Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z6548,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4257 u22 22) u86 86) u90 90),(R Z7643 u92 92),(R u65 Z450 65)⟩,⟨Z1366,Z5152,Z1366,Z1366⟩,⟨Z2319,(R Z6008 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4633 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),(R (R Z5371 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),(R Z6152 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R (R Z6878 u68 68) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7131,(R u1 Z42 1)⟩,⟨(R u15 Z763 15),(R Z4907 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1905 102),Z5600,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),(R Z6430 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3873,(R Z7332 u92 92),(R u102 Z282 102)⟩,⟨(R u88 Z1158 88),Z5042,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 Z3100 122),(R Z6584 u44 44),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z496,(R (R Z4284 u22 22) u86 86),(R (R Z7680 u44 44) u92 92),Z496⟩,⟨Z1404,(R (R Z5314 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2354,Z6035,Z2354,Z2354⟩,⟨(R u127 Z3258 127),(R Z6746 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,Z4736,Z676,Z676⟩,⟨(R Z1631 u24 24),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6194,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z6971 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,(R Z7167 u116 116),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4944 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5653,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6472 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3980,(R Z7458 u116 116),(R u79 Z341 79)⟩,⟨Z1235,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5942 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4316 u90 90),(R Z7727 u116 116),(R u79 Z539 79)⟩,⟨Z1478,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1478,Z1478⟩,⟨Z2401,Z6071,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z6808 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z705,(R Z4761 u106 106),Z705,Z705⟩,⟨(R Z1733 u38 38),(R (R Z5417 u22 22) u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2671 u20 20),Z6219,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3517,Z7005,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3763,(R Z7232 u92 92),(R Z165 u20 20)⟩,⟨(R Z941 u20 20),(R Z4971 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2007 104),(R Z5737 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 Z2992 122),Z6504,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z406,Z4080,Z7578,Z406⟩,⟨Z1290,(R Z5114 u90 90),Z1290,Z1290⟩,⟨Z2277,(R (R Z5982 u68 68) u92 92),Z2277,Z2277⟩,⟨Z3213,(R Z6676 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R Z588 u44 44),(R Z4420 u90 90),(R Z7787 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R (R Z5352 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2513 49),Z6112,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3328,(R (R Z6834 u44 44) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z721,(R (R Z4796 u22 22) u86 86),Z721,Z721⟩,⟨Z1796,Z5508,Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z6260,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7049,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7058,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4813 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z5519 u90 90),Z1809,Z1809⟩,⟨Z2755,(R Z6283 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z200 1),Z3773,Z7238,(R u1 Z200 1)⟩,⟨(R u84 Z952 84),(R Z4977 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,(R Z5747 u112 112),Z2029,Z2029⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6520,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z421 1),Z4112,(R Z7594 u116 116),(R u1 Z421 1)⟩,⟨Z1299,(R Z5131 u106 106),Z1299,Z1299⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5988 u68 68),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3219,(R Z6684 u44 44),Z3219,Z3219⟩⟩,⟨⟨Z604,Z4524,(R (R Z7809 u44 44) u116 116),Z604⟩,⟨Z1512,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z6128,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R (R Z6843 u44 44) u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R (R Z7113 u44 44) u92 92),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4854,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5562 u90 90) u112 112),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2814 63),Z6408,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3830,Z7261,Z244⟩,⟨Z1069,Z5010,Z1069,Z1069⟩,⟨Z2095,(R (R Z5819 u106 106) u112 112),Z2095,Z2095⟩,⟨(R u127 Z3061 127),Z6556,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,(R (R Z4264 u22 22) u86 86),(R Z7650 u92 92),Z465⟩,⟨Z1387,(R Z5172 u106 106),Z1387,Z1387⟩,⟨Z2340,(R Z6015 u68 68),Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R Z6727 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4660 u106 106) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5377 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6160 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,Z6890,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R Z7140 u44 44),(R u65 Z67 65)⟩,⟨(R u15 Z768 15),(R Z4914 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5606,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2860,(R Z6440 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z302 15),Z3878,(R Z7423 u92 92),(R u15 Z302 15)⟩,⟨Z1167,Z5054,Z1167,Z1167⟩,⟨Z2141,Z5856,Z2141,Z2141⟩,⟨(R u63 Z3126 63),(R Z6591 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4295 u22 22) u86 86),Z7691,(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1415 u20 20),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2364,Z6051,Z2364,Z2364⟩,⟨Z3264,(R Z6758 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z688,(R Z4744 u106 106),Z688,Z688⟩,⟨Z1659,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6200,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z6980 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7192,(R u65 Z129 65)⟩,⟨Z864,(R (R Z4949 u22 22) u86 86),Z864,Z864⟩,⟨(R u102 Z1968 102),(R (R Z5689 u106 106) u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2929 49),(R Z6480 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z353,Z4008,Z7466,Z353⟩,⟨Z1254,Z5091,Z1254,Z1254⟩,⟨Z2223,(R Z5959 u68 68),Z2223,Z2223⟩,⟨Z3177,Z6624,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R Z4379 u90 90),(R Z7736 u44 44),(R u79 Z551 79)⟩,⟨Z1483,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6084 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u112 112),(R (R Z6820 u68 68) u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z710,(R (R Z4784 u22 22) u86 86),Z710,Z710⟩,⟨(R u102 Z1757 102),Z5451,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2707 49),Z6226,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R (R Z7028 u44 44) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,Z7074,(R u1 Z10 1)⟩,⟨(R u15 Z735 15),(R Z4820 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1815,(R Z5531 u90 90),Z1815,Z1815⟩,⟨(R (R Z2776 u22 22) u38 38),Z6311,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R Z7243 u44 44),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4987 u112 112),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2062 104),Z5752,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3019 63),Z6534,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4128 u22 22) u86 86),(R Z7633 u92 92),(R u65 Z434 65)⟩,⟨(R Z1312 u58 58),(R Z5141 u106 106),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2300,(R Z5994 u68 68),Z2300,Z2300⟩,⟨Z3223,Z6695,Z3223,Z3223⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4544,(R Z7837 u116 116),(R (R Z615 u68 68) u92 92)⟩,⟨Z1529,(R (R Z5363 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2526 113),Z6135,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z6852 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7118,Z35⟩,⟨(R u79 Z755 79),Z4858,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),(R (R Z5569 u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6414,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3858,Z7279,(R Z268 u22 22)⟩,⟨(R Z1074 u86 86),(R Z5029 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2105,(R Z5832 u112 112),Z2105,Z2105⟩,⟨Z3071,Z6562,Z3071,Z3071⟩⟩,⟨⟨Z475,(R (R Z4270 u22 22) u86 86),(R (R Z7662 u44 44) u92 92),Z475⟩,⟨(R Z1392 u92 92),(R Z5177 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2344,(R (R Z6020 u68 68) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z6735 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4684,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5381 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6172,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,Z6899,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,Z7148,(R u65 Z71 65)⟩,⟨(R u79 Z789 79),Z4918,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1955 102),(R Z5632 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6454 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3883,(R (R Z7431 u92 92) u116 116),(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5076 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2158 u44 44),Z5890,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3137 63),Z6596,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7700 u44 44),(R u15 Z517 15)⟩,⟨(R Z1420 u20 20),(R (R Z5324 u22 22) u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R Z2372 u38 38),Z6060,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3268 63),(R (R Z6767 u68 68) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,Z4748,Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5409 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),Z6210,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3496,Z6990,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z150,Z3747,Z7216,Z150⟩,⟨(R Z888 u20 20),Z4955,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,(R Z5713 u112 112),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6486 u92 92),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4040,(R Z7483 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1274,(R Z5103 u90 90),Z1274,Z1274⟩,⟨Z2235,(R Z5964 u68 68),Z2235,Z2235⟩,⟨(R Z3199 u58 58),Z6660,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z562,(R Z4400 u90 90),Z7746,Z562⟩,⟨Z1494,(R (R Z5342 u22 22) u86 86),Z1494,Z1494⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6091 u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,(R (R Z6825 u68 68) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z714,(R (R Z4788 u22 22) u86 86),Z714,Z714⟩,⟨Z1782,Z5459,Z1782,Z1782⟩,⟨Z2724,Z6242,Z2724,Z2724⟩,⟨Z3542,(R Z7034 u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7097,(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4825 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,(R Z5536 u90 90),Z1822,Z1822⟩,⟨Z2781,Z6328,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3811,Z7248,(R u65 Z225 65)⟩,⟨Z1038,Z4994,Z1038,Z1038⟩,⟨(R u104 Z2075 104),(R Z5769 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3031 63),Z6539,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4253 u22 22) u86 86),(R Z7639 u92 92),(R u65 Z446 65)⟩,⟨Z1349,Z5146,Z1349,Z1349⟩,⟨Z2304,(R Z5999 u68 68),Z2304,Z2304⟩,⟨(R u63 Z3234 63),(R Z6704 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4576 u112 112),(R Z7849 u116 116),(R u15 Z619 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5368 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R (R Z6874 u44 44) u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z7125 u116 116),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),(R Z4900 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R Z5580 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z6419,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3864,(R Z7287 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1153 u24 24),(R Z5037 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,(R Z5842 u106 106),Z2121,Z2121⟩,⟨(R (R Z3095 u44 44) u58 58),Z6571,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z483,(R (R Z4275 u22 22) u86 86),(R Z7674 u92 92),Z483⟩,⟨Z1398,(R Z5189 u112 112),Z1398,Z1398⟩,⟨Z2349,Z6031,Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R Z6739 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4728,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R (R Z5395 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6186 u92 92),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3458,(R Z6914 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R Z7160 u116 116),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4940 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1960 102),(R Z5643 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u88 Z2889 88),(R Z6460 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3910 u22 22) u86 86),Z7445,(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2203,Z5918,Z2203,Z2203⟩,⟨(R u127 Z3153 127),(R Z6611 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4309 u22 22) u86 86),(R Z7720 u116 116),(R u15 Z525 15)⟩,⟨Z1467,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1467,Z1467⟩,⟨Z2384,Z6066,Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R Z6785 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,Z4755,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2659,(R Z6215 u44 44),Z2659,Z2659⟩,⟨Z3503,Z6997,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7227 u92 92),Z159⟩,⟨Z934,(R Z4966 u90 90),Z934,Z934⟩,⟨(R Z2002 u40 40),Z5731,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6499,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4060 u22 22) u86 86),(R Z7569 u92 92),(R u88 Z393 88)⟩,⟨(R Z1286 u90 90),(R Z5110 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2240,(R Z5979 u68 68),Z2240,Z2240⟩,⟨(R u122 Z3208 122),Z6668,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z576,(R Z4412 u90 90),(R Z7763 u116 116),Z576⟩,⟨Z1499,(R (R Z5349 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6104,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z6830 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z718,(R (R Z4793 u22 22) u86 86),Z718,Z718⟩,⟨Z1788,Z5465,Z1788,Z1788⟩,⟨(R u113 Z2733 113),Z6250,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,Z7043,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7104 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z746 79),Z4838,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1845 104),(R Z5540 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u102 Z2796 102),(R Z6340 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7254 u116 116),(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),(R Z5005 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2086,(R Z5783 u112 112),Z2086,Z2086⟩,⟨(R u127 Z3050 127),(R Z6551 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4259 u22 22) u86 86) u90 90),(R Z7646 u92 92),(R u65 Z452 65)⟩,⟨Z1367,(R Z5153 u112 112),Z1367,Z1367⟩,⟨Z2326,(R (R Z6010 u44 44) u68 68),Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z6720 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4636 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5372 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z6155,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z6879 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R Z7132 u44 44),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),Z4908,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),(R Z5601 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R Z6431 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z284,Z3874,(R (R Z7338 u44 44) u92 92),Z284⟩,⟨(R u88 Z1159 88),(R Z5043 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),(R (R Z5847 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 Z3109 122),Z6586,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4285 u22 22) u86 86) u106 106),(R (R Z7682 u92 92) u116 116),(R Z506 u90 90)⟩,⟨Z1406,(R (R Z5315 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2355,Z6036,Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R (R Z6752 u68 68) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z679,(R Z4737 u90 90),Z679,Z679⟩,⟨(R u88 Z1646 88),(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2598 49),Z6195,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z6972 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7168,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5656 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6473 u44 44) u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3985 u22 22) u86 86),Z7462,(R u79 Z343 79)⟩,⟨Z1236,(R (R Z5085 u22 22) u86 86),Z1236,Z1236⟩,⟨(R Z2214 u44 44),(R Z5954 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R Z6618 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4356 u112 112),Z7728,(R u79 Z543 79)⟩,⟨Z1479,(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6809 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z706,Z4762,Z706,Z706⟩,⟨(R Z1734 u38 38),(R Z5420 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2672 u20 20),Z6220,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3519,(R Z7006 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3764,(R (R Z7233 u44 44) u92 92),(R Z166 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z4972 u90 90) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2009 104),Z5738,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z3002 122),Z6512,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u1 Z408 1),Z4089,(R Z7583 u44 44),(R u1 Z408 1)⟩,⟨Z1291,Z5116,Z1291,Z1291⟩,⟨Z2278,(R (R Z5983 u68 68) u92 92),Z2278,Z2278⟩,⟨(R u122 Z3214 122),(R (R Z6679 u44 44) u116 116),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R Z589 u44 44),Z4428,(R (R Z7788 u44 44) u116 116),(R Z589 u44 44)⟩,⟨Z1504,(R (R Z5353 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6119,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z6835 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z722,(R (R Z4797 u22 22) u86 86),Z722,Z722⟩,⟨Z1797,(R Z5510 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2744 113),Z6264,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3582,(R Z7050 u116 116),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z7063 u44 44),(R u1 Z6 1)⟩,⟨(R u15 Z731 15),(R Z4815 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,(R Z5521 u90 90),Z1812,Z1812⟩,⟨Z2764,(R Z6284 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3774,Z7239,(R u1 Z201 1)⟩,⟨(R u84 Z953 84),(R Z4978 u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5749 u112 112),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),(R Z6522 u116 116),(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4125 u22 22) u86 86),(R Z7602 u116 116),(R u1 Z423 1)⟩,⟨Z1300,(R Z5134 u112 112),Z1300,Z1300⟩,⟨(R Z2293 u112 112),(R Z5990 u68 68),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u122 Z3220 122),(R Z6690 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4528 u106 106),(R Z7810 u44 44),(R (R Z612 u68 68) u92 92)⟩,⟨Z1513,(R (R Z5360 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2522 49),Z6130,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3359,(R Z6844 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7114 u92 92),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R Z4855 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R (R Z5566 u90 90) u106 106),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3831,(R Z7262 u116 116),Z247⟩,⟨(R Z1070 u86 86),Z5011,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,(R Z5820 u106 106),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z6558 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z466,(R (R Z4265 u22 22) u86 86),(R Z7654 u92 92),Z466⟩,⟨(R Z1388 u92 92),(R Z5173 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2341,(R Z6016 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4664 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5378 u22 22) u86 86) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6163,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,Z6891,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,Z7141,(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4915,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5610 u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2870,Z6442,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R Z7424 u92 92),(R u15 Z308 15)⟩,⟨Z1168,(R (R Z5073 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2143,(R Z5863 u112 112),Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R Z6592 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R Z4297 u22 22) u86 86) u112 112),(R Z7692 u44 44),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1416 u20 20),(R (R Z5321 u22 22) u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2367,Z6052,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R (R Z6759 u44 44) u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4745,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5405 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6202,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R Z6987 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,Z7194,(R u65 Z130 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4950 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u102 Z1969 102),(R Z5692 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2932 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z354,(R Z4024 u106 106),(R Z7476 u116 116),Z354⟩,⟨Z1260,(R Z5098 u112 112),Z1260,Z1260⟩,⟨Z2224,(R Z5960 u68 68),Z2224,Z2224⟩,⟨Z3185,(R Z6654 u44 44),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z555 79),(R Z4384 u90 90),Z7737,(R u79 Z555 79)⟩,⟨Z1490,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6087,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R Z6821 u68 68) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R (R Z4785 u22 22) u86 86) u90 90),Z711,Z711⟩,⟨(R Z1762 u106 106),Z5454,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2712 49),Z6227,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3538,(R Z7029 u44 44),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7077 u44 44),(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R Z4821 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R Z5532 u90 90),Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),Z6312,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3800,Z7244,(R u1 Z212 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z4988,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R u104 Z2063 104),(R Z5761 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3024 63),Z6535,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4136 u90 90),(R Z7635 u92 92),(R u65 Z437 65)⟩,⟨(R Z1313 u58 58),Z5143,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2301,(R Z5995 u68 68),Z2301,Z2301⟩,⟨Z3227,(R Z6701 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4548,(R Z7840 u116 116),(R (R Z616 u68 68) u92 92)⟩,⟨Z1530,(R (R Z5365 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z6854 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7120,(R u1 Z36 1)⟩,⟨(R u79 Z757 79),(R Z4884 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),(R (R Z5571 u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6415,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3860,(R Z7283 u44 44),(R Z269 u38 38)⟩,⟨Z1075,Z5030,Z1075,Z1075⟩,⟨Z2107,(R Z5834 u112 112),Z2107,Z2107⟩,⟨Z3089,Z6563,Z3089,Z3089⟩⟩,⟨⟨Z478,(R (R Z4272 u22 22) u86 86),(R (R Z7664 u92 92) u116 116),Z478⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2345,(R Z6022 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4700,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6174,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3452,Z6906,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3704,(R Z7149 u116 116),(R Z87 u68 68)⟩,⟨(R u79 Z790 79),(R (R Z4937 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1956 102),(R Z5633 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6455 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3884,Z7436,(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5077 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5902,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3140 63),Z6607,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4301 u22 22) u86 86),Z7701,(R u15 Z518 15)⟩,⟨Z1447,(R (R Z5325 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2373 u38 38),Z6062,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3269 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R (R Z4752 u22 22) u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5411 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6211,Z2652,Z2652⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3756,Z7217,Z152⟩,⟨(R Z889 u22 22),Z4958,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1989,Z5716,Z1989,Z1989⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6488 u92 92),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4057 u22 22) u86 86),(R Z7486 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),(R Z5104 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2236,(R Z5966 u68 68),Z2236,Z2236⟩,⟨(R Z3200 u58 58),(R Z6663 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z565,(R Z4401 u90 90),(R Z7756 u116 116),Z565⟩,⟨Z1495,(R (R Z5344 u22 22) u86 86),Z1495,Z1495⟩,⟨(R Z2477 u44 44),(R Z6092 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z715,(R (R Z4789 u22 22) u86 86),Z715,Z715⟩,⟨Z1783,(R Z5460 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,Z7040,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7098,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),Z4827,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,(R Z5537 u90 90),Z1828,Z1828⟩,⟨(R u102 Z2787 102),(R Z6330 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7251,(R u65 Z226 65)⟩,⟨(R Z1044 u22 22),(R Z4995 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5770 u106 106) u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3037 63),Z6540,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4255 u22 22) u86 86),(R (R Z7640 u92 92) u116 116),(R u65 Z447 65)⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨Z2313,(R Z6000 u68 68),Z2313,Z2313⟩,⟨(R u63 Z3235 63),(R Z6713 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4580,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5369 u22 22) u86 86) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6150 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R (R (R Z6875 u44 44) u68 68) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7126,(R u1 Z40 1)⟩,⟨(R u15 Z761 15),(R (R Z4905 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),(R (R Z5583 u90 90) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z6420,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3866,(R Z7290 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z5038 u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R (R Z5843 u106 106) u112 112),Z2122,Z2122⟩,⟨(R Z3096 u44 44),Z6572,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z484,(R (R Z4276 u22 22) u86 86),(R (R Z7678 u44 44) u92 92),Z484⟩,⟨Z1400,Z5192,Z1400,Z1400⟩,⟨Z2351,Z6032,Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R Z6744 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,Z4733,Z669,Z669⟩,⟨Z1629,(R (R Z5396 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2577 113),(R Z6188 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3460,Z6938,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z7163 u44 44),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4941 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5647 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6463 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3918 u90 90),(R Z7450 u116 116),(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2204,(R Z5934 u44 44),Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R Z6612 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4311 u22 22) u86 86),(R Z7723 u44 44),(R u15 Z530 15)⟩,⟨Z1470,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1470,Z1470⟩,⟨(R u102 Z2394 102),Z6067,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z703,Z4757,Z703,Z703⟩,⟨Z1712,(R (R Z5415 u22 22) u86 86),Z1712,Z1712⟩,⟨Z2664,(R Z6216 u44 44),Z2664,Z2664⟩,⟨Z3505,(R Z6998 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3761,(R Z7228 u92 92),(R Z162 u20 20)⟩,⟨Z935,(R Z4968 u90 90),Z935,Z935⟩,⟨(R u104 Z2004 104),(R Z5733 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6500,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4073,(R (R Z7573 u44 44) u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1287,(R (R Z5111 u90 90) u112 112),Z1287,Z1287⟩,⟨Z2241,(R Z5980 u68 68),Z2241,Z2241⟩,⟨(R u122 Z3209 122),(R Z6674 u44 44),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z579,(R Z4417 u90 90),(R Z7766 u116 116),Z579⟩,⟨Z1500,(R (R Z5350 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6106,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z6831 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z719,(R (R Z4794 u22 22) u86 86),Z719,Z719⟩,⟨Z1789,(R Z5469 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2738 113),Z6255,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,Z7047,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z7107 u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z4851,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1846,(R (R Z5544 u90 90) u106 106),Z1846,Z1846⟩,⟨(R Z2801 u86 86),Z6344,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,Z7255,(R u65 Z237 65)⟩,⟨Z1063,Z5007,Z1063,Z1063⟩,⟨Z2087,(R Z5784 u112 112),Z2087,Z2087⟩,⟨(R u127 Z3051 127),(R Z6552 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R (R (R Z4260 u22 22) u86 86) u90 90),(R (R Z7647 u44 44) u92 92),Z459⟩,⟨Z1381,Z5154,Z1381,Z1381⟩,⟨Z2327,(R (R Z6011 u44 44) u68 68),Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R Z6721 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4640,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5374 u22 22) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),Z6156,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R (R Z6881 u68 68) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z7133,(R u1 Z44 1)⟩,⟨(R u15 Z765 15),Z4910,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1907 102),Z5603,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2852 127),Z6434,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3875,(R Z7348 u44 44),(R u102 Z288 102)⟩,⟨(R u88 Z1161 88),Z5044,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),(R (R Z5849 u106 106) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6587,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z7683 u92 92),(R Z507 u106 106)⟩,⟨Z1407,(R (R Z5316 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2358,Z6039,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z6753 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z682,Z4739,Z682,Z682⟩,⟨(R u88 Z1647 88),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2609 49),Z6196,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R Z6977 u44 44) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R Z7170 u116 116),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4946 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5659 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6474 u44 44) u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3987 u22 22) u86 86),(R Z7463 u44 44),(R u79 Z344 79)⟩,⟨Z1247,(R (R Z5086 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2217,(R Z5955 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z6619 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4360,(R Z7730 u116 116),(R u79 Z544 79)⟩,⟨Z1480,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z707,(R Z4764 u112 112),Z707,Z707⟩,⟨(R Z1735 u38 38),Z5432,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2673 u20 20),(R Z6222 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3521,Z7007,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3765,(R Z7234 u92 92),(R Z167 u20 20)⟩,⟨(R u84 Z949 84),(R Z4974 u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2010 104),(R Z5739 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6514 u44 44),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u1 Z411 1),Z4091,Z7584,(R u1 Z411 1)⟩,⟨Z1293,(R Z5120 u106 106),Z1293,Z1293⟩,⟨Z2288,(R (R Z5984 u68 68) u92 92),Z2288,Z2288⟩,⟨(R u122 Z3215 122),(R (R Z6680 u44 44) u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4456 u112 112),(R Z7791 u116 116),(R Z590 u44 44)⟩,⟨Z1506,(R (R Z5355 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2515 49),(R Z6121 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R (R Z6836 u68 68) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z723,(R (R Z4798 u22 22) u86 86),Z723,Z723⟩,⟨Z1799,(R (R Z5514 u90 90) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2745 113),Z6272,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,Z7051,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33532 ok33532)
