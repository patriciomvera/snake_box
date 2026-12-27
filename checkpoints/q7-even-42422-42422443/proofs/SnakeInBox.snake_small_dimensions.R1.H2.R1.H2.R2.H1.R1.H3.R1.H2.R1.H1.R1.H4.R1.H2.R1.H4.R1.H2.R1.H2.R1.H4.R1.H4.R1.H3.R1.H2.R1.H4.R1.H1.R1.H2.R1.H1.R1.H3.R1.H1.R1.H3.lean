import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s35050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 1098986069003272260) (lf 57349)) (node (lf 1826967) (lf 136349911810076) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 891817738707189768) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 738667311682322444) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 3309941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 119858847760436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99739700883462732043010058) (lf 122606553202724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 765702103586127908) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728584) (lf 16643981379) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412517) (lf 864791188308672556) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618214931) (lf 860290895269298232) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615707) (lf 882796791798988838) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 8855355968876922372112) (lf 10268893321) (lf 10268893321)) (node (lf 864792845495992472) (lf 918836586887086138) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369947) (lf 122610311200848) (lf 8389369947) (lf 8389369947)) (node (lf 3260681) (lf 846777890921480248) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 10805813393) (lf 900822190524940316) (lf 10805813393) (lf 10805813393)) (node (lf 614467) (lf 1004396184787566604) (lf 614467) (lf 614467)) (node (lf 1621361844068098150) (lf 6936777489418304241676) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 1351112876580175884) (lf 113262180548666) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8634058124478159274122) (lf 105014501179430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 8117396144929766834212) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 981890282822516800) (lf 12013723795) (lf 12013723795)) (node (lf 12416622757) (lf 117661166649388) (lf 12416622757) (lf 12416622757)) (node (lf 2007251) (lf 1004410481660166204) (lf 2007251) (lf 2007251)) (node (lf 1056891) (lf 9002839863767970807850) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 102264782405656) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 963883583377424462) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 134153237332072) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 8117477220718175928376) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 10773132750418740527108) (lf 9150512887853136592924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 105012756414476) (lf 13490495621) (lf 13490495621)) (node (lf 16108044516) (lf 7748479264659274694668) (lf 16108044516) (lf 16108044516))) (node (node (lf 112709673787525) (lf 963859940119330832) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174817425) (lf 14631370842) (lf 16174817425) (lf 16174817425)) (node (lf 13758980237) (lf 1004406082405629994) (lf 13758980237) (lf 13758980237)) (node (lf 7986667575) (lf 9002893903664964468772) (lf 7986667575) (lf 7986667575))) (node (node (lf 1482905) (lf 85771570872336) (lf 1482905) (lf 1482905)) (node (lf 135802102669463) (lf 918844286823923758) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 107764957970500) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023615) (lf 990885382684540970) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 981868287690637336) (lf 10537361549) (lf 10537361549)) (node (lf 33539064504349) (lf 8043744298613848326220) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 8117306057544056471560) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 882808886426894396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 1015852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093634) (lf 1004406082002976804) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 76971720179724) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 1335340) (lf 11745239183) (lf 11745239183)) (node (lf 100617462112403) (lf 136354072559706) (lf 100617462112403) (lf 100617462112403)) (node (lf 999912930287337614) (lf 1004403883919212594) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077785) (lf 6936741474914936373286) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429659287) (lf 7084360451406527102992) (lf 14429659287) (lf 14429659287)) (node (lf 35737953542169) (lf 8043708256622689763380) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765696388745191374874) (lf 1004423676470984774) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249018049) (lf 8117414167024857743410) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 9150512885654113337368) (lf 270351) (lf 270351)) (node (lf 106115557187741) (lf 14966128703) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 7748515291257270468616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 1098981670956761148) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 990902974870585418) (lf 155655)) (node (lf 1318945) (lf 864776894657429532) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705601592) (lf 1004418174752014344) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 6936723446222775697420) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609028) (lf 3424633) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 837765199679471754) (lf 102266795671606) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206509478091) (lf 1004396186532397094) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 801730898994544676) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715085) (lf 105564055535660) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 109963645501484) (lf 64325524299813) (lf 64325524299813)) (node (lf 14698602707) (lf 1004411580903374904) (lf 14698602707) (lf 14698602707)) (node (lf 16846315707) (lf 6789203553321033809962) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458905) (lf 9150512881256066826256) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120780440) (lf 963880284305670208) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725718605853) (lf 122609640079442) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195149) (lf 7453367412465659838520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 12953329809) (lf 900825489059872796) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 1004403881369075724) (lf 1663171) (lf 1663171)) (node (lf 1958123) (lf 7231952416195958210572) (lf 1958123) (lf 1958123))) (node (node (lf 15944059559941) (lf 3473791) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 12483264570) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921869) (lf 122606687289382) (lf 44535388921869) (lf 44535388921869)) (node (lf 13724936101522781798452) (lf 7305757420083579682852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161436819) (lf 117661167542358) (lf 14161436819) (lf 14161436819)) (node (lf 16443154597) (lf 927853678659469356) (lf 16443154597) (lf 16443154597)) (node (lf 2007237) (lf 122608163618876) (lf 2007237) (lf 2007237)) (node (lf 14093889000144529899582) (lf 846770193803214890) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12550627467) (lf 113259898847256) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 113263120449614) (lf 138001260044443) (lf 138001260044443)) (node (lf 8657772625) (lf 6936606350433440595976) (lf 8657772625) (lf 8657772625)) (node (lf 3359007) (lf 990893079265935416) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 11677319212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 105012756545548) (lf 1630279) (lf 1630279)) (node (lf 16107995340) (lf 9002857861673805905932) (lf 16107995340) (lf 16107995340))) (node (node (lf 7526974222789667537028) (lf 819744752580083736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131954281660560) (lf 113263388508236) (lf 131954281660560) (lf 131954281660560)) (node (lf 990904631520952460) (lf 1004411579963850794) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 990882084149657636) (lf 16712130743) (lf 16712130743))) (node (node (lf 1482885) (lf 100065222246416) (lf 1482885) (lf 1482885)) (node (lf 7010591510958326464662) (lf 7084387492795500675124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 122608700555332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105473) (lf 6936804531906789441586) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 7896017195049270280216) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 981896877275037772) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 8117333079141820743688) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 882808888037507132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188959098322862084) (lf 3260777) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 819750800901554310) (lf 105564793733166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 1004411579561197604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 76972793987084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 16644014200) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 1004410480989077554) (lf 5436465229) (lf 5436465229)) (node (lf 66527500640313) (lf 6936804525309719674918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 8855247882485865283600) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404404) (lf 981883683135504436) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 121510733373595) (lf 111063492853834) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 9002893911361545863218) (lf 3195139) (lf 3195139))) (node (node (lf 10551816850932691550222) (lf 9150566928849641881624) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 105565801365684) (lf 1004392885984198664) (lf 105565801365684) (lf 105565801365684)) (node (lf 7047258149) (lf 990866690986868744) (lf 7047258149) (lf 7047258149)) (node (lf 3326259) (lf 909834882237677636) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 6980042832) (lf 1204357)) (node (lf 270365) (lf 85770228826140) (lf 270365) (lf 270365)) (node (lf 12953559225) (lf 105012488110088) (lf 12953559225) (lf 12953559225)) (node (lf 16577781927) (lf 6789167508031340363788) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 113261912113206) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 1004403883113906214) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 9002812838871671652388) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570224147) (lf 10939760684) (lf 5570224147) (lf 5570224147)) (node (lf 12685058227) (lf 102262903357484) (lf 12685058227) (lf 12685058227)) (node (lf 14698569875) (lf 105015709204536) (lf 14698569875) (lf 14698569875)) (node (lf 1130536563082215610) (lf 6936804527508742930474) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 67624059232299) (lf 918839885421969472) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718491165) (lf 120959097602136) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375377) (lf 9002893914660080746552) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 918844285615964188) (lf 352291) (lf 352291)) (node (lf 1459208065340948484) (lf 891817738975625228) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040943819) (lf 828739303156154380) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 734172510832263184) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140421) (lf 122606687420454) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443662517) (lf 846766895805202468) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147990675) (lf 1117012567442522202) (lf 12147990675) (lf 12147990675)) (node (lf 65424633159703) (lf 963883575726948396) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254355) (lf 1004423675799896124) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105567) (lf 9002857878166480322602) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 136349643374616) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 117661166960726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585337443484827680) (lf 8117197971152999383048) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3522847) (lf 945857083797553208) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682161262724) (lf 12885426220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118211393167559) (lf 1004393987374891044) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 8117450174931155845132) (lf 7584211023) (lf 7584211023))) (node (node (lf 918820095555379332) (lf 89620667007004) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 32439284441139) (lf 136353133035596) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556295) (lf 1004418177033715754) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 945846088681275428) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 113259361976336) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 864790092823658548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 122608700686404) (lf 5973401625) (lf 5973401625)) (node (lf 8658067521) (lf 828760193340211250) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638221) (lf 927851484602286104) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 9150566958536455831630) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 6936804508817045258248) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 8117477222917199183932) (lf 3457325) (lf 3457325)))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 11677958190) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 122606553006116) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657386792662138960) (lf 6936723459416915230756) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1187857) (lf 1638467) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 819754091852234796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434513) (lf 105015306485810) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303956283577) (lf 828753596807315494) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 48929945346057) (lf 9150449830861283524624) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614297269) (lf 900825491073138746) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407790235) (lf 122609103208522) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 1098976173398556722) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 98966515908636) (lf 1564833) (lf 1564833)) (node (lf 105565801316508) (lf 1004396184519131144) (lf 105565801316508) (lf 105565801316508)) (node (lf 2007269) (lf 6567779557548658819084) (lf 2007269) (lf 2007269)) (node (lf 3522871) (lf 945863679390908484) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 134148204068944) (lf 1204359)) (node (lf 4362346513) (lf 8043591149838238384156) (lf 4362346513) (lf 4362346513)) (node (lf 17248559289) (lf 1004392886252634124) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860044900) (lf 765688908372852748) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 12214829110) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478226456770) (lf 1004410480183771174) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224480056519836713138) (lf 7453313358275015016484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237139) (lf 927843788759089210) (lf 1237139) (lf 1237139)) (node (lf 16443154611) (lf 1116998268757737516) (lf 16443154611) (lf 16443154611)) (node (lf 16443482323) (lf 122607895380024) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025499227619388) (lf 828755795293700138) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6107127827) (lf 10200907800) (lf 6107127827) (lf 6107127827)) (node (lf 103916399648939) (lf 981896882375311436) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738461) (lf 134153237332056) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 891813888269008952) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 8043699236229295472668) (lf 1400995) (lf 1400995)) (node (lf 13758963909) (lf 105012756348940) (lf 13758963909) (lf 13758963909)) (node (lf 15772246187) (lf 7231970430594467725324) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 819744752043212816) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 12885917760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980293) (lf 1004400584847409194) (lf 13758980293) (lf 13758980293)) (node (lf 1117027414004498612) (lf 7453367401470543560740) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12147990681) (lf 7084234350616960499728) (lf 12147990681) (lf 12147990681)) (node (lf 101717107957911) (lf 119855089664044) (lf 101717107957911) (lf 101717107957911)) (node (lf 12617969311018801217558) (lf 891820491177246788) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056415) (lf 8117477213021594533930) (lf 2056415) (lf 2056415))) (node (node (lf 10478164998020239958042) (lf 837753097467297816) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738222026797) (lf 136352864632952) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 7231862342004387381256) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 990893080071340088) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 14362001452) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497927) (lf 1004400584444756004) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 909804095912099852) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 981874339434151964) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 131955757547606) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12322920481182758518798) (lf 105014769811498) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528440393833) (lf 1098968476817227812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 9664692240) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 109963243388980) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 108864469598278) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056881) (lf 9002839868166017318962) (lf 1056881) (lf 1056881))) (node (node (lf 121508719730829) (lf 109961364340760) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 1117024657305698416) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 846751502105542664) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 103361072988220) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499205) (lf 3539313) (lf 110510650499205) (lf 110510650499205)) (node (lf 58827026571307) (lf 13423247412) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 122606553071652) (lf 1663051) (lf 1663051)) (node (lf 2105585) (lf 7231889378995314442276) (lf 2105585) (lf 2105585))) (node (node (lf 44531361882121) (lf 14362632278) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 963869282075574316) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 1004423675128807474) (lf 7583965201) (lf 7583965201)) (node (lf 136905708437688) (lf 7231970444888118886438) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10330573028833030774806) (lf 1080973871396290576) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 106115288703129) (lf 864793391358541882) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956933029609626) (lf 1099000918181838922) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 1098976173398753330) (lf 3482023) (lf 3482023))) (node (node (lf 1564827) (lf 112160655638556) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 860290892048072712) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 7453223273088327909388) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 1098986069003206724) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 1098986069003403332) (lf 90117)) (node (lf 1564815) (lf 10469998620) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 1004411577682149384) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 9002749775282748817420) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3342709) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 131953475846196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1098983323445657636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255332403) (lf 9002776810074652622884) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956877) (lf 1335420) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 109963377033260) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470512453668972421186) (lf 1004406083345154104) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615675) (lf 882796792335859750) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393367) (lf 9150503874056812068880) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120780468) (lf 981886981670387770) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241869853) (lf 12818645072) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 846777891995222072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 8855274910680699322396) (lf 12953329821) (lf 12953329821)) (node (lf 680003) (lf 860285394758287372) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 801717704855011340) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 122606687223846) (lf 1679437) (lf 1679437)) (node (lf 112434676557187077582389300) (lf 828752498369429540) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 1080969474624847936) (lf 14161207443) (lf 14161207443)) (node (lf 16443187381) (lf 131954818023468) (lf 16443187381) (lf 16443187381)) (node (lf 16443482309) (lf 891817742196850748) (lf 16443482309) (lf 16443482309)) (node (lf 1056879) (lf 7231970447087142141994) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 105563317338136) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 981897981886939214) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241853521) (lf 134155384815720) (lf 6241853521) (lf 6241853521)) (node (lf 3473693) (lf 909828286778523704) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 10773348927599370608674) (lf 9150566931048665137180) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15369609413) (lf 122604942458892) (lf 15369609413) (lf 15369609413)) (node (lf 131957100675276) (lf 846753701665669132) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 112710479126669) (lf 981874338628845584) (lf 112710479126669) (lf 112710479126669)) (node (lf 12886327440) (lf 16107765872) (lf 12886327440) (lf 12886327440)) (node (lf 14832738501) (lf 882810541734133802) (lf 14832738501) (lf 14832738501)) (node (lf 16712130803) (lf 891802891542118436) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990661) (lf 900805697044971536) (lf 12147990661) (lf 12147990661)) (node (lf 100617327796375) (lf 927851486078681134) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 122608700489796) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958111) (lf 93465468338218) (lf 1958111) (lf 1958111))) (node (node (lf 12684861595) (lf 1116976278525018136) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860085) (lf 8855401037858544992332) (lf 68723570860085) (lf 68723570860085)) (node (lf 942147) (lf 9002749773083725561864) (lf 942147) (lf 942147)) (node (lf 3309863) (lf 7748515319844572790844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 98967723868206) (lf 100617059360903) (lf 100617059360903)) (node (lf 7896134315035445444742) (lf 882810541331480612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 990868890010124300) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 548908) (lf 13892722831) (lf 13892722831)) (node (lf 133602945179827) (lf 14630748250) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998050958) (lf 860290894866645042) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306077753) (lf 7453250308979743342630) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 900818891184701456) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 9150512901047276126260) (lf 66524816023605) (lf 66524816023605)) (node (lf 12765696388745191309338) (lf 108864469794886) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17248952513) (lf 9002857882564526833714) (lf 17248952513) (lf 17248952513))) (node (node (lf 221207) (lf 8043744270026546003992) (lf 221207) (lf 221207)) (node (lf 103916399665309) (lf 860264503768612872) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 882780299661443080) (lf 1876069) (lf 1876069)) (node (lf 3227955) (lf 990895279094595644) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 111057654382666) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 109961632120860) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 105012487979016) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 747674509326467084) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 1053944579064422562) (lf 105565330604086) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813212455051) (lf 860285396503117862) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662547) (lf 801730899531415588) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715081) (lf 13422321708) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447603) (lf 918836583665713196) (lf 103916265447603) (lf 103916265447603)) (node (lf 16309215443) (lf 1004413779926663224) (lf 16309215443) (lf 16309215443)) (node (lf 16846250203) (lf 6936777505910978658346) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416393353) (lf 8855401004873196158992) (lf 12416393353) (lf 12416393353)) (node (lf 1116998273120764056) (lf 109964048695360) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 8389369933) (lf 1004423677276291154) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 882806687403638840) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 7600923335263932383260) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 860290892316508172) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 7305739392490930634764) (lf 2056427) (lf 2056427))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 13423345728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458688581) (lf 990896932522786854) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936103172250566708) (lf 7453331372673524531236) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537345171) (lf 131954818441328) (lf 10537345171) (lf 10537345171)) (node (lf 9002857885867424759972) (lf 1080976068271767596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134155184259268) (lf 1004418178241675324) (lf 134155184259268) (lf 134155184259268)) (node (lf 2105595) (lf 846770194340085802) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 117657945423896) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 981902379933450326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973352481) (lf 7231754255613330292744) (lf 5973352481) (lf 5973352481)) (node (lf 3408159) (lf 101162049732664) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 98967120789636) (lf 12080021548) (lf 98967120789636) (lf 98967120789636)) (node (lf 56630687948871) (lf 122604942589964) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 7453367388276404027404) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 864780748853870616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131954281660560) (lf 117661435084876) (lf 131954281660560) (lf 131954281660560)) (node (lf 1695823) (lf 1004413778987139114) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 90166933454884) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733705035399300) (lf 105562780467216) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076653869361651925158) (lf 837768495059386420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 990899682979577924) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658067577) (lf 7231952437086679138354) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813389) (lf 7527136356769936703512) (lf 10805813389) (lf 10805813389)) (node (lf 35738221977645) (lf 8043744299713359953998) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 7231925392399170682888) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 9002893916859104002108) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1035927981531652258) (lf 13423198254) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514274869385) (lf 909832139095752740) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 1098955282677825548) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 12483584058) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 810743593928343596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 891817741525762098) (lf 62127843434573) (lf 62127843434573)) (node (lf 113643749955258445950812216) (lf 7231952430489609371686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 900825488254566416) (lf 14429905047) (lf 14429905047)) (node (lf 11511308769138242387992) (lf 963880283634581558) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 138003542139035) (lf 122609103142986) (lf 138003542139035) (lf 138003542139035)) (node (lf 3219847) (lf 9002902918560800620594) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 981868289972715544) (lf 1319067) (lf 1319067)) (node (lf 864795044787683484) (lf 860278797419986952) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852564549) (lf 9002956938666584981512) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 909834882774548548) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 134148203937872) (lf 1335429)) (node (lf 2214797329) (lf 6715398554930970476572) (lf 2214797329) (lf 2214797329)) (node (lf 12953559201) (lf 122604674154504) (lf 12953559201) (lf 12953559201)) (node (lf 15503777959) (lf 7231889365801174908940) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898341) (lf 117659958689846) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416439435) (lf 860290894061338662) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 6936804524210208047140) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 927840490224205876) (lf 3422773267) (lf 3422773267)) (node (lf 134702859460787) (lf 109964048203820) (lf 134702859460787) (lf 134702859460787)) (node (lf 133605092909203) (lf 122607895248952) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727732084797) (lf 7231952432688632627242) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3959660571) (lf 7084252369413516525592) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 927847084676726848) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 122610311200856) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 891813886658396216) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 981894680399265820) (lf 417827) (lf 417827)) (node (lf 11953940561512599404548) (lf 1004411577950584844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 8117396131735627300876) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 10939924496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 119859653066816) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 1098983323579875366) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114405) (lf 8117414159328276348964) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286291) (lf 119857707188314) (lf 1286291) (lf 1286291)) (node (lf 93696104730989123407855638) (lf 1080977167783411756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 105015977771068) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105535) (lf 882798990822244394) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 10201563160) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 1117012567778066522) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 6272631650169745866760) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 990893079266000952) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682161262724) (lf 1638444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127007486189767) (lf 860280998322323492) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 882782499758440460) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 837759151358033948) (lf 1171471) (lf 1171471)) (node (lf 30240126951443) (lf 13691224140) (lf 30240126951443) (lf 30240126951443)) (node (lf 43435743043599) (lf 105014769680426) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 9002956954059747770404) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 117657408552976) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 927851486481334324) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 1098986074036666436) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658034801) (lf 828760193877082162) (lf 8658034801) (lf 8658034801))) (node (node (lf 12684861581) (lf 963880281621315608) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311917) (lf 9150566962934502342742) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 828737103596027912) (lf 1990887) (lf 1990887)) (node (lf 3506477) (lf 945859281344397372) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110510650499207) (lf 3457393) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 945860936114782244) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657395039200723024) (lf 747687704002871332) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9346855575561) (lf 1638595) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 837768490630152236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965261) (lf 1004418177570586674) (lf 7583965261) (lf 7583965261)) (node (lf 140754200477940) (lf 8117396146029278461990) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48932092846089) (lf 918844284810657808) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719513) (lf 7527136375461634375738) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675210) (lf 1004423676739420234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 9002956961756329164850) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 1564735) (lf 860285394489851912) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 6789140486433576091660) (lf 1876165) (lf 1876165)) (node (lf 3211577) (lf 107758045757508) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 120953259130968) (lf 1335431)) (node (lf 270353) (lf 810733703155580956) (lf 270353) (lf 270353)) (node (lf 9445602264933595545760) (lf 860278797688422412) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 8117333081340843999244) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 1351112876580225060) (lf 105565599039546) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 8043708269824413548682) (lf 1004411579695415334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007157) (lf 828752496758816804) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 981886984287633466) (lf 1269907) (lf 1269907)) (node (lf 103916265447589) (lf 105561438289964) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 1098983324787834936) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 828755795830571050) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 95667712540696) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 1080976074177642572) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510666272924) (lf 134155384815704) (lf 121510666272924) (lf 121510666272924)) (node (lf 3424537) (lf 9002902921859335503928) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1155205) (lf 3277139) (lf 1155205) (lf 1155205)) (node (lf 1466531) (lf 9150503880653881835548) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 122604942393356) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175161549) (lf 7305757406889440149516) (lf 16175161549) (lf 16175161549))) (node (node (lf 112709673787531) (lf 837759150552727568) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953444497) (lf 13691846732) (lf 12953444497) (lf 12953444497)) (node (lf 112713566560397) (lf 860288695306485802) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 882795692287361060) (lf 2023543) (lf 2023543))) (node (node (lf 1286297) (lf 900803498021683216) (lf 1286297) (lf 1286297)) (node (lf 135802102669491) (lf 136347764326444) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419557713788950) (lf 1004411581708681284) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056383) (lf 909820590197129258) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 864774695634173976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 7896134317226884448332) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 738665111048454152) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 9003002001051137835064) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 14630469676) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023109831) (lf 860288694903832612) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 909804096448970764) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 1080953531236483100) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 136353804124246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717255) (lf 122606955855914) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440295481) (lf 9003001990056021557284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893331) (lf 109960826814480) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 8043699249423435006004) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 122608834707526) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657969217) (lf 846774591849726002) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939724) (lf 7896125281440327368728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 122606552866852) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 846751502642413576) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 1098981670956695612) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110511187370117) (lf 3178869) (lf 110511187370117) (lf 110511187370117)) (node (lf 58827831894059) (lf 112162266251316) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033081294923) (lf 990896932388569124) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990771) (lf 765702101975515172) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 14631067738) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 981883680853491756) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226540220432) (lf 122607492726834) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140754200477880) (lf 846767995316830246) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10330573028832560988168) (lf 1117002668415320080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136902151184565) (lf 918844287629230138) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956382669815962) (lf 122609640030288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 7231970454783723536440) (lf 3383707) (lf 3383707))) (node (node (lf 1826971) (lf 117658213859356) (lf 1826971) (lf 1826971)) (node (lf 516143) (lf 1004406080123928584) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 738667310071709708) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 945863679793578052) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 909835981749305414) (lf 155653)) (node (lf 1826959) (lf 810733698323677212) (lf 1826959) (lf 1826959)) (node (lf 1581121) (lf 105012487913480) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 6272640659568023879692) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816082649227) (lf 136351522422836) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233316286277107722) (lf 1099000915631702052) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 6789203550022498926628) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 98960543219756) (lf 9731956873) (lf 9731956873)) (node (lf 64325524332597) (lf 1116992771199516716) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512451469747699730) (lf 882810542673657912) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255135803) (lf 91265371340838) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 7896134284241535614992) (lf 101715094462601) (lf 101715094462601)) (node (lf 9150449853405433594008) (lf 918844288031883328) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 68725718605901) (lf 14966128720) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326217) (lf 9002857885863061717048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 10805780625) (lf 9150422815860589019164) (lf 10805780625) (lf 10805780625)) (node (lf 1614019) (lf 1004400582834143244) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 9002812825677532119052) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 131953878499386) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 1004418176765280294) (lf 44535388921925) (lf 44535388921925)) (node (lf 13724936103172250681396) (lf 9002839860469435924516) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013756563) (lf 105564056027200) (lf 12013756563) (lf 12013756563)) (node (lf 12685058213) (lf 136352864600108) (lf 12685058213) (lf 12685058213)) (node (lf 1810629) (lf 1004411581171810364) (lf 1810629) (lf 1810629)) (node (lf 1007735) (lf 7305757423382114566186) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 13423018008) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 1080977173689270350) (lf 102816351084699) (lf 102816351084699)) (node (lf 8657805401) (lf 6051162634893771505672) (lf 8657805401) (lf 8657805401)) (node (lf 3490077) (lf 9002920936257845018680) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 981870488995971100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931077) (lf 990896930777956364) (lf 13758931077) (lf 13758931077)) (node (lf 16108044492) (lf 8117414146134136815628) (lf 16108044492) (lf 16108044492))) (node (node (lf 112710479093893) (lf 89619862355984) (lf 112710479093893) (lf 112710479093893)) (node (lf 16107700398) (lf 16644636792) (lf 16107700398) (lf 16107700398)) (node (lf 13758931085) (lf 1004410480452206634) (lf 13758931085) (lf 13758931085)) (node (lf 16712130791) (lf 909817290051633188) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286277) (lf 9664036880) (lf 1286277) (lf 1286277)) (node (lf 135801968418983) (lf 6863008549512073887796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 945863686705791044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1958079) (lf 1098971775352045610) (lf 1958079) (lf 1958079))) (node (node (lf 14832345243) (lf 83571205570584) (lf 14832345243) (lf 14832345243)) (node (lf 33539064438813) (lf 9150548943038434689100) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 6936741458422261956616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 882808886963765308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 1004410480049553444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 76972793921548) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 11678277678) (lf 11745222795) (lf 11745222795)) (node (lf 102816485367955) (lf 136355548954736) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998018190) (lf 1004406082942500914) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528305946681) (lf 6789203551122010554406) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 7527082309176361648144) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 927840487606960180) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439179) (lf 122608834904134) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 882803388868755506) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 8855401009271242670104) (lf 221199) (lf 221199)) (node (lf 106115557138589) (lf 1004379691844468744) (lf 106115557138589) (lf 106115557138589)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 9003002003250161090620) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 990907372917112912) (lf 1106053)) (node (lf 2214830097) (lf 1080949679992438812) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 122604674023432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 747674509863337996) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981793255562) (lf 13423263798) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314784459) (lf 1004400584578973734) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662515) (lf 8117369123332002562084) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 113260637044780) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740197) (lf 1080966172666970156) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1004418177973239864) (lf 14430134419) (lf 14430134419)) (node (lf 16846250171) (lf 801734197529428010) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349897) (lf 9150548910053085855760) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 7600977398250670227520) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 122609640210514) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 882806687940509752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 9150449837458353291292) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 1925323) (lf 7453313345080875483148) (lf 1925323) (lf 1925323))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 1004423674323501094) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114419) (lf 846766895268331556) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147957907) (lf 136352864952440) (lf 12147957907) (lf 12147957907)) (node (lf 1499191) (lf 1117004865827602476) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 105015977639996) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 8117414162626811232298) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 119856968712216) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 1080981571735781462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585337443753328672) (lf 630578719991365640) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3440927) (lf 1098979471933440056) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 125356406513826) (lf 12214255660) (lf 125356406513826) (lf 125356406513826)) (node (lf 12027736546106338197510) (lf 1099000914021089292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 882782498147827724) (lf 7584211051) (lf 7584211051))) (node (node (lf 918820095555379338) (lf 1116999920173121560) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16107700368) (lf 119860458373196) (lf 16107700368) (lf 16107700368)) (node (lf 44535523139655) (lf 105014769614890) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 1098968476817162276) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 13422952464) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 900825490670485556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1004423676336767044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 7305739413381651562546) (lf 8658067569) (lf 8658067569))) (node (node (lf 12684894365) (lf 7896071238244798824472) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977629) (lf 8855401038958056620110) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 7748434226463977652232) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 891816086218522684) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188963496839159814) (lf 3342697) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1035923583015338118) (lf 131953073193006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490503876) (lf 1004413778584485924) (lf 13490503876) (lf 13490503876)) (node (lf 70926084153425) (lf 6272640672762163413028) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13892968591) (lf 12886237248) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 819750793317302316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7583965263) (lf 1004411580500721714) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 7305739406784581795878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7896026202252887867526) (lf 7527136352371890192400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 8043699250522946633782) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 9002920932959310135346) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 10469343260) (lf 1319063) (lf 1319063)) (node (lf 105565801365660) (lf 1004393985495842824) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564517) (lf 990866690986934280) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 8117477227315245695044) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 120953259130960) (lf 1597573)) (node (lf 4362346521) (lf 7084360458003596869660) (lf 4362346521) (lf 4362346521)) (node (lf 17248559293) (lf 1099000913752653832) (lf 17248559293) (lf 17248559293)) (node (lf 1108016365720617126) (lf 7453250294686092181516) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509461643) (lf 1004406082137194534) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 7231952429390097743908) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 98966986260532) (lf 5570256915) (lf 5570256915)) (node (lf 12148170917) (lf 981890277923356716) (lf 12148170917) (lf 12148170917)) (node (lf 8929206034056095482002) (lf 1004423675531460664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329235005) (lf 7305739408983605051434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 900805697581842456) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 927853686846767180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 12818645080) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 891813887195267128) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122437) (lf 3244369) (lf 1122437) (lf 1122437)) (node (lf 1351843) (lf 1117002669220626460) (lf 1351843) (lf 1351843)) (node (lf 1459221259480481796) (lf 909832137485139980) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 828739304229896204) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017446539126980612) (lf 89619861700624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (node (lf 51132727140365) (lf 1099000915765919782) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905641205941) (lf 846766896878944292) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1482899) (lf 83572547584016) (lf 1482899) (lf 1482899)) (node (lf 93696104730989123407757334) (lf 1117005965339246636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 122608163815484) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056439) (lf 909820588586516522) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962124) (lf 810731499300421656) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548349) (lf 119860190216282) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 6567779555349635563528) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 101162049798200) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 13690830892) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 1004396186398179364) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 9002893890470824935436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 864780749122306076) (lf 1140973575) (lf 1140973575)) (node (lf 63225610018867) (lf 131955220676686) (lf 63225610018867) (lf 63225610018867)) (node (lf 61028197556239) (lf 122606955724842) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150697582724241866934) (lf 990882084149723172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175943) (lf 131951059927056) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558581) (lf 981894682009878580) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901657) (lf 1099000917779185732) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 8117396152626348228658) (lf 1056889) (lf 1056889))) (node (node (lf 14832345229) (lf 1080973871933161496) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311901) (lf 981902374833176662) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 828737104132898824) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 103359999246396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 32438747504683) (lf 102266661453876) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490503816) (lf 1004418176631062564) (lf 13490503816) (lf 13490503816)) (node (lf 1657395039200673872) (lf 6789167521225479897124) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 44531361898509) (lf 13691543628) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 864790088797028396) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 105015306551346) (lf 5436448785) (lf 5436448785)) (node (lf 1153058410315284664) (lf 828753597881057318) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428900450345598984) (lf 927851484065415184) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 7600923351756606799930) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 111063493050442) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 1098976173398622258) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 105563585773596) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 860288693024784392) (lf 532543) (lf 532543)) (node (lf 1876133) (lf 6936714439023520940044) (lf 1876133) (lf 1876133)) (node (lf 3359035) (lf 990899676335702084) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1098999263142838360) (lf 1597575)) (node (lf 532513) (lf 900819991501651996) (lf 532513) (lf 532513)) (node (lf 565315) (lf 1004393985764278284) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 765688909446594572) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 1351104630041640972) (lf 13423296570) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634004080183119200394) (lf 909832139229970470) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867109) (lf 7748461263454904713252) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1466515) (lf 102265521143866) (lf 1466515) (lf 1466515)) (node (lf 12685090997) (lf 112163608428588) (lf 12685090997) (lf 12685090997)) (node (lf 16443400389) (lf 1099000916973879352) (lf 16443400389) (lf 16443400389)) (node (lf 14020102025499227422780) (lf 8117396148228301717546) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361555) (lf 98966247473176) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 1117004871196672076) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 122610311299164) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 909828285167910968) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3293523) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 918820094212669468) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 945860934504169484) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175112397) (lf 7453331359479384997900) (lf 16175112397) (lf 16175112397))) (node (node (lf 112710479093899) (lf 864780748316999696) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817455) (lf 13826064462) (lf 16174817455) (lf 16174817455)) (node (lf 14832738507) (lf 1004403883382341674) (lf 14832738507) (lf 14832738507)) (node (lf 8121147479) (lf 882795692824231972) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957893) (lf 7895891089861657165840) (lf 12147957893) (lf 12147957893)) (node (lf 101717107859607) (lf 6715425586424339398702) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713690646) (lf 909834889686761540) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023663) (lf 9002920928561263624234) (lf 2023663) (lf 2023663))) (node (node (lf 10478164998020038606860) (lf 109961363685400) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723839311931) (lf 8855365009061525962828) (lf 68723839311931) (lf 68723839311931)) (node (lf 843843) (lf 7748371176069194350600) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 1098979471933636664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 16107044908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211393151111) (lf 1004403882979688484) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 8117477196528920117260) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 89620667662364) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 14362312790) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 1099000916034355242) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926621122665) (lf 1098968476817358884) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893319) (lf 918813493921415184) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 8855355988668131672116) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 1004418178912763974) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056833) (lf 7748479285549995622450) (lf 1056833) (lf 1056833))) (node (node (lf 270363) (lf 9150503878454858579992) (lf 270363) (lf 270363)) (node (lf 68723570745373) (lf 122606687084582) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 8117414143935113560072) (lf 1990851) (lf 1990851)) (node (lf 3522863) (lf 990895278289256508) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110511187435657) (lf 3195253) (lf 110511187435657) (lf 110511187435657)) (node (lf 90067113590792198824411146) (lf 113261777895476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 1004423674189283364) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986913395) (lf 765702102512386084) (lf 7986913395) (lf 7986913395))) (node (node (lf 82209907356971112272592904) (lf 16107462768) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834789) (lf 98964368425004) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 1098983324385181746) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 8117414160427787976742) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 84628054252200188107210760) (lf 109960827469840) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136901614280857) (lf 927851486883987514) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810525) (lf 12818514000) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7453331383668640809016) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 119857237147676) (lf 1237135) (lf 1237135)) (node (lf 1581247) (lf 882810539452432392) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 738667310608580620) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 990899676335767620) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 111056580640842) (lf 286725)) (node (lf 8191210140627507527822) (lf 819740897712635932) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 122604673957896) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 6789149493632830849036) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803498022609030) (lf 3375481) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167022219) (lf 12080611380) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410416455883) (lf 860280998456541222) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 6936777502612443775012) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 102265520603180) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 864793387331960876) (lf 64325255864357) (lf 64325255864357)) (node (lf 12470512453668770955282) (lf 1004410481391730744) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315739) (lf 990883183661350950) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805780617) (lf 8855364976076177129488) (lf 10805780617) (lf 10805780617)) (node (lf 1116994424628740248) (lf 927851487286640704) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 51133398229021) (lf 115461539430482) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178765) (lf 7305793459875714990136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 12953329817) (lf 837755300919853084) (lf 12953329817) (lf 12953329817)) (node (lf 1630403) (lf 860288693293219852) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 6936804511016068513804) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 136351925076026) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132727140427) (lf 105014501244966) (lf 51132727140427) (lf 51132727140427)) (node (lf 13724918087124272316468) (lf 7231970443788607258660) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161240211) (lf 117661167280214) (lf 14161240211) (lf 14161240211)) (node (lf 16443220149) (lf 13422788652) (lf 16443220149) (lf 16443220149)) (node (lf 2007261) (lf 1004413780195098684) (lf 2007261) (lf 2007261)) (node (lf 1007727) (lf 7453331375972059414570) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 112160387203096) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 1117005970708299854) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241853473) (lf 6272523563778688778248) (lf 6241853473) (lf 6241853473)) (node (lf 3522845) (lf 101160975990840) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1116978477817331740) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 1004423672578670604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15705342156) (lf 846753702739410956) (lf 15705342156) (lf 15705342156))) (node (node (lf 702640716170477700) (lf 10939990040) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107552912) (lf 1638524) (lf 16107552912) (lf 16107552912)) (node (lf 14832738445) (lf 891817740988891178) (lf 14832738445) (lf 14832738445)) (node (lf 16712130775) (lf 90165859713060) (lf 16712130775) (lf 16712130775))) (node (node (lf 1482909) (lf 98965710602256) (lf 1482909) (lf 1482909)) (node (lf 135801968320663) (lf 7527091336166825705524) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 1004418178778546244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445859000902036996286) (lf 93465468403754) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186381) (lf 7527082313574408159256) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 9150566957436944203852) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 765686708812726280) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 8117450201319434911804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338427527) (lf 102266258800686) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 891817740586237988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 1098955282677628940) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 12080930868) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 16107143280) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 882810542271004722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621024345) (lf 9002812839971183280166) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12282159239) (lf 7600869285471334072336) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 8043744285419708792884) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 1099000917913403462) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 882803389405626418) (lf 3187075) (lf 3187075))) (node (node (lf 516111) (lf 963853891463200792) (lf 516111) (lf 516111)) (node (lf 864795044787683484) (lf 860277697908342792) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7047258181) (lf 74772696924168) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 1098981670956892220) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 120952453791824) (lf 1138821)) (node (lf 4362346525) (lf 1116978477548273692) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 1004423672310235144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 6567806579146423091212) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 1053944578863022218) (lf 112162400469046) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410282221707) (lf 860288695038050342) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880275) (lf 801730900605157412) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 119857706909740) (lf 1204243) (lf 1204243)) (node (lf 12416622771) (lf 1116994970222805036) (lf 12416622771) (lf 12416622771)) (node (lf 16309248211) (lf 101160975851576) (lf 16309248211) (lf 16309248211)) (node (lf 16846119099) (lf 9002812842170206535722) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278472) (lf 9150566924451595370512) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064487979) (lf 9150503900445091135552) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 1099000918718709842) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 882806689014251576) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 864776898684125212) (lf 319523) (lf 319523)) (node (lf 1459221259950268482) (lf 1004410478438940684) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1925291) (lf 828739302619283468) (lf 1925291) (lf 1925291))) (node (node (lf 42334217707533) (lf 1335363) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452175) (lf 113262583201856) (lf 11745452175) (lf 11745452175)) (node (lf 51132458688525) (lf 105014501376038) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905641320629) (lf 7748479277853414228004) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1253523) (lf 113260637421646) (lf 1253523) (lf 1253523)) (node (lf 31339772796967) (lf 112158508154924) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 122608163684412) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105583) (lf 846770195413827626) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 131951596797976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1117010368754810966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337443753263136) (lf 630578720528236552) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3490079) (lf 945857082723811384) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 125355399856260) (lf 12482723884) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736550504384708614) (lf 860278799299035172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 882782498684698636) (lf 7584211047) (lf 7584211047))) (node (node (lf 918820095354028164) (lf 10940022812) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 131955086458956) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 122606955659306) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 945846087607533604) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 112159850332176) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 7527136372163099492404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 107764958167108) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 7453313365971596410930) (lf 1056893) (lf 1056893))) (node (node (lf 14832378013) (lf 918844285347528728) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311925) (lf 9150548944137946316878) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 9002812823478508863496) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 909830484191166524) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188963496839159812) (lf 3285391) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1035927981061849222) (lf 136351119769646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 105014366961700) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657395039200723048) (lf 6789149506826970382372) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7600842263877932630150) (lf 1638563) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 864786790262095916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465169) (lf 1004413779524010034) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554745) (lf 828753596270444582) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1253401) (lf 7600923328666862616592) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 9150566945342316298294) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 111063492919370) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 97862441107506) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 95667980976156) (lf 1319055) (lf 1319055)) (node (lf 103916332548252) (lf 860280996443275272) (lf 103916332548252) (lf 103916332548252)) (node (lf 6778560549) (lf 6125057699778824273932) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 909834883848290372) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1098999263142838352) (lf 1138823)) (node (lf 270361) (lf 900818891990007836) (lf 270361) (lf 270361)) (node (lf 12953526433) (lf 860277698176778252) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642341) (lf 765688907835981836) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898317) (lf 136351656640566) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314768011) (lf 882810541465698342) (lf 129207314768011) (lf 129207314768011)) (node (lf 16309182643) (lf 7305739405685070168100) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 864793393975787578) (lf 5570453523) (lf 5570453523)) (node (lf 134702322573477) (lf 1080969471201902636) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832787653) (lf 105015709335608) (lf 14832787653) (lf 14832787653)) (node (lf 14020102025499227619420) (lf 7453313361573549899818) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3959644179) (lf 9150287705672744402968) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 963882483865796684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733389981) (lf 14966128728) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522833) (lf 8117459206319666413624) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 109961632776220) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 1004413776973873164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 9002839847275296391180) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136196747268) (lf 810737552788455440) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 136352327729216) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132458639373) (lf 860285396771553322) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712114357) (lf 9002857874867945439268) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537345157) (lf 6641512492847125954576) (lf 10537345157) (lf 10537345157)) (node (lf 101717107957927) (lf 1117010363385823276) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1099000917242314812) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056431) (lf 909820589123387434) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875817996) (lf 819738698689380376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738222026805) (lf 1117024662405972080) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 6936714436824497684488) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1098979471933505592) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 30239724199943) (lf 13825065004) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023060679) (lf 860285396368900132) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 891789697402585100) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 927831143905607708) (lf 3154255887) (lf 3154255887)) (node (lf 32439284424723) (lf 136353267253326) (lf 32439284424723) (lf 32439284424723)) (node (lf 12322920481182758551566) (lf 1004423674591936554) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2039929) (lf 90166933520420) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 136349106503696) (lf 5838659591) (lf 5838659591)) (node (lf 31339772813337) (lf 1080973873812209716) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 1004413780866187334) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 828760194950823986) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832607389) (lf 1117002668952191000) (lf 14832607389) (lf 14832607389)) (node (lf 33538661785629) (lf 1117012562677792858) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 7231970428395444469768) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 990895278289190972) (lf 3408175) (lf 3408175)))) (node (node (node (lf 84122371432581) (lf 3506545) (lf 84122371432581) (lf 84122371432581)) (node (lf 25841543503883) (lf 105565196386356) (lf 25841543503883) (lf 25841543503883)) (node (lf 13490487432) (lf 105014367027236) (lf 13490487432) (lf 13490487432)) (node (lf 1974511) (lf 6936741473815424745508) (lf 1974511) (lf 1974511))) (node (node (lf 44531361898505) (lf 13825761358) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538930286643) (lf 109963242799148) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843418129) (lf 122607492595762) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153058410315284664) (lf 9002839861568947552294) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638421454856) (lf 981894679593959440) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 136901614297241) (lf 9150449853951027707962) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675162) (lf 122609103339594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 9003001997752602951730) (lf 3449251) (lf 3449251))) (node (node (lf 1269903) (lf 13423050780) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 1004403881100640264) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 7231862344203410636812) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 107759119499332) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1098999263142936668) (lf 1204363)) (node (lf 10805813401) (lf 7084387479601361141788) (lf 10805813401) (lf 10805813401)) (node (lf 581699) (lf 860280996711710732) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 6789203536828359393292) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1351112876580225036) (lf 112162668904506) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8634058123378647646346) (lf 1004413778718703654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867061) (lf 828752497295687716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1728659) (lf 927847087293972544) (lf 1728659) (lf 1728659)) (node (lf 134702859493557) (lf 113263120072748) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728709) (lf 882810542942093372) (lf 1728709) (lf 1728709)) (node (lf 14020102025498824769596) (lf 828755796904312874) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537361547) (lf 100065759117336) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 112163608821836) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 1099000919389798492) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 909828285704781880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 7896134290838605381660) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 1004418175020449804) (lf 15369576645) (lf 15369576645)) (node (lf 131957100675276) (lf 846753701128798220) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174669969) (lf 14362935382) (lf 16174669969) (lf 16174669969)) (node (lf 121509793849485) (lf 860290894329774122) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 882795693897973796) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253509) (lf 9150269686876188377104) (lf 1253509) (lf 1253509)) (node (lf 135802102669479) (lf 8043600166933097791534) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1004413780731969604) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023647) (lf 93464394596394) (lf 2023647) (lf 2023647))) (node (node (lf 10478164998020239958028) (lf 963853888912719896) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 33539064504365) (lf 9150512914241415659596) (lf 33539064504365) (lf 33539064504365)) (node (lf 843811) (lf 738665111585325064) (lf 843811) (lf 843811)) (node (lf 3162407) (lf 7453367414664683094076) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 16643981356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007486173319) (lf 860290893927120932) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943823) (lf 909804097522712588) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 360483) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 131956025983066) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998051014) (lf 860288695843356722) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926621122649) (lf 6789167522324991524902) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12282175639) (lf 927820693310373904) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 918833288352202804) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 122608834773062) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018097) (lf 846774592386596914) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 7896134288639582126104) (lf 270359) (lf 270359)) (node (lf 106115557187765) (lf 122608700391487) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990819) (lf 882780299124572168) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 103361073053756) (lf 3162419) (lf 3162419)))) (node (node (node (lf 684626317392527492) (lf 3277173) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 117659824472116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081278475) (lf 105014367158308) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679251) (lf 8117333094534983532580) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728588) (lf 16644333688) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 837769590141796396) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 1099000916571226162) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 9002857875967457067046) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774792) (lf 7600977371862391160848) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 136902151184537) (lf 109963646042170) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241869901) (lf 14965997648) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 846777890384609336) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 131951865233436) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 1004410478170505224) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 8117306059743079727116) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 107759119564868) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc0648f9f084217d474f822d048a3bc4302804b0be63e343bb87670f7e097c1968539048e0bd4180902d1ea514e63da876b0efe219c29c42458be610bc6ea85f51d3e08b407b85f11f6e178c2e785cb1f1a170c2e6824705ea0c241808f811ea6047417882ef073205ac78d82451c6200ec0e9814b031e089c1f845cd885e37547c680f701923e7c21085e30ee1170e21785cd0b8e170c37e47718f761dc440a84348dfb10bc6ea8f8d01ee03247cf84210bc61ddc3b386fc8eef203c21a46fd885e37547ca804d01ee03247cf84211032415c2668fa68df313f429545c380c211dc2334539845e1814025825d00d2427c30e45038dfa1cb437c40f7805600a484d8f8c8193032420e9098819342642e185cd0b92425440a87710f76032424f85f50be23edc2f185cf0b963a7c116824709820bd418483011c623e047a98245023a0bc41cc8f1a81930324243909510221dac3bf842d085e37542608e311f4e11dc07c80f700d1054e41f88a30f3103de2e685c7008e013484240c981923ecc2f885c3085e375421685cd0b92171c24e8fa708ee12c429584fd0ade14245cb80f7008e013484e40f7885a10bc6ea9095101e1d9c40c8477099620443b5877f20ae03dc0a8806a81ef10bc6ea85cd0b8e34446898f950a72119c26e883f00be1dec1038799041205e403540c98be23edc2e1842f1baa4254408876b0efe203c3b38837085a343c3e385570aca3ebc33f85070a0600240a981150b263e9c23b80f7096638c401d81d5019203c403440f78afa16545188b9f04221d3c2d6907d10a603dc3bb80670f3605e23e3c5c30b9a172425e849e8b8710bc6ea85e3013238c401385f31f1a107421a842f1baa0264718802701463c6c84585e3102a1dc43dd85f51e923a7a217d0990be23edc3e386811ea619fc7d785c30b824224045801f001e178c2e685cb1a22344c8548fb3212210bc40788150ece1dc441287bb211a38c404c80950126025c7cf8f1b090a155c2fa90970a2a3a7c8508f8103a60c448388161214d42367d384b3211942b6831880ea15712947d350a98be23edc3e3867f0a363eba848c4b7095642423e3c7c7094617cc7c69089001e42a47188099020e3e7c06884ab03aa3eca854c7c70be63e342598fa68f8f17cc7c6841d0bea3a7c11690972112022c00b800f0be23edc2f185cd0b8e344468990a5101e20543b387710f8e209442e87bb211a38c404c80950126025c7cf8f1b2142189c7c085c5090618142658ef10c063e5423485cf0b8e041c03f826d02c20a8c103828303a2104c1c683eca11b178c2f88fb7211217cc7c690a5102a1dc43dd85f51d3e08b484b801f0b9e172c8548f1b1e92091c14c82f506023e048468f52a15320543b887bb0bea3a7c2f982451f19429e0c38206a14b107421750898be23edc84485f51d3e429c8529098a14f173c2e683011ea600d408e8022a14b42943dd8771102a17d474f8031083a4252852c5f51d3e00c411685e3048d428e01981070195428611683090526092221bc41d086d42762338f94a113422484bc5f50be63a7c0188f8ca113425c2f98f8d213a422284fc2a301e219ac163509d80aa3bc4117805300a2006400685f11f6e178c2e785cb1a22344c12382f506120c047c08f5305e20e641cd8f1b040e09140c381cd20e238c284dc5fb1d3d425e02b8f95212e42662f98f8ca12f1eec3b88815083e42562f18434a127087c11383e6a1233e7c04c8e308edb1db443f86a8a11f1b4c0b5834ca11b0e64178508b852a42262fa8e9ea10f2094448880ea10b11947ca4245805e08c414a85ef0489420e0c38181040d420634a870f05e141fe369816b0a9141f610881e90b5a1ea4451884ea0f720944488786a0f300fc223488d8f3a216444648878fd6228c4434089812e031a043c089001a021a83ac42920e941de08c82070306052a83ac63901461272834c70d0759001e003800520d141ce04b82ad051941c60a5801f02320424063411982360464103506f8a861b52830c60520c2187c82fd05f0f7d093e11a80250bea093a271c66709c541b62d0866709cd41ae02f8022a05308ec18c9028a0d31a0416d47c58b42138a3bac7750f8920863e1884d1041419e4518870a0cb224441250638ece2062830c0070002181412e505f9122219282ec8910f8d416e40d8826a0b30584103483b8eda20ea82bc6030899415630f90538ed6219a828c61f0b761a823f2c76d0fc9206e3b5881aa09f08d4190824a907320a444288388f83224c3e0504d846a092a3e4c7c111261f22825c41107cd412611a824ea08f22443df50458fc61f2e44287ca84a708d412950438c0a187a820c8550f2721d43c9464982ca05a401146458c921724322503f82ce058c011503d82ba056c011503b81ae040281cc06104dd40de2ce848709c5079e0f381e50e060e5c38e90358fea228c44a503387ea1032818c8550ef31de44398672a05f0c3c816c11d05dd40ae815836306aa2a5a815cab706b22a2a814c11d0d1a0bba813c1ed03ea076a812c9dd0aa22f12811c19f0346127a0e7c1c5039e081a810c1ef03ee076a7a4c22d04893a1e8108f491d0e3adc17c8f62a043408418282f706063a42743c2fb060e3a1a7a4cf492043408417f83091d09408675282fd1eb13d267498f4906023e12218c41d0861) (ReplayFast.packedGroup 6 0x976117825c84c308bc13042ab87f60aaa153c3fb054d120e210848287270fdc1c94247845a091a121c22d04850926116824885bb08cc16e42d984660b62205c3f5081510261fa8408880f0fd4203450588461412226c41f08991eb640687ac9017203440547fd901a1ff23f8c80d0fe11f7640687dc8f2f20343cb41e990b207a23d2c8590f4920c642c88308fff2164425479590b21e523cec8590f39002e3ff800a8f7b1ffc3de478f8ffe1e3a3c2c7ff0f091fa63ff87e88edf21343b7478d909a1e3241ec84d107921ce43a88728fb321d43ec47d190ea1f42420c88b108121fe44c88969093226442447f791321fda3e7c8990f9d217e451885e8ee7228c3b948479146211a41fc8a3107d20be451882e8feb228c3fa47eb91461faa437c86f10fd20d6442883490532214414478b910a1e2a419c89310651fce44987f290bb224442e476591221d9241bc891106d1ca64548728914b22b439448a1914a1ca2431c8ab0e512186453872890bf228439445c590be171242ec85d0b891ec643185c48f5f21842e241e98f5e07a23d6c7b103d11ea63d681e88ee71ea40f4400b8ee6002a3b7c76f00151da63b4800a8ecb1d94005439587ee0e521cbc3f7072d12062108480890b108424245078846141a88dc2392235444e10e9112a1ef08dc87b50d38b3e434a853c613214d092e11a824aa17f086c85f47998eba1e62868c62721a1099e0748266a13b10a484e509f8852427a859c6972165343e2148d0ea10308ec8405039885240e22e1c41f0b851dae212876aa0f3109483c506987fe41a2894c041209d0ae620182b8849b08d412644e78b42139a144c23905110a3611c828c851708e41454447884a111a2b9c59d0ae5128621484a0893710a424d449988521262817c23b205d13862d084e089bf168426f44e58b4213921a5c40106950d3e200834e86a310041a843b387fe0eca1d6c3ff07590eae1ff83aa84df08dc137426b846e09aa138c23704e10a3e11c828e85d708ec17542ef84760bba28ac42b0a2909a611b826888cf109c233454d8b3e15322a5c59f0a9515262cf8548869310041a4434d88020d32179c23b05e50bb611d82ec85e308ec178429184720a42234c42708d11196213846488c3109c2304463884e118a24ec4290939127e214849e8a8b167c2a245478b3e151a20dc3fd0835449e32d90368af716742bd45778b3a15da2bac59d0ae915e62ce8578a04710a48115119884e446288ac377222944962fa87bea1cb08e487247678bf21d9a022c235008941fe2cf907e8dfb08ec37e508f8802423a891c1792243214c3cdc88b0f3509b6309826c8f571eac0f4484390b2210a3f6c88b0fd9447688e86a6a23f1a9c21a911d902a220288dc2af01360a3288cc0610c2611a288bc0e901ca008a21ac41d0869445620086c902be0d32889c75d0b5925fe279897ea2232aac4d2835b1519443e2e39048a21b064c0dc510b8356037410351098422216c0dc87a7901a1e9a5bbc21d16ed441e32c86570bc14416200815f0691440e429888991162222880d10113460d744cf510186ce0d7c54550cd80aa2c3e01a807e945b17ec8664a258fbe203a00ec01d1361283e5878a2d144a0ee45074b778eba16b440c9032961f2ddc58c83bb161d43fe01d8088875f0ffc1d750fd806e015403f47cd8ffe1f3200ecab706b62a5a00ac015003a01fa87dc01900fd43e61798023050a06a41d850f780aa09ba87ac6110c1a1d1a16dc23305b52dde1e283d116ed43ce2fa9048a1e3180c02690ef8c3e01ac876c86b0f0721343c141cf8e821cfc0e750eb844a063a833c34f02be059c04247d5a0ce1f52874c0d705550ec61ff83b0a1cf06840ed50e58c72028c14750e38e961a7c38d50e1845e012c13050df8bce187a13ec231011a09f286ec6650cc2178286dc231011a0a02518c973146202ac58e50d98bce10d27f6c4b5096612a47f650d78082052a86ac7350e561bea869c1610a914346118809105012056426881484a307ac0fa818e808b17ec0228250849700f412550cf8be21ae2866c0452091432e2e885d30e2143262e485cb0e2140b6309902ca18f1cdc39c845109bd099e39d873704ce0ae2862c581135940c63299030881b1d3c1fa821d07a61032861c6530ce543063a8840aa17f1d6427c85ae8ecf08d41948766a17b109c2d0859f08d142ee048827e8fbf22443ef50b9846a0c843b350b7844a42d6071810ca16704a428a433387f20cca219c02b0866019c858c0f710211e661fa8798a15f00ac21950a9884e016c076846884db08dc03082b504d9429e19b902ca13f026424d509d8346067c24d509b8b3e1924011819d040d25fe27c84ed12fd4266400909791461f5284ac1f1040604320dbc5af036e424642887a191321e82846c227211705840c75089a0ce20ba068c6310cd10336066800f01a1421611b826ca073026424e502d846e40e27d7c1950ac5138e2d080ed09c5343e04c849e90cf18b43214857843a1e64412c5af103320243e3c85910ad1efe01e90488f330874207477f82be089c1b9818e8ef70ffc38686570e8d1dc62ce83ff0e1e1d1a3b5c043088d1d9e02082508dfb1a5c09482ee8b9b17a412345c38c12013c22745399e9210be03482458f6a03de449877e81933ed42f185cf0b9617c47db842f1baa)) (q (ReplayFast.packedGroup 6 0x56419a51c987ba09d48e4528382a21af429d477790ba1dda940c5ef086946061e49180a4ff1fc442d527da07e008c170834ca4f72edc2768ba6a4f308440ca858322c7458c2d651518422163c8a8527786be053c35f8334a4eb1c048a85273842e05f24e9d271175e15544e952718a9e15444eb518d842e4632937c6bd0dd549b62aa90248247049c0918206948b162c2c6857f148949ae2848544a4d308541e7875106c2102a4c4c4f509d22622933c7510e0216148e0526587fe0684103520181d6196c900526383420ec25e8c1a3091a15e24c7cbd109de263a905c28d0cbe482a930c66701da139292fc19f22f7039c8bd522d82b248b28ccc3b904ea466292ec1cd0231496e17a92391d0d49661cb92552065495e10e916b84ea0ee4382819b22d60e5c92ac7f71005494e04b9250a42f485c21b52518c5e0a32927d0990551493610e916aa45713a427a8974a28f48ac0d6914707611de62c8874d042213cc8e5877922a1479e42f91e6a49702b410684f501fd492606c820d09de03fa923c759043647ba922c12f027e008a921c033018d4906025825ea47f07f41a8523d8c6e0a3a91dc035010148e608e82eaa46f05ac2a552358b5a44e438d5233842647ba0f3c27503cd45463a79150a46310ac2148574a45f1a34867522d8d820cca915c48f035615e2914c0190295489e0d38206a44b15e40fb87c4a4471e9c0dd519b8b2645d28c0c1930e06466c0dd516f89f245ba3bcc8550e4e1de27d7c7011f5e460438e52218076031a839c16120e5487e1cb85630ffe1fea2e2d0530b894876284907ea43702d490cc78f102d485e30f9215a0a62042909d02103b6043401a807323d9477e1ff91dea42300d48968022a41f44b403f520da27216b2905c6390f89482621c84c8a40f1ffc0ca870103d214cc2b0520588aa1382901c8730cdd467606186448bf317e41265147851a0a2431c919c89af194406c914709ad480622a84e4a3ff398c7eb82991d9147f625e84e281ff03fc3c98855239545961ee9164a3f741048e64849909221428fcc7ff0ac547de81981bb23eb1e9440451f381b203fa8f8d1b7086947be32880d90f2d20fe41f884f0b61426e05f909aa38f064c8e351ed833a067c01151c78792471a8f5c1a303b547a610383430571479e4388672a3cb1d441de916ca3c71b2c3a351e18caa135a8efc709075e1a463488746a3bb195415451db8446439a8ecc61f23af414c3da51d590121f1c2d851d38e6a15228e8c0d70ca61e5a8c5c3d52315451e8a380fea39f08348e591a5879246928e6c0d701fd472e2c7874f0b5d46be1ea91aea393064c8e3c703072d4716317828aa0b3167c82c51c38ea24706819871d237f21fc40151bd826e04ac01151bb84ea0e5a8dcd127090e03ac07385750a22008a3c4d0530f1145f60d1917ca2c308748b05149a29219ca880c759220242fa8dbc7bd102d1e4684b8790a36b102c8a9817ca36740fc1a751b181b613628b2c58f22c946be107858f234546b6387857aa2cb084427c80ab217e459442a81e50f2603fa8d5c5090af546a636091a782b214f28d2c7030b1e1d3c88051a389f245828d0c15f0699457e328915ea33f035c8b6d03322da03fa8cec1ad0af1466e38e87a78f4e227a8ccc19b0e0a0e5a8cbc43908dd46560af834ea327015484251918e9e162c8a8518fa2da40ca8c6c15102f9462e3a89032a313068c2bc51878c26119a8c2c1f70219460e0ca85890e02158a8c0c7ff113945fe05184c8a2fb121c2bc5165842245928bdc48b014945e624384e2a2df1d348b790bea2ef1c0c451865304ea453e43890970fea453c15441e78e061c740f38895212e0aa28bac4870e4706b438785788ceb1144272873d0a9519c633a87230ce145ce1079170a2df214442a887f10e645ba8b8c75b206545be38e87270ce545b63ca8808900f40cc15087d1100d45ae3ae9032a2d3138c1635167806e094a8b2d0bf22c742440dd51618eba2094819515f81b2135a8aec0e3224d456e0c981baa2b302640675157837642442d75155901621e28a4d1490b61454e3ce8808a2a344042d7514f83ca0e5a8a6c7030e39452e2d791498f8e21da8a3c82f0f21451632a82aa8f471e4c3d151439076204a8a0c4ad1d7544fe33582cca27b131c066513b83fa063a89cc87f10a144de380871ca26b1f343d851338bea0932898c85f109d44be04d80a30f8944b60288053040d43a606190e9021a037406f912b828a04cc011510b8e9e16b4880c85110fe1c7287cc76f0f5d43a621c810700e601e42648133091e008a86cc43908ed43060f488628f2f03fc339879710f142ee32d84e4a15f005c03f50a18bd6447a839c4510a95040606c8100a0e300dc82650678e9e415e2c785ac8ffb1ff442d505182521a5c178503b90fe1c7a456c23b21f11dde2f58776915700ec83848a98bca4142453c40120cd06de10881b6886710742194539805214e2451c74d2185215e1fa885691331674885489780564362449c3fb21d10076880801c91230fd4860488b883a42ba442c627217521d620f905690b317b485045cd845a1732426c6c50de5212e11c9072848308b4120440f87ea103a154c3fb05510a061188280850708c4141427f846209fa406c2192075113e20f844e866b0fe419a425f845e097a12dc22f04b5) (q (ReplayFast.packedGroup 6 0xa4460880291e920ca46438d63260a128c3d987bb20ca20545f38d4f0972360c6ba84cd011e120a5f3c29100524c14251843685230ca495392ff0522443c5f38027182d4bfe88792ff05224c1498e84c518c54c9e60f92e718694c96301861ca647306c1945321a0ca120a974cbe3009a30c2633cbfd009a34e2148d2e9260a128c1948c8707fe1004201826904d6011c00b85d10522443c63f8c6718a6318c2628c17011a12e46378c6b099a4c46313887520b7416c241510fa21e0ca2974c32925d2443c63f52e98652443c2018329080209ac13485fd008e179c98284a3254e10dc408905307fa2f9c9888c5b264219ac30c86d725d20e0a990c40307fa0b12988c81120a6205c3c2840107fa4c4403590df06ce2a2a98fd2d7048d4c76018802b17cd4c6e8588434a63302340478cc325ce34f298bc307048d4c560158435216201a2989c6d7223d44d6313913521a14c46015881710221e14829806b06be437a987c78500d54c361af83671601443e200840304d200342008403221e09aa60dc3ff0802100c1458c1b05114c2e98585e90bce318a985cd4f0bde31fa984c40307fa0b0a983c5c70ba2190a982c3290802100c13593038b8e1744323530199860a4c68f52ffa54e0ca297ec3ff0802047417950c382a249bc446c88d02f11f5686187d511254bee38a86a8a07318b481c52e9828210041fe801d0712316a95bd2b714e534ce026806a9a47176435c4ce387fe0ff417a92f319c6318c67382fd07d2347a671c2f525e6338c62b8d2318b632ac6718c77190e319c9538be7009a00ac63f8603086a203c290906318e614bc2274d2385ea0ffc1fe82f707d2317a671c2f519c60bf495f8031190e34cc691843525d24a9c5fc4ce3a5e6338a5f9d2a717e5338e67192eb80624baa671c3ff07fa4b1c65b829307d2338a655c40107fa32aa675d2f519d54be601892f6a5eb0ffc200840325ea09a297bd1f1048d4bd600c82f30ba609aa979c3ff0802100c17682eb0ba6006413852c387fe10046a992c319cd4bc604b8290a5df023405a52eda54e2ff2600cc870802100c2fe860304e201546004befa54e2fba975d1f11e914ba60148603009a100c1fe881710221e1482992bb80d24aec30e52e787fe100c972c63901460a42971c029060217322e2c5c50c3d4b868eb861c93b74b7493689daa5bf189c24152dd8a5a153c81252db88ea1daa40fc44f0a0a20ec40f52c18bd247642e651598afe27a2878c5e50c3e21a4437858b0d4126364c68551127d36561228f48994f1ccc200874107fa329a68dc5e50dc243c2687c0db03d1329e1c48ca187021adc3794c9d907a1eea64bc76f0f75321e20084030c2601841384c4f989e321c6cc86e31b29321e37486e51b41313e6888d170dc2346a60dc5d1002e09c21f5c62d1a1d0ca61948ca719410ca61948c4f07d60bd46438525192e17bc01882490f76205421b8525192e4b0465084b3094a306c64e803b03aa4562960d2c10946321c1948c4f07d60bd496cc5ef0062092496bc7bb25ab205421b52d38aca343a657c05708cd324e04886270909321e1948c4f07fe0ff465792c71926321c14a8c1b03b20fb2968c1d907fe0ff41f652cf87fe1004966c1290d2e0bca965c039088d4b26120878b8f1602d2822c4c5088d32ce00180050502411416e4caf8652313c14992c8991f1f744524329a24a0ca258cc1070585283e1ff840325710ca61f5832507d60ca46498cb318364b349658c8f07d61ccc3a08caf0dea1b8c1ff83fd141e2c6409c89c2a59b0a5c9644b1988020ff4582cb1906b62c12965c32107d54b2664392c787fe100c8e252c583a60f9a961c68d05d94b062928c968f6f023405b478b8f161eda95fc3ff07fa0fa295ec6e115094ae604b8288a56b180c026844ea55f180c86f4c8b80624a025a2c685022e14121f5c3eb2552322a59ec2490d4e2bc643787b887d74abc62783ff0802100c1fe83eb05f20bf46478c930702062c1f381d3212a0b0a1f5c40108060fac59e83ff168a2bc413a91c5190d4abe2fc92aea5670ffc20082ed05d6172c0088252a55f32cc1ff840107fa48e49578c8b05f6323c655d2ad0705329e65585a3194d0fae20083fd25720e040c583ea97d71a0435343eb97d632bc95a8c4f005210041fe92b9070205bc95986d707d6100c2f485cd0f761ed43c1905300de188c95dc0f10cd60b2a95cd2b30e661d0437b8ca71942168c2938caaa56f26741ad8a76a56b1d9c95692b387d610041fe8a850706323c958c35d14ed4abe659840107fa32bc9568a8507061b8c64752ad8e661d0437943eba552322c1ff840107fa4ab462782f905fa323c649838102760faa956d2a919161ccc200874107fa1d9c65982fb191e4aae3798382a5530ffc2009238a54f100420192a580aa09a2941c55325054a8e1e78890a5430fdc381885ea2db1fac4004979843245b24bac97909f213b44ba497992f213bc5d2529f8062429494ed1b71e914a6e289854c8d231a5434851e181b6478294cc0c30442076a94bc0290bda0c1c94ac06b048a091a949c04b005601ac948d0b1086141ae103812320d54a3e0d6870f0aed48d63a79234a51b037406f8022833b067c0ce928b80ee01c401152898da20d42943c74f0b0216ba942c57f08f613a480451f3843613bc8f943358d82) (ReplayFast.packedGroup 6 0x28963ef87b2911f462c3b988009073083c8fb47e3822e1a1428347d585264b1c60f47cb8be213042b2c62d0c8d155e1de8af487d7202c44742f784e2318c60b82f707d6155c62f8c5b18ae15943e5838f0fa91f2e62f82ff19061cec1ff81f90a42149c2bb8c7b0f9604ec3f183ff07fa0f3c1ed8a1e8fc72e0c2c18a268f9710041fe83808acb0ffc1f58c5f04e2315c6318c1705ee155c5078c53071e29d22abcc570faa316c1918c830d0217ac17a8c5f0aae001408b8c730aca1aa44408815086e051c62f838f07fe146c63d858d144d159638a851b18f5155e1c7868105ba1f9c3f187df107a1f2c43d86a90e2a31ec0ea883921a231ac14885570aca141c63944bf897e4b4a3f4c2dd0fd21ec241cc3ff07fa20e451383d3143d20e61ff83fd07a20f745bc43eb84e2318c17b8c5b063a4afa17bcc5701e60cbc60b873b03f228942db85eb1906283c62982f70a4231cc2938117107231ec2bb82db07d61f9c635883d0ab2141a512cc57182e0bdc5128c83180a31cc60d8c6e980b1a04079832f022e3012512c0f3065e14846398117144a31ba17bc3ff07fa0bd417b92c518bd306e28d8c7b0b4631da602cc0505b52896290852718e631ec34284b105b628948524c058fbe21ec35386e518ed2d0e10c91e4862f1dd440b427184e22fcc95483170632320a3eaca0f18a50c5e1388bf3062e305c9548c6325fa2d0c9678c730cfe17643ea8c53163220e625184c7098231ec63580910c4e1564283883909092d0e9678c730cfe0bd4002831118be2d0c409886f0d521c5463d84c71631300618692b297fb411c12e4bf387fe100418a9238862f0c5c2f285eb1a9d0c5e1388bf30bce36842f383ff08021a34176831718fd2fce1678c6325860c5c6a94271859e09c42f785ed25860c646a94bef8022007c0654be7802e032a1f9d1430a0909c613883f31a9d09ee12c827b10b92f8e44187bd048d2d0e21b84a31633172c2ec86468fab0ffc20192f087e7100401883ff24720bd497b427187fe1004138803124720bd41f944e78dc61a9a1f9d1f10b9909c61ff840104e20ca617a923884e30ffc200827124710a4626083ea84e330b41388243141e0c449804271985a09c45fe840307fa2c62138c7b520a61eec3c180f30c0a100c1fe804b00524aea11ec559090903ce148832904e203cc018802907e64bb2079c32904e2306c079829109ce17a498284a3190e1f5411e8cc7196e4bcc17a85cd0f661eec3da90630f062054829843718220fcc661423d8faa09c41488295260a08f42628be2847b0a4427385e9047a4c14251832919c617343d987bb0f6a418c3c1881520a62d0c21b92ec96870a4427385e90652321c6088be71a711f561948271183603cc14884e70bd24c142518cf1199a4bcc14a82f51872173426287bb25aa3502138c0f3065210042018bf319e21f54602805504e2174c97e47d597e60a4427385e9065203cc67892f305ea090c3d9906316861ed482987bb102a1e0c82e8c871ab2180c5f7822d260a01345f3861d0c3e11340348d410ea6194425c87d5110a35a25f9c29109ce17a45f98c0100523d243d987bb0f6a418c3c1905318213006079829109ce17a411e9305065230040168b4310461ef412182f519c64bcc2628c229803139c5f98603052217a498284a306523d243dd87b5102a414c21b861d0cd64bb4982832908060ff426292a7212a0b225f9c0f30652321c6754bef8522139c2f48329190e2fcc0148f490f661eec3da90630f06414c5f78c011823180c026861d00d213c42264bef97de0ca25f9c32901e62fcc97a83289803306c6634bef98363332079d30501e6131419492a7212a4c225f1c3f300ca0ca460d84e7260a128c6438c31183e4ba425c8c39186a1334048931096fb01a4876861c87e74c145f184c5180103ce1948c1101e60fcc5be8be38652306c148829517dd0fce1488c1101e60ca460d811309ce17a46248be6822730b414a8cc281e730445f1829109ce17a41168329190e0fcc69e80651e921ecc3dd87b520c61e0c40a905317ce34e46168c67083e180c6999319089e01a430f821302a21d940798113022e1eb442292829a7b2f8c69e8be30522139c2f4930509461eec40a843725da0ca26b1c6e90c3d34f614884e70bd208f41948ce3049130465f18c110522139c2f49305094610dc624c8170f7a0ca45f1829109ce17a411e8ce30b9930461948c1b0522139c2f4823d260a128c6438d39198613046718d3d1a8217340488627099a4c843d94be385220ca4018802d005230045f192ec98032df41944be3898a4c125a1c32909ce0a440148c01005a00c40009305190e2f8c69c8c2d098234f45a18d4097c70ca42738291005230040168001260a321c26284b9186230e45a18c3496fb4a9c5f14b43899a1132273c329254e0ca46438d63052208f4982873b07fe1d1410181f908060ff460880291892443c26284c70982338c6a7857909ce35d46c1847117ce13345a18ba3170e2df440b821d0f7a45ac124510f852208f498284c5261531266088c49221e16d497f510f98924c741488c11005208f49828329221e4c8c66c86271aea12e46718d4f049246dc5f3531d85220ca414a8c1b19b14bfe1948c871ac60134148823d260a128c2d9930b0972360c6ba84cd011e416c226510f9892)))) (q (q (ReplayFast.packedGroup 6 0x312c6d185eb0e621cfc37990a5102621bc4c28d190dca277c182876d0b51277e3538a850d020c5467d48cd897a4612280c50104a615546cb45019b462f2c33f8bbb0bd610dc409886f102e1e3c35086a7119a14022d4c2f504a605bc17d830713bd14066ce8be10e02368c12985011a322f346c2820b032a0f6c0dc8d970f4a22742d4871c97c3094c0b787310b3e1cfc6cb86f320492f3617a84c7097a312c6bb808f016e0f6469a841103ae0fc2466c59d0b4215642c48d7717864614260862d0942336c625808b119a02da5e5cbbb1b4617ac21b881310de167c2ce8d8d085642cc67d86810a36365c6ce8bcb0b021a825e5c55504a51ea642087a89777094c398859f0e7e16746cb86f30aaa15445e94b6382a2085c2a8874f224616b24c7c05721791db60e98d348b574c3c3d844d58b3e16844c7425384a6312c2ce8bbb1b3a131c0ea859a88671db44094431966214aa129c253086214846c6443189aa149c2948d51005e16ac6bb8d9d095e10cc100859f0e7e16842ac81411b2e14bc6b291190862203c41b87e319f640a4346834f06ee433a4c7c05708d6118a129cbbb04a63672299c4ad086d140618383050a65094e6d185ab1aee023c26a84330e621cfc2ce85a1028204fc292851b1aa236346cb86f3095a00bc2f58437101e094c280854f176611dc03e898f1b09094e2d0859f086614bc6b29119196208bc41b867f0b5635dc21084d50a0e1d94023804b217a304c2e385fd031621741298d1908fa3204372830716c52f0e2ce85a1014618e425049e38d1a0bc22d5d185097a16aa466c297052a14ce69a91871901135626a8d968a63005c06344d5978616ac2618bc30b56166425189b30afa10cc5f087310e7e35445e58da313c61bcc2f5870113c21d3c2a78997119a42940ca8211102621bc5e686a707b6146c6c685330a6206e43cf88470ee6217c26a8562979b167c2ce84ff0d0236348598cfa9797149c2d54bc38b5610cc5e5852717852f2e6cb85ab230a35dc2938bca93c316844f04bcb88661cc439f85a10de6278c23d89e18a9e27824f1c59d08661cc439f8d970de6278a5e1c7310e7e365c37992dc9777365c5d8c5a31b0916ae2d58d8497131d4420491bf0e312cc62cf859d23ed28fe25b843693c7153c4f449c1938216044e249df99f6435c64049cda30a35da4c5c0db23b926160189129190110ce4c58d8513c610ca2d5c9df1b3910ce62584331b0a262c2cf8d970b4636742cc89530b3e16842778b31015628fa219c98b130a2734102859f03e616746c282c10866312c086807700fa365c8798c8117562c845c48bb10b4616a42d582991b0510ce07884a30b3e168408384c5224a304c6a88c810bde10cc025804d196244646b2498b8b3e262c56549e781b61954927498b8b3e16742d091851aee262c5e5857f1b3a27942928d5093cb12946c24985930a27942cf85a11b0a13b42798bba93cb167c2d08bcd1786262e2748d84930b2734102859f03e616846c289e5130a2f342778bad13ce262a4c2c2050b3e07cc2d084ed09f22e844c289e780fa04324f2cd8513c7277c2638d9c93bf168c6cb49cd8b3e16844ef89bf139a27942768d84939b167c2d089df0b3a278c6c284ef127a279c1608581139a08741e98da0986f08743ae87010b020f3c95191bf0e351b9e216859f0b42312c2f38c43255230dc36b86e90dce30a41919043086a203c40b90470f0a4aec5f291c11866446460e8c5300960cb4035816f070d470640b878523814aee19182010b3e1cfc2d0803503160e1c917835100aa446495d51c1a38234ca821c0310ece306261bd2a91896179c821886b102a42942519185186e149c62352bb88da0212954cc431896179c62686e125520bd461f911f00624aec60c4c3f8b3e167433d867f187e4b0e08f8514a5770bd42f38315184a1a0482186a7256721bc43452a98bce1074821886b102a10d444b803117ca41c460c52338c3219ac32050d7823a435a8fbc42b216547c62fa831b0499479601b90f2870b10441c251c19022414c40b8785101e418c3018c1118ce013430e923300d146de61991191839461e2fa8325049946162ce85a122d718b424c514380ae118a821c5e70b3e16849578c332232410c60e4c37895612dc61b510f8e9e1c7a6d5c70f035a0ec2003c5eb10f622043ef8815000e10d26d0c7511b071c048e04d758aaa162c37591030b5935a603091869ab3440c3754d4f8ebe1bea6a0d2150c3934f62f38d629a7307ac8c2498d8aaa2632678c04f04b908f604784af0479121624285c10a0d331e3178cc699d74a3c2504ce38e6e15ca3f3c83d0fcd00262828009089d333618482990491331e1cc828e996f18bc3234c878c5e190a641c2ad24a131ee316849c98e71b8430c4c6f851a17448424c6ba3ae3d22633c603009a113262bc33704dd314e30292409893180c30f4c4588c211a402b8476987b00c41244c23805a00a46d54a25822e0bf416e8a2504911f5661187d505fa30ac61cc2f5257d2e0e8a184368fab17bc01880f30a4230f434281170faa309c1978b828fab1f546028c2a8fab17bc01887d504921ecc3dd87df102a14842938437187a3114342811709560b741c79326986b0f243544c319836307e2f78031048d306e2f7803123e130161ff83fd063e0fa25c1c24705b6) (ReplayFast.packedGroup 6 0x8f429282531262055c06a82338bce179463287671aa9055e012802f21e6319206ac23d1262149464080d5096612b46b540d5847a24c466d88170a4a28ec4078c81102621bc41b825317be1e3c293841d0a3615f462c8c8518ea2f6c6368233022e1a143f1808f0abe002c28280b7016a03540ab820d0ee631e43cf86e103720bfc3534d518c5e0a3a66dc52519b62f0469f84a91a85336e4988525086e32066328bdf808243ca5e3c62710b92f062998437096635aa5d7c59f0b4231946428c7518da315420e85e7005e19fc29982310c4e203c42e8b6f8c0a180c59acc51223231a251dc9310a4e149412987310e7e16843798a3b226631946428c6d18f2179c017808f095a14cc3708817166a1e3c05a84ef18e128ee59882f5062a0c3c6328c8518ea17042f3802f0cfe447a4f0c67f060e139a498c5270a4a094c2f4802d1e921eec40a87310e7e1bcc4984977843a1d742078819222524c62cf8a5914be153c6a485331ae1171637085c4903f160c51a46f98b3a24c2268c59d0b4213345d1423d847a1be426887cd103e12bc28f87310e7e1bcc4bb859f13c2169c21c90250276160c51d49e18b3a2f1c21c85a692ef12bc2ce8d890ab224c65e384391765207e37c823d09a21f34257851f04a6207c3708d890ab224c42ce8acc92631564053820503e616742d08439174632046af84d5181a35fc08680f912ed207e6cd8d8f0ab2167c2ce854f175610e45e045c18b821b8c3708d128b83366c3748d1c8b4f167c2ce8bb3175e49c42c1813b146916962cf85a10c0a180c64f91191aad00262e085b9001115762cf85a10c0a180c269cc99223234ea268c6f9047a094c398873f0de6207c69f8d551a921b8426884d31932157464c8d490402167c39f859d17a624c42958551216627a4674835103162dbc1978d068abb181411786e10bca10842ac8d471896278433d85c489a735546a486e10bca10842cf859d0b42446469d860309a615646a3842b2166312c67489e10cf6172c119885d10f61a9c17a830122ce3192269c2010b3e1cfc2ce8bd3126214ac2a890b3189627a42e9818b069a43da268c2531aaa3524370808f08422f7c39f87310de6167c2ce85a117fe009c66d8c99223234ec2398ba717662ebc26984d10b4e16942ae855b0a6e14d48604cdb9a92355437085e50b3e167411786050096187c4328869208e1d944378c530a5610ac8598c4b19d219ec16986a6903f08f437c82530bce00bc51f880f102e418c3de8cdb103e1b8c3708d131aa23594606804b262a03e46bf4d659aca31e42e68301086233da6b2c035209d3546129859f0b4232a488c846d19f632a46b88d35181a319c640c4cd1afd207e01785e7147e20448298c81103d33ee2cf85a1195244646af4cdb84a6336c30286031481336e1298d9b005e179c51f880f1022414c40b878520c6207c3748d1d0a56312c2e98cdb089233ec65a846d0aaa34d46998c149a6b00d40c58d1980aa021267dc54f0b85336e2cf85a1188a359a640c5e70b7618143018a410a5600bc2cf859d0b4210ac8598a3f102621bc35086a70e2a2f3c88c8d2519da461c1808c68979f3254646918706023142520c59f0b4232d488c8d6693c3167c2d0847d179e160c2a88a4102762782625c59f0b3a4b0a40fc81f0a552f8608e82f0903f167c2ce811f0a2a17642e585e724651be611e82530b3e16746b98d9f0bca207c5f08d4d0df2362c21590b3023e33e46c985150d021b842e5911f05ea0c041268c7c8df335cc11e82531b3e207c37c8be184a6367c2f287310e7e147c6c586f31b261b845e6859f0b422f142978d61223213546568c0f0096187c43587830aa201aa5e2c59f0b3a16845e98baf179e10e423d8bc4903f2f340008005005e009c6a68c0f0a3e13546c58d931ac219fc297881e979b167c2d086050c0632b488c8d6093cb18bc320483b8bd200b4124482b8ab21f8a11ec2530a5214844f28be1011a08c411e8d931b1635cc6a684230c4e179c01784ad086e203c40b905d106e20ac6098cf9022e1a14282800b10ba14bc02385fd217a3582415c73903f60e341d890db230e0a5463e423d84a614a429089e517c208f43e6cd710b4635aa11ec73903f6189c5e68d470ab208f4416882b0f9a20ec3f18ce918260e341d890db230e0a546324bcd8c4e12bc2f3802f086e203c832823d0ece31d414a8bcc987b0e3c8684c138d1a047418c82f097c333146658cd119ae179c01785590a66203c4089065106e414c11e87e30b7232e43468319219e1b5c86f49e58a5227925e6c02d0bd24a725e5c7bd1e912eee69382fd193e342c677833720512ec60c590cc93cb029c2f884c9196d277e2f78c3c939b004487d49858c5a1282129cd9717623674293825289ff13fc42e476d8b3a16a6263859a8a03013c304844c84a714046a88253094646144f28d768a03361412984a30a02312c25489cc8a03094c251859d0b42427c6bb84a70a4a3672129cd970b5214046a882530e621cfc37984c5130916a62808d510b52365c39f87310de62eec3b68d7704a612e44c2c16f0b3e49b23b6c4d51aca094c3b68d9d0a2e36342978985099a36124c2c59f0b4215545e7476d8ab2147c6c645a98e621cfc6cb86f31826312c129816f040a167c0f98d85021a03e44c645019b2e14040188c81005e)) (q (ReplayFast.packedGroup 6 0x21ec23e885c802b0c3c08e8b3106a6000c5ef80d504a6167c2ce8c19190a31d401d829118da2dbc00a82730c5e025c929828f05460e64630884b18a22eec0a581d518fa156438a8b3917aa27ac14e81510aa21f4e10b81790f3a1f4a5ddcb6f0bca062c63c8be90dc2012c30f905f04b92dbe2cf85a116dd00562ce829118da315431382310bca2cc463a867f084600ec187811d10ba1ec440788650eea00540e9814b031631e45f486e1112e1864632866b174713143224015861e047439c81fb076248e4178832d066e174c628825f008e013c85e8c6880072f7c06a82530b3a14840018c7518320a44294852718da319463e85e7095642944079047106e20ac62c8c1320522e8c19b8c510c0a005439c81fb24a62eae5b083b084c3025c1464015a0520cdc628832d063208ec15190e104c22fa4023818b020e00543f24ba38632134634684d096cf18bc42544d18e621cfc6b2400384a61cc439f800305ea13445b6852716ce345417c8d7719f12d9e29485271a9a00c42f48435101e411c5b08527179a1ce40fd8d3105fa33e4609902907620cb419b862f012e0a345b38cac96db03546c28c4689a3000c12985e901aa167429490d705222db426885a51a7e00c421a880f102e204482387bd20a62e8c6858b611776349c17e8f4919de0a4c8148ccb065a18bc04b8b6705192e8e2d282f50bd20be430f8cef0dae48ba5b6c59d052215f417a82530bd21484398873f1a8e35b40188437101e411c5b686fb1a1a0be49178cf296db094c5b085210e7207ec69582fd19e6304c81483b1065a0cdc3178097194a0a343028b678546096a5b0c1d314751f06014804b21dd13462ac80d50a52435c00182530bd2167c2ce85a10f822eac5d184d12232118c5b0804716ce35246bf8c0d09de4c525b3c5a30aa2350c6518c0709564a4a268c55909a214bc2d18d5a89a335fc2688d5e96c3167c2d091428f8300ec17a859f0b4211b423b84272232311402b85d70fca2d843e0818b020e01fa5b0c5d30e621cfc0e990cf07e2104437d47e580761ce410081fb0e7e0474609902900460d3c04b818b0762074c0a547c18f820be41818ce48f83340c17e8ce0890b1e14411400381aa094c3e09167199e1b5c290859d052214a42938d3f1a8e35342ac87e50006350c2908d470ab208042cf873f0b3a168425384cd16b634ec18c8323223233a41a88d0719320cbc5b640038b3a0a4469f85590aba17a4251861f10ca21b483288370f7a091c001800509091f962ce85a10d6e2d823e0d16716ce094c29485e90a42080439f855d1a8e32645ff834f1a0e40a46748685022e0cbc16d87e10fca1f043dc825f0002091a5ffc323150a35248c2816f03162ffc8e0c02900964a528c2c59f1393153c2aa89c896cf14848b38b670a52351a5b3c5a10b3e44648b38b6701aa333c2948d070a5234ec2ce82911a7e094c2938d4d0ab235242cf859d0dd22f4e2978bd2a2cf094c87dc5e925f135b66c584ab1ad92d9e12985e901aa0c8c542852921ae4be42ce8291064614842cf8d3f1a8e149c6a6855916ce153c6a450d78dce30ba827c18b208b041c8665043a23211b26d1c5f3007e41126cec59d0b4202642504d978b3a168425d909e9b1b418c2e14d858dce14946174d8385de0eca694c36102f2454c2054ccf8a5230ba3f4c147019908f608b86850fd1055e020904881ab16742d080d51786157c8c2862d097212840078157047a43cc62a423d8b3a168431684a10116461425c84a3119a094c6678c711b02350c8c3823d1a52205c3c781b2999f16742d0862d0942003c87988cd18fa168c63c41b3852e06cc05b4cbda42a437a2fdc5fb217132e600f814a8a73012c29c4bcb83b6052a2afc02d04a617a406a8bc30b3a16848c2862d094612e4250800f0116005c5e58295053233146678437102e1e3c3de855f036202cc07880f917e224c42f482010e7e32f4123830705f2337465c9029069e04ec866455f84a6461425185e909722f0c6628437102e1ef466087310e7e28ec65e855f048e0c1c17c8cdd197235de3468d658df6433a5e5c0d5230a12e4251802d04a617a45e58817086e35946a14bcb805a094c2f48bca9acb167406a85a10c5a12840459185097200b412985e91aca359e3c687bb1e9135962ae84a3005a17a405a84f925c23d2266dc11d029530d608b82dc978313342804baf878230d23f1d21508691a86302804b04b914162f48f48847b179c21b4233864a413206ac23d0a4a0354119802d02ad08ce5ef87e30a0a094c29282330a3631d435081d71476149c62e8c85175e170433f911f05ea0bec1f7839918b11a8628287e30a3631d41298525046631842938bc1190a204c33f886f19b61a9c1ec86a099b71b8463c4931831601fa3f1c52705320a5428282530a4a08cc5e0881120a61f8c69b81d71476170495790df0c0a29023f1c81310de205c3de82530fc624c45edc1d7147710444f0c31d07e124c640890530b3e168449892af1a4a446464a860521bd24c63708d2e8fc7094c29282330a361cc439f86f50abe1f8c69589e11a051f8e0eb83ef0b822a141838301197a0e64670455f85ea1732282c2530a4a08cc28d8d4717be319414c8d2103ae149c6aa8d490cfe1b8428286a711061ef42e6450585ea0c1c1f884111a0d08ce2f4823281ab) (q (ReplayFast.packedGroup 6 0x1cfc2ce85a10112096c0c786fb02e6169437489d714821a342de911908e610e44ee852322b22f322dec2010e7e326c1a790bd00320bba2d4c6030c0a33ea23ec59f0b4211f22d2c005060e141a2aec0391a31141e5ef8b6e89ff326c02a8c56870b349488c8c94800b0224302860309fe0e4412d8bdf16de035408a85b30b764be42ae8d970b4a14a4520838510f6220c41b87bd048e001428385590a4a2f3227fcbdf16de1814301825b19f61ba42d985bb0a42147c520855d0062447a23ecced223232321c8c59f0b42329488c8d5c870b16cc2dd84e685d3167c2d08c0322322fb214ec69b01aa0454398873f05ea0c1c12d829d1936349419b841125550a7601d859f0b42446423090bd192a005c02b81d305d1096e2cf85a11a124464648423d8b3a0a4401d8089002a000c5ef82530e7208042cf81fb0e7e168452085e5047a18bc04b828f075e0ed418e81d3019e131412d911918a20d446468bcf19321a04208803126260e0a12dc84b193508f61298a410bca2f7c2cf85a1047a446414e8c691aae33b4664822d08421a0431387b10f7a4b8c0838c02847b094c5ef8a4104b61794398873f18a2327c64d8c8d191208b421090bd0602189c2e98c4b194a08f41c78c950de633ec18e92bc853b17942cf85a1223231a46ab8ced199208b421086810c4e1ec43de92e31762300a12dc5e50b3e168414e911900aa31a46ab8ced1992300c11684210d02189c12d429d8bca314464f8c9b191a3224116842100ae1a043138bed04b71ec43de92e2811300540018bdf01aa094c2ce85fd0b7e16f42d986050c062dbc52081150522169412d8c9b191a42f4023801700ae2fb401492e30f661eec3c1881500d203c40448c8901221d9408b8ca50a3e10d42ae408980761ce40fd862f051e02240e983ae84b7094c2cf85a122322d9c3018ced0602167414885a50b7616e439c81fb07663324048825b1a4a0e3c1498281196641743d9885884b70c740e9904a822b167c2d091b6802b0354129859f0b42096c3028603236e094c12d86050006180c52086010bfe16ec2de85fd0b720054187811d0e62167c39f859d0b4200ec14885a5053a04540e9814b03161bcc1c28c9b08c242f400b82e9a1b2033a08ac5e9045a0c3c598873903f60ec491c833717ba329464d8c89192a42f404882930612011c02b8bed048600a43d987bb0f721dbc82e878310de044408a90d104fe01ac034839101ae084c3d688a50dba1a9a14ec03b04a618143018a410b7a17f42f4862f09fe025c64d828f217a0e640238057192a2fb41848029048e1eec3c1881500d203c406584c5112e157212dc253002a17a4187811d1662000c06a859d053a31346c7803b052235e423e8cb50b52052c0e981d51b3e15642e2862f012e494c14782a305d240bc196825b0f86411c40a88650c3a19ac32086450be6128c8528d5485d3172c1748641057a0e022e2cd371662363c211822d0e7207ec66e83b10c4e0a4c178867b10ba1ebc3d9883d1e92001428345a98b3a0a446bc8b311b1e108c2f4822d02de062c60a8029009601ac3be904704ba314c151832d205e494c33d8bc719b911f62ce82911af22cc46c784230076094c2f4822d061e047439c81fb04aa0cdc27f8a41205e48e466e83b10ba619ec31381d321ee21740a58c150efa05bc0148d32853b005400187310e7e0a7419b902f0ba643dc3798385866e40bc2e5830f247216842cf911916621ce40fd859d08fa0ec41c281d30b8a16a429545c5898a4b6a1c2c0d504a62f946198029070a05bc2e24385861e0e1223ec30f066e48e42d0859f2232047406a825303e607ec1cc84ff1b0a1b9c6178c3303b6010c0a5816f08fa00a42e2cd1b188513fe19b902f0bb2212a14ec015061e000c06a82530e621cfc14e816f03161bcc3e084ff0c5e494c04b82a3051e0e643bb847d0052012c035825d0b57411c3be447d981a11f45fd44ff8b3a0a4412985e9045a2cc427f8ca5193e322465484230cfe189c2e244ff8b3a0a440c5816f04a617a41168b3109fe1b8466a8d711b12303421086270cfe00a402585aa89ff062c59882530b3e167430f8865208e1f4c1968c5304b6297c56d8ae112022fc4604827909fd1f4e187873903f62eac91c47c18bd230746218be50dc21f023bbcc95195211f618492bc853b0054187835308fa2cc408e89b504a617a406a87d30eee0a724dac00301aa094c398859f0e7e1b9c6178b6d187e1bcc62186e10b4e43c421c90248eef0474598873903f6167401d82910296074c1d882f10cf617642e58647098a26d469584230eed26d62cf8309052627ac4da8af90e2a2d8a3bbc5e9045a349c690862700621dda4f5c30905262bf214ec22d0b3a3084668803b0cfe052c0ea81d319ae3304184871505220a7466547d3823a03540f981fb0c5e494c145828d1b0a0e640078bca88fb0054187811d166203543a182050b3a0ae41398bc308fa30746528c9f0076052c0ea81d3195a32542ac83090e2a2da223ec2a304a600542f4830f00061cc439f847d0dc21bcc30f8865208e096c196838688fb005406a825318860c3c08e8b3106a600ec0a581d503a611f433f8d8888fb17a423e8d2f0e2a364a23ecd71045a167c2ce829d061234c4695855916722f544f5829f02a21f4a14ec4210b3a16843548b6916ca) (ReplayFast.packedGroup 6 0x1d5c10a8d24930f261c27489809ab31a7c6ac85b09b0b06b40d183ee9af30e6c1784d778b2614242954d718f3605e26b6c74b0d3e1baa6b2c28d1abf003c00b80849abb015402983509aaf1d5410b85550b6114c600685309a8f13a46794d3d9d9a0bec7444d3b86c229424dfc54f137d34d61b28a4a966f270c2a88b369a5f071c0634cc1807633023e4c7c904b934ae19e826e999f08746674d27812a071c0674ca3801e328a692d27722da102a68dc35d136d343e1cf828e99e708546794d0386be293267dd1230b6133ce2aa8cce99df04741774ced949a297c1af899899bb07640664cd58232052a668d11310322f32667c75d23aa2f32665d0ed00d1332638291309983074c0a5801f018d32d60918514996726642a88a5899631afc3764ca9805601a4858888a9623440c2d84b07902a2eaa1dbcb07079e0edc5884b07960e0f0c58d4ca5812e032a651c0170101327e09082ee8b5700ac02586a10b5601a264dc0330195326602b8464992b2b9c1e98ab49923350421b4c8d862e10da644cab907ba27d2636ca6113da0f545284c69802e0a3262bc09f05191ebe3a887ae98ab179c90b4a258d0a2892628c421226930fe2a990c296cf1b2c5b344e78bca139a3eac2710fa906ce04681b29867160493a4c2f8e9a1c7a611c4f1248d30863879146983b0f1c8bb4c198432467a480c125120121ee108887a8dbb160c36e45bf8a9e16fa604c5f10c8114ce01785329807181469e4bff87f6343a5fdc21b23452fc62f78bc692530c844944bed805214125f4c03118452f96365929a97a3165c5e84bdd841e462a5eac21123952f3e2cb917c912f107444b4885846222125e6c75d08112f2e07190ba801300246584bc7806210da5e2c23b04722f0e1f48bbb87e22ec60d083b29757179c4454ba189de2b225b7c5eb08692d9e2ef85dd0c92008c22c854a96cb08849094b398da648da57cc59515f12cd635f833295f314240d18576947f017c23149eb80b6081a4dac22101be081a4c7c60504b924a63b38caa8fab1f54616490183f607e4466c69105e121ee2c185ac8bff153c2ff48578cbe1782425c75d10ad20fe3a6867289b30364278865109b11f960508569093d1f4e04b828e8f83089444c928b0f63167491347af8b0a1c0489b9267113a07748fc47778442030c85a476f8446106a3b2c6b70a051b760ca86dc8dcf086c27792868dbb08440dd45ff8eaa49ba2eac85b10161e622e2c59d1466163c5da45bf8eaa085c41f92828b4f162c5ea43f38d0a045c1f9455f89da2c7a1c2c68d0d710ba62f889e4853b17c4867823d8bb21902044c75524f100266548089053a002464c859f0b42035460e851f1b2e329464f852f047a2e82004c29d01120014398873f0bce0ba406a8bdf183a31441168009194a146c2908cad0de60e142d34009883e167c2978927125210d44079063106e0024227885d008e013433f868517da32d464683190fc90a760448449053a11b21c8c01f0022031a174c03117be314214ec2e9193e0224398873f053a32b429186f3070a145c1c88bc485d32334174447d8b0228da1c8c52f19490e1665a86e119510ba6656829d8b46328a11ec4cd1945045621c80ca811302245ef859f0b422cd2044c5e90b3e16740448391085642cc290851f08fa2904269830125f1022606a811501120ba401485e9045a00142118003148219fc11e8c9b070a21743d9824725c60c242af847d0ba60a721c2c6251b3a16fc6ab423d8006290433f842301aa04542f4822d01120ba4002859f0b3a168488c8291193e08f442e86250c4e322404b828f070a1eec40a889709a617cc2de438581120ba401485e9048e4b8c184847d07320e1211ec0d5022a022417480290bd21ecc1238307047a096a269c59f0b42134a1c2c59f0b420e122d2c5c70ba21902044c003011113fe0e99220811302242eb85d50ba200142cf85a1148217942d284ff2232135402b8cfb19321b845ef85c518a211f40188301223d171620e80d517be04546288035023a367411680310046327c21a8097101e2f1c64445a58b3e167433f8681072242cc23e44ff89fe31a41168c9b1482179404485d30ba200142d280d5022a312c6ce83911aae108c42e85bf8c4e212c66445bd898a191a2d2c8650bca001467d86e10c3d157e180830708fa096c19b902e89ff02242e384d1806e4122044c98f01122f7c6344089811211f427f825b0abe0bd418384d08abf022423e84ff04b617a41168b310722108c4c780050e621cfc2de8cc90b4a34ec2af81151b2e355c313852914821bd4371867f150a217418887b31a4a0a4c12145a58bd2263c01882470f7620542d281150a6628fc6ab88cd1ac1169601885e9131e16742d084370946427c2d245bd811211f42f4898f1936015411b80d5022a00d408e80970046109469d8031048e1eec40a8437178616966ab84a51ab502264c78c9b00aa080439f82cf01120d341374089931e0222283c033020e020a044cc9b01aa413c08a40058bfa1814301800501120ba44c78c9b17be2dbc2d2847d0a0e0c0412d8a411a6a16a6294846c8b4b17f4302860301120ba400282f509fe096c2d284d189a2290227fc98f09fd022630286030b5211f4283808904b5141e00282f90a0d16a62d48065000a0bd430186050bfa0804398859f03e6))))) (q (q (q (ReplayFast.packedGroup 6 0x452e3ac914b0ce54e365558ac506ba2a329c5caab158a0d9c4d251a3a34626c42a789aaa34715548d15155a2aa4d529c4d3870abf157c591538790962c4a9c2c84b155510be2f4804d085d4e0e5288a5f06ba29329c0ca5113320d9c52f41bd837a2b529bfc4ed14ad4df62768ac8a6f72af42768ac2a6f32aac529935387a227da9a8d15522e14b7e10e821113e92e6e9a98b9aa2ab45549a84b1781224b7a506ca0d162d39e673c82971bed4dde14c82931c094dd67218eb1052a3caa6d3c2931b4d306e60d8dc09b9312dc96c4db3852e36ca60dcdb1052a37224efcc1b13bd4dce2f58edca6e32b2c2a889a6a6df231c2a888f8a6db269c568836715594dae3069084a6d3183415a9084a6cf18149604dcd8cfe1a046e650878cfe1aa2241d08709054d962748abc8a7317a429c5363958a153c55f536196ee29425d2c4e917494d7e562855513494d76025842ea6b717a4217c029085e091a068c4db01a14d6681e818e8e8708ec3a152c9811a0a5496451498bde077a68dcd1b14522c4c1e28b70960b2c144dd4d1b9a360f441dd8b089a37282c1dc8a2093872c1468d89c2911b0d7c4464b0d8eb24522511c7f90fb2262a506cb0d141a0ee4511514989e645229abc5e903bd4d563ad840ea53f17bc94f535389da2e529a8c75b0ce547568ea8798a69f1d648a4534d843a1d742d8881924994d2e263810ca6931d6c3379347a2aa45c2586c3d107762c329a2c0bb018240fa0efc29503bd4d0e0f681fd021926f62aa89bc9f7f4d0c25884a71f7d4d0e7e884a51f8d4d063818193250d158638081950b121582943d2870e39471e10a820f132d40ee5ea87fd238d102e1e7903b08153e762568f9ca5874aac9614d598eaa3562588c58b0b5d17fe3aa854f162217fa2eec2ef0bba40f299fc1f503fa029481e533d966a078c1ca5157843602b42c69156a077164481d43eb87d635b2990c04f04bd415e3a5855520ad4c3e1b2855521c1404698791c683730f6c0dc4d479f561b847d649719f4e404c371901092c30d9c6a34939843a16c238bc87f0e2d1d0e3a1802281fb03f42d74937926e25844b88365127125861b08363127d24de542896106ce24da4b9d22b12e5117616f9321075d018e22e80629b2b3654035498d82de263299dc11f0a5530d63408c34a41b475c12147458b1e48323a1c7450e86048488f53399ee20bf476653379d5a3d6c1808fda99930fdc66453358c1611a2999c0e309c1264e10e8211042e264a5aacb590b022d52998cb3913a54cbe305846096d705440a78b6aa55f10ac95741b5841e0f3420591f50369489e04a8093040d2546913895109d2253a996c05b08c94cae168922ca653027c1035327825a008a991c1c1019d4c860fa834ca63b003400b80ce8d2f05ac34b8350a62b1b8c80e53138b2615ca2c2c585226d4c468e4930fa06a4532984c14d06a13326664887a83731c042c4819503712d6e2c5858116b51c9634f87550e4941f62c1819520f94c16319828a836f16340db530186be155410b92ff079620145e652ff829e35c297ccc4508d94bd626284708817083c1e6840aa1c7086c27785b08cd3174c2ec8668837306e43d3c7a721c522360a786bf11194bce1b08a84a5e30d341a581672109315e1d68c57075d43863a7858f21c14ba697483508a17142c2a444738a8a147423952eda24216b2974c1f50765143e28784870ae54b8e01d814aa5bb18a432052d5846e08ec1a550e1841616b442988510f361e8487081788e4b1c942d652d3805210bc5f648578cc6215a961c42b0bc14af62a4854502d21192215c42b084e1512582d30d16091a5e11d842b0d2e178295dc46900be0d42957c6490a954aae28590d2a553142c2a2529d81de081a392c85310a2222443f86eb0e4a438a94dc09b05194a5638081950e364a1e3d381b8a5071d2c1e9821520764a0a827c151209d1eae8e481930fee1eaa1c9c70307254a0e1e9836711214836906914ca4f3030c4fb519f911221fc8cf4cf386ce33ca8cfc69f233d49de3a59269079e1a7c81d5275963e13a458e4d758e96162c2aa8217246a1c946ba52718b16085c909526d8e5e1cf46b348258eba08542c5882524d1223644686eaa49f0e6414552478eaa16c291bc0ad141548ce0b58350a44f13d45d0521784161d2c2c785552427483488751f9831611da8eec72f0e7a1bca8e5d1090b5d46de0a78151152546d61ba86f4a347154456d4485809a4ad42428068a33f1c6439286eaa31721fc88751859cca1b8c733517d80ae13820a9c15302f945de2c783d519a11da60a78b3481ef03dc3b4515b84220f148ad516d8eba20945e651678d7a14f28acc14f02f1451e44891bf226d44d630192c0999701346659324a24704640b646ed8d7e0d7c3764283a0ba0a0a88fc125040d444e8a98174a07740ec401510380522fb4026842ea1e305ac1a74bfd97fa1eca820c019010103f682080fc99e3182467850ef8aaa2cda6bcc1251af143b61ea88909acf1acc37941df805a359c97741bf832a488c89b41bd89d22b3a0bfc1bd03ba06fa0bdc17f03be05ea870c1e30371430e90a90a4a1771d5c82750b392aa13b44a850b180ba09ba827c215236934be04a8d2ea09741441a85025835a0eca6cec061210934ae02e8d2a9b1f012c6544d898c0a1a8482f861c9a4b) (ReplayFast.packedGroup 6 0xbd4534831b18c603cc11783ff0802100c1fe92cd04e235140168423061e0c4497e83191a0a347c33d85d91aa60a2c2f6824119861ecc3dc886f136e1a8c13d8aee8d470ef41ae86a2936f0bd420083fd16020eec1de8a070d4604e498689b694d329a41ff8a4f07cf03cc1ff83fd1252044c68f8c2d04e2074c67383e7065e0c7468241138636318c05392c7022529a620083ff151124a618d8c63052629a218dcbf319ce03cc4948d05065e0c6c1ff84011512293413a8a6898030e3c534d2c719850c6e63e831b1802339a18dc3ff0806299c6568c7d08060ff41688a6914c6292418d83b91a3d32b6200840314c931f60798401080634145f98ce7065e2992623c6050c39303e1ff8401061e0baa4e1d3e1185921d620289c2800300045ef8c7c8003094c2f48875188e34c46a68cad0b4200046c084c509e62caa43accf90cd6094c000cc471a6235346cb8d73195a001430e886510da418c3de8f4917da000460784d51ac221d42668d809a6317bc0188c47195a16742d08f490f76205421b84a3213e36042528d729a2b312c2954cf98bd2094a66bc52f2569311e06a8c46995b000c6cf8cad19ae0a546238d3106020c1c67c80151a29120e252848317e134c666b859d052235cc31384211b02367c6c585ed045a41846a68da3098a364c60780291a61364e6cf87310e7e1684083846b1ac2094c6c986f3099a1b844c48bbea0c3129498f4d319a6221743d982469a6300141294cad9b3e34c46564be38bda2f8c8434d3181aa311c04b803b03a6033c25180971aa213141cc8d4d19f20c0498f4cad9b3e17b439c81fb1a620a641848c47012e494c3178c83051e0a8c65683af04a6001400a8d150dc641849604d8b8d0219fc67c8b311b1522463a88363112220148cf8802a4271d3c9094bfd8be6219a3e4cbfd0b6a16cc3e4827e97fb3d245fe87b30b72417413f533d8bd22fb48eb8c4897fb2ff47a447eb86b20b44381874b0d3e1fac44a87188fd71fac3fa933ca46b163c108923490334ef440c9354a4d71acc35685e0a2c708448b15223835649aa44fc89f0e311c6e911871aa827173c32354118be218faa07c5f10c8d50361ba876e89231c1c2f084910af1502e0d6870f075d4fe61bf82270835227e44f880b20654c4e25e8564a553198c22d84e4885310a42f893f88d171a24345868703fe1522839c45120e61cf426f526b834e008a24bc509255249ac2a387350d9e07d432485e1092e15ea246c48d262550262a3854503fa1cf42725407844242d29dcd3b90bc15016316849ea35b06b48d647078e0e1c2c2f054038cb61f12a00c5ed0e2a0c24843454d81c6139226dc73d09b615329ffc05727d14ff61568d9ca7f718ac3168572a7f318b42f04835906a20729fbc46b25954fd633b8746907b20f444048339066209a9f9c75f27854fc602b846b01094fbe01c846b27554f8601d93e0a7db13049f5c09901954fa601b8084a7cf024c04c87c4a7cb131406653e3823e008a9f0c1d327210b6e34282daa7bf1ba4311522b80e243aa8b6c7590b5d44be32d912f24a12e5610e916c92e725cc91584ef17294b9698292e50f894f7620086c90e8d4f6603093d8a7b71b1c37a5237815e48da9ecc61308c94f5e367854aa47b0e8491e4b3d8bda2cf29eac6930d1e1d1a81ad035072d1a2634486870e8d4f4e10683dd015606ea287c7070a1d4f4610c93cf87a640ca8a2c133028a445a689c0db228934466898d11040d4f3636286c30bc14f2e22492608fa718bc3e953c98ec20dec9e053c78ca213c433953c586ee46529e1c6c70de5459e0a8855322cd4f061f2876ea77b1d649de53bf88a249829dec21b09f216c23ccc3670f314eee6278a84a773008424f53b79ea63edc1808e9e80df1b1c2a5406d80de000403653b588c24cbc9d9c60f0e8d4ec609b812b0806445c103819f23794ebe11b82b8a75b016c231518f843240ca647c3fb0caa323c15540fb8432463c07d4b59969a2bdc58983cf164d2d369d68b4d07a62d629d6c3cb07b22e2a579c65126a11776041805100ae13920adc23b02b6057c2ee455795e6155c57e53ab80ae020a92cc20d07ba02ac0df51718c561902825c16b167241fc6ce904a83c30ee413a875b0ca645c415481e103ca49628b8c7d7212e1fdc400839703ba45c264bc98b23c220c43ed49e793ce49325c9cc9704812dd61de89f2945728ac5ba83c917254ea64fa8ab907922a6a9d3c5e70a65142e365850a8ed30d7c3b452a98d964aa28d8c65523614aae0158b6ea46300a42e651e98d964aaa878c6d321e136763098d9c97cb05945f24bd18e162f42835c42720d543a62ca90e8a373100c8f450efa46246e259bc6670cb60b124dfcb3721de26fa6c6c80f1e2a363476f53a58eaa16b29d1c5410a554e8674f8e311e364b2601692c8a73f38bc78c82951d354e7625b84b11c5d4e6e008801901092cae59484ed16554e6656184f315751a5e34b907ea72f004c00d8084a72b3f1498f8eb0a727398480384ad1fe5454e75a8e47052a3cba578caf10d5505f60be9153080d4dfe02a936a9cb312ac72c537d852a3ca298fc5ef1cf300c498f4e6da6fe29726fccdfb094a37e26f7cdef052e39b2709ce7905260a6470941bd837a13cc9be539181321304067538f9332155452f5155841e4552306c60d04d5)) (q (ReplayFast.packedGroup 6 0x42042b952cd8b3214aa83ec74f20f94b1639a872b0ded4ad63049320a53b194c586527f878e079a213c21b09f2452a212c425084e11b23d1c3dd261d1b763d186dca4e707ac20d52478992190a91cc0ab2491362e1e48d8a9b4f36a46d38da4a46f3b6c74682fb1d4148ce328934ea34b46945ea521982c2151a3c8c2750f21478e32d84de8f2347cc3c8898aa0db03b483651cb86123a2a8d3c3750d9210041a6834b0402059c9b48746a33f13cc8a54769842e415c93f8768a317087c93251739f5a3b341818fdaa2c712f43e25011879240428abd17713ed45064fc917715a5448e16f838aa23f183c3698caea1db0dcc882509f832616341e280b122c5421e54e83c3158d40e62768abca06308442c191caa00f0ef48a64f9d8c1e1b1c6574a8b86c20d5c5454ec58b1e43b41ea918b100518a6314862b0e8d3ae62aa814f06be49ca72dd2272539372642091669b3f0d9453b4d9987b64c3a6cbc5ef25d51a5e22b86d30d2d364e18383031fc136467df8fd71f8212dc71f4d8b8e9e163c80842e189c60b82691c5c91a45361e2778ad482a71b040a88153234d360642c8129825241fa6bec73d0e5e1bea3c3c0e70f0d25a627a89689ae73b5c3718ed8965f1d845974d6f95ca0d945414d61843e4ec26a9c40301ca02841034d4d940215544c84d4b934e15545684d45851a0a2431b83ae9a63183c36384689a5b12cc01784369a3f074c9714d05805e486a67cc4c12071144e213845702ca144a67acef10dc23bda673c68105b9144e2a485130bc1334e7d584b31c6932f66f984b31d3531de0178c418bce18146484c399d461b84752486790ce12942568e6090cf401c2598e5a8f0f12543e245b5897a219a05ac02f011a02d43c3878f20ba205c13f85b5086d307e727931f1bf9302e32d933497e71b1c37d4bab81c6500a59ec6c70a912bfe10885830b5d2896279858d2295283e10d92469107057c85848598da648ca410ccbd17551cce228854c8e1b1c341d9471f8c0a358a170c2e122311a8e91b895a8c73319c41086a08a67028c31c828c8a3319fc59e44bf8d924f12194c3db0d3e1c7a18cc3bb22e506ee0c983c9037506fe2c481be84931d849fc42438512039c972420387fa090c696820307fe0fa2121c249022614941ff8203080248e467a82431b320bfc1da81f103f20ff46c8871516962d441c783bb19a6286c50781da84870924294811284070bd425f8cf5259e361c28c8d91040634b45f9831918ee3664a0085ed11061ef419482428a3309242928112897f12fc63b8249145a044a25fcc1f040634b419483ff071e293a194c293183d080e1928c7703e207e40ff8203063a34441938d990bda0bd419492c719a6092408980f3052a31040e993e501e2041c9ae8c0a86531d0439986f708020ff40a086a284e312e42b24249849244cc1388249258e334c8c38d2d052e2fcc67a838f01e607fc1ff820303e207e4200832115fd09c612491251881092625f8271049231041938328849309c461c92c719a631dc14a82491b923642124cc77258e334c14a85ef006209243dd8815097e14cc2f893131add09c625f8c7704e233d401885ef1a5a339c42c8c1f05320e3c51285191b0d339e63b827119ea34b425f80310bde100c620925319a60e3c1498ce690b3364463b827119ea0bf414c8dc8897f31dc6cc8859097d307e9638cd290b336641388cf506024b1c669829519f112fe63b827119ea0c0401885ef188212fc69692d127c236446b78c1f09564b5a25fc40324a6334c1388cf50d020c0401885ef052621641c787b30f72289482e886f1b0e43446b7862d097e4bec6c8432987fe0ff4962427187fe100419483ff080248e42168271062234b414c8cf9a5b212cc6be4aff95fe0cbc6884ce78a4228946c3468980061a22666c59f23c514460588838834f069c288857499870acc8424cad8a8611a263ec39b05e531a62f68ccc98c7038c33a8451268611bc25d9332985b00d49f147ad87f2053c3d64c178ea206542c4883885c71b341a7835105c60e2a424c5af1092158a600c4f522ad2e4e3a6914c96030a24145801f160121e613582690ba231a23f8c3d922dd1fae3f8887887870f0c3f54b818ec2503259fc28901364ca2597c37516171b2437d4b058eb24ef427c9030960317442ec82f125e12bbe53d836515a12bb6187838a93bb2bb497989dc95db0d8c1b389c685b7045c16d4aeb8bd2090a534ca6922823b12534c4a909663ae2509c73d26fe0d3a3eac7d5182d281e89182069387176ca0949b7936e38a471784a51c5926de4db8f8b09523e224dbc4b31f392616259802f086e24a690c80b2920b2614264487590ea2cbc1de8b0a90eb0f4c1dc8b808d4721d4582442b88561524103811f251911ee2f785e91f1d108e2f3937287cf11ec3d7431b84724eba170d07f20590b5e59c8d9d21e109ee2008163223e1b241a6424185c20d22089c31b18c609ec01693190226090453480f307fe100491c8ce707ce293411782d705a2095c4828b9287cf10042018aeb05a22bb213dc113048229a41ff83fd185a09c45078ce719860e3c9628d1e822729a439d81f90802100c49481131a3e30b40e98a0f07ce330c13a8a1313864b446a585790b062cfa120c401149a090467380f3065e341413d831d1a3d09ee6008a688483) (q (ReplayFast.packedGroup 6 0x508a1cbc58f11a509de2c788d484b3240c12b81e11e16270c484889311c20c6c9268801212e1fd44c5915d1232472446b425783c215f4449890311c2022418d825704ea1c0c4e18259253206441cb87f511da2004206425986360224629425793860c6c044890903c215f415186b903464a6416141e193860c6c470856304ee09e4044890904ae245c0f08893120608d412c8eb3052a391426284c101863f5c7e38fd1117613bc24145638112242412b891703c2224c48182391e5a270c12cc597123608746d042579126240c470831b046a173c2ed823904ea095c73b8f2d0c82270c261866b09463c8c2f78f2f0c0a35045f841e19212224c48188e101120c6c0f088d511a609d43818751200e40d48e141e183c22424449890311c2022418d8259122e09d40c991c90ff61fe43fa87a50fb222549e98b93117a248c2b1891e84b3238418d890317ba200484b88030f9e1fd48e4825910121e943ff889311c208d4759829502fd1ffe0f085931385158e0719127138509660f089091126238418d85cf0bb6262c48c829f0c82270c8ae942883c3022447089031126242412c831b11aa2364469870104ea46640cd81e10ff61fe43fa88db0ffe1f64400856313163bfc23c8bab11ad0966484889312062384044831b04b2248448d875126210966484889312062384044831b0e02065412c891704ea47243fd87f90fea1e943ff87d9112a4f4c2b18b93117a11e44918bab123f262c48f4259912609644814f0b8b1e3c2a484c909120608ec11c83ab075a1bfc0d0935511263cc48e1820f119d3cc63a8924d100621fc38e8f0b8b022362484c08911d9224e48188e1011208ec11c83d307ba24247f588d48663200484b880907f6035c10c8893066207a277fc751231e2f7445848cb843a085c4654c5385460b0a457c54d12091e8e35d93088d7324742c0891a8bbf083c8e14259841e3682044c5cf0bb650540444257863608dc11c8275078e3b820f6c1ed083508fe11191ea81130c6c15182c711c2022411f823b003608dc00988b31206086c3a7825911d6509c12b807f21da23a212cc8b3047608e49aa931311f6233c05581be84af0c6c11d801b0472004c13a94271e1601fc168814111cd08fea108902811322cc4778763063608ec11c88e11206508412b88c7047e0bd4a0f88ff0aaa283c47a825911d64d5498988fb0112233a12cc31b046a08e413a8e771862505a11fc76311c2240ca108257118e1d3c10d866b063608ec11a82370472239c12c86d70bbe23ac13a8ee11e1639dc79782d1047e314c82f86228bbf508411d823926aa4c4c1d683ab11f6233c37f81910b124a1a12cc8e712060c6c2ef823b0b9e08e447f86b90f461a7c4678f31262609d44754257920622bc18d85df047608d42e7822b046e08e411382490282106c47f88e70d720dcc34f88e91d6e3d8c77f8f3104ae0964014823f05a60b5413c827721f150a646980ab1175509e18d8239078e09d46e25421847608e447083dd078e23ac98988cea83f08ec11a837b284d2ec635b93f291cb14d4460431b91ca0c6c5d8942909de22ca5d8d41f057e23dc27688fc86372394a15942d11660afc070831b11c223b447e864b0e6e08745d888eb07724d425d8d35528422ec447d83b5119e160c8b0542d857622caa15d42b11ca23b415e9422a85750ac472942901b2508c1c6875d080a08dc11c865d057223840fb81ef077245844bc857d014e02ac46781db028e0fa2a15c8e528560ed4a1088eaa8572394a14924d10121f1c475935511f61b9c4815429a83e23da9e8c75127a1509e35b832aa84b10e423654238b9e176c3204bb1847608e45d84909921224941e38916a84308ec11c83ab075a07dc39b831aa83f03b4333831aa83b16048e1541b83462412a0cc651043a4d429bed37d1c7d505e21c8f229ec33f9475983011ec150561608640a8271d3438c5355835a4d52a06c7032385500633082b8a37b10941128137237a4a3405c810ca7f34c8428186c907011c962aa8724a29f09d4329914f0cdd49ce39a872d07be49cc1d753e387c236aa173c2e7076532c63aa8cb0a7c3255c2a78952800f1a0400386a684c30ebc1d5863704c14f1615682c4a76342b421b53af9ad2447c8ca53778c0a17a430f53738d8a18526f5c039010537366e68dcf0d0a37aa9aac23b04721c3c1d940fd8422163427a80ad01f91c762c7871ca3a3086c27c91d0a6531d6467d53218ebe1bca2eac75d0ba94c663f987b4911f0fd40ca888ea4df1b241a751fb8e9e16b22c3c3e10edd14460ca858707a2144281ac1dd206903de07b806a9bdf4ddc6f74a0f89ea086c50780af23f524e627c8672906f20dc5a245d58baa24e267dc21719f548ce276923290f71d5443d4b35a2424e92443d26f110e2cd2989c3e11fd54c3e14a8e30811302ac044530d84ea40ea94ac763278144361e4910c8e2f1c5c42848f38b06084494a4425884a23ca60bc3d5182d2bfe3ac84ed0ca2218c3e38afea5fb08748e14519805a1462903c3f5240e20245ee52fb9d4a3c8414a8e36a5d71d442044281811e0a543138280a52b1d3c94a4839815620e25c1c1fb0e8d20ae01885ef09562e0c41552e5864e0fc296bc6c906954b4682392b4886710cc8524feb83420eaa433c86727263fac2548e4ea59f3d4c1808fb6a103) (ReplayFast.packedGroup 6 0x169c6bf47d784a6001433580f1057e041c8928c0718e217a4014861d10d61e0c03480470096421400447cd8c5a1f323d5c00d17cd169e2cf859d0ab214bc2d347a18bca17a464247918b16212a22ecdef1dc2382414a8e70888b068c3d184451ac107b61b6927308ba0d3439581ec8e5319e49fa47218c7618f42f046e78066483a35ac6b50d5e178236ec2c10039181e073855b81d63cba29bc11d1a3d14d689581650a8d113e37090a510262044437905311510aa60d6870f1b560ebc29986fd235903fe1548727237502de05580fe8027240c29a80b711ce0c6c15180890a6e02dc4738bfd11d2240c47088b301120c6c11d8021046e08e400981b10156031c22783df06f223ac13a8e0f1c0a0cbc7084535918e0c6c05b88e701120a8c29a8537919e0f9416145359166084c15588e10636035c05b88e707f60224055844f07be1eac475444f8362022447683ed182e4d5447d442189ea162c8b043319be638dc1808e1e846b08ec11a82391e1e0be474142d182a234a2115c23b046a08e47848e7506023c820f0c553209d02de17a88b3016e270c00d801311de2384481843908ee1d3c03f81e10b32164c467919911f5078648188e1011204ec46783ef233245d447d40b791ee22cc27780b68333216423441978a12151a0b8c7a127a502de0b88197016e02241da821b0332234c9aa88d9186623720ccc21b063606640f080ab239a1e4c42a8bd5123a4d5449941e1920e4d544874199843602241da8199186624420ccc21b01120ed418d80ab0dba47320cbc0b702e202241da88b1117608449aa88c31866231205bc1710332065c47b831b016e09d48e788d0816f0c6c81d898b016e1f6a0ccc17101120ed418d88b1117e22d4108819304ea325c4c584790fb61f5c3e3883117fe1fdc8d891bb0e421bfc38285af0b62230c2be85370ae61424460419782e20c6c47b88dd0f2224420b8c089063608ec11a823902e20f841f28197122224740f08914832f02240b883e507c2066404483e507c206c4475831b011208ec11a8239032e243448981e184ea3c320cbc31b016e1f6c4c5827511c102de18d86550e061d3c10d80d707f61f1c3ca88310dce438c2d791f3020247848d8858b004e013405b81970a6a22943ee881a832f170c2278607191d02de210808f01120ed418d822b104620743c7800b105202dc0cb8c93144646ea0ccc089076a0c6c1fd823b046e22fc45a88bb116e19543a7870304ea262c3ed87d70fb21f1c41887f70e5246c41c991bb05a2077445c85b110b223920b8c089076a0c6c0b888bf117a19543ae934d249a458440488010afa20c48f091b108f223142c088c303464d542ba88bb0a1223949504171904e2494497831b01120ed43ae8c19249a20243ca880d004e200484b883122c24d3432a91e12362262c68984af011e05c42ad881a82e301342108089076a493440588010eba086c18d80d707f608ac45285350b86208c40e800b1052324c0cc877303c20cc40b8813b1191209e18d8089076a1d3c476934d249a458460c88091002162c2c087951062425c406802711ee206e8f091b11316344c649882d104e1e1440d8d330aa2170a3c8c0ab0f21467e234846c93d7017c4f551998b124962786cf0d1cf60be42088f18a31f216c4058798a2c703ac0114c69817202fc634515d8b022b028a3c75107a6451a8a2cd9d09c64f62898c19504222122895c54516721b2c1775117897617cc2b24095812a4c8a512c2111449441e380858110be213c8fd50f98e7a1cbc37a4623825646f205dc0bb021918862c5919e8b67188c2d986208c17182c9d94d618b32068c3d18487018a13221f5c36307d64a8a212c4251ac130b62128c2ca1df109493550ed884a4ee2248c42509211c1e2128706892f109424b50e9884a488a870c4252289426e212909aa1bb10948f650bb884a4f3282fc4252365415e21293588e8710943a1503f884a4d1281ec425267d40d6212932690af109442b47c1884a1f025b2c42516c9401e212928a833b10940ce4fd1884a4a32798c42524f93cbe21292449e1710948954eff884a4372692c4252421337621290e8995b109488348ad884a22b263ec425207d31a6212903c8c9310943244023884a008a2f0c4250bc124a60178435096e24a2629c55302f931462438396925b1af48988562924f24b42a7892697fb08ec11b836f2209175e18d82a3047608dc2eb823917f905f610a817c981f10441c04bfd86924bc40fa8735076524162bb8904978b1b1c6a74b8383f22e0a3a2c2110e892e4e1e38b9292470f4c975492181c6458a48fc761234d1a2e2cf868a9033087440c491b978a0222173c1a505cd24663078cac922f049463e4909805a31a2211c5ef0845236e0ae922a8483058c12048d789722ff246ac4c719b9143e2c9850e8f0f197c3c34893823a303a3ffc42505460c6c88b47fb87924d02205c75108151d163a787448ff30d6497f47a58e9e49c23d1c59321dd1ae61ed90e08b2f0d9c85d4231846231422b1c20b20ad120e1ad8d24872f038c3e242ab847608dc0a7815111d2216447c42778eb2474212cc5551aae095e1af92ff10a507a692690990555078618d83fb047608dc3ae924d101220040f487a310bd022618d82a301120b0c12b81e11212240c4708089063609dc1cb827504b2)))) (q (q (ReplayFast.packedGroup 6 0xab4299490d80ba0164103465f83ee4274811865f09c9241e0e0820691d700d445f48e586aa2f3246ec65b0f8a138c94d48d9813e081a469c6c92369234638183c92469126e24e849b0c6a15da466c20721ba22fa464c6d302d6412c6c080231fa206a410348c58e7a183c1cb8464918740ac53992b11509000600089ea9183000490746e780021b9a305c0010c151ca60008728917f000466a48bd8002354a45dc0011cb518a60008628917300048c5442580021092455c001140d22960008b3e88570004215427b800209ea434c001119920b60009226904300049ea481380024ed2406c00127b91f5e00090828fa700044da469180021a423d0c00120d51e2e000925c8ef7000493241238002048a3b6c0011a491d1e00091b88e7f00048ef4731800244b237cc00121e91bde000877a8cf7000483b4119800204622e2c001115517060008746840f000410345a780024f5465a45a1806a24c22cfd0bb0ded167600081c119a914de00089eb08c900162f286a72566187a001ca451019000629b800300020754002453780062db221ac5e70869139e4c48bbf09de260a269c78b107510c63da90532649096e0ca903084a71664322424580524b02100c201246108168d18d10840309140fdc029009601aa0f9c02f0869035649e854f127d00260069228800b000c3b680008007000c45c8bdf04b605bc2d3857d0b3e00140f980090a5610e44e98d9b060e31e2004cbdf000a07cc41682f501aa096c0b780091662047c7438d1f184907ce0028bdf001215f40f98c5d1a3a14ac18084d2800b002412985c117be169c251857d000a07cc62e8d1d1a0e345433d82d0800b22e400482530b822a140a38bdf0f4200142be81fb1a2a171433d8d6317be094c3d085a7094621ac434881510de42942738d5483f722e42d3859d08721f4a0f9c5a70872096c0b78009040a0804398859f03e607ec39f86fb13a6344212dc0030862096c410857d0b3e167429b830705f21be467f453784a62084218825b0e7e002439886f50bd2169c251859d1cf235543718a850282051c4cb858313d110c612d8253104217a400485a70946341c68e8bc7102621bc2188ce106021a042e086a6886315f421844d5862214da269cb3119c1096e2d3843904b6135439f80090e621bd441082530b82134c542814113ad134e39f80090e621bd428f80d504a617042d0830709a5168600485a7040a08040f981fb1a1230a46868d1109761f5c685425b8e7e002439886f51042096c1298bf7182a0c1c3718a8502821682410cbdf1149168600487310b3e1cfc37d89d31819134e2d384391b46313212dc5a717be22ec21c825b18ca00ac410425b84a6096c2d388bb0872001400482010e7e00a42f4882109a60954025834f00d64a5c3c28d5510da358c2d044d389a6000c02692971aa92086129825b000a169c2518003112e208494988170dc622fa12dc5a7117610e412980090946341c44b802b2526205c45e825a917f290445ec7851a6522ee5ef825300061e8445c806500120814100859f03e607ec2ce818f0b82274c4f48d1118f2366c2c0830715e248c245cc0090e621cfc37d48b78b1e160450c40078bd60cbc00348b58afa1322416c2fb05f232122d0c5292052169c2518d4919ee17bc17c8e7888fb26941b08aaa802b00d40a540098b4e00242cf85a12232509400a423d8b9608f200ac47d0e62167c39f80030de622dc9b18003116a005441648b78b3a2d5223ec8b7028e11f245bc5a70872167c2d09043001122d645a8c81145a229245ac42d0afa000c68a85cb0bb219042d384a3085a15f40018d150b9642e463c8c850bd6429440890530cd6094c0028c72903f17448c94009800600223e9c81f17651ce62c089fc8a5f14bc2e145c58afa345433d85a70946366c6a482d118f111f62e2858308f91be68fb852a889f279415c423195f6160457e400984a600242278bdf0df21e842d384a304621ce469b81d3098a22ec6aa816f03164a4c60a473997be094c3d086f9089e08c439c8301002a2d8467247398b4e13142518e7916c23482118c253000a169c25184c5098222d41848e791a7e00541da873903f633a41d786810fa63314149838f046122d62d384a31aaa39e417e801519fd113e5ef86f904a61e8464288b518ca113c0e98c610e2a22e42d384a3214a00544098c5910de0bfc354444f97be094c37c88b518ca32143d085a7094622dc2278c789177104418e803b04021cfc66d8351070122e633d867f189631d245bc7151476318245ac5a70872368a37cc8b5116e094c2d3843909461cc42cf873f01aa1bcc62189d30dc204ec40f86f8916f035462648b581aa435a459c9f70b1e2b1a458c65109da1d648af908912710b462f5911d178d07a610a82d081b7036c32a81e8905b20b46cd48a993ba2e3c4e58365169d169e2d3859d1095229663c85a318e1212e5698581159920c600b8082905b0c0467b482782a233ea40dc21706ca17fa406c80d147a160451c480d8b06163c5e447dd96b62d7a3edc5d90b96190a2d3c5a70c891f5e2cf859d0fad1f6623a8da28faf15645e945a78fae16842ce85a7093235ac25887cd1a7d1f5e25584a70b4e350c3e6c5f30c8d169e3e684a7095e30ec2558d43007e17442ec859f0b3a1f5c5f780cb0a2a005c6bd90bd1ab6) (ReplayFast.packedGroup 6 0x432891c34f22460d42932c28d013e41646af525d875a06ba3c4c031187518662f4802d0c321e2405949cb93960e2a169d2b505a6173292cc0311881036e2068abd14d62aac14980daa4af00ac5be524f945206845b84ccb8052332a206cabd14d62aac2068ac6a48b12a427d412d825a010c7e84ee186223b824e5c23900e2061410388a5013e272a8f0cd1923c148ae038819d2453275c1f650c387d20fc41c58185117142668618618881b262c84c840ca44f4e3403e801ca44700ec82b521185ea4c7a907c5ef1b1d20ce21c89da89f7133427d8833162d47de21c8ad0a3e7089409d80cea3db10e447a48359782133441a51eb82122fdc0008918a0b7189c82d430b87e20fb41859024a0b70244266905b178147866af91df98fa36028c2c35b11d128be08c8022944f18dc1454a1fa30a289c50f83c7145d019e015929100cd474620085e1131a1a4497851c9950a15544e351bda69a2aaa8dcc5d5155546d6555817d1349204e3af86f30e82204a4f3ca7915562af453583cb13cd46ce04f802299b326942a88abe98ff31fc14a8cd890271d7c37993f310253d76369816b069e0c3442c48138e6a204a794cf2908023c341cf8f5c875310040b586d3040e0ea42e051b190b24f6459c51a793a64cc49ec88589e53100414588a50c6e3ca28c7c99d13460d8c4d8518b950e26cc1b28ae89723269c568893d15592dce0b586d305be0d42513c3b907a6289a43ac87516e60f1c5c842e596e20b941d7518587a20f741e28b7896e346145c583c716e146161e983b916fd0b965a68a2905ca088405f8fd10ef545f61e583d707b228ba5ccc62b0c8d2dee363816c96832e645a08b8524ae2dea8afc55502f9455e4c6834ca25b26348d0512b827644760a083f0a21318ac3884d0f813e343a87ac31d1981438e383857b0a7e1702827c3f1209e0fb25f2d1a316cf14342a3471d934a27dc5628ac70ac61d5489c871c8a272d9c2898be4a1af268c2a88ab0a17b0d4439a8ee0a17342e41f850359aa60eca09ec13d2069025601d8094a1730b7c1f6509d81ba3c2a094c129211d426e1ff85c11a931bdc6a45089826a008a3f3cc350fce2d12672cce51149420e9288ce9258e037410350779f161b8c7fc506ba1761bca827c30b0765410e06180b91386426a72ec4a51cb940ee2f88cd4a07302e484d4f0d8c6e3c32818c12115e140963879024a05718a438850239bde20327f3c91908d9033e41680ce9f7f0694103812107653e1634490ce9edf195c690494992920d5c49a4d0d802e34327aec2071e530d042e04f21800211a2786c3a105153b861d983ec9d07122c3e24725842e1c92469c76111a5396e00084669c1f24341344e05931a17026f7c735073a0d326cdc3710d6a1bd26c0c34f06a20c2c1c54d7fa6c62aac8ab8ac69af7333c5554d6ba3ba35f435a83809ac3163c5b14d5b8cba0a8c18d84030ebe42ec2e04d5986de46826abc35b15311bf637c826e8a6b1bf429a4d558e6a359c6a9c62b1a931c242f04d43999a1b3c2f040fd83ca03f26a0c6bf06b2356269fc59907d934de22b8614971b13bc5c64d298be632da232c60b08c9263636886cd0bc103564c680d4822b00fc08a4d25839a1cc24c3c97f130d1986151831b0cca1984690d0ef23b9261e27a89869a3f081c666816c9a3b1bbc37885c09a2b10e43224d0d803e05b2685c6e11c6d342676086e11d7d341e2e083b30d221b5267fc2a30636100c147864919c933de348902e99d30e7c04f8d5099cb0e7c1034ce18992191266ac6290c8132466488cd51fce1b947ef4cd58dc61ba47f04cc5805e30ea65ac649147d250e05880af1285325e8c28e2e99273dec7be84a51efd32467c28f830dc23e02647c09704c20a22644c6050dc20012642c6d50c5132062fa89e498f30c145424c759e5212a4793434584aa03cc34883450c521782639d3e7223112ae7df84ab1f8131c613790dd18fa081a621ca7907b22b1a514d353188628a2632cc8907a20f4c5014c618cd64c9241ac83509f531760b6820698b3087c82c44ab9f7e12aa626c6031875312e95586e1136b26d440844ab9fae12ac7e740cb807e13140654c4387ba2e2a61dc5e7192106360c68185105930a62f38d411a593096981908496fb012c3028b7c983338f471d84cd1c7d305634885e0981b4ec45e04c07905a032a5ffcd4f0a0617c485d4bfd823a008a5fbc1090206081a38dc1950e021c6a5f3c05122f92f4e0618bcd8d6e0fc25ddcbbb12b52f260508206978f43a42bb4bbf8e0e15ca5ddc4ef163d2ece39d8578971f14a47d64b6d8c92151a5aac62f249d2cfe36392bc966343bc2cf409d814202743eb4afb9d8e404c1808f6e95e31a441774a4187d2051c1f646358cfe3d722b8c571094318d42504a3d8ae2128251cc94d09de2af2511c97d09de2ea250cc7070af1281e874848f014927f6247857493d72d5c2768b5293d32c942a78b2093bb163c2c08a3293af06a44e5c1a5004526d682985b2893f028424f49978fa64c724c4cfd10219260e200815f040d24fe5dd83ac927b463c6ab493984421dea499c12d027a1ffa498c22501c2081a2eec54d0bb924be561894d0a9a40e20f6c2df07be07b2492c2110aaa4e940ca9108891b1424246491d88ae11b248ac5090b264a3a489c2851b5524463ff82b8921f)) (q (ReplayFast.packedGroup 6 0x219dd36305572f2c55d9365237907668459362804300840ec833b0bae0b0415545d78c7a18ec20082c10bae26344e791570e520e74551c31107d1175e11b823b0bae0d241f680c32685273e81f93429253470c6d0870315450cee0ec89cf004224a415f833b0e3b367423a433b8be6191c3168bab1a5210045cc87290da61b44160847508d22e1419d871c9253273c2f98b9903b210041da8447001a0b0439486d10da6119c49449cf8582273a38ec401001a059c38e4b85a606270c15f8d9d21e225845c2846901c62eac5f28221280e02e405f928697cb0fc41f682df204a0d241489342970b1004006816711ea0d243e990b892c344bc928801708d124a65e58abd15762aac4d2896115891c7647a87d3217907660ec892908721c72494c02108ee1c7616086dd26be2aac4d28a8d158a2b1c8bb930113ee145e0a38a7883b30b0401083890cf219dc36e866b01e224a44e785f30c8e18b45d581d901e64afc5fa8c5b1a2e012c17a935a83b317cc5cc85c103b2145c01f88f523d611d228bc5f30c8e18b45cc8d2901e234e42bc85171a460c4c1d98a408a2f0e242b292fb0e3a1b846888d4a83b34c0c58c85f31732170436a86470c5a34a44e183b5170a07641f6859b0a2e46b25c2c0f11a720e242b2847521c6148c97d871d0dc2352c56b8ae1156e0f9c57449cf804211dc49449b5840a00044554929876a4d7c55d8aab158e162c5bb48f59a4e34e238ec4751baa3edc7da8e9f205a17940148b7d1de1081604a8d388043008403e88ef0582008410282c1004201dc91581050fad1036139840c88c7122c5d5420587fe4afc09c83ec8043042c33c82bf040a08dc9538d9d23262f2c2e385d10df22e6401084b908da118a34ecc3b198a00c46f945659e3e38d414a8ea28a27179c84c44639abe4e6c51e876c80430afc1608205254e042c082867923261be402a8269046e19dc08385c7173200849438039099201e437f83b50b321c72102c105021619e433b82c1057e01941da85650c7618f423182050802314c4c68d810e52059c289869d00f24a1c24790cb073a0aac1a5469d9b02058c0fa84011abe1db2345cf471cd20a5476b4513a3a20aae18e838a840b0b0403283b50dba081447688c70556457c47f4205820e159423184b905820e2415f85330dba469c25e8105021619e433b80f10d3a015c49480790a260814011813317c908160508d0d0409144e31e863b0946115c39086cb0d16144c84d842301160fb41f481b105ea23d2494c69d11ef015c01a80848d6318f4390909b0d620fa234ec2c10aca1b74a12869c91eb4c7c6f989291d411a7633b8d5f00ca0ed447a89d31709118e2b2863d0c760414083810b0cf219dc16082bf00ca0ed4010846300721a74629898d23bd1a7623188330aca128c34e91ed272d20ce01c93f08d3b1b7416083890aca118c15f86770cf2042c083810500424944251866b01e223d44da883311ed118e15f82c10cee19e40858107020a15940109251094601941da84c90afa118c476928118a6231c155890311fe0e240be92830d3a49dc37091a71cf23a8a231c565020e132415f82c10cee19e4085810500422eac31e863b139e26346c0816718fa05ac03c84630c2a426c69f49cf8582273c03980790aca0afc33b86790216041c0828021004613242cc8be5826a0fc24e7c10705820e2415f86770cf2042c08285650042494436e91a709920b044e7856496cf3c6c9878e9e939f128c2cc83f105ea4d7c98f8e9e936b1b741608389057e19dc33c810b020e04142b2802124a219ac07888f513a623de7cf8f951e3637e47d348f591ea003447b87210d9630b42a248f78d9e185247ac649255e4f5c3658720804318f431d800f002e007c01091b5258e343c78690830b82263468f8d0d0d9e1c822b2c9b50be615941da82c1139e042c4da85f300f211ac5e588f500e604140838679260634a432391b50bb24a1c01181650daa18a40ff8be5040505960b28b6691eb23b447a88c711ee258447f4df9a48a38c24dac9cf00f201cc082810b058201941da89b50802314c9438df90142081c0b5862d0c8e17c42e5801f260601cc236846909261454295928b83ae166a629c23b11da4a0442c88c7055623fc62988f8a50f10040118c7d23c2081a940c8ed118e0d9c47f4df9975626d44e7807900e60414083810b0cf219dc16082bf00424c0c8da91c50752467a688cad7250a2b825ceca691bf126d6083810b139e01cc5ce86dd05820e24688862d0c8e17c497d91a70cd603246a58cd3197a1b8401889b5250149f69ce8fa9096638ca688c10b139e01cc5ce930313861b74160838900f204140838bab136e46d401191e108da11a40b28d4b1a21478686e81a507d946d605290dd03520fb25cec2bf1e1a2e728d3cf131c520a5474a4433884610ca5cec6790cee0afc89792c721063f9c2e049cf939e2e5e2f992ca939f00d46af9397020e042c1608065076a021402b8053179631ec939840123c20b8c39886d324fa273a5c2c9a5236a054455f49cfa34e273c9b29392939f2e5c5ce89cf170a05442cb527d862235e2939c10705820e2436e89b71575450632e937e955b45045565271a456260a51fc10902062fdc82c8a3e9dc3074c77083f0a4d7017c0b08468a4af3ba492b8f7a825b0e241c18225025a) (q (ReplayFast.packedGroup 6 0x21622d3c19d00420b04082810b020e125408c8035011201cc01186792606197c58c86770c5a10a40e78647040e17cc0b5846d188a124c2d386b98b3614aa32fc19d00420b040838035057e197c5cb8d5f010a494402b8053179631ec939806f0d2f28a466c93748cbf0674082810b00420b040838495023200d415f930316320bd433c8677011201cc011865f0dba0e2434b832b0be214a42148647136e18bc83488751a964e5234bc07316320bcc0d4820718ba1ccc34b80a50c5e0e9c32385c10be63f9a34bc5331b5645aa32fc035020a042c01082c1020e067424a8119011201cc01186b70eca4fcc1a988ab035606a404f8a1f26ea197c68889f9134e3584565465f943e264c68890d7148a24a224fcdf51d5a12d4759449587fe4b1c50f820398be30ac14a8cbe839f43a424f419d839e041408586790cee00840448b19028e433c101819d1306062c3eb86972775080e24a8147039e042c01080891abe4e6c32f876d26be080a32fcd5f05820e2c5cb82bf2606464c33c867703ea068448081a30692501432f4495828e0afc98191931632073c082810702160084160808900fa01cc03c8b650716437429288cb080243c408c876d0b2a11b462289611756125487686b911d2468c8c583d926e923a6160807d0716468c06446b98a4a4c0c2368c4517560afc4b08021058201f41c58b19219e041c54286b9139232446b98c311c25232e010810701122d940858525028e073c160807d07162c64867810500ca19e433b86dd0d2e2a1435c89b7169e2d1c4e38b5f1246053c10a91128d73041c15f862d0a66191c2b292fb0dc2032234bd25b1d0e0ffc818877a8cbf0b041c48696894b29a45ce8df6863f129472f41cf820a041c085867900420c7c044819d03b6062c0c081cf0df50c7e33c831f08021b243148d670c8d0c7e0a38021057e4c0c18f8d5f24a24e6c5cb8b19020a042c33c82c101120e04177865f0be210a432390690d2d197e9cd86f5258a4f6c3a08f9d075a317432f869796e22aec8888c928b3f493c6c88aba863f4c0c082810b0cf20084160808900fa01cc03c90dd028e0c7c20086c91e410c7e1c08bc511561d046a742ab8d9218a46cd4021858200820a9c9f7134a2b1c35c8a7880430ed40a980210556240c476821d02720fb446793550b1e368447d42ab876a0fa448d93550dfe240c47688fb043a5072010c153055618ec0108bff06fa04ec1f841538d2e23bc18f8153055618f431d80210ebe167c3458bcc8f17114c5e5431f82a600841558697063d1a2e0618221212a4d0c69c810d0fa6427218fc75f0cee0d4c31e863b0f161bbc6028d1d063e0fc41f4838117a608843bb8771073a04348d8814502661a2c7e8478b8ebe23bc8354697855643640a9c0210556054c31d8bff21aa1d9448d4153820e054a30cc14f02f9054e155863d0c7600843af867702a620cc01c8439272e346485d906b0c2a43ba0a9c2ab0c7a18ec010875f021604140a993971abe41ac18f83f107d2303c3bd81671e15054e082810b0cee0d4c03280210ebe0aac15f863d0c76128c36b80f100e601e423684491b3a054c34d86ef063e0fa460787710d2e1a2c6028d1d0d120e8437f86188d1723b4481936f11f616044bb4619981e0fc40d8866b0bc24a1c2fe808b0f161a2c2898e4f0c323af23c5c353076a435c5c48d1082a70d4c3af93f327f241ac1b888cb11d223e4463936f02a50aae01082ab0f160afc929810716c2094486a8ee0938717c46028d588557270c3c58021055617cc6d1803f1732191c47a862d08ea2eac3e58741194e353a3e5d1eb0e510aae010875f13861e2c98183b508ee2d8428186fb0f961b1c5d5846119b20aaa5b0cb610f15270e083878b8f1608944e18f412686043406f90eb0c4628ea7a0c0210f162c6498189c300ee48ac03b82250ebe04147a0850317fe1bec214862f0e8240f41034f4186fa061495f8206902701f423b478b902617cc010875f0f1619dc5cc880d1a522c6484a85c11e8240fc22380110eca420e1778bc2a07f4c0c23a86c71bf2140c1108bcc9e8300843af88130be62e6433b880d1cf30c746074e4b8c521ad2409cf41044207ac72588131cf22f2c010875f057e0fb498189c3081a355482748139cf200847a0822126060afc0f58e4b13860fc418f83ed0ebe3554409912f209d39e67259303138600843af8bff0df618b43638bab08c239e27a0ce4b0f164c0c0109343021a42d4996806f1cf3336473c4f218c5243bc3794e79876a0aaa725c78b08ed37e669c9095216a3c826c0cf43052a3992688cadd0aa226ca3c5c6772606270c010875f1a221e2a6accb991a3934fe25a84a70962392a693d1e10045344618e83e9181e3554406478b9a2201e403981050216008458c93031386140c2f88429064e4b9465b91b5257e070c3c5876c9a2300843af8d110e6a359c5cc4d1f9c9a0a5479943a387460fb40d190c89a23344439492bf063a00843af83270de93446010875f0cee203415f8d5f24a24e6c082810b16321d043638c5d122e2f0c18e80210ebe0afc6af9251163219dc406810b020a4e6c3a086c718ba245c5e186b70a06008262ec73118b90086160802098a70fc41f682df1ab10086895802097eb17cc23b4be582c21b543944b85807e47ca4e7cf41052a3b222ebc00d11ea) (ReplayFast.packedGroup 6 0x1742f9876b025a100433c805d0be6191c31486d3004218bc0c2862b0cee203498184751bf221d411291a2821302e405f869680bb04b420082bf00420b049818495040209ac9298109054201748788ac7155629ac55d875103922f2c67c8abd095619541f3857d1582079c6d58a9c8393396c2338461263a2eac0d1829080bb0afc1608d9d210a2f2c02e8997263a33e40e481a3034212ac5a0426b892a0b041048185268634e41008495260604b420082bf00420b045638aab157609ac6ce90851796005c3e98abd18f627dc0588c1884d72aec9a18d39080243c4937834f157e2b1435d82a7134a08944c190b71cb603749288c7b04d50a9e10a83670aa63dec74983eb1861080624a812d057e008416083530402029c92982a1158e2aac5358abb0ea2102440187cf10fe0a7c13a8a9d1b56161456042a1a49e2d345b882df04c1080624a9303025a061415f8021058234e4100822513060dbc85b80dd265a494463d8b4d157609ae17b84a48403061469c8495025a0afc01082c104023194110810d01ba49445b88b4d040b0b7c1d54201830a4d0c24a812d080219e433b82bf058226945638aab14d62aec10a87512066499c4008ac1212e1fd410287290ee2080437f8a9d04aa09d48dd81e5054d081624a812d05821b24369833b025a1b4c3648021092a4c0c15f896126c621d2100c3510ee20b3c54e8275072506761b383d3136504b60968185040208140ce8da3268643aa0cec205044a061415f9303040204b433b802105820224335819d020615945638aab1576162c8b0936527ce488a0cec22504d6022485b810d01ba037c928813d18f62a34555819d06aa29e2102c12d0a86061415f930304d608040968021058219ac0788ac7155644441e98f7b1ba23a4c7c185ef24ad08060968543040a05bc1a982bf260609ac096818500420b0404482e5014e040c29b838305ea15945628ac715561d2c20488030f9e0a846188fc91bae080477c4565844a28a45b88c690ef514de1028353057e04b401082c106fa2d345638aab1576162c10e91c3228e1c0c56082a915390b961028225057e4c0c096818500420b0484a8d39216e043429b80dd24a231ec55d84a505ca0e0c17b813914510bde3998c1915790b960c290b7057e0084160837d13ce310c9b282951c7d0816096818500420b0404480f107020bd410281f90e7607fc0799095014e368c17b930b05ca4d745fc45438be61daa104cac707a62aaa102c5430206042401080890cf24c0c1608389070208240c293f3040a051c98e88aa8a870084044867926060b041c483810412061469c802105820e041c482bf025a19e49f986f30e6a0c3c1d791c519b221d2104c6ef1c9504b60c2812d03fe08248758021025a4b1c16082090a861d0433c86fb0039150e6808cbb0526316a104cca723f214a40a08caa825b08240c2867926062c6409684950be643ac323862b0c5a18a45f28bab0a8504b658c93030412061433c80210582022424a85f30c8e18ac31686291756150c5f28b850259150e11286c708ea37e49358b84893f389c74982951e2108260c28475092a17cc32386790c5206141049303163219dc01082c10b3e1b7436a84590a86127c0848103007e410c067449f8be6191c316862f16324c0c0448d3910ea15948718d4b0b4e1b8497d90cf0a46051c632849e8b4f26c45748ab715c2085c1e992668b3f14a428144719e5a391414a8eb28413008416083810712061415f80892606082431786470d6a17cc9f9896108e1082616083892606061433c84950be6191c316862917561b1c23a846901be082408489b484134c0c2f986470c5a2eac234805f0c56061401082c1011234e46fc887507621f4c1048a1f1a22435c2928a19000624a224ac18508ed0aae913819d936e23a20c2c2ab020a042c33c8677057e00840449303232606144c1818b220a049480381a9028224020c2c2ab00fa169c16081070b3e2e5c0c28abb244e26da0c2c2ab00fa169c01082c1020e067424a8b97020a042c04481848b4f00841608107033a1254155807700e20414044862d039e1f5a2cfc2ab00fa2e5c03b8071033a0414083810b00420b040449303163212542d388f911f640f42cf87c10b3523ee3178bfe8b3f022481e859f040d23e698182ab00fa0084044810b020a01c403b8b190582041c0ce84950b4e2e5c0c2c185040e1f042cd859e8b4f18b40e78429040e061428142ab8556042c0ce81050b4e100447548cb835606a43884697880231f40118207024a0d422d3c2bf1196357c928802105820aac1c0819d020e19e42d38d5f24a21bec363869691d311742b291a70c0a1e246f98e75052e3a4a465c10b00f20aac082819d0042041c465865f117d232e03c82c105560e040ce81050216353c3a088be90eb4dd443a8e19052637f243ac297053239f224fc49f0e6638fc71e84a71c891cce14a8c748cbf4b1c16086dd0712309c68082971975169e36e802105820e249af8f811c620a5c78d43a99a1a081a155c19d020e19e415f8021058202249818495006a197c15583a91abe0214928805714520084998937487530084044867926060b04083819d092a197c15581050216046401a82bf232619dc03980230b4e2eac399862f238a191c1d485f3233d1cce05281a9143e4dd48d182d7061e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbde06484d105ed103625188e10cd619e431d863d23ca0bdc4df891d0bc21b2c3588495028e0fb43848ccc85ef3ed47788f8d24b23a7a104c67708c6036c01088e105ee11dc206822511b643ac128908b03fe4d0c09e89e904124f9c51f42f7864e0bda104c2c100422f2c93a938d04110bde082846301b6008447082c10cf22c649818495028e0bdc206807724561f5a206c2c100424d7c20642f785820fb4082810b00422384236807d00e601e491382f7040e41bc84d87710192166c9d189be892b313c52f446381b61d92206ca5114c2266452a8a4d0b160d6c66843e78cae196435a90f881e703cc37c43a981ba037c79742a78ba2176436a86f684d71bcc31d863d217508266678b1281b7036c0108a5281b7036c21c8209027628ea104c0db0be6191c3168bab196e2e6498186790cee0a9c10482c1071210042e086d308ea09ac2344393804226fa153c20901b6008447082c1057e042c083810500fa01cc03c82a707110bde0d48d26854f19dc33c85f3250e3ca413891b48413082406d8677054e43644e142a788ea17cc3af802111c20b04990906b0e6a1d04317863b0c5a2eac698826b801a175c47a8221209d082606d82c100fa0c7429493f883cf0284011417d8cb23dba06dc47705820c741f483f1044247c433c867706a6008447082bf0cd60194083810500fa01cc03c90c30ef6303c0a6816b067a0ce49438f29101a40948da80db094612f4659812d138205f458d8581162904b6783901b1daa49647fe41278ea21c648df926881b719e401088e126063552010cbdf004101767fa8fed1ca1008601082c10cd603c415f805d094604b409384c1098a030c2639253020e2eac51481e704aa367406d8e771d5a3aa427d8eaa83cf22cc1f34127824e04b41608208824f04b402e82bf00420b040f384b909862eac0938d392532103424a420393ba28dc2c18bb484034f0c28e8b3c824f01740f384b917560084101812d0c7619e415f82c10112042c082803904021034093420180aa464c9528d190ba61be44c188cb21d2008c0d28710824f008402e81e7098611c40968127027622ca093c021011219e402e863b025a080c0f384b91756042c082863d024e00e433b808500a608044c683510c2a3052100c10b0042080c09681e7011219e402e863b09722eac082863d024e19dc16084a126e619e433b85e10d1241aa093c057106632648a188c508ca174c8699059024e232c80341e780420afc02e812d040234e40f384c90a664a6424a41e78042080469c8203025a017433c8677057e0b0433580f10afa12f449081e7081a0a9c8a982f70bce0e4c66583a883cf02245558a6b157a2b1c3a8865503ce2a7439f87210c161bfc97e42018042080c02e863b094619e415f866b021604141008bcb0a26132429982a722a614dc8c992a50bfa1be4231826a8a6f0a9c8a9845d0c0a1e246628df48a270414085812d057e144c952853724a2027c4c18d5e8a6f144c15f825500ba12f40108201179604b4160866b01e2036c17b451380ba12f40108201179604b425182bf058219ac078840d054e454c22e925905ed08060858021025a017431d86790cee0afc3358057040213242558533092b22cc238420180ae04140858203094612f4490914308ca49941538c990bfa015c082810b0112125410080251876454a255c08903b600d486e44a18712007424f4495a2a632642fe8089040e029465a8463804a30ea096c05d025a041c86c4461a1d215d21f5c1f917650f9e77e8fc71d66483c6ee412d80ba10e409643a99c760a5479243939b520cee14a8dc485ef39dc6fa8ead1d52491475542e59bfe0a5c73f42ab85320a4c70d412d825a11da153ce391d4e0a5479142a1a63e3ada096c2bf025a3674236426b8ba60224299826b1196123c10390cb06860eaa135cc7d147a081a100c5d3119615ac01181a5219506160fa80a518f904b602e82bf058204b40c285330992166463241c9a2fa28541e98a1a830b061420081050216017431d863d004202244c6872900e601e434b826b025a0b0405284bd16ca31920c2c07d00ba128c010866b030a03cc963865f02264ab43ea8c7718fd0616096807d020a042c02e863d0c76128c33c8677057e008416080890cd608043948185039201f431e863b058202242648b65143e1c246d5909b0f1634dc250801f11963172100c1050216022439a8d432176489c1c488e924a2027c1d4412d80f201cc03e81050216017431e863b094619e433b82bf00420b04044866b025a080c39482010dfe1a5c135820702d60a8429991c509920e9c84d834b0bfa0a9c4e591a305ea4e52153c57d094619ac36b859913260a9c7e285131fbd0a9e86b91c31a210a86010820304020414085805d0c7619ac16084a30c7a01f40968729011201cc03c869704d6081c2318679014a123c236816b08d221d486591a307560ce437d426b83ea232c34a835084074b1c101420180420b0403e8089057e19dc33c805d0c7a042c082866b094618ec09681850402489c1c4849e839312f40e482018042022433c805d00fa18ec1608ca117fd07261c482aa830b49448e2801f0352426c69b8c5c825b022485d898d244e0e247748f831ef6181434e405d830a01740e48da308ea04b420081c900ba17cc323862b0c5a2eac04a87ca8393) (ReplayFast.packedGroup 6 0x1b7600790ae8d97220c2128c528d6b026c04f87d68d634c7c7f9469d801e20c2343c30905fe3a3232fd157046e0d2232bc05d2012398c2568ff480bb34fc02e4655a6da2ab2315c5d1002e4212160cd5f0581188e65e8e9488fb11f453c4619a5aa417a2ebc125040d169e4598b951555167e00f81a91b0515ae3af86f48acb15ac2b245979c6612a47d045859aae26ca2a1c543142d15ae9d483d507762aa22b2ca0316ea27d22a1c543146905fe8fa817e8aaf3f7c7588ddb085e3f322a9c821177d150e5108a370786287229cc74f0e2e16ba02ec05d1fda397229bc5831249144e6a185c086bb2bf41ae8af487270edc2ab42e385c626ea06dc0db0725134e1e48744892b0f3c4484463910608944868931210910264869084880f02e405f80228403068c10043e787e224e41f442c1a7361db201ec14713d9008601082c114a200f453083d513da0f3c0a38a4a872728241ed8b1a86bb0f54502435b86fa1d92171c9c5077a26e215fc05526e508060fc8b83034240aa0f1c221018604320f0c5f30972191a06dc3cf079a284201ec02114a600f401081e314be08044cc8543058229440f080db01e249344009097092a0d6a100c021058229440f18a5f0eae00f40f080db0cd603c410a8367206637447c18801212e12547748409009628b49698e9283c700841608a5108c600f60108a5306a600841608a5103c6297c1718801212e125401e81e101b6238415f80f104020d6e23b8a2d06b5080652f82250a9e11d423b8a5908b211040a084d283c700f41a9837d06ee008452980210ebe204c0f18a5902c208020f1c021058229445258a4d11ca20143f6821d03c20afc06d932b149e43641548a6114aa499c52d403d8042294c010899906a6078c52f85550582294410a84071002425c24a81e101b603c423a803d06b5078e0108a5300420b045288353133208542038801212e12540f080db01e211dc51681e306b7376c7ef8efb0a723ac20f1c0210ebe078465986c727e6329c86c820883c300840f081e3020a0b0452880db11c20d6c52f85430eae3e041b1835d1496293409c840102be27b43e0820f14b640cc40487c710f50d6e0f180210582118c52841e1804226640f0835b14bd07860f1806500420b0452883670aaa1d5c17181e10c32200452c8a4d212e1254878435b80420b045288999042a078c470875f0a260e4c1b0835b149629341f386c9101a298437a86ff0ea21a6c44f439380ca18645858a4c83c700840f1807d14a5078e032839300420b045288353133208542038801212e12543fa8a5f071215543ab8597080207840a681e314b21b4c42c9123059e293c1ca86ff0e510e4e0108a5300420b045288353133208542038801212e1254402879b0216019447082bf00e601e42a9853706e20e4a2a9c99914b232cc8c6453793320d4c5288381149a18645d88cb288133e0c7bd8dd10bce495a186c6c50df50b8e3ab8408807b0afc6ce82c107120e2c7ae803d05c6059c9a184690b8e1efa171c2c107160c3415f8d9d07123d749448469001a43ca01ec2c107120afc6ce802111c2196c229920105c64d0c0b1803d27ce008a171cbab05820e2401088e105c61c8431685f50c8d134e1c18393880223220d2c1a5200d0826314940e83d318f431d86b720d5036e06d81e9004214dc52f85430582082452588e10aa629340af839309a5154e01082c114a20d8c3ab8409100a222435f8d6d14c1150e11280210a9e2964529807d211514de01082c114a2036c231d24d100621fc47085031a9e1a6c34386c50e42298452a858b221d07a6010820914960b0452880db133208541b08407100a200484b84950a6e297c2aa87f903d2118a29bc021058229441048a4b13320d8410a84071002425c24a80db0a2614dc0a6814f24de293229bca4b06c208542038d711009125601082bf092a29220f4c75703d1144e0108d4f0d8e32ca27dc9831af24412269c3f107d2188c06f88b887270414112802111c20b041c9449584aa36746898bcb14ad118e52c90f11499111e4c180a1200d0826010820914a50e4e03b92708413082423180db05820afc010839314be125421c8446892b153c16b8a58872711dc104840108c6008447082c100ca042c082807d00e601e417b8207029a05ac1c98494894300b4269449594a2297c2cb89988907088466e444794aa4d842c58a6085ef4374914420988c6036c01082c1041228b417b8447145a0bd401088e105820afc335810b020e041495280390872120c915849513d24e0c24b4483857e4a940838a2d004219ac36e84a1092d0bde1048a2d08c6036c160802105ee111e52980f108ea11245288a5f149a493435f88050f36210444484471332089484590eb14b205342a7853c888f0d743ae85550dda120c75c85391d3d0bde17a803905ee111c0a086dd26be032217bc039057e4a940828107145a0084160866b00fa01cc235922705ee125e7da8e9f1c623bc42f4883b081b181497042f7804223844df843f092e0084470816500462f2c1608d2922d646d2104c46301b6008410482f708ee294a17bc2f70cee103217bc2bf254a041408584a300422384160866b09f601dc915849513d24e3417b4495a0b20c9c24a44fb857e4a94010866b0dba0bdc250c9bd1649103615f92a500420b0403e92270819)) (q (ReplayFast.packedGroup 6 0xcd43f7879d02f10976014937700961814432886b208e1e0c12e8b0500d122e686a868d09aa1a6c66c8a790d8e1bec3b08ac7155630dc39f8ac115f227da161c3fd05851a3623e8a79134a0d5c5978a8c89ab1a3428188b926be03246ea824d1d3e294c47b80211f4e29e44a692cf01f2135471848f78192093474f8a79259e1354718829513ca3c6a45cc503110122b6329934e91032704562476f8ec21dba43ec9a506ae2a3242cc3571525195e32b8761101a292c4cc83571499204e070929a824b04941d8476f8ebe0b32346d1330a061dbc53c935f0d191dbe9af8a791b263ac41828ed88d5f1d8c3b7468d9d3e3e041848fb68cc3048417846378c2a18dc066465792da292a31bc7610edd18561148761083517de7638e6105323f52227c85709bd100e27c8956858b47940ccc1990587100c150c2a105850afe3ca8100833306649cb8d5f057e0e2416286d302d62ce42a4805718590b160cc808700420b142d28caf24c20afc1a989d313f90b8e87284e2857f0afc0cc808700420b141b888f7010e0084322810b020a041c9cd8d5f272e498417180390be6198468c844e85c723ac3b6859928350afe0cc88f7070206641a9808700420b14930810501e2357c9cb85a50c8a051c1718d5105620afc48a8203271228a449785a6857f336415f42e3a1ee1a9c6b582b8857f021c01082c524c2021c01089fc84130ef454e419985c6066442c802105860afc1c4865d139a004c2f886790d1217dc104833f131a18bca00846d00721ffa2fbc65d0042004c31d8721131a099430a42bf8dde11b401c85f700fe0afc357868d12350afe03f8055139a1ffc0098eff1a3a0ae431b82be85c70b8c1c593f910b112be1e3910a881f13d4274896e81ab13d406a42e3881e21f442c82c30cee273440982e3007217cc03f87ff00aa32dc15c405d80ba195c50884ae90270e24009863d0c762634409487d86e2103c4e68013033221643af884d08da4c8487b85f3007242ec161862f0ffe500242cc40f0599079e1d982e703cd1d2676786851d151a9e2e890f7280118d66ff8dfd0b4637ea215c5f308d9103e17183e78872272a171c19908d90a8601082c48333216450a802105420e0436481990de240ea0ccc85905420e0450a80790216041401083e70112015c8ee82c50b4a272434b82b90146285c27181988543216435b885906e2285403c83e706a64774816810500420b1415c89e500ae0414085902d23ba008416282b91396128c465810701e2022436b883300ca178c2e588ad0232008c04580a3050a027c264892509c622ac215857d0de605342a0874905420bd40a389930c6a283417181750f362014429840f117216ba31ac92310fa4b6431a8fca85430bd40a38a1f10fa18d41508fca8c6b1a9c5f5863490fb220443e881520a642947538fc926ee3be2456c12111590c7e259831e87cf216402b8a15020a042c03c8e7900420b14151831b06e2281434b8021058a0fa41f3828502d6287415c4a05867a0f9a491cdf51d563ad4753802f12452166502883300ae0b34082810b00f2286c51582c505460c6c1c583890b4a0464187802310b24be424584e2947b21d444f4a2b9436281416282cd00f2042c0828107071220cc02b833d05460c6c08c8023117a132428d82e0943b2cdc99a4a1b940a191250bc339024246cc1034a1580ae1682508c4b71cb1282622984890bc1281602b80210b4127f65618abd09da46e22bdd0e90af51a5e364869683a307440e3820685c30b846ce49e9950a29cc1af899c8cd30bc4334886893cf13a459945d78046048609085d693bb150423649cb8042191232cc6590c29272611b833d1199271e54690871589271636486f293872bbc4d34355933e0d544d149c194f20d944d249bf84ca4dca4dec5e923b23d224ddc72320a126e61ab8a96936b297c69a8998919323245f846318c62198c6904981a6fe1532257ce4d095e3fa24bfc97f130213bc5de497789ea13cc4aa496d9a7626624b2c2ff06123a220bdc17b042e4bb24b0d3770bd231aa256ce57095a401247acff711ea402a49ccd051a5924c653e84ed150524a68c7892906ce4bca494cd9f156d1bf640686fc87a30f741e88b50924b1cf41cb8d309247486c9d3491d89c6223a48dcd5d0701246620086c90c5124065ae84f912c9209e378882691cb239429948fb8b1a28da47cc4011c0923d62568e648b0b161455c48e98da2464a41dc9af10762ad2468cac7153a23444fb48e5a4c241d2465c7350e561bca34cc73d0e6e1a6442b48c9a15a140245cc4ed14550afe009807f057e178244fc9ed14c2134c527489188521322447d0b31b0e13e4859488390ae139243dcacf09f2253a2b3c56d0ace132241dc36715c920e62f984b9259520c686580f29027433440948278dde18a487748138dba00d403f861915da35723fcc551104d1f562c191308fa713ac57947cb841e223a3d1c77b0f45036e8be80da83c318b40f047c180424b723dfc0dd01751e2e1089066891b1c2c24641ab835627f2390c77b0e411e2602f89188ef7008400940f384aa03ca3b8c02105851d5e2c492068e8b0f4441c473f84223b12194c74b06511cee369904a8e6702245b24717a5aa3cc2388c4e31b391c265c6896c8df33e348558f9e8def32b430a46f58006195a376ccd31f1d) (q (ReplayFast.packedGroup 6 0x21d401093c107be10fa315cdd51f4e38c407c894c887f26944a688b3158a27dc10b8ac7153a1d54055918084e30084009847708ea17cc6ce843f223209c4271440d822a059417a840d0c56368c9c588b99d3e30c47c6462b881a029c08a824500421d8c15e93c111e207b46ce8531019a4dac26084df0c5622e454e8ac7116627dc10b8755230122e65d38bb912f6492451a471d9d3e4c7c7c6459794d62a74563930d13ed1036122802100261034150865d0cf211dc2f980cb087e165a206c2bd0e3909163358165022a091445c840d05420a8c9c588f6881b0bd43b193c1081924967638e61052a3cfa491c2991cc11036010866b129a27dc0558e691bfa38342068dae917309146d188b8923703b415c48f79baa3a7c7788fb50bd2362245cc8b905420a8c12281650cd64e2c6ea8e9f1de23ed423d8d88917309146d1811502ca09140108763278222e406648e7951a0d7c56248b9894619ac263812d916604b2122c11505ea059445c8245003a0a8432e847708ea239c15c85f311ed091608a847702ca0bd445c85f30872191c981862d0ec64f04010801305ea147c2928529177e000c80e901b1bda3b5478386050dc6091247bc62f0872191a473d0f103fa42a4368834e917319ac6ea8e9f1de23ed4206c5e9081a48c20b2c47326be225c0b2462b927626544e8924913b105962398165234518461568879054207b4145862b0511165e00b8475181631ca21fc47508ae40b41a2908e82cb239c47b84730c22008408a935f087e10e46a5851f0a4a051c0b28647117218bc31693fb0006165c0b98c1a8b2f165c7d448f788e618444738021022a4d7c21c87e891e300849e082bd0a6209a2473c47308ee4d7a45cc935132226cc91c89a881ab03544ed4879855a21e2435c5c10c161b52422c98d06951e6615082cd01c20ae2388c4df09c61832355c12105e51a9635585b70d49195e38891188c2311cc1c2935e88e71d9408a41538292422208ac473022a26d43cc86571baa1844010866b02a625147da8bed0bd21ed482993250c3a3e543028ef11b3a1e966ea84771f4e03e427784f51c62295c52a84bb09c51e66239938f022b04543cc8611004211cc0a98935136211dc3d28929057a266c5078439134d1e9608a8dd50f321844010893502a6211423b41158c2211cc435811488830af46ce41158f321844010847302a61e9423b84750026468c49a845708b2114421f8439088226a46a58951015e3eac71786e1019a04547d690dd0132148c50c928513591e963cc847313611e6623987990f4a1844010815308ee22e41b2894721b22bbc27a852912e122e60a984730f3224a43d286110042255c86c8aef015e13d473080cd19821aba3ccc15308e618443d28657117237547da85e9005200847d3847708ea21143cc845108722542422cfa701f213d471880210cee131406593e717411e6622480210cd6254c5be91671de221146ce880b057a1e644a548b98042255c7d3847709ea47da3d2c61108e621ac2aa87a4912f28b423b47a582a611dc51684730c2200844ab91a3150a054c23b87a508723a6c6a580af171e38bc660888d86123dfa435c9292346123424882bd05ad059601080132402196c22884e502ca11bc073844100451e964ab84ef09ea2b5c6a58451232d195e064824d1d3d171608185c48bfb085c3aa858f0ac60f7490b910b10aa1b8c39392028bf313644178871278d124624889b106b2267a248c365137112365428555133911ce36b85031afa43542fc8473091a195c0648fb51baa3a7c2f48bed267a1ed47ca90530b66187c9bb866b0bfa3bc48168b2f09222942246c4730a0617e436b86110cd6353c36286c90f4a267443592b7150e1d7c24683b507ba1abc4f8486b9f6a375474f88258b66475c91847a58c22353c36186c50e421b2423985030d362094010894904360d543d283b507ae0f643578a028f4b1e944d989a70b16484a3d2c35715321e9454748258a061b5c3358fb51baa16cc4358815112e14a47c6448d842e239c34d92130f4a163c2c08a7b13e22a045e886b3166111ce2818153091a2a1c525899d0aa229fc5e28bf30d8e2a0c3b0847314ee11441e98931283229f2246c1530a061a6c86a8d7d111a298447089990cae32cc5e28bf30d8e1d842398a5108a2115c61b8e6d21de296c412848d14a922362818611178a34441ec8d4f0d8a1b0c010869b117224d410d888c9173140c3088bc51a220f646a786c50d86008434d82170aa2254c446c74f0e424dc42c584f50b5e44e4887435595160d5243ec2f9060e3dd23f7cfad06023a6a248c69b1496238453083cf186e3e046688ccf14b61ab42be8e6d1b0a12423cec1e307e11a3642b83968c230e140a944d5a05a42c40374385a1b2191219ac87d14f10b56010896282a7054c44084d502a64d7c34d80c9158a26943aa821705aa2afc1c2908f111a2a3216ac9a5042e2b143aa869b187d097683f902d0a8a151c30890b082a71a3436b84d50bf235f486a81530cd600843af8d4f0026203412e80c91d3e3ed485d822d14f223c44d28a8d0bd216cc312821710ca0cd4302885d05aa40a47a9425d9a9e1b1c66c41538d1a1b5c26a85f91172375474f8fb5134a2b0c10b825d066a1d848dc89fd059a054c3bb9398866b43546be86fb101a1b1c5468abf16d6) (ReplayFast.packedGroup 6 0x25a23b4d02d08d91ce60e58c068e3b171c2e885d317c244b2384c3c507ba2dfa2d3d3790b4d02de10d80b682b7056c52946f5931a4652351c4f51cc5026e04d88d88c7320b4910462b823a21a22cfc491146115de1cd834889b33eb471b84b31f2112464a186a288e725044fc80ab129d118e50583c91611018e0b4806284b3085c12c406381d6018a0c2c34b069226340fe862d030910f60fe8184881f13bc52b440994be26644f68a610ed229321e6cb2909de2572000c13303820004011438588360a821b5cf8b263e3a6a1b1ce971cea3a6c737905b1d310d562c78738854f4b5c0bf41f1892227a20ecc40f0e11063e5558a7906c62b120bfc355256d05967d186e11f4905761b59319048d056e4a680ab13ed04b60798408822b048417740bb82b6008409685030be204546be80bb03e209442d289e508c61e620adc11502760454096850321aa094429085290a4e15dc009812d01760b345ff84770c7618b406686f5157504b60ad812d0176447408a415b82760452096c12d14be02ec528811513da05048998a4b079a0d8c6488e930a52365c7bd413d8fde3d42096c115028244cc09f813b01760fc4632813d192228045428ab715d204b496f858f1d0e1d746d090eb0ff60a840ad8ae112262a9a09ec0bb022a04ec0a083f10112348c2f8922f219e14a489691e908ee230c6bf412d98ca28044ab8ab715d202ac2c7817f249902ee08a813b025a0454113818f02ba11cc01086452846089c05d8f2e825b04f408a8227031e05743bf81f1002604b42818d7d21aa1d842f886890b8210f431790ba825b04b41c2812d027a0ed4473412d822a1dfc3b1908d027a05941f782a7025a089c2cf81d909b218aa2cfd0d90f9a11da096c1150efe089c0c7815d057a09a4335813d230e033486c81d9019a131426384a308ee04b209ec115027604540ff8227047a191420d872b049202240c7815d08e607c408c908d0efe094431c8a5f14b2153c44f83b1027a0b1c2cf8a528c730454113818f02ba1dfc0ff85a5047a1914124808908e607c408c908d0c720b1c078859f03b2119c0b29133053a0bbc7438a8713e20f742ab4639822a089c0c7815d0efe07fc2d2826f047a106c397872b08e607c408c8251057204f44f28c8105e617c42f9925b065611dc53c459f8f7e11dc021905683ff089c3b1841a827b08e414283af027a0bba0f8c1f103fe063a21ec141027610f479744d98282125e5628a8d06b229e2239c1ef2275096e3ac825a887b167c1f741658282045608a876502ca294c44b811502ca11cc21e84972702297c6ea8a5d14a220647da861705ea3a7c31c88b91f4e39b427984e30972295224bc16514be294c0b2899908e629743ac8115092e340c0f68a4f07ee136415d8a6114920b5c381865314b21af4430884122ce112423a44d982ca2664239843d14ba25149de88531082213c41784d908e9125e239816514ba10f408a82f51baa3ed430b849701e20aec31c88971d3d18e69ae91031de236747ca44d98892459c26c8a5908a2295a24bc16508e6297421e894509f23e9a239c1150eca0594010843d08e64e0452982a10f4a2512239c16514a6225c3b1811527820af421e80210cd6059417a8999128a085c52f8a4913da0fec06b847708ea11246ce93e5092e340c0f682d7149e29640c981510f52459a21ec1150eca4e3c0b2c47302c909160e980cc82cb091432281650c721c745168115123618445b385f3048a21d447887c1046e12e41cb8d39125e0a8400e938b01c2098c21e8475014a008c09491189237059438e8a2d0be618e4122811505ea247447880f10f8224943cc83e50c8a128c9d090d9123524962f989e491e317cc51688d713ca23c4492491d82ca1c7451685f30c7209144f28874869f26341a748f1923a0b1a38ec11502ca091447886390c2225bc23b871d271604540b282450c7223c4308896f07ca24c438ec64509460bd4192871c91ef494443a48f182ca091431c88f1126a23dc08a8165048a18e44a588f091ef23dc08a8165048a18e4478896d12df2f7c43a496d926a18bc15d828b08ee07b413848f7822a0594122863911e20b344a58245058e0a8c08a81650c720bd45ef894911ed254e3719366928302c4057894091ef4e5447b8c1f053236fc75e85ab1ce523de76b82991cd123c66ea8fb51c623bc47c6804b0bce16ac15182c701e2252465445ab8d4216ac3e180af160d18e61228ba3022a18e43088165224a09144a988f711e211dc4a68ac309f23b1c7ea82931e7d254e89282f51d3e3e3498f89498946191231cc2451746045417a8165048a44944a488f7059a18e44a5c3e5126118e608a82f502ca09148928949058e0a8c23b9125014e252c4d2894d158a09c456184f9277a43c46118f051bce214c55f86391b91252e76b8fff1fbe4c7c14984a31e8e00ec65249499baa3a7c7da8ef1009617a491887b3208e263c15182c701e24d7249ac477271524c623b891a925f0aec1f28d9d08ea246e56189a5158a2b1c2fe89f691ef11dc56189a527162b1410b82bb14d62b1c94e85fd24f22aea478c2cd07ca0ed423b88e795862534459916f158d10fe333891a881b2aec27a894c848b11cc5ef824484e3239c4d2424580420594122840d0cee19e4138862b2716059408a82450c22103433b867904e2)))) (q (q (ReplayFast.packedGroup 6 0x21f44938089044a00843848983034a050403e8c13222a0a7203ec2250112260c0d2835d11b601dc2008a2f013e028403e93af0a060084999888d031e346c24f855e8e132bc403b90f300fa21f446d892701120894010870907fa092420d8a2f0e5e191400f897f028208f414e888d14d227aa384c14115e221f446d892701121c242f885271e5e0604038822500420b0c15086b5117a1a9c9234709924e022443e8af100ee01f487982c30fae069492d8a78888f111c83f435d80fa01dc044822508360aec396871d114d07260e4835c88c7118c3848a37078e2882231c463164d249e5788927020a2bee16187d695e321f405d4927828234e40109423124d231653589f7118a2b0a493c1a507dd21f60c5887c923b008414e487d95e21044044891c8de317c437886ef19a9207e6b482b9087e4cba385c411011101c6599807d172e2ccc221807100ee4122244d105103e197a038cb3300fa110c0c0851f00e2434c39688ef091101c659981410e1614a4010807d0a0601c408284b913f62bec11d892710f92bee599807100fa04144fd870b0a5200840c082250586081c0a081a515f608f45f04afb8a064d8c43eca790a062bec93d93b710fa35ca599c70b01752cc6374931496570b0c1034b2988220a8c1504b1b88220a82385c13b031628ec044813f0e1610e448e8183044a2c5616180ce8e1728ec0c580891b462472147d28f21ca0a3c385857295e308944f3c10d01c20a82462c6531449049659584f313cd045608a929b0249143617b8206888f01f403b82250a1a3f448039059088e06a4828873b09c646c2367c0210b4906960d481a48913434c90c85490d9e326402b8489118929f63a785b08a6b138c15043d1967214d20e4c3d10391206640c8e02930f261c5784739819a00ec39c449b893615d24a3c94709de29f2589c1c30295144e1618512961f0ff41b68c8481df024c0774b0b8ace1452257c703095d23d61eb83bf13e51156006801908a90c7e18f88f4906f203c29688369437286c37a40fd81fa300238ed1930e3a4a92583c6c9142d2c1630286e918a92be60a08a0c8fbb1f745ad857f16d12bd68fc8a0c95e741fc95d458d8b1616345014aed8bca1872446c971111a2a1206ac2ff01aa1fba4b3c4e912cd286e1a2912c8d6b1ad479748e78eb21fe218fc31f11cd240685d86fa8a8f24042a349bf8bd2483430f4997932e1eaa2cec1f90b3913c63a684f08e4b0d94392477b8e824b0a321c0210c85199633289be888b1dec22243b794360eda565c0eb24092ab605e925e95270f848ed46338ea24f3a15bc633056d15c60508570951f08ec5fe492b8026008449548fd8026008447e46559a961952219c69b08650ffe1ff8d06951708dc6384109844204223abccff0519111e11284468e37162438d434584760d122cec1eb0b3913c627891ee879f083c3ab4127879e049a326c64d0c9e2172540c6450872283253dd1db03b6067c6a84a778cce291e22a897e94873c8c14a8e3885db0bb45238581148529ce37486e51cd60a6476e4a6999de3a1a238cd5324c5115622a898c85cb3fd498f8ec885570aac1728470920307d40fe8900948b25fc2344a3f9b6636da518c5c3215a34b2515c3c1149d28a686e81da8b5739146ee8fc71dfa16ac7f14a1f801e32e250dc3cb077e0f645bc4a1987224b8a176c58f0b062f5a092c2ef024a0bb250bc43d069902b60568a54942b27c452583c514e9283e5258937926e283c9be4a119c5230c46f942b7856e4a6a155c2ab08e1283e14c82931c2d24de6fd8e7b052e3ab23a0c72d0e8122a649b84f5115122364469173060a0c1c75645199d92405c731851920192836236847700ae2c3a4b8c971141a351a446d173111a3a6a506c6e50dd240624efce9313be3dea505cd53076127f683b8ff682cb05947cf46639f763ecc3708fb885971ffc16542eb82420baa2e9c4530cc6137a2a9c19f01490fae2e983eb0aa527ee3e284e10cc6119a48dc91b16ad27a65f3808093b33f547ec86e11fb5274680b86e120292726500854f13f51c46816871092c7138c6ce8962938324bc4dcc8570f89265630387c4839b07340e1873091b300d40c5808080230044820442391b2108c76085e51d7d12ae11184aa931b24bc272498787fe0baa358c6b11d8d25fe011892f1d0525de295933b0a2900060e5800092df1004348923f0f8925b6574858f140119ce3a986728dd71d54375496995722ba449e89b292cb2e6c2798ba492c7138426f80eb26d525764c3897e86a307d41cd835092973ac43708eb6928718140024941929a13e4561487b92ee21ea49ad0c5136524c63aa874f0eb22f62497c0e722c5247611283a9021915263a08548923713e44b149138306081a3f7c7ef266d2406052864891e31b849b3426da05a09b447c48e79fde12a472948d9884617b42f49002906320c484248c39bea03e475648b99d664b647e3486182c215243968860912f068c2ba48618e6a1cf4289482fa1ce2f82343c6871ec107ce21181f290331b84700437d8a96065c39a925c83330dec1be81988ff700bc6fd47ef92ca4ce2343c6871db60bf47bb42ff8fde1fec17f91ca8ff73dd417e8ed88fdf3f847af83011d611d0639a873d0e82144a3e6d261205a10fa1b7c36f06da0b123d4c43f205a41b23d2c90109e6) (ReplayFast.packedGroup 6 0x33c020822907fa011c06d88bf0e6602e4083800108e9036e02080891fa2047c06e80df151e038c07081f7022e033c0108135037a126c0819021225235141d5893701b6096a09ac0cf020610e402080891fa2047c07180dd03ee0ff401089050e6a1cac81d852a822f010418e837b026a071402380cf022e4d7c0448fd1064605e4023935f011208a41fe810d00e6054c4e58439284a14ac26485411791045e0e28041063a022409a8fd1019e0c8415d8323061e0dec1b6835303e6282c08b816d02f3041c0bc416d84520ff401088f710ea471404f816d040e095e4ee852a83e70714020831d026a051c19082bb06460db417a81f3008e041c12b845108da147ca0441c580820c7404481351fa20dec0a3832105760c8c1b682f504520ff402391a3038a07cc0838c5d04ae01cc0a9809f035228f212bca531abe23da0f9c229004203c485a81792722368c462871108460b8a0e2c31d06da0dec190811706a6011c8d18a0b0082022409a8fd1057608a41fe8179020e317420c809f10e905e6010847717461bc2067c1c5028e033a0bac047004216b44d941178042011c736868e819f07141bd80211262071418e81170082022409a81750de207d47e8822907fa4d2c06741758afa071418e836d06f6095c020813502ea045c12e82bb061e0bd41a981791402297c1ee8ae882f308a41fe80891fa2081c0a6857d008e03c40bc899b133e264403683fb0ca608443c0886f0666468c32487bf07ae07ca199c6bf274a214c42787ed1112217c1998cb10dd61a0c2f287130d5105e62aa8217166a05e212bc047004226bc5728a950aaa085c12b93a483e726444d083c5133105d608b825d038a0c84191830f06f60bd402385250a3637340f98c311bc6372c6f08de51a9a468c2f6817483e737346df8db91b8636f46da8d4d234617ac0bac52d0fce2d1441e8bae822f09740e2832106460c3c1bd836d05ea15f41a9804700ca041c292851b02ea07cc1f98ecf1d161d2475e8ec71bfa045c0178b6f0966203c21987df19ce0e341e3889e87e7011c0f9935f234611b42968451029e34243708819005e2dbc74783f31da107ce76c8ec11c063b4c74891a3106e07ca0bac047186205d472a900105324e3a0bac04702ea468c7fd8e4f053200b452c899916c62f8a0bac52d02ea3fec7b38e4f168a32744844175808e00849af846d08a2053c3708e531fee0a64736414f808e00845728ad713622a5c0a784ed02e909760e2832106460dec18e82f511ce1c2c292851b04ba250c6188ef91f863f2c7e4867f1911250e7578eb71ce23ad433f894b12851c2e0e282f5063a0c8438548e7808e468c385ceb10a4a30c47e241c58822010411483fd008e239c0e283750e16075408188be838b0ff40e2898983aa17120e2c5250452011c15d808911ce01041fe81c5117e287c0718105083211dc66c41c5808208a41fe8047026607147e88c5d0de1239e023851b20fe0e1c3b086c70a4e1bca385c047070e00848d1870b04a6287a385d12905760224020822907fa011c63e88f70832294c07190b500e6233220cc353008e008489488f708311bc6114870b131110664cc88e714b10106007803b00820aec2088a0f11ee274420c83fd008e00849af8cd90d8e1bc43794a0f93a2294a505c047004226945618a8d157a053c276932891cf297473688e693a3010c01a847692f71b1c3698153070d22ae08c8b13115510061fe84010039249e20882c4854f0a9c494491385d2500460448f5a1e20bca12dca5d14b627b4736825a82eb085c0ba912122d916b610b81770f36214c2d691fb0eb22b9a089c113184e316c8a48cba91d3011c17a8e8719b6166494c48db9cde3a9474b8e9519e217ac646414b8076011c061814a91b31c8c1f748a7810e02ea452c02d1e9121f60148d948f9b25ec0558a348ef72c8c27c895a8e3b015c46c470988b61dea36ac589238509664d28ac504b22a3219dcda7147e0a6419d468f949a297c12c89988b8b011c2e2467b8a12000a313c5f325b5173e0448f0a888f409c87388a487af502c2cd435d88460d741eb931f1ce2012c6db43d786ba32a498f8db686bb0d7475343a9812e482a1bec9d1201d01de2d289e500ed0d7677c935d1bad0b8e171931f1e064d746f142e39d7a39cc6c78dbe82db16942f9942313ca40d202fc05f02d90a0e57b8b2716060f0c58442258a7e183c34786d48393070c48940d181a217020dac34911d246820d2c7ef141d063e17187cc81b7285447a8a2b13d901de0448a0a80e313b45484047827601dc083804702be01c42ed85cf04760c6c0448b290cbd01c60238225025e04fc7e8898302be01dc200882d1e5e033c053877f21b206440a082a104c612fc0c781b4808f01dc08380470175019e06d81c8808f01c423b8141008e018e1418a78808f01c401083a906fe06940448183044a01dc161882d1e5e011c09f8b150946040c0a0867b025e05bc078835d00ce4d8c8f4902f00c640b443c837c80c7018c9bd40679bb6019c7e243a9844a01dc1618103027e050433d819106a601dc0538141036b2aac53c89f70eba06d21aecfc100ce3762141ca5307ae27da0d2c077020e069405d40918122189c14141a58822447203ec02b263501de493808907522bc4493808900ee05043848401088d01de578807721e6)) (q (ReplayFast.packedGroup 6 0x1ba4273400d97be3a447b88f7900823b9c30281b50bd233f40e8861d185221944368f6920c61ef401c85050b9a0a5414c8f0f1ec601443178d0f22361f5c006851f01023dcc2358f6b0a5e3dd20e8cf791ee201447ac8bdf1d22010477385e904263da469681d11021084e7bc80511eb22f7c748866b0be6084c282829513ca3c3a109cbdf1d223de42f480411dce1ed40e8d0530e3e3dd20dac0411dce3de43028bdf1d2217a47b880f103a23dac02781b50426087c2e687b30f761ed40839063102a414c712844d178234b430e84cb1eda3da427584b9259241d4787421f836a2f7c10f8e90842706d45ef8e910426087e01681071c49084e17a81b51ef23dc40e88f6b00823b9c027804701e22f7c74885e919fa0414083810b1c4a01447ac8e87048e2f0401a88eb02322c4c7b681d71eee12d40ef8f0f046a028c3b641b59ef23dc40e88f6b00823b9c02780f10c0a2f7c74885e91b9e06d4014806926ba2df4242877d0f0a19b4823886d248231240ac8359110d074610981d11ed1084e07880411dce3de45ef8e910bd23dc467e82131b9e4d7409c920f05ea389425889891eed084e5ef8e911ee23de40208ee70c0a17a40838e251a5a2044829805121be108c7ac41d1808e3dd441981b5808e03c40208ee71ef218145ef8e910bd2373c014804b00d24d743be878505ea411c43692410c3e1c7c19686d7070e3d6209cc4b301f2483a048c03305ea2f7c67e8e871a5e330427f80930fad02169298f0e80df015428340419ef2087c05d821f1b9e01041568f0f05660a8c5ef8e9119fa01bc712808505263d8c208843b1eee04e47b586131a5607441f8830b07da0bd4148838d24623db404887b282733dc4224926119f23db425384cd157a4bd4564408580de2f7c748821f1b9e00a42f48041055a3c3c1518bed0f661eec3da905d20c61e0c8298885010a3dac0da91030272319c608821309ad02165ef8e91043e373c02082ad1e1e0a8c5f687b320ba22147b68a5300de38943098d2b19fa445c14884c11ed22bd452a8f7117ee12c42b48f7680df2f7c748821f1b9e17a402082ad1e1e0a8c0428295114a1ecc3dd87b520ba1e34829827f0b721874335806e843f2f7c74885e900820ab478782b3054633f40288f59006a087c74383911c4a021414a88a50f661ed482e905304fe16e4211861e843f01041568f0f00a22f7c7488f59006a17a415982a319fa087c19583911c4a021414a88a50f66417413f85b9084626fa1c8d045020e34bc3eb421f9eb23dd42818682836b17a42188bec827317a4026887c8083010411b82a1036a373c8c992a50b8e17441b9912c808301040da8dcf254a0a8409c88d3136a01447ac41b59ef22f7c7488d9d1ed604e45f691030f6a03c410f4139854204e47128bdf1d2233f414c829507223d8c787839f0742104c20a812c80830104244842f1b9e06040da92a4808301041508dcf06da4a92244c42f1b9e464c36790cc885f0bd47bc8bdf1d221224078842e89130bd47bc8bdf1d2248c43da821fa0a6087a217c42f0b9d01be5ef8e91005a1914251806f25dd0e465ef8e91052a4714787421f9ef22f7c74885e91b3a087a020c2f51ef22f7c74892310f6a414c2f48d9d063a0a84020821f9ed631841634139827241146e78f7917be3a4467e821f072248c43da90530f761e0c3d99063005217a47b88c110b9d0e4617a82618b8a286210fcbdf091208dc67e821f1d0e072c0e08e0f121a0cf44168f0a843f2f7c74884891ec633f40e581c1191e3c3c149821f0656292a10fc2a114960db47074139808e12247b18139019a43fc2518f0f17be3a44149929f27ca3da209cc39100763de411b8bdf19fa087c0e08139121a09840118093105a260c0c18f750a06496c7ac86838dd22a121c8c04702560e422cecbdf1d2233f40e9867505ea48c461887bb1ed21e0c2ce93e48ceb074c2e28cc089132c6c24480ba8b9f36747b54489a32641149528b1b0b8e057c244459d83a633f407885c5063a3d642e7806c810b023c046859d1ed9020e04180470109173e0b98f748b3b243c787449b898a1fa221dc8d5098e272a211c6e91ee910662618644831b479405d406f81f23dc2029c18d0db901460c5805107e6021a028c18b23ca3a441f98af51eea3dc4235803900fe1b74493805100a6032c7b18e2505322664659894509de1554037867515ad0fce0238019819e0b12006c2f50032003467e8e8700122c4c69243d7897641e212fc0331a5e13fc04987d71945091e302882320c61dd43de886504be091c1ac9376877f43d40e98189030618e2104cac7041235ea0edc021114d067e0ed819f0b9d047e21c811e8667174c390430f882e081a0d7c3df035d097614a8f1e84b730e437486e51db907ce01a807f030210920e2c02115e905e64068b7a82db1a6c281416986ea0b5a0a5c43915e904d63bf82a0823f11442364117890e132491285d308761c1a081c0650175037e27e907e81bb168c47b40db847a25da067c4110083045c06d8a7900422b0c067804104520ff402380dd057644a45298a6b01be13b455e80e3117e2a4c2238a9d05560efc13a85a31e55037e49b8447143e494206ec0db0112045c0208353020600845618759008e269411483fd023222fc2ce840702962fdc9cc81690ff22afa06dc089022e) (q (ReplayFast.packedGroup 6 0x64c2fe8a6d0ac61ff48dd4177808e04e41b280211ade26d424685fd231504e60bb81390362001415d802115ca29bc52f8ae90ca61d344b6927e832309d46c5417780422b9409c8047000a0ff4085810500e601e40c881f111fe2a9c4eb8207029a05ac8c5820b008e01948d181770f36214c3c541918272082c0d8800505760ff41a9810b020a01cc03c88ff154e29bc4eb83df0ca6106c4b6872b0e5e28948a583af15a213b40908a4715ad05fe121817e82c7007c12081630f621c5c396883082ff008c4bf848b087a284a09cc107000a0aec09c802115ca2a9c5378a010ca62a4c57482170c4216645684139820e001415d8073004223fc5728a6f14be28043298ae90e9a00742be84ab07ca085c310858115de120c570401d8ca649fa002c04700f201cc082810b020e05fc09c819d250224a4010883b003a10041a980051346079c4d586d3211e05ac38b82cf040e22640c890dd135a264438283bb063249541ca41e78042011c0bf883b000a26c44d1807900e60414085810702720674940801d08021af415082ad04ca4e041dc8247004631f454587b1135a1c140f3424793460ee44d882471322154c23c89b303ba19444d48493155a26b43d7936c848f007c4d887531346083c18c8801048e26a4271849314ee26b4288936c848f268c1dc89b10ea60fdc32887d310be4db43828a0713590016023817f270205fc002804700f201cc082810b020e04e40ce8929048e0f140a389f4848f085c09c804700424f140bf883b000a2adc3a9807900e604140858107033a0fdc940801d048e053463e816b087a2ac435e825526da281c2458ab3155e066c38286512182218c4219167099e479a12ac17f000a2adc023801d048e05ac55886bd027200849e2928100f2041c21e847918fa01cc082810b033a20ec12a8ab309262abc32881dd1571095655b875303361c14279857f1091091e002804702fe4a04039807902160414200820721ba27d48748ab30a6e2ada002c04700f201cc082810b020e05fc09c819d07ee4a04010883b003a0d4c1b3875b000a06440fa90e921ba2b84500870507760c64402880110821fd41ca82cf211e0d3456d86bb0da2054442f91930ca22b5c9308449234614f2002c04702fe01e403981392702042c082802106ce041c0ce93c515d20084023883b0eb608541dc9033100621fc402884110020d9c00e810b020a1004103816b071a24a417a81070e06504c1238005148247948a9419d808e06745538a9b06ce26820cec047250224a4010883b003a10041a982df13ae081c1a393c5204a285c1d983ab08f21bfc1da83e303ce095455b8ab9156606744fa425586ce471c5748ae10daa28020f3c9a3136626b44c885890bbd06763a985891f5d04e6023817f003a24a403c8353048201cc94080230272067457481e7154d04e609c82a083cf011c4d88ab7042a0d4c00e90f1004220ec3a6892905ea1c0c1de9033100a2004401884110fe504c12380052692192c328879903ce2b5a002c74d000a193c30092a0848f2b6c02389b102a219fc33e91a30a75067603c8353008e05fc00e8929048201cc9408023033a2ae41a98047003a43c455886bd1252008441d82a12702091c09c8a9b078e077209cc139050a0b7c39e873725d1091e010864b0ca21e6455781e781460e5a0eec7030ea64a8443888950cde1b8c38c419d8042011c0bf883b0ea601e41a9801d125209040399281004643c41fa8367136626ac35e82a1270206740ee87990272028c4d083970e0626a432884ed23cd07761fa873d0c960d2c16782df13421c0c95088a110021fdc31981dd072905fe023825505420b0c1a9810b020a01cc03c81e7048e0ac43b285030d5a05fc153869702721982123c1e706a600846be879883cf011c1a9824700424f14150835304ca079c3b28079008e0954085810506a60b0c0838021047a198458384290a05079e03c804704aa01cc085810506a609ec01182a104ca00849e2810726d206a43a380a503ce40d435992c484ff085c919425586a608dc11d88c711da4b5c8c242478eca05fa11ad2a7046e041c0858105004230242d2862d21ee464c21e82bb0a19087e2d29192842700840a541d183fe0b1a0dad0d51afa1bf209cc01f001e0a1448840f984aa011c79d81071c2a00b409c8f3d01f2249c78b830712a504e679a85231e6e168c79c40f99dc63c9c18481071c2a00b479d93670dc23cda048c7150d4902162f68029262d01062f8917125ba347414e400d97be3a440208ee71ee23de42f4800d1b9e00a402580851c4a03e409c92d316fa3da414a866b124a3c3a042c09102de2f7c7488f7900823b9c302800d1b9e17a42ce8f63036a19ac30e8d8910da0a8c3de8bed052602120dacf79001a373c5ef8e9100823b9c2f481d11b120a8c0da41d19ef200346e78bdf1d223dc40208ee70052012c0da82a3131e1f0c3c184f900d106d60da82c681232f7c7488f7900823b9c302800d1b9e012c0da85e903f621f48e0877d0f0a411c43692410d42187430f82a30cd60d6492982c91eb23c3c20882931ec500365ef8e91001a00c40168f6903a23892028c05708d60202006c00d1c4a00cc5ef8e911ee206d402893ed1eda07447b4809120c107460288f59006606d49f68f791ee2368c26280cb08d6024c2708f750a06) (ReplayFast.packedGroup 6 0x414039807901e202240528f191cea32ec78f8f110532064417e81770942022c51740a588924794002810701e2029424f8f7f1f063a4c2f4819102ee077a052c38f052e01dc038810b004202d41d68a4e814324e410f40778142011c8f2817510660b3c11d8071000a041c085810500e601e403280210586048401180d10226275c052862f074e0a14150841b0c2a169411e864500ee1cbc26485f1019225fc2be88e908d243c408a8147008e1024508814f19220a6412d4113847604140858121020e00840898253057608f4322825502fe0bca089c62f0516138c12a40d18476041408581210046041c068811316aa0aec5514113820a041c11d810b0242008c0688021014a094c15d85a5047a191448b817f21e211a2068c23b13ae0e6405240a183ba011c8f28175106608ec0388005020e042c082807300f20084078862d048e044c09080230142081c4e584bd22f61e241378c0902a20e74068879904ae2872068c021057610542d280d082a30484129831102a109be0908021016a0ec412ac5a5047a23d4234425380421e6450e90f10d56172c3e0424784764b9c05185d684833a8c74b8e6f1d32179c606417582ea008423681e78be610e4643417580f201cc002807103ba079c21c807900e6001403881dd03ce041c16791e502ea08ec0de41e7808e041c16791e502ea08ec085810501e2044c090802303ce08ec0908023008e03c410f81f1065a08d42968c5d13ae0284175921106c508d610f82351d463a5c73785e7146108d623d8bf103be363210fcf8f1d2a4d5c78941f183e23a8c74b8e6f0bce4ad418b8d2c83e311ec5f881df101e3b7c9688f1483cf37cc7158e111c0e38a482d8bf11c5a203c0509063208e170c95a852d065a31720dec5f3020a00843ed88830379077625189ca832300b44b04177800a12d4259807102ee3bcc775852319e905de00284b3096a05dc8f2819110461ef40ee846d03ce17a445241e79d42148c12d41dd800a067430b88a51d3d06760108a5c8323008428084eb14b905de7cb8f870a463e6c3708f9482eb3a6c7778f931c5e3eac78c85e9005a013c04682951e921f243d987b5054a418c82390530b864ad49bb9325245a1fac339415180420aec20a8668816b1cac39b841b0f3101c6953810b00e6008403880b5278a0ab43088c6f013621e420d919306860d1c39585d118ae2c0205ac15100e20014039807900423454010810b043e099408382bb054647949538237020a03c432284a3016a05d45148a8b097a154a0bac0670aca275c10240b5893e389c78880b51ef501c6038815180e600842d2826e80e3008403893c5020e01cc08592a7046e041403c823505ee08f43228207087231f421e816b140e12f44bb407180420aec10f403d8d922c041d08399123d00160a88071007a001401083530eca2a0c59783571529058e9e48a8282a305440028353007a18549e4876117e601e4039804707fa042c0828b2f11550546038821706a600f4002876117e618540398047057601940b18a711a222b743298b0d02a22b4c0ba8a03120615f42c1817715c5058e002803d0ec20d4c30a807302c615f42c583550b1e27e446781778eca140c37d942511b21acc3568a091a61058e0388353007a00143b08bf30c2a0ed4032802102c605dc2a88b2f10b229fa0bbc217242616b434d88d3236d058e1a98765007901c61a9803d000a18541da807900e6011c08382bb07fa042c08280211336231c4d789990ca601c44ce816313ae0f844d989910b1e1de4108914b134e13b44d4817703220a6c139917b004643547df4191860e23cc8cd89ac82ef163c3e8889b02da30ba0b1c005007a0d4c30a80470576266c4cc80711342058c1f74071808e01c44d94163808e00844d78759118e26cc00e858b126a120c4d3403d807a011c00282bb021601cc03c8021133626c44d789991366058c03881f102ee04e44d04177808e26cc4d882bb13362664038899d0d3e0ed446383fd02160414039807913ae0f84103899102d626ac108858f0a9e484a0b1c047004226bc4cd86531332231c1a9841b0e561cbc09c89a113ae0ec41398533072e26a44c584ed212e21c441f41398ea6194c1e3870303b901c61f283df132206444d0403d800a01cc03c802102720d7c2aa803d02ee01c41f283df13e62a9452785fd155101c608382bb07fa0d4c08581050042022420d872b0e5e01c45528a671512058c10b929d115a2a7c276817f154101c6044802113ae07b41d88a65152a14cc10b88ad072e01c20bbc00502720d9401e8107004229d40bb8253152505de09c80211ade011c1b2918b136a15542fe89f0807b04e42aa817702720d940238107000a0aec085810500e601e40328021033a1c0c3a5803d048226d46b781e714c509063a58703000a0aec010814713fe27b44f781e78ca607768a786db03b900f61e3803d136906761fe80470042240c8c58a0321ba0f941038a29029a15f42d64177827215540bb83c5079229820bbc02102720d4c002817712620d7c08382bb07fa042c082807300f206740f382d706be011c0108ced0bfa2a520f3c2d7153106761c6835f06a606744818ae71532298456e8a7102c6427c35e865300462b4c6648ae321d2281c2478593144e15e20cec3f70e06067452e8a4914b2194c496419d8e06))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc123810d05d2011c0ef82c50bea140c446821f006a03420efc1470bea04341748005258e011c1628d5f2736042c11a8d50821b18bc409864509460ba4078822f05ea077c4f285f30bea11dc0f1810d26f24f141ae41df80f20a8415689e5045e02ec8f886450c5e204c03c83b509460ba402380f10bc617cc5fa81e31326094c12a8d7703bd09560238cd884a70bd4171422f8c5e204c322822f00f21e72117c645008e18bc4f28bf50be6446c0f1810d26f2094c25e82a109c64dec117410d857608a4929810c84a718bc88d81e304a6132429982a3055a294c45985aa84a74b1c2e242478576359211ac239046a0052120c2391a1e1db211ac32b074a1db2117c47d0b4d037606e82aa803b1d3400e422b9c023a0414b9152844b097475141af87ca06ba10fc021000a4dea04fc2c322360ab464188790542027c19e830e83f336b46e382951b7507c64e78e6283cf1acc28141df958222cc5638da11555075e49d84f913a906f60de8ecb0bce3aea0dec5e90bde3fda0cdc033020e4fb2039cb1720f601ca0c8c17310f9061640a8c8a82ff00cc9f54069809617a401487c3208e1e0c40a886500d2222c27b8c46801b0be4006417b8b1623ea0bbc7010b02442a0bad08f068a43c20b2cd69087e4eb440f41518c7a1bdc390414f80260b0c0f781fd012603ac7858638824744641a5411582ce0d22089c2831649043e0ea913c81f30b34150865d05710346002808300ae17743978023166d02d60cd921e816716ec2db8d62814b0edc0528b5115fa0ee45a540a587260f1c1e98b4881470f3427a84e912bd02862bf884a811f137c15b84e0811707d40fc8ce480f3104405d4077800a4362038c2c31041013e00280ba804708a420d401988ee001602380190009002e02388332666008446b4005800a011c083807723ca002c027802310663e647a68f931c563a5c7ca802d01663e6c29185a31f2d008e02791e500ee00140838021004638bc7d58f511d363e2c01680a11f4e01c40598fac8047002c02391e500ee0014083810b020a01e401080f10046345c3768e351eae3a8c7cc8f8f17e211ec40788171f6a1f7c3c780731e3e022c7c182e919d23ef4103868106020b4421986df047a191405181650992023c2be898520220b7416c8c35021e0cb47d8854100bd028e674862f047212f405190e50eae1e84947897681170a6417e92d880e700b414a92ee8047013c8f28077000a041c01080231c3e37cc71480311c6202cc71b807101164c7a038c5f124fa16d44db4023809e479403b8005020e008401184a30c4612cc4db802d1e963e34316941101661362011c04f0c0a011c8f28077000a042c082807300f203c40508c5b1d0a3a5420e802f0bce10dc74f880f102e1e3c0118e75011a4bbc4c2829703623a4c0388ea504b61a0485082f511d501c6002807723ca3a140058e9718b6013c1178071020e04140398079004217c460489130c4a17442ec85db0c5a0a8442e81850d1a1054342846920763a745f9822480474794083810b020a008417482391d2a3a1462d804700423a9412d868121420bd4743811911d6191401181d722fd0286027860500ee001401080f1005a4d5c0508f4b1e123d4c62a86e105d20032050c04f000a02947c68bf1263e2044180905326ee1b5c0508fb6814b013c0028021014a3c4c05982e91f2102ce18088f0814b013c3028047000a042c082807300f24c7c62a82f50dae0b0c050822b11d623346a591a313ba4b32050c2f51239013e005804723ca01dc0388005020e00840788e071dea39bc7778ee51dda20cc7788eeb009e12cc05082e91ded028634083010dc20b42027ce6f1dbe0a540468ef50bd202842598eea80170014038800b1dde47947378ef5020e381c22480f1009e3b7c9ab8295094612cc47081bd1dd5013e083800500e2002c70391e51cde00b477a860300ee3b9401082e91dee0c0496086e11de1002e083800500ee47940058df31c3e013c045c021060238dc60485270a5218b4670404f801611240109423000a47940838e2f142210e40de400b8892479403b800502160414039807900ca002c7ab8e85009e3d4466f802101e2235c0528f4b1e1212cc9ab404f805a3d44224804701e23d3c99984a9011e20d45e084cd0cda208c40e906313521e3c4148865016612049bb85550b0605ea005c44923ca01dc0388005020e042c082807300f2008404582c3014a079c2248047004226dc05a800b06d60ba409e400b805a013c117841f01a22fc47c78f89011e2f0441187750f7a0b4c00540d1805a203c40b9063208e1ef42e18bc10a5a3e8c28285cd256a0a6417a832d11563df205ace9b1d2a00bc12040a58c5e08e4051853321ca23940119261097a048c675408b83ba022c078800523ca029482d80b51d463e8c14a81df14aa12e423d40b583ba022c078800500e24794052905b011a1824117841f089200849ab8e990c5a302475285e50d02272c25c821f014200bc69688db101e09e442e40a59f564d5c74d408b8116112401080a5129200148f28f19058601c4083810b020a01cc03c8021016a106478d85a31e3902d673a804701e2469c0f88235263e0cb429682f51155029600291e51cea3c7c2f48f190892064445281770f66295494f90631e262f0425c80f8811711248f280050216) (ReplayFast.packedGroup 6 0x1b740b082d10ada14fc1ae42d1a3a62f1a135c26b0b2a4a2a135c62d0fca092c01081e1002609ac2098a0d013a04bc103426b87e2050401081e11419092e0f0847684032eec010855e82f7080c0bd9379004227dc2c78b2712fa2e2c5cf80ab0eba25e406980d9224e2ea20bec1e50e8905e60be81511a9e00840098bff0c762fbc029862d019a18bc3648d7d0ebe1adc4c3817903a618da0bcc6b704961b1c36190d502f2145436486c51afa420c49f80a5040209ac1a68da3068d09ae29492f884034f9c00084de82fb0544010801317fe18ec0ea80cc82f316548c4415180a61d7c377835902f200842f8864709822bd41a9815106fe04ec15084e31472169a0a8c0530d5a1bbc01080130ebe0d642f8864702fa054435b8261017a00020bec0210026014c2f8875f0d5a32b41d786b70dde0d6432384c102f22bd48a2896302fa105c59782bd04d60804134426b85a20e6c1ad417d854219941c041798be216f2029c75f0042004c0bc84c51b46032c42693c30f56140c0be93e708d2014c23a41798ebe0084009826b02f10806100853082f3232c281802115ea0d4c5f787ab0cee1d7c1ae86c50d8e119c1ab8411049205e41484357854249844b9835687eb18b49f684c10c850f362f58b6f214220442dd905484bb038c12e940683a3074415043c98442279a1e3c44923510836106871a878b088400280c313cd0b4e64b82d3078a1b8c663939e878b3b3414a8cc71e890b4e7658295198e3d0a161c2c305a50b4616182d085c70b0c171409d858602720e6c2c303990efe1618674836b0b0c0da43bd8586111a0e4c2c303910eee16186b480030b0c00043b9858621821dbc2c3180d0ece161886a82430b0c090425d858609721d8c2c320750ebe1618826874f0b0c51743a585863e121d0c2c308c90e7e1618d1c87370b0c48643958586265a1c9c2c315150e4616188c086ef0b0c37343638586182a1aec2c30e510d6e16188ba86b30b0c3144313858621a2160c2c3105909fe161868884130b0c348420785861db20ddc2c30e610466161811882ef0b0c2e04125806a346400290cc820b2b1c5618105024a25340bb81bb153a081c52987f10a2d081e1f0857d0b02162c1038ac11576130439141bb82ee04944a6821b1282041456381bb014e082453e813b26bd08263818ac51586214443f8a53078e2e4ca0982070d3e0f9453c42078afa160411f8ac082ef0494086c94d15862b1c08689f6824b04145628ac3158e24c4023935f134a04944fb878b1b32214c4278a790f360aec535865302ee07b45468271041505de5638a9d11a21b649504125824a2a745298ac7008e269410b935f15860f1c257827f02ee15f42c58ac115760c4c5e780c30a3e159a092c2c3008e269410b935f020a08a45618ac711de24c40d0827f01c604949cc82c103c504962d8885510e60aec0924105958e2aac103804726be4e2c8bb89f7020a06842ea82c30442011c477939926f60b043bb41059556087456388ef153a08241de939902ee0414560420795562b145618ac7129a25048d7893d13ee04ec4d241bb85862b145618ac7037627dc1038aab077a33cc4d28047129a2fec5a191bd0b02034c9b18ac103463162103cac71586081c5358c1d14a5081e56387031586081c55d858b0576253488083c714a5081e15d894d04362b0c5638a53078e13c46198abd22f22b020ddc58f04222f5484881ba825b011c16340f381e609241bb86c9008e353c16640f386b60d740798207025a0fba103c76102be44541bb873706b104b616182270ec212fc40682b5038604b2079c2c306ba089c3b0815f097e44541bb839b1bde081c079828486bb1b2409d8c5286b30b0c811862a86af4e14563858b15750d1e1a38fd686ab1cd46a4434d92ca00844b9420b8416456204dc2c3013628ba12fc2c304bd0106161804085af00e416b434b941226e2141c4c505050d1e7ad8fd31f823ab44158fce811f4984299808e868712ec9f5432b8e1227ea029c2c300a50c6600c8af481170b0c1568f0d0542104c20a808b025908be161822e862f27fc0558a5c862731442438ce283eb07d42bb425b84b635cc74f430f8fc6300a185c18b05890bf66ce898085e725d421c895c85d724bc27042e3858a105c46042df8a9e4e9216ec58f1445014e851810700a50b6601b805727fe01fe002807e85af015c235808285ab001404142d38e624fa2168c33d1c1d0b2649b8a5284ff2af44d2935f04fd04964518a6a8147049401080a2856f0c4c4f142a7912633da05ac7050169022e0fb808a829f038c0a742a585860efa148c2c30e710a2e0028c6280a300e4028428580b2330a141c0d1194909ee00287be81a3008406840c78076031c0e582c3120d0986161826084f3088c53d426f8d9a25ba000c03b000109b611b826c84bb088481c42578e9e441a12ac2c30c71094e4cc80471289091e2ca892b179e121c22287350e56225c1238509175a13f409d89d50b7e14843798bb6848f16540828975179e121c39b81a7206e051449741058d16041410f90370e6e2f3a120c1e5180108d65a989eb09de0b52117c09b0519077e4e38a78815b11cc4f680ad128904368b28a5280d338fc7238e091c7236a46fa80690d4103464f2862f01a2043400292c7008e357c9cd810b048103460868005008e)) (q (ReplayFast.packedGroup 6 0x6c02b81348393009404140818026072407586070101072600981c900ae1c74040850307760274359812a8393004c09a41ab8a9a087a07fd0970fea03fa027c04f0495069e364861883131c0c3d3910c82ff367430684e482eb454c1158293053238720a8d15d158d04de0fb81ef0c0e0e4209ac4e10c621392096c4df05d6047434c412b8c0e40f43e289fb0a16215a089c21f12e904364a881e123c5040e09d8103021a011c05d869d02b6490c7214103844e106c396824902064d8a086c14100c5040e0b082d10a9503e60d3908081d3140c63c40e5860e1b8c89a40d58dc60f3203fc07f0105032e01b90fd00aa0b52064d2150869027604e8f2e812b057c64f408f80ea01ec4eb406f828201ba046c0470026022e303940280df04ec51d80470306062403782550cf219dc009803f027e04bc0458529074a09241cf83af01f60a8426487ff117a2cac797857108be4982045c03f00de04ec097813f1476011c0c1818904aa19e433b91330026062c04585f30ed6147c25c863b077241ac046808f040606ac2b9928f07d62efc230828f1382099c09a81130a860b7449b408fa6c63f72046c18b16b2118c15e877f18420144153820305561a1c57b408b807e04ec031806f007e04ec51d866b031622cc7e38fdd1bba3f946258fe280e72b1c023894d04362aac53c835307062b1424a869f26c61cfc61b813b243a28ca037c1890316011c01f9129047a0104037807312ea0b343bf902f0fde29e2039c12d0c8a011c27184c1059a1dfc0c790e7021901be0c480471476104409b812b0596072201fc01915ea10e401f405183060624117403f80322bd428f81e100de0b842f9930300262e643228cb706ba00fc07c82a101d203948548f2f12f500fe00c864515ea17cc981801317320d7428f81e1177e14a458c8cb700a217ec0218411007e000c15580ad14aa1a8c4a2403f8026051c099803f138225440d2406f8032004c57a85f303c24c0c28f8bbf0c8a191c2948b19196e01442fd804308ea478c2a3818b05c60c2c49385a10cf207ac0378009105e01cc36b808b05561a1c051851881171f7417f85a30fdd01ce03980d50fb901ce1558687149501be0cc8b0e80a3006457a80430be6004c1528283098a032c9f2849b0a3e2c6432293030c8e0254148813b08e22f840a8878700860b8c1c38d2b0c4e0d04579401987ce0062027c353001a48da01fc72d0e6a1cf493183128067040c6ea805100aa013c01f807300260b3416382b3011638c4019806f208a1da4113815f05820e9a045c03f1f1a02340818dd523ca3a7c5f888170f1e203c82e804f00e60b1c151805101163c6c018829504fa1edc96c838d078206c417a83ef1f01014602780731f4e0324163888f13ca10fa027c1031baa03240bf80c9020637540288e3100660fd4335803f1f1a02347da8bf124b2203c7789065009e023c2368613223245043b4867902e9023e081806f1ba90146335803f1f1a02347da81031baa03242688e9f24b23bc402a8051006a020a028c03f1f1a02340818dd50192134474f8fb50cd64964778808b1e360a5496c82f50cf201540da86770ed211b43098345074a4b3a01fcfa7007e01cc51c84391f4e00fc0398950807f00fc0818dd5007201cc00980c90cb601440478017003e25fc9fb898c80a3040c6ea803f0cb600e4039801300a227344c6408f80e600fc32d8013011e156c272408f82060b5c6ea403f86ee040c6ea835900e6023c01f8be71bd5023e0818dd50192134474f807306b23e9c718808f1e360a543bd408f820637541bb80730026023c02b83bb00a10dde1ac807312ea3e9a1acc0731f4e0bcc0818dd508d6498403982c682ff134474f408d885a01cc7d381031baa128c37c84b302fe38c2039cfb51f4e040c6ea80c901e213440838e9f1c6217a40688f1b052a02340398f8d096624e2039c0d11e36040c6ea81071c6203242688e9f000a03c47d392cb1072128c7cf80730996087a027cf9f0996138c58b92531e3500fe064803f009e0f5a1a1c10706ed02860508acd0b162b8a180c177073a0c4a156c31119dd0036183800c83a319142d2823d112105f66328c6c807f00fc1a1408b81a2320c04582ad03a21b7207dc30100ca167c9bc8a53155625345638abb13ee1d4407d859102f90c0606683f126f2167c7238e430cd636a405d835307d20c0471d86030b3e03341f8937915562b1c55d8a7913ee0d64576840a87d30fc49bc82a1054603342cf8da91c8e38245558ac7157629e44fb8d890bca102a180c3f126f20d4c2cf80cd214e38842cf937914a62aac4a68ac7157629e44fb87510432102c180880686b321948318cd706b239021adcb19219d0d66290851f1c92312c71c402b805e00ac0188da486af034449b419f897217cc46b8b9906b9048e84784690c1e048a0c9c22102660224203819e81ff064c13a80fe869b48045ff87871e5d0d1e0238a0507010b4602380132116434c02b869d185901c6295807112ed03be02c80ee85630084009835507fd0a26010801307d20d545e1426b93da2c248e78b26824309ac189801f02420abc144426b85624c12125cfbb1d420c047aa41cf8c5a00840f0824b08da09ac26e8a0d08da015c010801300f6073c57d426b849600840f0862d08da015c13593030026126424e8469001e) (q (ReplayFast.packedGroup 6 0x1dcc3e5884f14a22f5485f837f081e0d3452e409381ae036452491fd14ad01c60ac83f9042247ec83e885301ae03644208a4914ae4f2c8d4404182b21b0429683f90e020844010804714ba32cc57f91fb04ae41f452b88530c96034c42083c709c900ee0108a5d01e2094c15d8a4907f6194c01d801d0ec21c04023837500460ed40b48cb3246a1a6c469403b842e15542b18257109e1af435f884714b2293406f8560805707b409c8a9c800304ec0a3800100560e2c0bc82cc805700040e981d5028e02240e0813b00764a640c980b9072a31f41c0400183a6072c09981470112070409d803b068600ac0209125012624bc7e8800108ea28e453c87ef00be0f4466c405fa0263b1c1848fd4808300ac0e581c10276051c0e9808900760d4c595814d00820e1c0b58c7d067a0d040b38339021202f404c912500be01c48d182fe80e31e94a01895080bf1fbc8d1801d133a1d5467d404183960704595802b02760d0c0e9813317021d8402093c300be1f62020c1d30ec22e040e581c1165600ac09d804127863432020c1d30ec2072c0e08b2b0056022401d80010c9207540e9808923ba232c09a807119f24622015c1cb038204ec1a181d303aa04cc0a38089007614a429080ef165608045c087610d5a1acc377902908ee025c7858001073607cc0158040812f022400b8099012e343444b89c11fd6151459f90cb07410806044838718fa02f41ad40ef8a4214a434d81cb038204ec1a181d30266051c044803b012624bc7e8800116da11bc077801d157e269451c881b14f103be0e980890126000401d81331fa2438449780ef03e600ac16341f381120eba0e4c9710039070e1009386837f0acc1cd8392801b003496741a1898a272a0ccc72b06a9027e317809e82e30c840cc403d86ea00f20a5c5031119050e3498b0a823336142ba4117802607ca07fc1e7120103d6023838881c700849cc40c584fe10a205ac331001a0724701401d816a28045748a5f07ba007455b820f018a0084568842112ad007652f80b512da2ba4500801d15ca00844ab80e3016f02dc5ea81e502e22142071cae9016a280400e8ae50042255c52f80ab07ba25b415e8a6f01ae038c553915b01fe1e7a071c0f5003a2b9457480b5140200844ab8a5f0156492456b82bd225e00745728ae9016a2804010895714be1d3c81280e281eb00745728ae9016a2804010895714be02ac9248ad70ec613d45688ac50cb61d3c10487212332174c2438ae081c74664570401d95d202d45008a5f07ba1d3c4b6821104961de420184ed15a208a45628ad704f60aec00280e3216a0ea453780a7018200740df8aa715c23144243902515961d0a062c0b512da2ba450080f504fa2b82047c08f04a102d657480c515ca00844ab811709de2b5c56284f515a202d455b821d14be18cc404813b023e11143e391a315c216048fd4117818a2b940108957029602d455b821d14be2ba431983d3101210848b0879515a2160457080bb088a0a2a062c0b50cd60b3405a8ab714be011c1478ae907a645849a6858b26be0f1456840b5816a1914062814b0d5d031605a8ad1076a0f845538ae90e061d3c2c5914d113a1f1c0628957008e0a3c4d882170505031610d84f5232102d652f88ff018a0a3c4ab840309de2b945628ad702961d8c32d86af057a161c57483b514de2a9c12182750b32046408b8ae10b0202d423c920882332ab427f86ae818b0314572814b0d5e0ed43b185872782070a062cae90276068453782bb12ae086c11188ff0286029c06284f115ae2b1433380ed0232291a0a1c1a114de0aec4ab821b14be23fc11f914b0fe2192c3288a8515ae04c40a18a47158908fe111857d0b022b840a2c1a3047e051412441a194be30744518aa710ee06841f087c704ee255c0239299136215f410b916c84ef194c13b8427014e15f4549428f80422b9427684f3158a2b5c56880050eed0a2e032810115ad052e1a9802112ae052c56884f505162adc3c88ae8851700844ab814b15a213d410d82bd14be29bc05791cd0f26215457482838e9e2c420a5c02102962b120e1c1450276166411181c30ec62a9c1118a5f08360e1c15e873b14de468c13a8f2b25720ef207ac02112ae305c1ea916116ee13bc07a8ac515ae0f3c08f8ada84fb00844ab8ae907aa45845bb84ef158a2b5c32d8487224e137c0fb8451234604fc3d1420f95ca2ba455b8a0107aa083c4b691af12ae011c13e8a6f0ca618845bb91610caa4d7c8d184ed05162b5a13ecae514022adc57491af12ae011c4b683d516ee45849af91a309da4efc56b4267837601fa125c3dd0422163c8a5872722a1070e0e1802104930e4403c422f821a2bd2115c6c90d6e15aa026c04d252d04363228021045e0924086822a84934fbc05d422f807e2aea115cabb007e191401085f30c8e08ac34d85230a3a4fec4a78ad301422b3410d87010a7108ae281897115a107ae2f3830e807f149401f41c985f637c2018c00d0279009e0138031005a3932015c6c50cb1009e3fd8eba8037006c0158525039207ac013863483d7072400d802b0a4a36ec6df85a31b81072600d802b0a4a00a40168daf1b5a168c6d8402b80562fa46dc80271bed009604381030541006e00d8005004a020432d8667058d0206002801308aa01fc04e89948037009404080e30392) (ReplayFast.packedGroup 6 0x1a4c2a4401b94a602fc2718b1b017219e429a80bd0c7623744b1803f00a219dc33584a322520224060805b02f2006c1bd845d067605d404b894d00c631040548a431185016e04483872806039c8f1805b0026054a060d40301ce478c271826f06ea1c8422d89d3029e23da05fc089147100fe05c8089010e00fc29a8a38817302244ba9169011202f425c80d2815302242fd8da3128202f451c863b0972130c46e80d6811302242be802101a2006406780bf017244a41a986451242131c0e1937b126d022600c80cf008e0b1405f802101a21e6406f8389067e0a8404493d9066e02e48948397033e18b460480a8811300840688019019e02fc3cc82a1008e037c1c4826304ca036417a80c3017244a416280f101124cc468d855681130cdc04480d1004236ac1d583ad1aa606a44eb86450be6030445740df81b20bd4061802101a2006406780bf0f3202e48948047058a03c41b8902d0b4a13549bc8cd90aad036602380c304c202e489480d10032035e45980d68187033c15080e1008e0b140f189ca817f033c15080e1008e0b1401080bf03c6191205fc0cf166e192c1a980210082006455589f726f6455205cc0d9019e034401080df01c6030c05c8221017e071c98382a1037e1e62071c0cf13c1037e0678047058a279c0f780d9004203443cc831d068d03660678047058a034439b80d901be34e482740df819e036402382c507910366010919d0e7a033c1f680d905420ad41a880f524da1f0206cc0cf0e6e034482740d78556294a054d26101a210fc03082a30636059412e84e30c8a128c8bc84c11a7202a410182ab0d0e22e2069c319128102f6071840c80e708643ad879680a305040378047027600fc00980fb0c7618f4039875f0a4e41aa01fc3730276089c023818304aa0de409f904d007e0af4208837f14a601bc05e863b097a014449b808d147102f62cd82a903bd0166134805902fd00fe01f81c4816f00e44f440af8c5e0af450f828c80f3025c0048078812f01041118b810d5e0af40bc8097077a149c3af8677238a18bc46582a718ad025e02086af02f244cc03b80410042294c49b8a39081a091c2cc8151055501de01f831880832b9c057801d0082025c2aa89af00ee035c0a083db150501de03b80af003a025c2aa89af1586153c56c816101a62b9c02081b10e9e02f44aa821b06e60de454a8a8307860f6c34f8aa5016e2b7c18b871a816f06b40cb870f122a36ac8d5845120e901de057801d012e153c56c8555135e034c02081b115ce1d3c05e8955076a035c1b98379152a2a0c1e1869f154a0c5c03b820d016e2b3a06bc0d3015e007404b8555135e089c2a78ad915ce01042c7874f017a255410d908b0282019454180fd031206e45678aa5016f245456f409795ce01042c780af003a1e2c428887f012e0ca45414097812e05044d7409795ce01043c588530f36034c057801d1b322a0c2698aa503da025c54a40418082051c4ff404193fe02bc00e8a8300820d9409d89ae808329745738a8307b202bc00e869f017a255410d80b7135e15543928d750b022b3c5618adf008235042ff8a95243a2b62020c0bd008102de09d89fe8083010444740af95ce1d3c05e89550436297406b8acf10f600040578283016e214442d89ff0f9e21fc40580df053e44dc9e8914d04e62b7c55a93e3154902de2c780b681af297457380bd12aa086c47e80d701b22b7c2c080df1b4230cc55a8941111e1d8421c83190b0e03fc1638919031d037e57383d902c6325206cc0d717a219042218ac30632079a06bca5d15ce1d3c05e8955043627fc18b858f233249248c08adf15aa466c55240d3859a02f600c8ac280eb17242ec862d089d007e05d807b01761dbc03a81b5002635f4488801f1e5d02b6151831b01360ae2004c03500fe07340044015806a08ca008c0112476073400a40a98aca081403340a18d361b9407440998696220a04bc35f041501de1ed8076812713d44b34031827a00c469e408180fe02ea000c58b0b1a04ec0ee857d0b1a128c05080810346088c0498343000202ea049c223028902064ac84f5157244fc573813b0126051c04089b31a22155490e801d07022f12049c9b315720d4c1b383610b0a00741158a868103086c3ae91d480e300d40404041a2f2121c2878333058d00ee01d8071008213d4279819d128901c62be807114a205f48b040778e9e0904925407193da29843a78071128a00ec2c98a55015a492c0f281b680e300ec4f682110042297453082bb1492194c31080418b26295201dca5b13da0844470857d14c2166c3a7870100ee296401d8a5300821f548c184f9081e211c52e884f042647ec16f8cb3069a0072020c9ed14c2294c01d80f111c211e402084f9081e2974a018213017600d409b40418afa08443a785af10b6202c5ee8a5110a221fc01d807714b244dc8d283db149e292c0f68a4d012601c42a7801c807701dc52c82110afa251412980410aa229348fd885b10162f7401d4077812e251403b8a52807700ec5284097812e035c06c8a4914ae4efc529409794a6025c5ea811f081d025e0ca821111be238c427885510b6211c3c98561230613f423c907f149a0fe43d68773133204440aa907314ae103c23f9249020202a407b40938afa01044a281590a5a0fe40ca821111c201c46598a530126)))) (q (q (ReplayFast.packedGroup 6 0xc4409140178cf219dc13f85f1000202ec02b8021002619ac02d8d4f17fe005c86a830d101a3e74698862d0a6a500c0fb834d139a017c177903500f20fba02fc0010ec9016e33c8677064e0e92021c0bb00ae184c6ce86cb21ed00ee4db89db0065003633c8677087218ec31e8021002600042368043013e09341d2800d27fa1104309806104da40b414283450332286c09194030512029449484c11d0e127c4ef400d8c7618f40108013008619e433b8439000200341048a0d0dea33ba006c43908da18ec31e8021002619e433b800d0e82115c28985e10d26434c506400d8042004c31e863b00022114021843908da02ec126809f0cf219dc1d28051141a061c09d818104aa016c2298363025e050c295801d0076096c4a3800d016a4f8405589c880b7000421c80bb08da008450681810276061c01a80570c7618f40098043013e19e433b92f9148a016c08d912f0ee20ac41f781fe8087008421c8af8800728b42f988d7047a000c0098043023a270417940038c8a10e402f80030be600043b584b900de246c11a808d016e02ea037c05f02820004453405f8be610b4000802100321dac02984b90f820e5c08980ba8023006404940038a5210b4001801900a610e4053400380023a1c17a851f0086000c2f9842d1b461dac02984b90036044c04d8be709c6004c008805f0259000e29480011d0e149417a851f004200c405384b90232013c0018021000200c40538001087201ba053c0010a4a013c743810d048a12d405a409f80022ffa04dc7c1072d025e4908c98812309ac4ad40898072099a03bc9d3006501ce9a3867080df04ec2168053114e02ec005c00b043d01b6000801680d3047409880508007000c21c820280a7014c01440638316249a029c52900930004031402d820e097a014cff700023e2c036801d00523ccc0008239005a3fe42f88016805b00040b64029800200b4281802d0dae00047c58bdf1d7600a47e082730a420c9c7f885270d5a35f486a804900a63d9411d82ad01e61b241df8d4f03a1014e16782f917860b6c20287e10fe60da2024c0291f820c9c2938ff50a423fc42f880011f1609cc5ef8ebb065a40a47b28bc305f20cbc20a8f0102ee0c3411b90bb018a4fec7f482310ab2347c5b481d3116d00b600e80011f1601b47fb4029805a39340148ff900022f7c75d829313fa012425186450042014c59d8715021e3fd2024cbdf1d7600047c583031fee0a4c57587b910de00a44fe802d1c9a3fe402484c701223fd2024c64500a62cb2016c04917be3aec0148ff912121eec3c687b320ca00b4149864514ba128c0d992ef1fea12f47f484270ca22c5a024cbdf1d7600a47fc89090f6a414c000866b1fee27f42d9402980023e2c5ef8ebb06060a4c7fb81bd15d61ecc3da905d20a600a4726804921b616e4034866b0c3601b63748ff280d32f7c75d82930052393402480011f160c0c7fb8aeb0f66417486d862505023fa401387bb0f1a17c431f85b5094606cc7fa4049871a0e3c6098f6480532f7c75d829300023e2c18180a700d22f7c75d8ddf005200047c58ff715d61ed482987bb0f061ecc0de822d1fe611dc374817301664f7c485819100da0574326804900e501a65ef8ebb00023e2c1818ff705262bac3d9905d03363fa461e90d11eca0e3460940638a06072202fc12b0c0e482c12182870655016e023801301da026c21f40518a0625c40188a84802f18bc5ff89e4801f005c007807e807f3e2c7c98e9b11923bba00dc0bb000301dc000803f01120b3400d82c70566105c2d28d2b0582031a00dc03f000202241668411013e44a400d82c8807f00fc0008644807f00fc028805b0986131400080412252006c04482cd08220b1c930894d14a62af449b8c2304f2056a02dc001008202244a682c724c22af43288c231162109c053847911690146028803f14a5014601f80010036022489482cd08220b1c02884e3087e130425e8279116647fa028c00100821124044894d157a1d642fc400180be01440b886d705ea016c894866b0036018c03480011bd23b24412901480d302241178aba80c7017c02886790112004c0f4405180be006c02d805122520074031837d000201bc208836d012e01a46a54097803a27641be800105ea3b1c358810d0d1e1314491406f8036016c00e806306fa000402f8051172225a403490130e2a0c744ec4069807e4d7a031c32300bf006c33b80510cf244a403b806307164d7c2088a79074a017a031c051003619dc33c912902f2018c4e28c0f07020af4034406380a201dc00d86770cd61a6c1cf86ff134a29e45638217024e14e45558063116501a633582a106ea018c15380af0349016e292831914a6006c5ed808900a2149418c810f225219ac49b805b057a4944034806326be17da034ca1f06f60db412c405b8afa016a031c37b00f1016e1a9938480a301dc028401b80ee006a01fc4390631006e0448a39003602f424580b90cb6022402d8087098212e431e863b2252004c33c8063054200fc1518d5b01da498483586b7018a0e045ac92a904ca117c0b2923d00d23c2c0ad4063817a006c2458a53097a130405c912908220af489780dc807f19e4044801306a60a841c58389007e10fc872814716e635fa02dc0bd003612f4037403fa4c218f431d865b11f235a4132833d0e42) (ReplayFast.packedGroup 6 0x4e5c08380210a0635f432281d10b4a025a004c00700ca35f40d58008801714a42818007800e011c007800527364e5c005801b003e087c15d82fd21e2041c010827114a6041400c401f8216087c002804720e200dc16c82c30c9206ac99984db0e5e15bc0d780228037002c0028047004201dc5618047000a220415d801d14a629ac563802b04e1002e003821f008e0a849308057006a01fa003c00b00ca001a00cce3501a20892005c065001600260038009000a0fcc083810b007228b4023800f2736157403f8a5301120d5c00d801f034e04540fa801d056e0b4a004c007145a006406881a103f2294a003c0190002001c00480471ba609c4888801f0c290026002810707e60024529801f23ca006a00fca53003e011c19a911105760f7c013401b81a24e7a004c005020e0092003c009003600140838007004b294c8f28356800f00941da800506de0bd400f8a53000e0aec0f6802794d62a7460e8ac6800f128c00f800515561d6c02389a5042a40cc40187cf14a600a498f8021020e001c017935100e60a6c325864f04e61e6462a80cb06ce0daa012c3b50042001408380070052011c5298abb134a02c425b89f707ca0f8c5558a9d158e0854a06401b8052002400d801914a5006e00d8dd905ea077498f8dbb01a2371c14b91250029006e010894905ea4c7c1928dba8013002400d8047004a006423e80011ba5009600c84111ba6105415d801f008e294c5358881007a371c13a8a9d0b0e2b1c12589f68013006c02380088037006c002810720e20d5c529401f80420102001c00d0005005e1cc90930732048200ac00d000f0094733801f002a37ec00380271b5a005c02680851cae1eec6ce878303f6382a013c0251cce00546fd8027060e0c2471780631c7d009e00a8dfb00a643ec7324025802a00940008e2f1cca007c029842d004e30242e886452326128c7058b051cc100966d68031003e00940258d9d1c15009602980151bf617bc2168027000e01f4035401f803e00c4151801f1cae0094029842d006a01542368082804b382c0298015004a37ea00fc001017600047178e6100ae399437480350106007403f80051afa1dbc0da81870302007c15780ac8063014c2168e57002a37ec01380071b5a34cc3c288171915009667881850f85005612787671cce00548948e2f1cca0354029401585ea44ca003ce65000e398400a86e10ece399a00ac053000e37ec2f7842d004e0004717836525ed001e7308017000e399c3b381731b5a05bc029842d0029001e0b78053085a000471781731b5a001c00ac027024a382c0f58e64800f000471781731b5a05bc0658e0b1c5e014c00a8e3f060a001c71183150141005e0008e2e80231914006c025001a008400b80310022004c323807512a100c601280110855009600b80211472004433b84e50042004c303800103b5005e33c8017004a004432d84e503fa07bc9308021002601d48f180310c7a121c02c800111f2197c34a91091bde0e12018c0250022196c00b84e501d649846124017800206340008011004a196c27281fd0042004c03a91e3099619ac00b84a30c7a003425c84c1069e00a4013803f00660bd45ff8496802f009400b80010022196c27280eb01ce07bc0fb8021002601d48f1866b0c8e07842f880bb0052009c01d8035040e2a3c018803308da01a424840178cb6008400080170175009600880490b522f7c01281790042004c00080490be201b400886d7178a2ffc31d862d00364b2c0218027005219ac02d8ecb1d861294626405b8052360406485b28087009c0148b1f163a2c84256831f094a112c4de4025809200442d48ac70002006c02486790cee0e9401280650d36051c010937902f6443c8b092df113a2e1c15f896a804b008415e9295004a0f7c2cb8090807738bc72b8e651bf603947334033a63e3b2c98f8c4d1d85005e9f38c9a8023004401d800d00024c0c00b846900ae02ea00bc001017600ec33b8070802300ec2288001178a003400b802100861abc0a3813b22660d6c0a584e7014622a40ec8c9100660f2c00891c8808700ec0068451002e0084021805b0be6283202dc03b08a2005c00680430042033422c8001178a32dc0ab805b06b6052c27380a31922096c43a8175053229cc685405b82920202021c001178a00840ff814122660d6c0338c9109ce052a01dc021000200ec05d40178042000405d801700be00ea00bc0010176008400b803b806a4eaa00bc00101760b5c0108a0d00760d7402d8413001a4c0c58c8043002e000405d805723ca0084009805d011611a202ed195017601ec16b90c702c2434c1db851b055a04ec02e867b009e2544172403b800202ec16b802115f21cd400080bb001a4c0c58c8043002e140c33c867705ae015c010806108a2500c1d981fd01ce0d24851803b00f62a3a01dc03b1386468c43340618e6a02ec16b805708d214fc506801300f615ec09d86b880b7003400080bb05ae015c0108013054214d402d835d0f12283421283f1054202ec009807b12660bdc57d405b8542000405d8b990746016c506893315f5016e15080010176045c1f840438cf219dc00080bb00ae008430990f70882010c02f82e112c6195c02d81230a7e04a418040438176184c87b8013114e447c021405f801a073a02dc613000202ec87b805712c6)) (q (ReplayFast.packedGroup 4 0x3411e4009801a00043bf815f044e01ec08e800f0ffe2cac005823d05e1001e00080058176001409d801d001a08f400491e500020fc41f7802b053a001c156801526f6014200ac009003a005c00a83ef002245d4101400780120074006823d07e20fbc2098001006a001c01484fb15f601540114007802e0054004801d001a08f41f883ef00560a7420991e500024dec02889711af20bb40dd8027000d005e00a8009003a003411e83f107de00ac14e8415082647940008a5300662a140278017012a35e41ce82ad16560b9c016803500324dec0f8401580120074006823d07e20fbc015829d0022131c25e8021002900ae00680010a062cbc1748c09055a1c340fb86a7001d0076006801d006e0504015403782de0012010c4e3001d00760048001003a0c9c4b8401d80120c9c00085030039007e006800e8013003400480010206007a00ac00d0002140c9bd801512e20082019c6631662407c372901a80630034004402180422c92003c9bb01f1000e0038002805f001c57c402b800e075a005c00b011d00a60058606804f002c04e402580160262011c00b13ad008600387cc803f001c453401b800e2a0200cc00b125d004e003888e801f001c163400b800e004a002c005010d00261668007800202ec002c3f3000e0014004800b008e) (q (ReplayFast.packedGroup 2 0x4794028801323ca0014004800100a200449df917909c612f4001800d01b500160068031000a30241748415053a0ec42d2862d165e1b1c0038529003e1ea497c4005800200142948031001a00442f88001053a169411e876117e6106c0f7802525f10026004811d00160bba004c00700620024006801a8017) (ReplayFast.packedGroup 1 0x200440038439005d000600f800700160014004800108ee000c0228050801700140008009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35050 : (runProg 6 (evenMask 217) (s35050,get4 s35050 0) p35050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h48 h74 h84 h86 h88 h104 h106 h108 h116 h118 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7762 u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z5071 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5994,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6914 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z189,Z3848,Z189,Z189⟩,⟨Z1048,(R (R Z5230 u20 20) u84 84),Z1048,Z1048⟩,⟨Z1893,(R Z6224 u116 116),Z1893,Z1893⟩,⟨(R u49 Z2921 49),(R Z7199 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4247 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1297,(R Z5341 u86 86),Z1297,Z1297⟩,⟨Z2096,Z6450,Z2096,Z2096⟩,⟨(R u63 Z3127 63),(R Z7355 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u74 Z593 74),Z4873,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1441 u84 84),(R Z5679 u126 126),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u48 Z2351 48),(R Z6640 u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3355,(R Z7638 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R Z5128 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6044,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6960,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5250 u20 20) u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1923,(R Z6266 u104 104),Z1923,Z1923⟩,⟨(R Z2986 u42 42),Z7234,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u74 Z1328 74),(R (R Z5376 u36 36) u86 86),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6496,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u63 Z3232 63),Z7433,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4925 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R Z5762 u36 36),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6706 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,Z7663,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3719,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z885 u20 20),Z5170,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1753 106),(R Z6082 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6986,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨Z286,Z4026,Z286,Z286⟩,⟨(R u88 Z1228 88),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u118 Z1960 118),Z6308,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u63 Z3037 63),Z7256,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R (R Z4751 u20 20) u84 84),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1377,(R Z5464 u36 36),Z1377,Z1377⟩,⟨Z2230,(R Z6542 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3259 127),(R Z7470 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4947 u86 86),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1506,Z5802,Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6760,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z7690 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z943,(R (R (R (R Z5207 u20 20) u84 84) u86 86) u126 126),Z943,Z943⟩,⟨Z1812,Z6192,Z1812,Z1812⟩,⟨(R u127 Z2847 127),(R (R Z7017 u104 104) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1264,(R (R Z5305 u20 20) u84 84),Z1264,Z1264⟩,⟨(R Z2025 u104 104),Z6404,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3085,Z7296,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z545 79),Z4815,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1406,Z5561,Z1406,Z1406⟩,⟨(R Z2318 u47 47),Z6588,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3297 127),Z7584,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5034,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1529,(R Z5942 u116 116),Z1529,Z1529⟩,⟨(R u113 Z2540 113),Z6842,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3555,(R Z7726 u108 108),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7799 u104 104),(R u1 Z9 1)⟩,⟨Z758,(R Z5077 u86 86),Z758,Z758⟩,⟨(R Z1628 u24 24),Z6008,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6921,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3860,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1070 u86 86),(R (R Z5235 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1900,Z6236,Z1900,Z1900⟩,⟨(R u113 Z2943 113),(R Z7220 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4270 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1306,(R (R Z5353 u36 36) u86 86),Z1306,Z1306⟩,⟨(R u106 Z2110 106),Z6460,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3163 127),Z7411,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u74 Z603 74),Z4881,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1445 u84 84),(R Z5711 u36 36),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2358,(R Z6656 u108 108),Z2358,Z2358⟩,⟨Z3373,Z7644,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z792 79),(R Z5138 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6056,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6972,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z258,Z3884,Z258,Z258⟩,⟨(R Z1153 u24 24),(R (R (R Z5257 u20 20) u84 84) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1928,(R Z6276 u108 108),Z1928,Z1928⟩,⟨(R Z2990 u42 42),Z7239,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4568 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u74 Z1334 74),(R Z5382 u86 86),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6508 u104 104),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7437 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4929 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,(R (R Z5767 u36 36) u126 126),Z1493,Z1493⟩,⟨(R u48 Z2471 48),Z6720,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3460,(R Z7669 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z889,(R (R (R Z5193 u20 20) u84 84) u86 86),Z889,Z889⟩,⟨Z1765,(R Z6090 u116 116),Z1765,Z1765⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6991,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z295,Z4070,Z295,Z295⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5277 u20 20) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z1972 u104 104),Z6316,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3051 127),(R Z7274 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R (R Z4771 u20 20) u84 84),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R Z6552 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3264,Z7567,Z3264,Z3264⟩⟩,⟨⟨Z706,Z4973,Z706,Z706⟩,⟨Z1510,(R Z5810 u126 126),Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6789,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,(R Z7694 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3797,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z964 u84 84),(R (R Z5211 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,Z6200,Z1817,Z1817⟩,⟨Z2855,(R (R Z7028 u108 108) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4202 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R (R (R Z5312 u20 20) u84 84) u126 126),Z1274,Z1274⟩,⟨(R u48 Z2032 48),Z6412,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3091,Z7332,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),Z4823,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1416 u20 20),(R Z5580 u126 126),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2330,(R Z6602 u104 104),Z2330,Z2330⟩,⟨Z3319,Z7596,Z3319,Z3319⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5049,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5964,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2545 49),(R Z6865 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3561,(R Z7741 u104 104),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z5087 u86 86) u126 126),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u88 Z1643 88),(R Z6018 u116 116),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2635 113),Z6934,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z5239 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1911,Z6248,Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z7226,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4310 u86 86) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u74 Z1320 74),(R (R Z5362 u86 86) u126 126),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 Z2116 106),(R Z6474 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3175 u126 126),Z7423,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z618,(R (R Z4904 u20 20) u84 84),Z618,Z618⟩,⟨Z1456,(R Z5724 u126 126),Z1456,Z1456⟩,⟨Z2368,(R Z6674 u108 108),Z2368,Z2368⟩,⟨Z3392,Z7651,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5148 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6066,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6977 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z267,Z3978,Z267,Z267⟩,⟨(R u88 Z1159 88),(R (R Z5262 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1935,(R Z6284 u116 116),Z1935,Z1935⟩,⟨(R u106 Z3001 106),(R Z7243 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u74 Z491 74),Z4704,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1361,(R Z5391 u86 86),Z1361,Z1361⟩,⟨Z2192,Z6520,Z2192,Z2192⟩,⟨(R u127 Z3251 127),Z7443,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R (R Z4935 u20 20) u84 84),Z671,Z671⟩,⟨Z1497,(R (R Z5778 u36 36) u126 126),Z1497,Z1497⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6727,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3467,(R Z7675 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z914 u84 84),(R (R (R Z5197 u20 20) u84 84) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1796,Z6172,Z1796,Z1796⟩,⟨(R u63 Z2814 63),Z6997,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4126 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1236,(R (R Z5283 u20 20) u84 84),Z1236,Z1236⟩,⟨Z1989,Z6328,Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R Z7280 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4776 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,(R Z5541 u126 126),Z1393,Z1393⟩,⟨(R u48 Z2249 48),(R Z6560 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3268 63),(R Z7571 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z711,(R Z5013 u36 36),Z711,Z711⟩,⟨Z1514,Z5830,Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z6818,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3531,Z7708,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z172,Z3826,Z172,Z172⟩,⟨Z969,(R (R (R Z5221 u20 20) u84 84) u126 126),Z969,Z969⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6208 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2882 u24 24) u54 54),Z7177,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z353,(R (R (R Z4215 u20 20) u36 36) u84 84),Z353,Z353⟩,⟨Z1286,(R Z5327 u86 86),Z1286,Z1286⟩,⟨Z2040,(R Z6422 u104 104),Z2040,Z2040⟩,⟨Z3110,(R Z7338 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z574,Z4857,Z574,Z574⟩,⟨Z1424,(R Z5653 u36 36),Z1424,Z1424⟩,⟨Z2341,(R Z6612 u108 108),Z2341,Z2341⟩,⟨Z3326,(R Z7617 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5059 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5972,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6904,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3579,(R Z7748 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7831 u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),Z5110,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u88 Z1650 88),Z6036,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2668 u36 36),(R Z6941 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R (R (R Z5246 u20 20) u84 84) u126 126),Z1093,Z1093⟩,⟨Z1918,Z6256,Z1918,Z1918⟩,⟨Z2961,Z7230,Z2961,Z2961⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4482,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1324 74),(R Z5371 u86 86),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R u106 Z2168 106),(R Z6484 u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3199 u54 54),(R Z7427 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1478,(R Z5756 u36 36),Z1478,Z1478⟩,⟨(R u106 Z2392 106),(R Z6686 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3432,(R Z7657 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5160,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z1749 106),(R Z6074 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2745 113),Z6982,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3998,Z275,Z275⟩,⟨Z1181,(R (R (R Z5267 u20 20) u84 84) u126 126),Z1181,Z1181⟩,⟨(R u118 Z1956 118),Z6300,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z3013 u126 126),Z7249,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u74 Z497 74),Z4740,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1370,(R (R Z5411 u86 86) u126 126),Z1370,Z1370⟩,⟨(R Z2211 u47 47),Z6534,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3255 127),Z7464,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4940 u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1502,(R (R Z5788 u36 36) u126 126),Z1502,Z1502⟩,⟨(R u49 Z2514 49),Z6754,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z7682 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,(R (R (R Z5202 u20 20) u84 84) u86 86),Z935,Z935⟩,⟨Z1800,Z6184,Z1800,Z1800⟩,⟨(R u127 Z2837 127),(R Z7009 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4170,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1257,(R (R Z5300 u20 20) u84 84),Z1257,Z1257⟩,⟨(R Z2002 u47 47),(R Z6338 u116 116),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3073,(R Z7286 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4783 u20 20) u84 84) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5550 u36 36) u126 126),Z1398,Z1398⟩,⟨Z2300,(R Z6574 u104 104),Z2300,Z2300⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7577,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z717,(R (R Z5020 u36 36) u126 126),Z717,Z717⟩,⟨Z1518,(R Z5872 u126 126),Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R Z6832 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,(R (R Z7715 u104 104) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z180,Z3832,Z180,Z180⟩,⟨Z1027,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1027,Z1027⟩,⟨Z1871,(R Z6216 u108 108),Z1871,Z1871⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7192,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z366,(R (R Z4230 u20 20) u84 84),Z366,Z366⟩,⟨Z1290,(R Z5334 u86 86),Z1290,Z1290⟩,⟨(R u48 Z2050 48),Z6436,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7343,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4865 u36 36),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1432,(R Z5662 u126 126),Z1432,Z1432⟩,⟨Z2345,Z6628,Z2345,Z2345⟩,⟨Z3335,(R Z7631 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5064 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5986,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6909,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3594,(R Z7753 u104 104),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7767 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5072 u20 20) u84 84) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5996,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6916,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3849,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,(R (R Z5232 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1894,Z6230,Z1894,Z1894⟩,⟨(R u49 Z2930 49),Z7201,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4250 u20 20) u84 84) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1299,(R (R Z5342 u36 36) u86 86),Z1299,Z1299⟩,⟨(R Z2104 u42 42),Z6452,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7357 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 Z594 74),Z4874,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1442 u84 84),(R Z5701 u126 126),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u48 Z2352 48),(R (R Z6642 u104 104) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3357,(R Z7640 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z5135,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6964 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5253 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1924,(R Z6268 u104 104),Z1924,Z1924⟩,⟨Z2987,(R Z7235 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),Z4542,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1330 74),(R (R Z5379 u36 36) u86 86),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u106 Z2179 106),Z6498,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3234 63),Z7434,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4926 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,(R Z5763 u36 36),Z1483,Z1483⟩,⟨(R u48 Z2465 48),(R Z6708 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3455,(R Z7664 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3722,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z886 u20 20),Z5185,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u106 Z1755 106),(R Z6084 u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6987 u108 108),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z288,Z4030,Z288,Z288⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5274 u20 20) u36 36) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u118 Z1967 118),Z6310,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z3045 127),(R Z7258 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4758 u36 36),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1381,(R Z5465 u36 36),Z1381,Z1381⟩,⟨Z2235,(R Z6544 u104 104),Z2235,Z2235⟩,⟨(R u127 Z3260 127),(R (R Z7471 u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4950 u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1507,Z5804,Z1507,Z1507⟩,⟨(R u49 Z2521 49),Z6763,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3505,Z7691,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z960,(R (R Z5208 u20 20) u84 84),Z960,Z960⟩,⟨Z1813,Z6194,Z1813,Z1813⟩,⟨(R u127 Z2849 127),(R Z7018 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1265,(R (R (R Z5306 u20 20) u84 84) u126 126),Z1265,Z1265⟩,⟨(R Z2027 u104 104),Z6406,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3086,Z7299,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4816 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,Z5564,Z1407,Z1407⟩,⟨(R Z2319 u47 47),(R Z6590 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3299 127),Z7587,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5042,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1532,Z5954,Z1532,Z1532⟩,⟨Z2541,(R Z6843 u108 108),Z2541,Z2541⟩,⟨Z3557,(R Z7727 u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7800 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z5078 u36 36) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,(R Z6010 u108 108),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6925 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R Z1071 u86 86),(R (R Z5236 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1901,Z6242,Z1901,Z1901⟩,⟨(R u113 Z2946 113),(R Z7222 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4275 u36 36) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1315,(R Z5354 u86 86),Z1315,Z1315⟩,⟨(R u106 Z2112 106),Z6464,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3164 127),Z7412,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u74 Z605 74),Z4891,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1446 u84 84),(R (R Z5716 u36 36) u126 126),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u48 Z2362 48),Z6660,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z7645 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z5140,Z811,Z811⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6058,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6973,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨(R Z1154 u24 24),(R (R (R Z5258 u20 20) u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1929,Z6278,Z1929,Z1929⟩,⟨(R Z2991 u42 42),Z7240,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4578 u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1336,(R Z5387 u86 86),Z1336,Z1336⟩,⟨(R (R u106 Z2183 106) u108 108),Z6512,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3248 127),(R Z7439 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4931 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R Z5774 u36 36),Z1494,Z1494⟩,⟨(R u48 Z2472 48),Z6721,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3462,(R (R Z7670 u104 104) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5194 u20 20) u84 84) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1782,(R Z6092 u116 116),Z1782,Z1782⟩,⟨Z2806,Z6993,Z2806,Z2806⟩⟩,⟨⟨(R Z296 u86 86),Z4078,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5279 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1977,Z6320,Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R (R Z7275 u104 104) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4773 u20 20) u84 84),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1389,(R Z5531 u126 126),Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z6554,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3265 63),Z7568,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u74 Z708 74),Z5003,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1511,Z5823,Z1511,Z1511⟩,⟨(R u113 Z2527 113),Z6808,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,Z7696,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3799,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z965 u84 84),(R (R (R Z5212 u20 20) u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1848,Z6202,Z1848,Z1848⟩,⟨Z2859,(R Z7035 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4206 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,(R Z5313 u86 86),Z1282,Z1282⟩,⟨Z2033,Z6414,Z2033,Z2033⟩,⟨Z3094,Z7333,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),(R Z4849 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1420 u20 20),(R Z5611 u36 36),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2331,(R Z6604 u104 104),Z2331,Z2331⟩,⟨Z3320,Z7604,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R Z5050 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1549 u126 126),Z5966,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u49 Z2549 49),Z6873,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R Z7743 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R (R Z7826 u104 104) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z5089,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u88 Z1646 88),(R Z6020 u116 116),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2636 113),Z6936,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1081,(R (R Z5241 u20 20) u84 84),Z1081,Z1081⟩,⟨Z1912,Z6250,Z1912,Z1912⟩,⟨(R u113 Z2955 113),Z7227,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4390,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1321,(R (R Z5363 u36 36) u86 86),Z1321,Z1321⟩,⟨Z2125,(R Z6476 u108 108),Z2125,Z2125⟩,⟨Z3184,Z7424,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z621 15),Z4910,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,(R Z5731 u126 126),Z1469,Z1469⟩,⟨(R u106 Z2379 106),(R Z6676 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3395,(R Z7653 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5152 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1735 u36 36),Z6068,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2739 113),Z6978,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z269,(R (R Z3982 u20 20) u84 84),Z269,Z269⟩,⟨(R u88 Z1161 88),(R (R Z5263 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1937,Z6290,Z1937,Z1937⟩,⟨(R u106 Z3005 106),Z7244,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4706 u126 126),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1364,(R Z5394 u86 86),Z1364,Z1364⟩,⟨Z2193,(R Z6522 u116 116),Z2193,Z2193⟩,⟨(R u127 Z3252 127),(R Z7446 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R (R (R Z4936 u20 20) u84 84) u126 126),Z691,Z691⟩,⟨Z1499,(R Z5781 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6749,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R Z7678 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z915 u86 86),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1797,Z6174,Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R Z6998 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨Z1238,(R (R (R Z5284 u20 20) u84 84) u126 126),Z1238,Z1238⟩,⟨Z1990,(R Z6330 u108 108),Z1990,Z1990⟩,⟨(R u127 Z3063 127),Z7282,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4778 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1394,(R Z5543 u36 36),Z1394,Z1394⟩,⟨Z2252,Z6566,Z2252,Z2252⟩,⟨(R u63 Z3269 63),(R Z7573 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u74 Z714 74),(R Z5015 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1515,Z5855,Z1515,Z1515⟩,⟨(R u113 Z2531 113),(R Z6822 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3533,(R Z7712 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z174,Z3829,Z174,Z174⟩,⟨Z1023,(R (R Z5222 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R Z1868 u108 108) u116 116),Z6210,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7183 u108 108),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z354,(R (R (R Z4216 u20 20) u36 36) u84 84),Z354,Z354⟩,⟨Z1287,(R Z5328 u86 86),Z1287,Z1287⟩,⟨(R u48 Z2044 48),Z6428,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7339,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z585,(R Z4859 u36 36),Z585,Z585⟩,⟨Z1426,Z5654,Z1426,Z1426⟩,⟨Z2342,Z6616,Z2342,Z2342⟩,⟨Z3327,Z7622,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5061 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6905,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3582,(R (R Z7749 u104 104) u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z7843 u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5114 u126 126),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1655,Z6038,Z1655,Z1655⟩,⟨(R Z2669 u20 20),Z6942,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5247 u20 20) u84 84),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1919,Z6260,Z1919,Z1919⟩,⟨Z2965,(R Z7231 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4494,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1325,(R (R Z5372 u86 86) u126 126),Z1325,Z1325⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6490,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3200,(R Z7429 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4922 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R Z5758 u36 36),Z1479,Z1479⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z6688 u108 108),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3434,Z7659,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3703,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5163,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1750,(R Z6076 u104 104),Z1750,Z1750⟩,⟨(R u118 Z2782 118),Z6983,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z277,Z4002,Z277,Z277⟩,⟨(R u88 Z1216 88),(R (R (R Z5268 u20 20) u36 36) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1957,Z6302,Z1957,Z1957⟩,⟨Z3018,(R Z7250 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z4741 u36 36),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1371,(R (R Z5417 u86 86) u126 126),Z1371,Z1371⟩,⟨(R Z2212 u47 47),Z6536,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3256 127),(R Z7465 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4941 u86 86),Z695,Z695⟩,⟨Z1503,Z5790,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R Z6757 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,Z7684,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z939 u20 20),(R (R (R Z5203 u20 20) u84 84) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1808,Z6186,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z7011 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4178,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R (R Z5301 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2015,(R Z6340 u116 116),Z2015,Z2015⟩,⟨Z3080,Z7289,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4789 u36 36) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1400,Z5554,Z1400,Z1400⟩,⟨Z2303,(R Z6576 u104 104),Z2303,Z2303⟩,⟨(R u63 Z3273 63),(R Z7581 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z721,Z5023,Z721,Z721⟩,⟨Z1519,Z5886,Z1519,Z1519⟩,⟨(R u113 Z2536 113),(R Z6834 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3542,(R Z7717 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z182,Z3842,Z182,Z182⟩,⟨Z1038,(R (R Z5226 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1873,Z6218,Z1873,Z1873⟩,⟨Z2912,(R Z7195 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4234 u20 20) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1292,(R Z5335 u86 86),Z1292,Z1292⟩,⟨(R Z2053 u36 36),(R Z6440 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7348 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4866 u36 36),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1433,(R Z5663 u36 36),Z1433,Z1433⟩,⟨Z2347,(R Z6632 u104 104),Z2347,Z2347⟩,⟨Z3341,Z7633,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5067 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5988,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6910 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3595,(R Z7754 u108 108),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7769 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z5074 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1606,(R Z6002 u104 104),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6917,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3854,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1063,(R (R Z5233 u20 20) u84 84),Z1063,Z1063⟩,⟨Z1896,Z6232,Z1896,Z1896⟩,⟨(R u49 Z2932 49),Z7215,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4259 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1301,(R Z5350 u86 86),Z1301,Z1301⟩,⟨(R Z2107 u42 42),Z6454,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z7378 u104 104) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨Z1443,(R Z5708 u36 36),Z1443,Z1443⟩,⟨Z2356,(R (R Z6644 u104 104) u116 116),Z2356,Z2356⟩,⟨Z3359,Z7642,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u79 Z789 79),Z5136,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6970,Z2700,Z2700⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1142,(R (R Z5255 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1925,Z6272,Z1925,Z1925⟩,⟨(R Z2988 u42 42),Z7237,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4550 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u74 Z1331 74),(R (R Z5380 u36 36) u86 86),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6500,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3237 63),Z7435,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4927 u20 20) u36 36) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z5765 u36 36),Z1490,Z1490⟩,⟨(R u48 Z2466 48),Z6714,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,Z7666,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R Z5186 u126 126),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1756 106),Z6086,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6988,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z291,(R Z4046 u126 126),Z291,Z291⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5275 u20 20) u36 36) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u118 Z1969 118),Z6312,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z3049 127),(R Z7265 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1382,Z5509,Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z6546,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7473 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4951 u86 86) u126 126),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1508,Z5805,Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z6782,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7692 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z961,(R (R Z5209 u20 20) u84 84),Z961,Z961⟩,⟨Z1814,Z6196,Z1814,Z1814⟩,⟨(R u127 Z2850 127),(R (R Z7019 u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4194 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1267,(R (R Z5310 u20 20) u84 84),Z1267,Z1267⟩,⟨(R Z2028 u104 104),Z6408,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3087,Z7320,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),Z4817,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z5565 u126 126),Z1410,Z1410⟩,⟨Z2326,(R Z6592 u116 116),Z2326,Z2326⟩,⟨Z3317,(R Z7590 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z5044,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1538,Z5956,Z1538,Z1538⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3559,Z7729,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7819 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z5085 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),(R Z6012 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6927 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5237 u20 20) u36 36) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1905,Z6244,Z1905,Z1905⟩,⟨(R u113 Z2947 113),Z7223,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4282 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1316,(R Z5360 u86 86),Z1316,Z1316⟩,⟨(R u106 Z2113 106),Z6472,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3165 127),(R Z7416 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z608,Z4892,Z608,Z608⟩,⟨Z1447,Z5717,Z1447,Z1447⟩,⟨(R u48 Z2363 48),(R Z6664 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,(R Z7647 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5146,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6974,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,⟨(R u88 Z1156 88),(R (R Z5259 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1931,Z6280,Z1931,Z1931⟩,⟨(R u106 Z2994 106),(R Z7241 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4582 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1341,(R Z5388 u86 86),Z1341,Z1341⟩,⟨Z2189,(R Z6514 u108 108),Z2189,Z2189⟩,⟨(R u127 Z3249 127),Z7440,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4932 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R Z5776 u36 36),Z1495,Z1495⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6724 u104 104),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3463,(R Z7672 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5195 u20 20) u84 84) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1788 u36 36),Z6100,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6994 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4116,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5280 u20 20) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1978,(R Z6322 u104 104),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R Z7277 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R (R (R Z4774 u20 20) u36 36) u84 84),Z512,Z512⟩,⟨Z1390,(R Z5532 u36 36),Z1390,Z1390⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,⟨(R u63 Z3266 63),Z7569,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u74 Z709 74),Z5006,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1512,Z5825,Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z6812,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R Z7700 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3800,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z966 u84 84),(R (R Z5219 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6204,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2876,Z7173,Z2876,Z2876⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4210 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,(R Z5314 u86 86),Z1283,Z1283⟩,⟨(R u48 Z2038 48),Z6416,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3096,Z7334,Z3096,Z3096⟩⟩,⟨⟨Z562,Z4850,Z562,Z562⟩,⟨Z1421,Z5620,Z1421,Z1421⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,⟨Z3324,Z7611,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5968,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2550 49),(R Z6874 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,Z7744,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R (R Z7827 u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z5104,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u88 Z1647 88),Z6028,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2645 u116 116),Z6938,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1082,(R (R Z5244 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1913,Z6252,Z1913,Z1913⟩,⟨(R u113 Z2956 113),Z7228,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4418 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u74 Z1322 74),(R Z5368 u86 86),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2135,Z6480,Z2135,Z2135⟩,⟨Z3196,Z7425,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z4911 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R Z5753 u36 36),Z1470,Z1470⟩,⟨(R u106 Z2381 106),(R (R Z6678 u108 108) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3397,(R Z7655 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3691,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5155 u36 36),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6070,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6979 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z270,(R Z3986 u86 86),Z270,Z270⟩,⟨(R u88 Z1162 88),(R (R Z5265 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1939,Z6292,Z1939,Z1939⟩,⟨Z3006,(R Z7245 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z4734 u20 20) u84 84),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1366,(R Z5395 u86 86),Z1366,Z1366⟩,⟨Z2197,(R Z6524 u116 116),Z2197,Z2197⟩,⟨(R u127 Z3253 127),(R Z7461 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4938 u86 86),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1500,(R (R Z5782 u36 36) u126 126),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6751,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R (R Z7679 u108 108) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z917,(R (R (R Z5199 u20 20) u84 84) u86 86),Z917,Z917⟩,⟨Z1798,Z6176,Z1798,Z1798⟩,⟨(R u63 Z2826 63),Z7000,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4146,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1239,(R (R Z5289 u20 20) u84 84),Z1239,Z1239⟩,⟨Z1993,(R Z6332 u108 108),Z1993,Z1993⟩,⟨Z3068,(R Z7283 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4781 u20 20) u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1395,(R Z5546 u36 36),Z1395,Z1395⟩,⟨(R u48 Z2261 48),Z6568,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7574,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u74 Z715 74),(R Z5018 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1516,(R Z5856 u126 126),Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R Z6824 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R (R Z7713 u104 104) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z176,Z3830,Z176,Z176⟩,⟨Z1025,(R (R Z5223 u20 20) u84 84),Z1025,Z1025⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6212,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2885 u24 24) u54 54),Z7190,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z357,(R (R Z4218 u20 20) u84 84),Z357,Z357⟩,⟨Z1288,(R Z5329 u86 86),Z1288,Z1288⟩,⟨(R u48 Z2045 48),(R Z6430 u108 108),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3119 u116 116),(R Z7340 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4860 u36 36),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1427,Z5655,Z1427,Z1427⟩,⟨Z2343,(R Z6618 u116 116),Z2343,Z2343⟩,⟨Z3328,(R Z7626 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5062 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5982,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6906,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3589,(R Z7750 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7845 u108 108),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5117 u36 36),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6040,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6943 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R (R Z5248 u20 20) u36 36) u84 84),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1920,Z6262,Z1920,Z1920⟩,⟨Z2976,Z7232,Z2976,Z2976⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4510 u126 126),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1326 74),(R (R Z5373 u36 36) u86 86),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 Z2170 106),Z6492,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3201 u54 54),Z7430,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4923 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R Z5759 u36 36),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6692 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R Z7660 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z5164 u126 126),Z864,Z864⟩,⟨Z1751,Z6078,Z1751,Z1751⟩,⟨(R u118 Z2791 118),Z6984,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z282,Z4006,Z282,Z282⟩,⟨(R u88 Z1217 88),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u118 Z1958 118),Z6304,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z3024 63),(R Z7252 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u74 Z499 74),Z4745,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1375,Z5418,Z1375,Z1375⟩,⟨(R Z2214 u47 47),Z6538,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3257 127),Z7467,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4942 u36 36) u86 86),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1504,Z5793,Z1504,Z1504⟩,⟨(R u49 Z2516 49),Z6758,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3496,(R Z7686 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5205 u20 20) u84 84) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1809,Z6188,Z1809,Z1809⟩,⟨(R u127 Z2841 127),Z7012,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4186 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R (R (R Z5302 u20 20) u84 84) u126 126),Z1260,Z1260⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨Z3082,(R Z7291 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z543 79),(R Z4790 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1401,Z5556,Z1401,Z1401⟩,⟨Z2304,Z6580,Z2304,Z2304⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7582,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5027,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1520,Z5890,Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z6835,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3543,(R Z7723 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z185,Z3843,Z185,Z185⟩,⟨Z1044,(R (R Z5227 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1885,Z6220,Z1885,Z1885⟩,⟨(R u49 Z2914 49),(R Z7197 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z375,(R (R Z4242 u20 20) u84 84),Z375,Z375⟩,⟨Z1293,(R (R Z5339 u86 86) u126 126),Z1293,Z1293⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u116 116),Z7349,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z590,(R (R Z4867 u36 36) u126 126),Z590,Z590⟩,⟨Z1436,(R Z5664 u36 36),Z1436,Z1436⟩,⟨Z2348,(R (R Z6634 u104 104) u108 108),Z2348,Z2348⟩,⟨Z3351,Z7635,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5068 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5990,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z6912 u108 108),Z2594,Z2594⟩,⟨Z3596,(R Z7759 u108 108),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R (R Z7798 u104 104) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R Z5075 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),(R Z6004 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z6920,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3858,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1069,(R (R (R Z5234 u20 20) u84 84) u126 126),Z1069,Z1069⟩,⟨Z1899,Z6234,Z1899,Z1899⟩,⟨(R u113 Z2940 113),Z7216,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4266 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1303,(R Z5352 u86 86),Z1303,Z1303⟩,⟨(R Z2108 u42 42),Z6456,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7388 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u74 Z602 74),Z4880,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1444 u84 84),(R Z5709 u36 36),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2357,(R Z6654 u108 108),Z2357,Z2357⟩,⟨Z3372,Z7643,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),(R Z5137 u126 126),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6054,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6971,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R Z1150 u24 24),(R (R Z5256 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1926,(R Z6274 u108 108),Z1926,Z1926⟩,⟨(R Z2989 u42 42),Z7238,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4566 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u74 Z1333 74),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6504,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u63 Z3238 63),Z7436,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4928 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5766 u36 36),Z1491,Z1491⟩,⟨(R u48 Z2467 48),Z6716,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3458,(R (R Z7668 u104 104) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R Z888 u20 20),(R Z5192 u126 126),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1761,Z6088,Z1761,Z1761⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6989 u116 116),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4054 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R (R Z5276 u20 20) u36 36) u84 84) u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u118 Z1970 118),Z6314,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z3050 127),(R (R Z7273 u104 104) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z4770 u20 20) u84 84),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1387,Z5512,Z1387,Z1387⟩,⟨(R Z2237 u108 108),Z6548,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7480 u108 108) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z705,Z4970,Z705,Z705⟩,⟨Z1509,Z5809,Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R Z6786 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,Z7693,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3794,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z962,(R (R Z5210 u20 20) u84 84),Z962,Z962⟩,⟨Z1815,Z6198,Z1815,Z1815⟩,⟨(R u127 Z2852 127),(R Z7021 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4198 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R (R (R Z5311 u20 20) u84 84) u126 126),Z1273,Z1273⟩,⟨Z2029,Z6410,Z2029,Z2029⟩,⟨Z3088,Z7331,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z555 79),Z4818,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨Z2327,Z6600,Z2327,Z2327⟩,⟨Z3318,(R Z7592 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z738 15),(R Z5046 u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1547 u86 86),Z5962,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2544 49),(R (R Z6864 u104 104) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,(R Z7731 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R (R Z7823 u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z5086 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),Z6016,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6933,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R (R Z5238 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1906,Z6246,Z1906,Z1906⟩,⟨(R u113 Z2952 113),(R Z7224 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,(R Z4294 u86 86),Z406,Z406⟩,⟨(R u74 Z1317 74),(R Z5361 u86 86),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u106 Z2115 106),(R Z6473 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3166 127),Z7422,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4896,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1452,Z5723,Z1452,Z1452⟩,⟨(R u48 Z2364 48),Z6672,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,(R Z7649 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5147 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6064,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6975 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z263,(R (R Z3907 u20 20) u84 84),Z263,Z263⟩,⟨(R u88 Z1158 88),(R (R Z5260 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1933,(R Z6282 u116 116),Z1933,Z1933⟩,⟨Z2995,Z7242,Z2995,Z2995⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R Z4646 u126 126),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1343,(R (R Z5389 u86 86) u126 126),Z1343,Z1343⟩,⟨Z2191,(R Z6516 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3250 127),(R Z7441 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R (R Z4934 u20 20) u84 84),Z669,Z669⟩,⟨Z1496,(R Z5777 u36 36),Z1496,Z1496⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6726 u108 108),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3465,(R Z7673 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5196 u20 20) u84 84) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1789 u36 36),Z6170,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6996 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4122 u20 20) u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1235,(R (R Z5282 u20 20) u84 84),Z1235,Z1235⟩,⟨Z1984,(R Z6324 u104 104),Z1984,Z1984⟩,⟨(R u127 Z3061 127),(R Z7278 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4775 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,Z5533,Z1392,Z1392⟩,⟨(R u48 Z2248 48),(R Z6558 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7570,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u74 Z710 74),(R Z5012 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1513,Z5826,Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z6817,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3528,(R Z7705 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3823,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z967 u84 84),(R (R Z5220 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6206 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7176,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z349,(R (R (R Z4214 u20 20) u36 36) u84 84),Z349,Z349⟩,⟨Z1285,(R Z5316 u86 86),Z1285,Z1285⟩,⟨(R u48 Z2039 48),Z6420,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3101,(R Z7336 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z565,Z4851,Z565,Z565⟩,⟨Z1423,Z5645,Z1423,Z1423⟩,⟨Z2339,(R Z6610 u108 108),Z2339,Z2339⟩,⟨Z3325,(R (R Z7613 u104 104) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5058 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5970,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2551 49),Z6901,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3578,(R Z7745 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7829 u104 104),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z5105 u36 36),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u88 Z1649 88),Z6034,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2658,(R Z6939 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1084,(R (R Z5245 u20 20) u84 84),Z1084,Z1084⟩,⟨Z1917,Z6254,Z1917,Z1917⟩,⟨(R u113 Z2958 113),Z7229,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4470,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1323,(R Z5370 u86 86),Z1323,Z1323⟩,⟨(R u106 Z2167 106),(R Z6482 u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3198 u54 54),Z7426,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z630 15),Z4919,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,(R Z5755 u36 36),Z1471,Z1471⟩,⟨Z2383,(R (R Z6680 u108 108) u116 116),Z2383,Z2383⟩,⟨Z3399,Z7656,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5156 u36 36) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1737 u42 42),Z6072,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),Z6981,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z272,Z3994,Z272,Z272⟩,⟨Z1171,(R (R Z5266 u20 20) u84 84),Z1171,Z1171⟩,⟨Z1942,Z6298,Z1942,Z1942⟩,⟨(R u106 Z3007 106),Z7247,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u74 Z496 74),Z4737,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1369,(R Z5406 u86 86),Z1369,Z1369⟩,⟨Z2198,Z6532,Z2198,Z2198⟩,⟨(R u127 Z3254 127),(R Z7463 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4939 u86 86),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1501,(R Z5786 u36 36),Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6753,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,(R Z7681 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R (R (R Z5200 u20 20) u84 84) u86 86),Z934,Z934⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨(R u127 Z2834 127),(R Z7002 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4158,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1247,(R (R Z5290 u20 20) u84 84),Z1247,Z1247⟩,⟨(R Z2001 u47 47),Z6336,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3071,(R (R Z7284 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4782 u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1397,(R Z5548 u36 36),Z1397,Z1397⟩,⟨Z2295,Z6572,Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R Z7575 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u74 Z716 74),(R Z5019 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1517,(R Z5868 u126 126),Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z6829,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3538,(R Z7714 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z178,Z3831,Z178,Z178⟩,⟨Z1026,(R (R Z5224 u20 20) u84 84),Z1026,Z1026⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6214 u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7191,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z360,(R (R Z4222 u20 20) u84 84),Z360,Z360⟩,⟨Z1289,(R (R Z5330 u36 36) u86 86),Z1289,Z1289⟩,⟨Z2046,(R Z6432 u108 108),Z2046,Z2046⟩,⟨(R Z3120 u108 108),Z7342,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z587 u10 10),(R Z4863 u36 36),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1430,Z5661,Z1430,Z1430⟩,⟨Z2344,(R Z6620 u116 116),Z2344,Z2344⟩,⟨Z3333,Z7629,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5984,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6907,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,(R (R Z7751 u104 104) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7850 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z5127,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6042,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6959,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5249 u20 20) u84 84),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1922,Z6264,Z1922,Z1922⟩,⟨Z2978,(R Z7233 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4522,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1327,(R (R Z5374 u36 36) u86 86),Z1327,Z1327⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6494,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R Z3203 u54 54),(R Z7431 u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4924 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R (R Z5760 u36 36) u126 126),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6700,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R Z7662 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5166,Z882,Z882⟩,⟨(R u106 Z1752 106),Z6080,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z6985 u104 104),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨Z284,Z4018,Z284,Z284⟩,⟨(R u88 Z1218 88),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1959,Z6306,Z1959,Z1959⟩,⟨(R u63 Z3025 63),(R Z7254 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4749,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1376,Z5438,Z1376,Z1376⟩,⟨Z2229,Z6540,Z2229,Z2229⟩,⟨(R u127 Z3258 127),(R (R Z7469 u104 104) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4946 u86 86),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1505,Z5794,Z1505,Z1505⟩,⟨(R u49 Z2517 49),(R Z6759 u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3498,Z7689,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5206 u20 20) u84 84) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1810,Z6190,Z1810,Z1810⟩,⟨(R u127 Z2846 127),(R Z7013 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4189 u20 20) u84 84) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,(R (R Z5304 u20 20) u84 84),Z1262,Z1262⟩,⟨(R Z2024 u104 104),Z6402,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3083,Z7295,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z544 79),(R Z4791 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1404,(R Z5558 u126 126),Z1404,Z1404⟩,⟨Z2313,(R Z6584 u108 108),Z2313,Z2313⟩,⟨(R u127 Z3295 127),(R Z7583 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5030,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1527,Z5914,Z1527,Z1527⟩,⟨(R u113 Z2538 113),(R Z6841 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,(R (R Z7724 u108 108) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3847,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1046,(R (R Z5229 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1886,(R Z6222 u116 116),Z1886,Z1886⟩,⟨(R u49 Z2920 49),Z7198,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4246 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1295,(R Z5340 u86 86),Z1295,Z1295⟩,⟨Z2095,Z6448,Z2095,Z2095⟩,⟨Z3124,Z7352,Z3124,Z3124⟩⟩,⟨⟨(R Z591 u10 10),Z4868,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1439,(R (R Z5671 u36 36) u126 126),Z1439,Z1439⟩,⟨(R u48 Z2350 48),(R (R Z6636 u104 104) u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,(R Z7636 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5070 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5992,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6913,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3613,(R (R Z7760 u108 108) u116 116),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35050 ok35050)
