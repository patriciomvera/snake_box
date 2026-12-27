import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 1564833) (lf 900805692213133336) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 860285394489851912) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 945832893468000268) (lf 15906676941) (lf 15906676941))) (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400973) (lf 864790094971142172) (lf 1400973) (lf 1400973)) (node (lf 8929206034056095482002) (lf 127556167467044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 111055640952868) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892722831) (lf 918841536836894748) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 113262583201856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1679517) (lf 122608834773062) (lf 1679517) (lf 1679517)) (node (lf 16980599029) (lf 11946098738) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429905047) (lf 1008916280780783688) (lf 14429905047) (lf 14429905047)) (node (lf 17248559289) (lf 1080976072835465292) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 9002812823478508863496) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 9002920943954426413126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 927837185984806936) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478226456770) (lf 1098983321566609416) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 7453286327881157722132) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 1433745) (lf 8855301932278463594524) (lf 1433745) (lf 1433745)) (node (lf 65426915254343) (lf 860288695843356722) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 1062958370958917668) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10805715085) (lf 13087801408) (lf 10805715085) (lf 10805715085)) (node (lf 106115288719541) (lf 123158993305676) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585337444088922144) (lf 15570108511) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 7748524324844804292664) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 8265060181606887161914) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621357445551800420) (lf 115457848393736) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391773) (lf 14093582418) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 963875879145439256) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 105013292859412) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194345) (lf 891794095985967124) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 918823943845543952) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 113261375242286) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549291054346977304) (lf 14966784056) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17248886969) (lf 11140562982) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013756563) (lf 878307492130979886) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 900818893198131246) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 1099008064269221996) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 1098987168514752572) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 8855139796094808195088) (lf 1286173) (lf 1286173)) (node (lf 113812943986823) (lf 9298086860234290741312) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960523) (lf 1062926485121433612) (lf 7449960523) (lf 7449960523)) (lf 3211559))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 1135024762163740696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717199) (lf 122606686879780) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 882798990016725028) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 109964249595928) (lf 10537246853) (lf 10537246853)) (node (lf 134152768102578) (lf 105565330604086) (lf 134152768102578) (lf 134152768102578)) (node (lf 1843419) (lf 14966882372) (lf 1843419) (lf 1843419)) (node (lf 16846315707) (lf 11409227818) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1135009371618508858) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 1008908583192756282) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 828737101985251336) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 8707755023276515573828) (lf 3285391) (lf 3285391))) (node (node (lf 10537312397) (lf 1008905282241953808) (lf 10537312397) (lf 10537312397)) (node (lf 57730333745223) (lf 8265105227498765598796) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930667) (lf 76971720015884) (lf 68727060930667) (lf 68727060930667)) (lf 3359031)))) (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 1826971) (lf 12214255640) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 1004411577682149384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 8707908114877520871436) (lf 7584211051) (lf 7584211051))) (node (node (lf 9740205143287027277830) (lf 3178869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15839084684) (lf 1080962877085319196) (lf 15839084684) (lf 15839084684)) (node (lf 16443400389) (lf 1004410480183771174) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 134148203708452) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 1008913529384468508) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 13556768842) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 882806686598266936) (lf 16980549869) (lf 16980549869))) (node (node (lf 48929945346069) (lf 963882483530252364) (lf 48929945346069) (lf 48929945346069)) (node (lf 581699) (lf 1080987067951743072) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 74772696760328) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 134153707094086) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 10805813393) (lf 112162266251288) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 76972189581324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 882786895388966932) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 1974417) (lf 8265060165114212745244) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215052822) (lf 891817741525762098) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023607) (lf 14093533220) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 13690830883) (lf 1812111379) (lf 1812111379)) (node (lf 105565532897460) (lf 131955220676686) (lf 105565532897460) (lf 105565532897460)) (node (lf 876645) (lf 15839518828) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 127555697705016) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 1080987068958376032) (lf 3959644179) (lf 3959644179)) (node (lf 15369609413) (lf 7527172407557188288576) (lf 15369609413) (lf 15369609413)) (node (lf 1621357445551784008) (lf 134149546344456) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3359007) (lf 15570108504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3293529) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069256880132) (lf 927851479636181016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758931085) (lf 1004400583371014164) (lf 13758931085) (lf 13758931085)) (node (lf 1153054011731837160) (lf 8707773011286746021908) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887580933094851559428) (lf 1008913528579162128) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 12215287862) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765570287405265141786) (lf 108864469516348) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 135256306679992) (lf 115459861659686) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1220629) (lf 112163273736268) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 9298023799943902789678) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 7231754255613330292744) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 14093533244) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537319477269) (lf 102264245534736) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023109831) (lf 9298122889031309770816) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 7231925394598193938444) (lf 7181262891) (lf 7181262891)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 10994520702000933650442) (lf 100066027552796) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998050958) (lf 107764957872164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 882803388063301668) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 117658683621400) (lf 1171471) (lf 1171471)) (node (lf 134152768102548) (lf 123157516910646) (lf 134152768102548) (lf 134152768102548)) (node (lf 1794253) (lf 1004418178778546244) (lf 1794253) (lf 1794253)) (node (lf 9298289549712696230074) (lf 7231952437086679138354) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 927848738507571264) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581247) (lf 918839889180065856) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 9127100424) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 115461874925636) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 7527136352371890192400) (lf 778273) (lf 778273)) (node (lf 48933166948361) (lf 122604673818632) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314408012) (lf 7748515293456293724172) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (node (lf 8191210140627507527822) (lf 13690830872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 14966390792) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960495) (lf 909808493555646484) (lf 7449960495) (lf 7449960495))) (node (node (lf 79174032212100) (lf 3342709) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594852366) (lf 8855256896282189807644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1613973) (lf 14966636582) (lf 1613973) (lf 1613973)) (node (lf 16443547829) (lf 107758045659172) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 1474595) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 117661166649416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1098989372571549770) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 945857082320977976) (lf 1007727) (lf 1007727))) (node (node (lf 48932092846101) (lf 1080976071694614604) (lf 48932092846101) (lf 48932092846101)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 7453367386077380771848) (lf 16040911047) (lf 16040911047)) (node (lf 3424531) (lf 9003074066341757288518) (lf 3424531) (lf 3424531)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 131953475846168) (lf 15101075617) (lf 15101075617)) (node (lf 59928551710733) (lf 909832137485139980) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 81369766526996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476770955) (lf 107212047581200) (lf 11476770955) (lf 11476770955)) (node (lf 63225610002451) (lf 8855446047466539712540) (lf 63225610002451) (lf 63225610002451)) (node (lf 1108007568553951382) (lf 1004418177570586674) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 16375513124) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 138552827412566) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 115455096979538) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 909834881834975292) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 9663873040) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 8855337980866691924032) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145189) (lf 7453151215494289850380) (lf 16175145189) (lf 16175145189)) (node (lf 3522847) (lf 134155988795496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 1135017065582231576) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 909832138022010900) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 129752305074196) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474236461060) (lf 286744) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929043885775664726162) (lf 13691682892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16846119123) (lf 127556167467068) (lf 16846119123) (lf 16846119123)) (node (lf 8389615707) (lf 828755793951522858) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 131953476264048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 864791196093382710) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 7748263089678137262088) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 16375513148) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478020867438799962124) (lf 113259361976336) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7896134315035445444742) (lf 9298239982621621616704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 7231952416195958210572) (lf 15906726059) (lf 15906726059)) (lf 3359023))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 12550791339) (lf 112160655638556) (lf 12550791339) (lf 12550791339)) (node (lf 12470404365078690807826) (lf 1564708) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1675407238955417700) (lf 882806686598234148) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301739535) (lf 131954482479128) (lf 5301739535) (lf 5301739535)) (node (lf 31339772698647) (lf 109963645616186) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980336797) (lf 1062957277017636932) (lf 16980336797) (lf 16980336797)) (node (lf 68727329366077) (lf 97862440943666) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 1008913531800387648) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 918844287226576968) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 134153572876356) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 8855301925681393827856) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 860264503768612872) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 8707754992490189996044) (lf 16175177963) (lf 16175177963)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 4362346525) (lf 15033171992) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 105012487979016) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 91269397528596) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576454) (lf 3187075) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745419407) (lf 7379562406379015110684) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 891817740988891178) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 909835981346619428) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 12483584058) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 1564760) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 882806687940509752) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210772) (lf 1008919579315667022) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953940561512800755778) (lf 7600923351756606799930) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15503777959) (lf 108860778528776) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 134153975529546) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 1080963973643681816) (lf 352291) (lf 352291)) (node (lf 1495254455082893324) (lf 945832893937762316) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1657395039200723048) (lf 7748515297854340235284) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 837759150552727568) (lf 11476885643) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 102266258800686) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106505241) (lf 1098983324385181746) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577798329) (lf 1062977062656868388) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013707411) (lf 16107044899) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 138553498501216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 1098993770618060882) (lf 942115) (lf 942115)) (node (lf 8658067569) (lf 1098986069003108412) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1008885487810838544) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 9395535884) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260709) (lf 1099008059235991640) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 1080976068271767576) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 945837291984273428) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 828753594659684388) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758472331) (lf 13087703064) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 15033860192) (lf 134702591025331) (lf 134702591025331)) (node (lf 16846119067) (lf 909834889686761540) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 11408998442) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243008891927830532) (lf 918836589504331834) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 11658900736126696767516) (lf 864793395116638266) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7453376426261984362564) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 138548129792016) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 9298077857433082495048) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 891789696731414540) (lf 16846250155) (lf 16846250155)) (lf 3227955))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 131951865233436) (lf 15772115115) (lf 15772115115)) (node (lf 16309215443) (lf 115455096930340) (lf 16309215443) (lf 16309215443)) (node (lf 1675407238955417700) (lf 101160975794212) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301985295) (lf 864780749122306076) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 131953878499386) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980385997) (lf 13289119814) (lf 16980385997) (lf 16980385997)) (node (lf 14020102025499227553852) (lf 108863597101106) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 1135017069340753992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 801715504489578504) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1098986069003272260) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 7896134284241535614992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 110514207752328) (lf 74773166325768) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177957) (lf 9395961868) (lf 16175177957) (lf 16175177957)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 1269911) (lf 1008892084880637976) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 882810539452432392) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980484301) (lf 8707809035685718540300) (lf 16980484301) (lf 16980484301))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1941675) (lf 900818891990171676) (lf 1941675) (lf 1941675)) (node (lf 1728709) (lf 129749620613156) (lf 1728709) (lf 1728709)) (node (lf 16980549875) (lf 491556) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222795) (lf 927831143905607708) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072733) (lf 1044943978019749958) (lf 2072733) (lf 2072733)) (node (lf 16980599021) (lf 129754318340146) (lf 16980599021) (lf 16980599021))) (node (node (lf 963870385950048390) (lf 1080973874818842696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 1135019268364009548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 828737102253850632) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 13288276038) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 4362346513) (lf 102266661453848) (lf 4362346513) (lf 4362346513)) (node (lf 8043708269824413548682) (lf 1099000913752653832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 97866467393556) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 7527172387765978988572) (lf 1974447) (lf 1974447)) (node (lf 48934106488855) (lf 105015306321970) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023667) (lf 1098987168514752548) (lf 2023667) (lf 2023667))) (node (node (lf 10805715081) (lf 13422362659) (lf 10805715081) (lf 10805715081)) (node (lf 12416639157) (lf 131955086458956) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450662432) (lf 15571083368) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 111063023042616) (lf 2105535) (lf 2105535))) (node (node (lf 1946378259) (lf 1008926176385433690) (lf 1946378259) (lf 1946378259)) (node (lf 13758963909) (lf 8855446063959214129210) (lf 13758963909) (lf 13758963909)) (node (lf 13282160193960349040712) (lf 9127526408) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473693) (lf 127557442535506) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 2483200005) (lf 2483200005)) (node (lf 160531180961796) (lf 1008911876090232856) (lf 160531180961796) (lf 160531180961796)) (node (lf 15906480331) (lf 81370236092436) (lf 15906480331) (lf 15906480331)) (node (lf 16175177961) (lf 8707754996888236507156) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 927831143100301328) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816485367955) (lf 123156980039726) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549287205854838808) (lf 1044940129259290680) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140753999134952) (lf 107763280150566) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 918833291707645998) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 5460866824533992112136) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 13556596796) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944730714125) (lf 95667175669776) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 8043744292016778559552) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 747674507984289804) (lf 7449960491) (lf 7449960491)) (lf 3227943))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1135030259721961496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 105015306240036) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 909820588183601188) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 112161125400600) (lf 13758472325) (lf 13758472325)) (node (lf 1098979476296319124) (lf 109963377180726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101288653) (lf 945863679390810175) (lf 15101288653) (lf 15101288653)) (node (lf 16846250203) (lf 127554758180906) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 900827140743299136) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 1080966177230815290) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 74770817515528) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 9002902928456405270596) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 7084369458605781860368) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964745) (lf 9298239989218691383372) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 1098955282677465100) (lf 68727060930637) (lf 68727060930637)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 1237135) (lf 12482723864) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 909832137216704520) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 765693303332306964) (lf 7584211047) (lf 7584211047))) (node (node (lf 9740205143287027277828) (lf 3228021) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 1135006072613863452) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 1004411579695415334) (lf 14161584277) (lf 14161584277)) (node (lf 2072821) (lf 891820483057057828) (lf 2072821) (lf 2072821))) (node (node (lf 13892968591) (lf 1080971123422527516) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 945866985240674378) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 891813885987225656) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 31337759301641) (lf 981896882039767116) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 1135030263480287328) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1044909887320457224) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 8707809067571555745862) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 12953329821) (lf 113261777895448) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 860288693293219852) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 891794094777925652) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 131954281660560) (lf 8855355975473992138780) (lf 131954281660560) (lf 131954281660560)) (node (lf 118211661586583) (lf 1004411580500721714) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 720932) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 13691543628) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 16376127604) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 129754720993336) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 1135030264486920288) (lf 6107389979) (lf 6107389979)) (node (lf 13758931077) (lf 7600959383852160712768) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 9003074032256896827400) (lf 16175145191) (lf 16175145191)) (node (lf 3408159) (lf 15838576728) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069256880132) (lf 963880277192015896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886822541) (lf 882810540257738772) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 115458653700116) (lf 1990771) (lf 1990771))) (node (node (lf 9887797105876965343236) (lf 1080953530431176720) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213598867) (lf 12483723322) (lf 133603213598867) (lf 133603213598867)) (node (lf 12765696389844703002650) (lf 1564732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140753999036600) (lf 11140792358) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 15944596496403) (lf 117660831875158) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227823600260169882) (lf 7527172397661583638574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 7305541231908302716936) (lf 1892547) (lf 1892547)) (node (lf 2105585) (lf 720956) (lf 2105585) (lf 2105585))) (node (node (lf 33537050976269) (lf 105562780467216) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 8265123235300205346880) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 7305712370893166362636) (lf 16040960235) (lf 16040960235)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380318601250) (lf 102265050841116) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998018190) (lf 122608700391460) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 11945787428) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 117660831105048) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 2072795) (lf 107764958036036) (lf 2072795) (lf 2072795)) (node (lf 2072701) (lf 101167015591986) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 963877535526600768) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1008911881727639616) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 74772696563720) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 13154058308) (lf 3482023) (lf 3482023))) (node (node (lf 221207) (lf 7600923328666862616592) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 122609640030271) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 882782498684698636) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 13825064984) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 945860934235734024) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449927727) (lf 9932406804) (lf 7449927727) (lf 7449927727))) (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 7379535384781250838556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007189) (lf 1004418176765280294) (lf 2007189) (lf 2007189)) (node (lf 2007221) (lf 1044942872669356068) (lf 2007221) (lf 2007221))) (node (node (lf 1224988445433233416) (lf 1474723) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 119860189937736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 14094426194) (lf 1843423) (lf 1843423)) (node (lf 1007679) (lf 101160975827000) (lf 1007679) (lf 1007679))) (node (node (lf 48932092846089) (lf 1135019267223158860) (lf 48932092846089) (lf 48932092846089)) (node (lf 1663171) (lf 8265042165009354391606) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 13556711498) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3490127) (lf 1089541) (lf 1089541)) (node (lf 1008911880453062800) (lf 138550545711128) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551661581) (lf 12818939916) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 1098959680723976212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 13624254603) (lf 13624254603)) (node (lf 63225878437907) (lf 9298167905236374257692) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553853078) (lf 105015306551346) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 1062964968028782628) (lf 16577650871) (lf 16577650871))) (node (node (lf 82814444134824463330082835) (lf 14631067738) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32439015923739) (lf 123159932829786) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 122609640079442) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 13153894460) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 98965710372880) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 9298059838636526469184) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388489) (lf 81373255860236) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178789) (lf 134156257230956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 927853678659469336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 43435743043599) (lf 12819005460) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 134150351650836) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940491) (lf 1335320) (lf 9731940491) (lf 9731940491)) (node (lf 8929061900174174208146) (lf 13825900622) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698569883) (lf 134153237332028) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 101166478721066) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243008891927830546) (lf 963877534855512118) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 68723839311901) (lf 918834391621926966) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 8707493781512778776584) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 127550328864828) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478020867438799912972) (lf 119856431841296) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486430125394151096454) (lf 7896125307828606435400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 7305739392490930634764) (lf 16040943819) (lf 16040943819)) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 113260167282716) (lf 11745452171) (lf 11745452171)) (node (lf 12470512451469747699730) (lf 778276) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407238955417700) (lf 891813885987192868) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3154239499) (lf 138551552344088) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508519) (lf 112162668904506) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843405) (lf 1098986074036666436) (lf 1843405) (lf 1843405)) (node (lf 14020102025499227619436) (lf 107764085456946) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838675991) (lf 1080971125838446656) (lf 5838675991) (lf 5838675991)) (node (lf 70922862567481) (lf 963880283500363848) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638241477) (lf 765686707470549000) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 8707809066472044118084) (lf 3227913) (lf 3227913))) (node (node (lf 516119) (lf 9298023783451228373008) (lf 516119) (lf 516119)) (node (lf 128106595147913) (lf 860268901815189512) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484331) (lf 111060070252556) (lf 16980484331) (lf 16980484331)) (lf 3178813)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 16107044888) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 122604674023432) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 93468420816916) (lf 16175194319) (lf 16175194319))) (node (node (lf 109960827576452) (lf 3219847) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 7600923335263932383260) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 11409285162) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 13288128548) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956877) (lf 12885426211) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558553) (lf 113263388508236) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 778328) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 8560172056890246201400) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252196339615170568) (lf 981902379597906006) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953832472922519257092) (lf 8265006138411358617658) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266164902) (lf 111059801817096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 8707809069770579001418) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 900825483422728216) (lf 417827) (lf 417827)) (node (lf 1495254455082844172) (lf 105012756414476) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1657395039200706664) (lf 882786896731209748) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624369291) (lf 864780748316999696) (lf 13624369291) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 105564793733166) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287234073) (lf 882810542673657912) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248985321) (lf 828753594928267302) (lf 17248985321) (lf 17248985321))) (node (node (lf 14161191059) (lf 16107462768) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 127556167467096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 909835981346619452) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 1134986279256260624) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 9298077853035035983936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 945832893064970252) (lf 1925227) (lf 1925227)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 963883575726948376) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 1004418175557320724) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 11140382756) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 107214866432024) (lf 9731940485) (lf 9731940485)) (node (lf 134702322573461) (lf 16107602032) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 13153894463) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1044928579018129450) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626131) (lf 963877535123947578) (lf 99516339626131) (lf 99516339626131)) (node (lf 1423205656064114716) (lf 900822192135667770) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315726437) (lf 666607517547266056) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 864790094165835792) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 8265105225299742343240) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 909804095509331980) (lf 15772246187) (lf 15772246187)) (lf 3277107))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 13745036271623) (lf 13745036271623)) (node (lf 15771984011) (lf 138548935098396) (lf 15771984011) (lf 15771984011)) (node (lf 14430134419) (lf 122609640030244) (lf 14430134419) (lf 14430134419)) (node (lf 204517485224036) (lf 1098979471933243428) (lf 204517485224036) (lf 204517485224036))) (node (node (lf 9731956875) (lf 878307490923020316) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 138550948364346) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101173917) (lf 13288333382) (lf 15101173917) (lf 15101173917)) (node (lf 14020088513050675347516) (lf 909824987169898546) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642899) (lf 927851487487967304) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 927853685504589900) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099008067021611204) (lf 7231925392399170682888) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 8707908145663846449220) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 9298239956233342550032) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 122604673597448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980517101) (lf 127552744914956) (lf 16980517101) (lf 16980517101)) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 1269903) (lf 11677319192) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 1004410478170505224) (lf 50033081278475) (lf 50033081278475)) (node (lf 9298240007368016167116) (lf 1062926485121859596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9740205138888510980100) (lf 3506545) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906201741) (lf 918833290499686428) (lf 15906201741) (lf 15906201741)) (node (lf 2007251) (lf 134153237332004) (lf 2007251) (lf 2007251)) (node (lf 139104664576181) (lf 5906071588) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706443) (lf 963877533110681628) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980222109) (lf 1098987173548294214) (lf 16980222109) (lf 16980222109)) (node (lf 141304224719085) (lf 134152364916786) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13745439023113) (lf 1135017070347386952) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1080981570393604182) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 101164197019656) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 127556637229126) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 6509830161) (lf 105565196386328) (lf 6509830161) (lf 6509830161)) (node (lf 8634004080183119200394) (lf 860268902083624972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 7748434233061047418900) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 1581201) (lf 8265042150715703230492) (lf 1581201) (lf 1581201)) (node (lf 65426915254295) (lf 882810542271004722) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023655) (lf 13556596772) (lf 2023655) (lf 2023655))) (node (node (lf 720655664502898824) (lf 13422362691) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526455) (lf 138552156323916) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668512) (lf 15839256684) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056439) (lf 115461069619256) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 1080983770423492698) (lf 3959660571) (lf 3959660571)) (node (lf 15369576645) (lf 9298167921729048674362) (lf 15369576645) (lf 15369576645)) (node (lf 1621353597059760200) (lf 127552476479496) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490077) (lf 129756465823826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (node (lf 160535408844834) (lf 1080969471201902616) (lf 160535408844834) (lf 160535408844834)) (node (lf 13758980237) (lf 1004393986301149204) (lf 13758980237) (lf 13758980237)) (node (lf 17248952557) (lf 111060607123476) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944059559941) (lf 963877532305375248) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213615283) (lf 131953073193006) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549291054346862616) (lf 107764957872188) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 1153056760913526968) (lf 108862791794726) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14161436819) (lf 963877534318641198) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998078634) (lf 1008905284255219758) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 630578717038575624) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 945866977925742652) (lf 2105597) (lf 2105597))) (node (node (lf 33537051025429) (lf 12080775184) (lf 33537051025429) (lf 33537051025429)) (node (lf 118210990497927) (lf 8265105220901695832128) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266891) (lf 91268860657676) (lf 8255266891) (lf 8255266891)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 95667980976156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 122607492284452) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 11408850980) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603405) (lf 112163272884248) (lf 13758603405) (lf 13758603405)) (node (lf 1098979476296319124) (lf 112162400469046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980386011) (lf 945863686705791044) (lf 16980386011) (lf 16980386011)) (node (lf 16846250171) (lf 129753781469226) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 918839888039215168) (lf 12147990677) (lf 12147990677)) (node (lf 516151) (lf 1135009372759359546) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 882780298319003656) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 7600878292670588829712) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 9298167937122211463254) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 7305793435686459179020) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506487)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 1564823) (lf 12885426200) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 12818907144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 81367887282196) (lf 7584211023) (lf 7584211023))) (node (node (lf 110510650499207) (lf 3277173) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 7084369465202851627036) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400341) (lf 12819152934) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 13153894436) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600842263877932630150) (lf 1134996726765027356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 112163608428616) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1044946177043005514) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 909828284765143096) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 1008918477656555596) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 7527109351664846848054) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1098953083654209544) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 1044943972181147718) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 117659824472088) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710789) (lf 882810539720867852) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 9932603412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8855364982673246896156) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 11946156082) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 15570108452) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 13690830915) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 123159664394326) (lf 33539064487979) (lf 33539064487979)) (node (lf 827459) (lf 16375513183) (lf 827459) (lf 827459)) (node (lf 2023663) (lf 134152767569976) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 1135039060579942512) (lf 10537361555) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 7896107289032050409536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 666609713080860684) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 16375513176) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 981894675969933336) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 1004410478975811604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913395) (lf 9932832788) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887797112474236461066) (lf 1135014318145765392) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 6863008549520194945170) (lf 12886376512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696389844702937114) (lf 778300) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140753864818872) (lf 129753513033766) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 15944596496389) (lf 123157383241824) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738222026781) (lf 7896134300734210031662) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 7453115184498247565320) (lf 1892515) (lf 1892515)) (node (lf 2105569) (lf 15570108476) (lf 2105569) (lf 2105569))) (node (node (lf 10477894764999764770828) (lf 109960827043856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127007486173319) (lf 8855446067257749012544) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 97865930522636) (lf 16846266603) (lf 16846266603)) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 105563585773596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 108864469516324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 945853783786012708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973575) (lf 119859854393368) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796967) (lf 138550679928886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794205) (lf 122608700555332) (lf 1794205) (lf 1794205)) (node (lf 68727732084797) (lf 882803388063383602) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910035) (lf 981891934036115520) (lf 1677910035) (lf 1677910035)) (node (lf 1564855) (lf 1080969475765698624) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 1062924286098178056) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 221199) (lf 8043645186436697161744) (lf 221199) (lf 221199)) (node (lf 57730333745161) (lf 14965997631) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314358860) (lf 7453376395475658784780) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 14362001432) (lf 2214830105) (lf 2214830105)) (node (lf 120410282221707) (lf 945830694914506760) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 945837291111481364) (lf 7449731119) (lf 7449731119))) (node (node (lf 900799099506311300) (lf 3277175) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 8264979100320919928860) (lf 11745452199) (lf 11745452199)) (node (lf 16443285653) (lf 122606687289382) (lf 16443285653) (lf 16443285653)) (node (lf 139104664461493) (lf 1062957271447273508) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784716) (lf 1474627) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 14093639762) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 1062950674377441336) (lf 974959) (lf 974959))) (node (node (lf 84626873552489231146975240) (lf 1135019269370642508) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 127556905664586) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 864791188308672536) (lf 303139) (lf 303139)) (node (lf 1495254455082893380) (lf 9396019212) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1657386792662171752) (lf 7305793440084505690132) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 9298239962830412316700) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348809) (lf 1044940128856637490) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896681) (lf 1098993765584617508) (lf 16577896681) (lf 16577896681))) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 131956025983066) (lf 67623924949035) (lf 67623924949035)) (node (lf 876611) (lf 1044950575089516626) (lf 876611) (lf 876611)) (node (lf 1958079) (lf 945863679390810172) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 864770297587499024) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 7896125303430559924288) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241481) (lf 76969840771084) (lf 15638241481) (lf 15638241481)) (node (lf 3195173) (lf 1062964968028831826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10847144907794593103878) (lf 963882476215304216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339946054) (lf 9932890132) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8255332435) (lf 1044916484390453268) (lf 8255332435) (lf 8255332435))) (node (node (lf 112709673787531) (lf 548888) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061901273685835922) (lf 14362771542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16846119115) (lf 891820491177246788) (lf 16846119115) (lf 16846119115)) (node (lf 8255135803) (lf 882798990016872490) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243006692703223812) (lf 864793393975787578) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1423172670715281436) (lf 1008906384169500726) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990851) (lf 666607514057605128) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 129749620555836) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 123154966773776) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 8265060189303468556360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 101164465455116) (lf 16040943787) (lf 16040943787)) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 12470512453668770955282) (lf 1826852) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 204517485224050) (lf 12348489764) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 5301723147) (lf 10940022812) (lf 5301723147) (lf 5301723147)) (node (lf 65424767508503) (lf 119859250413626) (lf 65424767508503) (lf 65424767508503)) (node (lf 2072801) (lf 1099000917779185732) (lf 2072801) (lf 2072801)) (node (lf 114852675792889672658419772) (lf 882803389405626418) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175955) (lf 1135012670153392192) (lf 3691175955) (lf 3691175955)) (node (lf 11806208975238779568160) (lf 1008916279774150728) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 93467615510536) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 9002956971651933814852) (lf 3260681) (lf 3260681))) (node (node (lf 778263) (lf 7527172381168909221904) (lf 778263) (lf 778263)) (node (lf 128106595131529) (lf 1004384089891045384) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 7748542315054057996300) (lf 15906726093) (lf 15906726093)) (lf 3244349)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 16912449560) (lf 2214797329) (lf 2214797329)) (node (lf 129206509461643) (lf 1044940126038065160) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 8560054943508725055508) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7896071240443822080028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254355) (lf 1044940128319766570) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 945864778902454308) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956873) (lf 12886237248) (lf 9731956873) (lf 9731956873)) (node (lf 171528109367350) (lf 117661435084876) (lf 171528109367350) (lf 171528109367350)) (node (lf 1585337444088922200) (lf 1826904) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2105591) (lf 9002893914660080746552) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210760) (lf 1008923977362178134) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681079912863791333380) (lf 8855301948771138011194) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 8707773004689676255240) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 1062960569982320714) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 918839882200645656) (lf 1368227) (lf 1368227)) (node (lf 13758980293) (lf 1044940126306500620) (lf 13758980293) (lf 13758980293)) (node (lf 132507192107241) (lf 108861583835156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624500363) (lf 878307490117713936) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 109962840309806) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549291054346977352) (lf 12819300408) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17248985273) (lf 7231952430489609371686) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 837768498414829614) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 134153237332056) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 13288128572) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 85771570872336) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 7896134310629814681664) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 76971719819276) (lf 7315742795) (lf 7315742795)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 1080977167783411736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 1044940126843371540) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 945847186716147748) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279629) (lf 107215269134360) (lf 10537279629) (lf 10537279629)) (node (lf 134702591025301) (lf 16912908412) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 13154902084) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 107763548586026) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 1008908582051905594) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656265465884) (lf 918836590645182522) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852597349) (lf 765686706262540296) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 7748524331441874059332) (lf 3227907) (lf 3227907))) (node (node (lf 10805813397) (lf 918833289694380048) (lf 10805813397) (lf 10805813397)) (node (lf 57729259987013) (lf 9298122893429356281928) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 9395732492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309875))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 819754098697355292) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309248211) (lf 12818513956) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 107756703416356) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 900827138327379996) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 109964048269376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980385949) (lf 14966898758) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025498824900668) (lf 9002920932959310135346) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12282159239) (lf 963880284506996808) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 963882482523619404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 97865662087176) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 111063962566726) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 10469212184) (lf 1319063) (lf 1319063)) (node (lf 127556839325832) (lf 1004393985495842824) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175177933) (lf 129751768203276) (lf 16175177933) (lf 16175177933)) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 1564827) (lf 1474584) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 891817738707189768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1098955282677694476) (lf 1957999) (lf 1957999))) (node (node (lf 9740205143286557491204) (lf 3539313) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1941645) (lf 1008905283047260188) (lf 1941645) (lf 1941645)) (node (lf 1728661) (lf 1004400584578973734) (lf 1728661) (lf 1728661)) (node (lf 16443662517) (lf 127550328635428) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266031079580) (lf 13557555274) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 17249050861) (lf 8707809056576439468082) (lf 17249050861) (lf 17249050861))) (node (node (lf 31337759301653) (lf 927853684363739212) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 1135024765922148438) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 9127297032) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 129755660517446) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 6510092321) (lf 109963242962968) (lf 6510092321) (lf 6510092321)) (node (lf 8634058123378647646346) (lf 105012755988492) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 101165002326036) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 1974465) (lf 9298059818845317169180) (lf 1974465) (lf 1974465)) (node (lf 47834326425623) (lf 1004410480989077554) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023639) (lf 945866977925742628) (lf 2023639) (lf 2023639))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 123159127523406) (lf 12953526453) (lf 12953526453)) (node (lf 843877) (lf 15838576735) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 12348751928) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 1080987066810892384) (lf 6107144219) (lf 6107144219)) (node (lf 13490495621) (lf 9298239979323086733370) (lf 13490495621) (lf 13490495621)) (node (lf 1621357445551800392) (lf 129751499767816) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3522845) (lf 134154512400466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 1315106069256880132) (lf 918844280247222296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906480325) (lf 860285395295158292) (lf 15906480325) (lf 15906480325)) (node (lf 17248952553) (lf 909808494495481876) (lf 17248952553) (lf 17248952553))) (node (node (lf 42333143965709) (lf 1008895936393117712) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602810945683) (lf 138550143057966) (lf 133602810945683) (lf 133602810945683)) (node (lf 1794139) (lf 108856349286460) (lf 1794139) (lf 1794139)) (node (lf 140753999134904) (lf 111061815083046) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 7748434236364146507923) (lf 1008913530592428078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 7379562416274619760686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 630578718649188360) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 1098989367538040892) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537051025421) (lf 100065222246416) (lf 33537051025421) (lf 33537051025421)) (node (lf 127007083520135) (lf 8855401031261475225664) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255266859) (lf 7231889365801174908940) (lf 8255266859) (lf 8255266859)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 12080873500) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 105015708942372) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 828760191729549348) (lf 16846315731) (lf 16846315731))) (node (node (lf 7526974222789667537028) (lf 113262784528408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751380) (lf 113261912113206) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101288605) (lf 945863680263340100) (lf 15101288605) (lf 15101288605)) (node (lf 16846119099) (lf 828760191998033970) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 918841539252813888) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 900825490670551104) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 891787497707962376) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 7748542345840383574084) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 8043600150440423374864) (lf 270351) (lf 270351)) (node (lf 57730333745221) (lf 9298239994716249522262) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429734148749317144652) (lf 107761535320076) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3178809)))) (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 1564815) (lf 13422362648) (lf 1564815) (lf 1564815)) (node (lf 120410416455883) (lf 9127583752) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 891794094777729044) (lf 7584210991) (lf 7584210991))) (node (node (lf 110510650499205) (lf 3309941) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049810471) (lf 8043600157037493141532) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007237) (lf 11140849702) (lf 2007237) (lf 2007237)) (node (lf 2007269) (lf 945863679390810148) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 113263120072776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 1062960575552520266) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 12348522552) (lf 1056879) (lf 1056879))) (node (node (lf 48929945329673) (lf 1008918479804039244) (lf 48929945329673) (lf 48929945329673)) (node (lf 1614019) (lf 7896071254737473241142) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 7305793433487435923464) (lf 15638257831) (lf 15638257831)) (node (lf 3391763) (lf 1062958370959065158) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 123157382692888) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 891817738975625228) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186217) (lf 945837291111677972) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 123158389325859) (lf 10403029131) (lf 10403029131)) (node (lf 63225878470707) (lf 8855401011470265925660) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 945860937054306354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 15838576676) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 13825761358) (lf 5570256915) (lf 5570256915)) (node (lf 33539064422427) (lf 131955757547606) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 16376389748) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 891820483057057852) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 7231790286609372577804) (lf 15638257865) (lf 15638257865)) (node (lf 3490079) (lf 129757942218856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 30239724199943) (lf 1008916274136809496) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 127553281785876) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797112474035109892) (lf 107212852920344) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273753084066) (lf 13423247432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698569931) (lf 115455096930364) (lf 14698569931) (lf 14698569931)) (node (lf 2056315) (lf 134151559610406) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 123158390014048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311931) (lf 837769598329110582) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (node (lf 2105537) (lf 15838576700) (lf 2105537) (lf 2105537))) (node (node (lf 10478020867438799962132) (lf 112159850332176) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466157489772093634) (lf 9298167925027583557696) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 801717705391882252) (lf 15906726091) (lf 15906726091)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 109961632350236) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 122608834625572) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 101159096746020) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 123158389325848) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508531) (lf 105565599039546) (lf 65424767508531) (lf 65424767508531)) (node (lf 14698520733) (lf 1044942878508122180) (lf 14698520733) (lf 14698520733)) (node (lf 70926889492541) (lf 11945869362) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1677910023) (lf 1008911880586788928) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 1135012671294242880) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 1098953083654012936) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761))) (node (node (lf 778267) (lf 8265006115321614434320) (lf 778267) (lf 778267)) (node (lf 128106595147973) (lf 134153237332063) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 108861046964236) (lf 139104396091627) (lf 139104396091627)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 2214830097) (lf 14630469656) (lf 2214830097) (lf 2214830097)) (node (lf 129206375243915) (lf 1004418174752014344) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194347) (lf 81369766330388) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960357789828) (lf 3449251) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 8855274910680699322396) (lf 16040452267) (lf 16040452267)) (node (lf 134154513055892) (lf 882810541734133802) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549813) (lf 1098986069003108388) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224996691971784712) (lf 12215148598) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 14966997074) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 107764488110136) (lf 909407) (lf 909407))) (node (node (lf 84628054144109948558278664) (lf 963883583041880142) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1613893) (lf 7379562422871689527354) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 9002893888271801679880) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 129755928952906) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 927841584031383576) (lf 319523) (lf 319523)) (node (lf 1495237412451287052) (lf 945860934504169484) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657395039200723052) (lf 107762072190996) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624270987) (lf 98966986424336) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357227327522) (lf 12081020974) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332287348761) (lf 1062954527366152242) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896633) (lf 129749620555812) (lf 16577896633) (lf 16577896633))) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 131956428636256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876579) (lf 1098993765584617535) (lf 876579) (lf 876579)) (node (lf 9445859000902036996286) (lf 107758045659196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 918813493921251344) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 8265060184905422045248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145161) (lf 891789696731217932) (lf 16175145161) (lf 16175145161)) (node (lf 3227941) (lf 9003074072938827055186) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1008918473160097816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322848423038629232654) (lf 14966489108) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255332403) (lf 1062930883168370708) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246859) (lf 107214061027352) (lf 10537246859) (lf 10537246859)) (node (lf 101716973740181) (lf 14631207002) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698504347) (lf 1004411581708681284) (lf 14698504347) (lf 14698504347)) (node (lf 16980599027) (lf 891806189405831210) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243008891726479364) (lf 878307492936286266) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1423205656265465914) (lf 1135007173736103990) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8929278100447367282850) (lf 7231790284410349322248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 134148203937852) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 131951059927056) (lf 10537361557) (lf 10537361557)) (node (lf 8486466157489704943750) (lf 8855355999663247949896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 882782497342455820) (lf 16846250187) (lf 16846250187)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 123155772080156) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 115461539381284) (lf 14698602707) (lf 14698602707)) (node (lf 204517015437412) (lf 945857082320945188) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 5301723143) (lf 837759151358033948) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 123157785346106) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843357) (lf 909835989198389318) (lf 1843357) (lf 1843357)) (node (lf 14020102025499227619388) (lf 7453376416366379712562) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5838921751) (lf 1135014321366990912) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 1080973873812209736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 9002776794681489833992) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 1044942872669519940) (lf 3293449) (lf 3293449))) (node (node (lf 778255) (lf 8855355968876922372112) (lf 778255) (lf 778255)) (node (lf 127556839325892) (lf 105012487553032) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091621) (lf 115458116829196) (lf 139104396091621) (lf 139104396091621)) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 4362346521) (lf 864786790262095896) (lf 4362346521) (lf 4362346521)) (node (lf 129207314768011) (lf 1062954524547579912) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 7305712375291212873748) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 1581231) (lf 8265006121918684200988) (lf 1581231) (lf 1581231)) (node (lf 48934106587159) (lf 1098983323848310826) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 108857557303332) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 12885450816) (lf 9731940489) (lf 9731940489)) (node (lf 171527639580696) (lf 119860458373196) (lf 171527639580696) (lf 171527639580696)) (node (lf 12987084341976450662432) (lf 15570821224) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 108863999754296) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107194376) (lf 1080981571400237142) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11953940559313576148996) (lf 9298059835337991585850) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 9002920909869565952008) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375389) (lf 1098989367538155594) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 927847081589604376) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 1098983321835044876) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194349) (lf 7748524305053594992660) (lf 16175194349) (lf 16175194349))) (node (node (lf 7453250302387237781643) (lf 900827137522073616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 112161863598126) (lf 100617462112403) (lf 100617462112403)) (node (lf 12691792317210438467608) (lf 12348809272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443580601) (lf 101166210285606) (lf 16443580601) (lf 16443580601))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 864790096179101742) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1062977068226936936) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 108857557303356) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 7084252365015470014480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 8265069192104676802624) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1044912086343516172) (lf 7315742763) (lf 7315742763)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 1080981565829988376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 1098983322371915796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 93462515236900) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758505101) (lf 109955994902552) (lf 13758505101) (lf 13758505101)) (node (lf 101167217918100) (lf 102266795671606) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956382669815962) (lf 13154115652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 111062083518506) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 1008913531397734458) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 963872586918969402) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 801715503818375176) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 891820484265033796) (lf 3260675) (lf 3260675))) (node (node (lf 10805813389) (lf 963869285968166928) (lf 10805813389) (lf 10805813389)) (node (lf 40136939708425) (lf 9298167929425630068808) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 945832893065166860) (lf 1941613) (lf 1941613)) (lf 3326259))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 837768497206870044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 6376063012) (lf 14698569875) (lf 14698569875)) (node (lf 2007283) (lf 108856349261860) (lf 2007283) (lf 2007283))) (node (node (lf 11745239183) (lf 918823944650850332) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 112163071557696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072781) (lf 1004418178912763974) (lf 2072781) (lf 2072781)) (node (lf 139105067245805) (lf 115460666966066) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 981894683016511560) (lf 14429642887) (lf 14429642887)) (node (lf 12953526433) (lf 1008918478797406284) (lf 12953526433) (lf 12953526433)) (node (lf 7986815079) (lf 8707664918298619166728) (lf 7986815079) (lf 7986815079)) (node (lf 3260685) (lf 8707773038774536716358) (lf 3260685) (lf 3260685))) (node (node (lf 1319055) (lf 864776894657298456) (lf 1319055) (lf 1319055)) (node (lf 127556839309448) (lf 860280996443275272) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980484325) (lf 134149814779916) (lf 16980484325) (lf 16980484325)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p29087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b21d6c38f075910a61c9842888470e4c2114421872610827e1c2411f85119e28c846688cb1464232446b8a3211aa188c36d06210c561b68314862f0db418b434b86d60d2a1a2c36b06890d0e1b5834284c708f4131425f847a097a132c23d04c90b3612082cc85a309041684481872a120212ec23d04b90f561c883d48967145c25944b18a2e12c2187c36d061d0c4e1b6831285ab090416a42cf84820b3a169c24105a509fe11f827e87af0e441eb43d387220f4a1e7c391079d0f461c883d0884b0e4c21244278726109a256c517095912be28b84ae89bf145426f4fbf87263efa856c39121593fbe28b8feea02f090480b4ff786da3fda184c23d06114306025908d02d106660cc90bf90b61e6e44b879a84c3166413047ab8f5607e23e5c7cb073d42f609690988faf1f5c44c90bb911219da3f1c8970fc542e61388342a16f06c40f150b58cee42ce1cf90b18fa2223a857c797111d42b603a859907ad42ae12086dd0dae0b52854c107020600c21cfc387073d147e28587430a3d3ef60dc8fbc95c72bf4507831b15c5429e10c834d214b06940e750a38436218c0e787a7900e1e9a849c2272125428636e83448a47142c291509f8c32185c2ab509d80d2426e0258090a1330e1c02281550f960e7a84bc395071e125a84ac7470bf61c2a849c50b0e86147c811837aa1230e4c2ed8556868f0dac1a3508f803a0094048508d80420242845c1b9069142260348262a10f165c2c98736a10b09c41a242b984760ae2841c087210321cc3bbc8550eed41fe18a817d012d41f611e858f04bd41ee077829286930dac1a4507986d61b741a45073a0e63dda83bc55f0b4909a611c80a304d13e3631286210aad130e24d84c29eef08e4051826e8a4b1d442924f5f9f1a3ddc1f28f5e9f1b0fac1ef8f8ca0eb0fac2af839ea0e71f243bd50718e4a1c6c365506f8e721bda434c0410741204611c80ab04dd0e862b283a08fa32154408479790aa1e5a3e5c8130f331fe43cc47c38a8e1524374476d8b321db23c4c56f0b1e40f21c1c3690ea608c41c14175844a1cfc285860f06ce03bc195885710ba22a444187a90fa2229c3c4888120da0a4c08a81170c6e18e4133858300b6028c01a85bf0ab609bc3e787cb10aa224c3b188690f86004c29d825702ea1a6c0fc871903421b3c1a4506d8c1e0d9c0778290a0d71cf41bc50698a161cfc2904dad81ca037406b8dad00da00c2805c5632015419e3e487b2a0cb40f43a28736a0c70e4428c851707ad41663a99058a0c31ae43608736a0bf063c0aa505d815609b282dc8990fad416628982310a49415e0808124a0ab41547b785691f6541562b185651ee1414e2ab867d0c0941460a2848085ff0d9417f46cd8d9a202a810c3612041413e01d839ca09b0e44037810b07ad098611e807505360982825cf6b086637e2824c0b3084506ce0d981af0845411e3fd904591521f42821c201041e0492820c50b0a42073481fc8590f4322843d0503d8db21b5c2ab503b8ba618a281cc23d04c140de05984248edb08f43b64df39be63dbc8158f649be737cc217842d1bf937ce7cb84331be540d62eb8425084200a436f8556a067364c6d3842d1b3540c61b48382a05f07b408a502d834e1332815c431085a379a234c519021611a2814c0b3084d409e6c98da70866353a812c50b044e408429090239006217e430885ea043089c1be501f86d61b9430b8736a03b14541b586e70e6d406e02983aca03316bc36150178cd6051416842498ac2092280ac58700c60eea809c0b90a9a152c2a3827f036a00c2808c247201f02143b8c7b50d9b226c3b846c98d9a1c74364500d90ee1eda1ccc3870731402e37885ea848b08d41225009846a00fc12550078b7a179a802c3870741400e2df85e6a0031bc42f44fff873a17ac7fec80d10ef224c43b4ffb8de219e27fcc8750bcd1d863b0888d0cf13fde359818106253fd62b4804507413fce09681569fe315ac1254fef8d6606042584fed843607e428f87a91152215a7f5c38d0c9e04b423a4fe982ae3f9e3dc879590fa1e527f2c1f9109e22843d5481d903a22643bd4fe38d6a1aec39b409b80a20eb204cc09b002a02627efc5130a4917b61c98fde8613163c184807104c517a62f685290bd13f8609a81689fbf176c05e8424826f1b941a24135826e04d41084fdd8fae226444444698c4e11a27edc5190c4e11b26d6c1d503b6035c1088135047a039c01881d503b636b27ecc07300613f0612082db1f811f1e28c84688ed31da43e34815913220723abc75710293f5e40a889910dd3f560e6843b0f46209e44188269cc716fc2de8e628f9322643e4483b8ec220ea7e9c581077121c62d2875b8eb621c23edc7610fb5205e3ad88168ecb1d943e748218e7218e23e0c89b0f811d963b288208f7f22643df47e78f7e22643f347d98fb2224c3e54fd18b0616927e7c1191f9b21747e5c8830f113f260bd817f00613f1e0be817900613f1607781168edb01d4131437b86c20dea3b5c60f0e7e143407782250a42215c42e876d0ed621343c48881099a045421886369f870b5c09c82d09f8304e433082d09f7f06bc0d98426848f08d41234fbd8e461c6c13b83489b5b01c4108439b870e0e6a6a1cfbd1a8600d401c8dac9a873ef46aa803f1a853ef601b803d008635127ddc22706f1) (ReplayFast.packedGroup 6 0x604259517b8d3e0bfa8bcc8570a4120be0108168895312a441751778f2220d28bac2d30625433e86781168f4f1e9c0e847ef8f4a1fba452c1a50da622940e8517380b6160c3d6416b86c61fac3c7833702d60ab418951718eb614ea8b7c4771fdd45b60658783102545ae137805b22d31d8c3e751678eb6202a8b2c6e504f20d2289fc36b227d458e02590750061458683a8090a2bf08bc292515d8ff2069c36881f9093e132a8adc3c108cd45662178f42a26344c422c5157909e21628aac37b03a2454e3d28802a0bf444c1cf47db8bc6417a3afc16f02da0ae43ed875ea24f06948935151835a06bc018512786a2449a8a7c21106160a723d4cfcb0f514536427882ca29721fc31b5115a22a045a8a4c1b120f1451e29190bf033d1dae0d586d50ed5451613f8288a287100c8a0c61508b144fe37083470ccb199439b513d8c2a0a4289dc5a50eb61ed289cc6e5069144de3aa91358f66091a82fc0ef0c1e417a899c1a5069a0742878c35321e144c686781148c270d44309512f81de0452896c2ad05fd44ae396829ca2531cec290510786a6441a893c6d30671449639e912386f6448637c911f90da1ff2420c3a307fd12a642084a8a23b01fc08b511b844e421286ad0d50c6d4466112807f0976445e29190bf033943e63a090f8a22b1e6c3c341ed83da43ea889c7bd1025444603f84bb0232443e7e68522a21b1b5420184cca2173f1c18a510981f2116a883c2192109441637384dea207093418050118bf2155a34ec0db01a600c2309c6d3034a0d8c39d821b0a16215c42c87eb0f4221b419c8337039e074437c86f72022028c2df86510256031c2f388750f92416c3d8826d05721a743098864a20303c422d83e50c7143fe07790faa1fb013c07350fb86f6437c08a50f9a1ca435c31b48a38bc61ce40d386d108061be445184cc914b1be43d3c7a711491e8e0e887a3022943de1d1844ca1eb01a481c502fa05e0742879c58f207143c639e837aa1df183422c50ed8b320f52875c2050249228e3fc88a2a1d3159c861900d0bd51c3e20980be8c77103c23446358c761c3c31a50e784361482872c21921c71d041bd50e1845e3f7a86fc78b1005437642f87d2a10b1d0c84250db9f96045a86cc87d0c71435e4028886a1ab4344291479d8f3a200a869c52121a3217c44250cf90561e12866c2a501311e8e7e587a2a19720ec40750c9885e3a32863c157001a033a85cd0c5216b3f3408b507fa0fe0de2842c37b20ff200c83dc85f0a4141d6032806704211eb63b187ac9f9f3f3c862506b83f2219a82fc1150c6e1e363c68886a0bb186c2355053803e0242827c5692169410630d8648a06b0ef4259502d8da2224a812c0f1022d1fc63f88862a033051433582d2a0231bdc2b186f882eb0dac0ba4dad809e36b27ffc57520a53fb62858fec9fe30e1c7ff4fd386da41fa7e2c21b20813eee01c9010915b00dc82f48ab8ad63fea454c3612049229e1b590b890d310cc43448a1807641d244fc36720f5226e1b790848f1308f43c4489986c241aa1d0c3870741225e1c3904e912b172482e48938a1a40b2446c3891fa5220e0218ff0910315ac1234249846a0922430c393206921563529018856b08ec15a4243846a090a1bec36106f90a461b3829084d708e4135426f847209ba136c23904d910361c5840c90a7088c7e245218a1614821dac38907690eee1c483ba86030d941804257846e095a129c23704a5095611b825485270d9c14944098716102217ec36505f90bee1b282fa857708ec15d42b784760ada403c3611f750de61b0837886ef0d841bb437586c20dd21cec387073911ce1c68472876f0e241db43b987120ee2237c38d08dd11c61c684708993143426444cd8a1a133222cc51108b11e464038790900b201c40247f1900e1fc23eac8070fa91e36403878c83f321840fc47a590c21e92414c861105120ce43088328ff32184429478b90c21e2a3cec8610f39004e3fc80128f7b1fe43de47838ff21e0a3bcc7f90ef11f7e3fc87de8ec721543b1484990aa21223c0c8550f0120f642a883c90fb220c4404831910620c2099c8970265210644b88408ecf22843b3486d9142227a427c8a1109d209645088248fdb22843f64865915221923c7c8a90f1d2136454884c905722a441547eb91521faa3f0c8a90fc11a8643e86a090d721f4446484790fa211a3fbc87d0fed1fa643e87e8903f224c40f47f591261fd23bec8930ef9211644d88448f6322643d8475591321d5241bc899106d1c66456871890cf22ac38c4865914e1c62350c8950d4114ee433853a8f63219429d47af90da14ea3d6c86b0a7507e63d781f88f531eb40fc47918f6207e23c7c7a903f104ce3c881328ecf1e3c09940138ece004a3b1c76300251d7e3af80128ebb1d7400947598eb2004a3aac7550025092e11a856304950cde1b1833686730d8c19c44cb8a1a132a254c50f0951115e288845688ab144422a445b8a22116a203c38b080d102e1c5840a88eb0e3423a451d8a16147228fc2270a3d42861b590a08a4b144c2925089847a4222848c23f2121431611290689023172440841b3872606ca824c393209141463359050a0530e4c8144ff5870e3fd2861c567201140de1c99036a02b0e2480a501b871e406a04dc38f013504de1b58136853b0dbc14e446d8a32)) (q (ReplayFast.packedGroup 6 0x11c1b6836f04ba097c654801f0a8e15f465a836b06de09fc64e824719a21ecc19687c90eae20441dc8d0d089e1092620cc8d245e31041324c5d8a8e1812620cc8d24560db41b791cd04be15f462e8c8d239a48bc9158cd518060f946204c5d808e091c31687b5180e1d6c1f5907698833234915922f19aa1604617d13b04892ffe1b5836d16b704e416a426584ca31a49158c6d19020f748e68bf7195200ec6318693073e3214407865123c509961328c69239e48ac6368c8107ba473463b8bf7188231f41fd818f144d2b268e98ac884cb09948e748a180ba021a142c7230e621b12132d22b1ebe0a14021922b070e09946818b5b048e1eec3e888a096b748ac5ff426584ca0f741ef921684cb19bc1328b5b0c5a485a5adc12b196e42640c78d3a8563010c0c691b0850b0ac4915913123aa01e414283df196e3174106873109660fec69d8b730936123469a428580f219bc13280472456340c1f582470f761f441ce8285193248ac664836b065a0fec5ad4285850a4924617842f19ed4756915921723aa2ffa90bd1cd183947563169131a4563d7e66a8cef24962e32682c3e5247131de63e922b18da47345fb805d007632041ee85811a0a2024246875718ee126c1dd4d05a4560e7c1f48f5e84cb09949158d050c5a32d265bc04707ba44c41cf4ca986d60db41b78cb704b918b6023921685630dac1b6836f0562347c3168ca9196f008416a854904bd32a61b6836f04b918b6915836d06de32946548c63196e09740238069180218b4123426586d60db41b782cf059a15240108264a06f0dac1b68cf323f23292682c36b06da32a48fc8d0485670f741f58bfe856348ac1598cef1a06320469f91cd183a0f7c1588c3d0866225c40987bd21850ac69158d0307be0174023836d06de40dc686825f06d60dbc2a3857d05623274058827ea06f48ac68183df00ba011c9158d0306da0dbc12f903723aa206a81bc5470afa40dc22783b8911b028c06542b3a49a0acc4468b8da39a300a446c88d239a307a446d25124ae492444685bf171922369289257111a196492a5257a39a302a92ac36d06de097412f91cd003e151c6099253899e109a90bc3dd242d2236928838724a608ec29d881724560db41b7825d04be473402b801f0a8e301c605842507ba113c4465253a4560db41b7857d0b0209940348c06a4a310b4023922b048e1eec3e8839d07ba2ffe8e68c06971b47345ff42b3a49a47345fb42b18b7e0e1c11d836b06da10b4055839d10121ec43aa82b305622e32926d22b249a335463683eb249f011c90b524da49631a42c083e5249a21cc2d2524d80760f943e8839e8c5b00ec1f287bb0fa2225c219842d0c59492e2c083e5007248e2898c039222518b62c083e500ba1ecc3dd87b50eae1ddc3ad888d010e02142d1821d01e218b4898524986d60dbc923c5db017a09fa917cc8d245e0dbc1b6853d04bd45c68b885a4a48b48a464652438b921022920c039006e310291bc547084948be646922f075a473491b523fa15e22b291ec83b103148ee2b09239a276092291bd22b06da0dbc83e83fca4671c8c1b6873106d248ca91ac51101f207e2919c32924631a4c361522f86da0dbc00a825c907b20f43dd522d8ec61eea915c36d06de166403a8264a4530db41b7907ca44f16dc36152258126488e00f80e6a443444c802521fa2a6073a90ec193010d486e01c856d07d2485a90cc561008e0f9c90bd05f048d48562679028a42701ac1ea521186d60db4907c1450cd60b52906c5cf0c09482e1fa9209809a0eb23b0c7610f71481e43b85e4a40b090c901d1f10195480622583aca3ff000c002826f0fb20aea8fec87f0c7147ee0aa90af0ced47e633082cea3ef0d345b251f58146033a8f9c5bf1eed47c63be87b695170fa41cf4a7f950229fc1a78a8aa3df0f942c0805d077547b602181551fce091a8f5c7230e621b2a8d0c047234147a62c683d4a3cf19640988472a3cb06440aa51e390d619da8f0c67723bf21ac3dc51dd8ca219da8edc56b0ca2476633b91d7912247563de8246a3a7281c18d8acca3a30db41b48328a39f1c8c39886c2a39b0db41b791cb80d209728e4c60f0c6d471e5b3834f16b51f863f087faa38b1d0487dc22321f5470e02383992227444c12346658cd2199237cc6d30df147060218242a37f15e404d51bd9fbe07fc3e3507ba0f6219a8a0c0f9228146ee3498b58a37316dc1ff51b7816e02b422651b587ce41da8d9c0390ad646c604391af8ee2091a7ecc211027e3f628d6c7450d161b1a8d5c74d0d8d451e110807f228d46a607d80fd0061437e86f837c866f06943698336878f0f1c2d783f6a34f1d347ef51a58e86468e1128522a34315b41cf48a586a222928cfcfc700620afc18951178442445a09fc143027e08428cec4770959466e0b281e2a3330dac0d88210a32f06c41a451958c4e042c2355193a16219c2387c1050e1d45ee0bb917aa323060c108433986721fb63f687fca31f411c14847db842e1ce406387daa29721948a5502f842e1e2c3d2902ea31b3f3408a518b84e20d22428c82710a11f960bb869f03f21f9417f47a98f5204520c4c2250a16045c3c28fcb0f1e21740c48522a31311dc258518780b6095a8c2c21b2251460e36886f88fdf1fbc0e751818096024a418c83110b945fe09c82cca2fb) (ReplayFast.packedGroup 6 0x31ba8aac42f07ce0e7289ec2270e860df4811851e989f120c62d4c458a2e14642c18581188a42b4627513ba2ee1162680c5170a32160c2c08c89991242b466b4c958a2e146464a90ad1a0144c60258069012d448e09c82d2a1db434431b500d8ac240227f9c66102720b6c169481f8a66102a3aec64f201a3fca204c75d103e1022875c173044212dc39d81998332148a86cc5170a3201ac1f883d0a15f10bc80250778a9e120281bc0bd0bb610a2228c66105a503de229845120d503d607a80f70ea91bd688f86f4a043145c28a8ce4a01b42bc33c4ffb81f244f27f4c21b1ebf34d42904845897e21144054d3d8e86408407c8615231d34ee686837c9a731cfc8628d35a1a218e2686d0d91001341688f86f699e746bc0454cf187ee025a675c7210e5e1b0a672c39520a1335617582b899a7173c2104cd180d60f420f6c0c7042e1ce41a981ed22a9331637381bd069132ee39e86d1224532e603a90ec99671d2c3654cafa2ce168a652c1fb21d5328e11a8ce49943018c12a4c9f852a40e264bc58d07a51dfe0ab87950efd1e4e7f98475106e1e4a62fc74b0d86311e3968648986f072c7f48246985b173c2124bef8ce2178c2cf4b658bb6109a5afc0a50862032a204c0a50b7a10221dcc58107ca01741dc4b579952072c44787971fe52d461818262969f1b7438547c18b06461a3acc7c10eb110262188408967b0c0c1684a81907e1e640aa46958e4a1c7434a870a94fb02ec05e83488feb0f3c1eb806b07fd0d7e123835b0fea1eda157c03f00723522128c131057631a412341c5848e095c3e087b481e731c45f88c2d01e6332c128856d008e099412387bb0fa20e7c34981c505da32f435f8d1907ce347a128c56d008e311c65182470f761e5c3e8839f0d2608341b5873106d209442428caf096232cc09682af16be12e40aa42af86a20d343458b6e84a3325c61b8ca0838b0dac1b6836904a103ce2b6804705ce03cc65c82470f761ee43cb87d110d607141cf425194fa2d3c5a88503069e2d5a0e2c1c5194609441a8867a84a3328c623836902b2094454084f716d612ec6594251869e19ea0e2c36b159503ce2b68047070e09941b5835f06de0da46528c5f19a62fbc09582470f661eec3de879702ae07040e481c514fa0bdc1288b59167a0d4c1578b6501e613d43c88b6110c61d0c2904251838229f41968251193d3296328856d008e476264bc159032232ca625c56d19a930b66388bf1185a32941328c4b192e0bb465d836d06d20ca434982e6992f04ac021828719e20a042b38cc5192e091c19687b320b60ad265ac56b0ca231b612382b918d3416c3d94c53a1e21e3c3fd47af84324552157c56d008e0e1c11b824f226d0946132823706d60dbc1b482af069a2cfc128824f0f5e1d542dd809d04fd30fe0c78086986f1afc65983e7196930ae00682ba984b111490a47df85761f7c3d74a7d86d60db41b48b4f16a20d3453e47698ed2204a5f8cbf118e1304e3aa879298070a1c3854bff8f7e09525f8c2ad17e215b42b5903719e60b6416d8cbb1896010c63691c10f761e5c0aa819119d52fc6908836b06da2ffc60180471826314c61b8c25025a31a461f866119a20b5461580190042091c3dd87970fa205541cf818d07b2024c5f84c6998062ffc6098c53184a484461b8265046e3392629cc531a0a31b4677842b008e0dac1b682470f661eec41b87970fa205540ab839f038230ec16a8c690c96198423984b91a7934169088265046e220c681c7b910d619dc3278d1299df011c9104cd5808e091a642c049244930ee00c802701cd30661ec809898272ffc629826519de043c6018047048e1eec3dc877710d6335461d8c1318da0994023810f048e1eec3bb8cd50f2e30640aa4c6d824e31b260cc11f03223062609d211023e32146094c3b808e091c3dd8797242230dc0968155032230ea677cbff19dd33de287847299df32f49088cd1092d339666c888299a30dac1b6866105b20b3a601cbff242230b46728c4b00863344601824719b3193c8f04c03821e0ab40218265206e33cc16c8cbb048e1eec3bb8cd5023e300a66ac05b031a0202668c28719e23314021921119ca0dac1b682470f661eec3dc87b70f921e5c4358877195233cc33082d50032009c7f981c101ce10ac2228cd919a20a0464b4cd18b7e17ac1a888109953193c7fd4bff86da3f045ff864b195230b412287b910d633146798287115633c2664c2a90b7132a602391d706da3f045ff864b0cee34aa642c64f0ced2e363de824488970914159d00d0bcd099613282b3171a112c39a8723248a19241b78369196d2e365c68c84991b0dbc1b482aa971b099464691cd20860dbc1b485fd05550ace6648c8d05662e346548c8d245633542c08c710ac23412159ccc918e232a42b0824718e232a42b082650856323491587bb0fa20acc1ce4cc9991a47346388039181932de06f82aa9953491468f4c9d865a47fa64cc5810b4532166469245239a1cd4391836f06d2410c32482aa99031f3c3c091f498fb0dbc1b4904305552fce021924117e50996646922904c931de2a7827e98db04b4634c36b06da484416a86611a71318e01d839f0d9a0212620c75710120e7a132d22f04ca31042b0855f18d13106677856d190109969178c8d04ca31048e6922b1a0633bc60e83df00ba))) (q (q (ReplayFast.packedGroup 6 0x42fe85f8522a55f0ef425652ad809e05a2955c23d04820c42954c7350e66075c0b091a904211fbe19b8351034a1fba953c039201e3252952c3bd25292fa63118be8832f42fc0cb52a381820732343c7270e5a11e4343866ca54311e40bfc4b1095a05fc1e9529f872a0e44256466b84820e543358556a53b0c8c36346d58daa06ac265529b8ace091a94cc66b092d4a5e7e484b2a52b11e4256529388f23fba1eecfa91ed60f747c15291a10a116e8a690f082ef03e40bb83b10d3e116a947c73b222d4a3615e8ff6a5173b8c1f58edca513060418b52878e3e1cb436150a3a1461482942c221043a2752254cd4f1bf60fac6f3445b8952116a475c22911d5147e1a9851ea50705c488b5281802a0f4a83fc74320fd49fe39f8522a4fb1cfc28e527b9ad23a341f58eaca4f3160491d5277808e401293ac135030549ce39a87330e5a0c5c19d821099e700e46795271877a18a2937c141042149b601c8c9507ca0174807526b83020c525ffcbff0f6549a60108092a4cf12ec8d15207a40e1eda650c5871941499678b8d8507be3c7a931c3e31f09460e10c8353113140fe42787fc8f4f00fc8e9888c83cb00fc8e980cc833f069c3d391828337067c0f2819a83a7461481f81d2a4c301c4131525f94362c2418d8aeaa4bb406418b525b9d563a341f48d68a4b301d481c5257890a12b292ac017003e025a928c06900ce0c5a926cffd074149161ed8e9a9d233a449228d6507b6359a922c3e307d23a2a920c43108b148a600b92289d2335ac74883df1d3d201e09c82d08a3f147c811880681a304fc24040cd81a2000c06646cd80761b3291cc3f300d6325a366c0850d9a225a91ac1b1068d18c642e887d0c6148be74684331b7148a600f8092a44b08a40f1521780d60f4a908c65102560aea657ccaf0739482e2a0853d06062d4401082d49b5b08f46d651b5871a48428b3c55f22cd112e2b3844a84a3196412847e58a1e1f92888c21d22213fc62b28ff0a2ab01048aa4b578ac62d5a8a3c4bb228d18b62af862ca1ff088c87f50678b12419a5edc22517b5450e0218246a15f0104857512f8b0646d2886c367246943c607c9142a10b06ac886505d844644ba4bac22521090abe02382ae866f0d4419b4961843243c2434c38710d1225611c8894910708d444148078e86201a4aac10120b924362c085831d8923de4aa88f712c20d3448648f7869e0d4c47b495592aa25d41a888f899df15b467751e5814616fc1364a8b8ad22a2a209c413020a119a8bec6b322f944ce2c4858b0e6d327e2c78c9ea20315cc90550998ae6026a83dc271198920c6290883108b5419e2e5856f0aad363e037821088af03c422b4cff845203f41084cf19b1e33c467f83e51ed933c66788d929b1f419c6788d8ea0cf33fc7ad50638646097a699c3dd1d3533fe1f583df1f0933c66d283dd1b3133ae33282d291d71464080821091d323a4475855699230864111821f135d2fb61a68a8697d71834078880310021e2c419887d2202045a5f4c61f0aad2f6e077918d218922a63a188a8967b03c4306845a949b02ec26b842694971d143614a49845640c246fc6930d911c4e3068d388cbf086489946558ca20ae2202c48f0b3a1014675459f8936479a284c2d905a1129e26587130f1d1016648840519160ebc28b85150b3a129c32f8481003201a467844a79a3a322c253849b1a2d129e64592150a2e167467f869316e51016242840519160ebc2ce83fb19c248542af8045073e202c3ad8809106e1d5c28985171a3a063c60b849b025a2f6c11087dd0a12063c25b859f182e2fa41da84730c1a1cfc329865520f5101664583af0b3a0fec67092150abe01141cf88130ef21e644048c910e42144c28b872f0a2a14645258a4d1492293c46f9063080a049c096812b196219843658693167910161d983890a12054407a87550436069c2028beb17da306c6998083094e030c3d44beb8a12128c24d8beb1fca1322831c5150a2e197c24081272131414602480691a03047c0484cff875e0fda66ac001073d32ae11a888320ce2252644c5170a32322264ac0390491322e6458cfc986f010c61b4c8b8a2e14648568c9098db04b48f24c618902125a622c30305a200845a847dd8b02160c3ee8c9497fb008413147dd8e5e167439086c30b02160c29385310afa145c28a87dd19fe0e54828848d0912197c6228d01090201141f3812700420e7c84c90631012063c6458c091956416c66a47dda44a16042c185270a6215f491487dd18c2485c0968043031e2ff486c8c8b21120bac1818c6d19551f7691487dd18c2160c2c08bfd07da149c01c82470f761e5c3bb8087001648ba3eed2250b02160c298857d21b2322c844806916a20bac6558c6102620ae43ee8797245f485c915c04302a9335666a9088a453340490c8c60a44b1cbc2ce87210d9533fe28b8519192642b467f52218092025a5fec5170a3230248568bfca16719e402390b298c3145c28c8c60a363016c8d85217892a315a900c303059d316e2bb80512401312662d8ce5189148561f083dd19d93f3e1128fcea42304c432c87dea3ff17842cf516787ce46d48b3839ca3c7009c0b451e180b63eea8eac0c10511474e3c087bb048d473609c8168a31f04c415d4ceb99d645de2498c5698df160c02d825498c3160c2c08c61215a) (ReplayFast.packedGroup 6 0x4c1e2f99306a73f1d3c1938a48a1bf088c86f539d8d4e1b0a9cdc6a727330ef481a820b08d5437e86f8116a07b16bc81e51a38e7e468a81ec5b520794e5e1de9194a72b19f45255393895601cc1ea408b8d4e12ca044c08b000202229c8c5950e6d4e3e11e829ca71b01bc1e8538b84460dea5f5c2230e822fac1bd44058c2a45042028292a713437c08a4fe78086091c7f3814ea70f18349a85385812a0194035846aa7070f3c9c0c3d500de1f1a9bfc06b01294df60ff820501ba489497a81612351071618d81c4a6f7175c21053798e361c943635377a5fe3fda92ec18122fa3fbc92c925ca6eb0dc415553738d16292a9b8c5b10b5640f29b7cffb2282101641987d282b31014691415382b200140a9536d8b1a0fcc2dc536b8b9a4182916d22d04853fa639f8fe894d70d3c53553698aee111c302536387224d8a9b3caf114de0d3457e4b9995362e641a88bc0956b29b4585835115dd2a7e1a78ab4952b2a5454f4bd18e7e1cec5e84aa597be2ebc1a98aa4a2ab157c8aa4ca98ac632a25abc03d16ad422e13b908a9d7315b475c530d843a4c32959c6ab25654a563559294a21318548844a8b80762a2a9b2c74d21c148d63709234a4d71acc93552598b3249627ecc3911fb14576286915ca277144489d47df84761f7a8a7c36f229d1d7e0b8875ea65b4cb493f533f8c7a4cfa9b1c5910aad4cce7958dd508663c5a1cccffd073103fe07f9332832f08840cb40ff855203fa9b0c0190042025a2c9c5890ae616e207fc0ff0b254d7e5388af3069a2bfa964d2c91fdd4cde8c88f5b07c23db207fc72d01fe4cda9aec01b0046025a9a9cf37264e3a128c8c3db07ce3e125e7cdf91f2610bc7b547339d5637e4770932b1f5104ee2c4862881ff03fc9a9832307e616242e582a1179e18a454486030b9604ec01484eb084d04ee08085ff01fe023c04687350e6604ec01380bb254a048c8c8535b877a45f29acd1df0cf51e760ce879d06e94d5e0349346a6ab01140238e1281ff0aa427a80fea4fb08646014af5834e069457a50ed8e7e43b493e4ba1869a2e8299bd33f266d4b0611090d28b271c9c38f92c084bf164c12f534f82e62e3a86bd0d726512f1e25b8bc6a67728f425b8bb4a1a71cfc869863698074d3c99440ffa6660c641528c030e4e1c7c30393530b3a1afc38585df0506329407f834915664cec454863116114cee5838b3726764c62318c73f0c6214829a9c72d266d4c7e020904ea5db2bf44548b14a563284457f831b15c94aa657f88a9164103fe1149315194a049482b922501fe4ac497692a8a1af435c98f5351a1c64d3e86b9324a48702ac92147ad80c61eb282fcc4b0ada011c82f534d963a12dc5084c038d2e1c9c38f8c02a6970ba418182e6a35f00e48d78082a693123c3854eb98aca157c75c4f7b8ac2159c2b68f7aa68f164c81c53459d5e10b475253438b0648ea9a0c03b209d4cfe2c4933d8ade16e2972c34d25c94cee5838a77069a2bda7afc73f1ebd4ce630f902915114cde3468a4aa5174a2c6ba53359b0e3d341f58f32a663016c99853338e3e1cb498d53318ace3eea81dc45d20754cbe022904ea5af193c3395205814648126abc0431aad3b1602e805b1d892ace55992d6a65b1cfc69a4d0d8e82343487252e5834a1eba954c15b25514b5e97292d69403087c10c8a00a65715843d353298e820df25d1c34d17454c9e2b691c2a64b1d0431b50d1a1a218d2991c16505d1435639f90d4a643080c05f531f8e8218ca98ec68d0d894c6e34686c6a6331d043199317a1ae438a98ac1fd041604925d2c391071e0fe2559d2e5043e08645014a9595660d3c1a98a9495672e941a68ab2a627037c2265309828a125a893c271232d1a1616a82e682771c9c396803126121a1416382e7027619b23f8d1850fe2449a8c4d1890a0d11fe0db847ea4e3164493852f38e6a1ccc2ea827f25e602d4108531180c6095a786cf091e2a10b4786530f8092039a986c21f042a26fa985c5cb0c094c262e593078bfe155a379c86d0de54b3615e92cd068d27061a989c0a60b012404953038e7620c2980c7270e3e1c2a97fd0191fdd31862748c60a54b1cb49528be8a5fb3dac7d5842d1f254bee00d802901cd488e00a9222a5b7368c96d8f26a5f30b0433652f7891619b28c7c651231d4bd60ad81e2a5e702e497052ed8a9a154c3144bcf87224bb254fca9f17360d445e742fb82e20bea549c34f15254bc62c883d688ff11fc26f52ef8cc20b42976c39325622a26080846681fb2a245b6407781fa01da975c05d1f75403e01c900f04854ba623d84b0a5cf368c7c183e51f514b96113821b044227fa971c7350e663f82970c5d504fd4b7e6d18f6b07be3e0a96ecda31ed60fac7d452db831a393296cc591079d2e7607e817d00ed2a865e88aa106a22e7294bd29f252d4b5e5218215153d4b2e33092ca96c7159c6794a8995120d345b152b18a964ac296ac5d308494b4e05780ad0421043600a801702194b4603783d2a59f434493e52cd84060c4a965c66b092d4b260c0866b062d4b1e33582e69fdb069c7f652c580ce060a91ac2c524694b0e27581bea5831a5c38547f58fea0fda95fc71f0e5a489a95ec5890b714aee1eb83f8a57315242a78628a56f07f425852b586260c440be9038a56711e425852b18aa218a28dac23b2369)) (q (ReplayFast.packedGroup 6 0x25544b8850b0e76086c94f896b08b625b40d386d11fda51648ae8963110a51ac4b4861510ce12742528fe5099551ae1c7839107260fdc232859d0b6e181c31c89729fdb4a7c4b5892112820d9c7f6817311b9517e490894107220e4c07780f928da22f222dc4e908b52556279845b8dd625549fe945f28de25a4270845aa8bf1bac4aa93fd07220e4ca2a947292ab0e44a35945f28e651c44aa8972a8e725c410d873b12ce24844a08393072a25a4290885710b220ac3d0886d21e245044b6910512ae509421886f8a8bf51ac4b8821b0e76259c0e086eb07260e5445e85210a0e216488287a128be255aa38c967124225041c883930fb62a2445e445b92da259c49089410806116c816546b92ce0704015838f003a0e4ca3589731be60aa4073546f87220e4ca2a546d951225a2a35c92112821f6c9b288bca8d33f2c42e8520a8cf08948695465896e4a7c4cb5117896e445aa31c22521a9248614f8920a8c30c9c1c1514d896e233a877d0ef229a224aa2fc0c7284951762758976a8b7140447d54598976237294fc6a7253d1be61a886f89f9f031c7e754578c4e0e441c9810b08d9515630d84649fb7042c7ed5453857a4fda9ddc5b7277551462f190d28a3f147c590544f86a629fa8fbd1f714fd51366778f16a51b0c8c946544b95b2281c25d8acea8931c1c3818736a88f110c3e3451f94e2147c5925445869e1be2909c5950d4e484aa21c5cb0b9a1cda964c3c30d664b22a20c6010bea155a5e3cfad1c9a3e4c7558cab1dc12e9e35491ac9543110c3c94a9f88d21e6254bcaa1153e2a5c1a98ba6953f0d3454f4a45948a2f1c5e6543f97de05147f753fb885a3c8a974c17b23fd3dee35392e89d731cb438f86ca9d2b04149fd4e939ef63ae474a855b1d251a2633e86890aad50563a79414a87b05ec258543b8e922d3aa1cc75b27dd50de2ca86a707ad501ea038dfaa86b0f5c2a38428a867141ca18c4cf092d50be23f8506a85b0294065529387220f0c9498556a853040407d842498570cb4615826ea7f710743e34765a4861d9444a537b88864832944c70927bd487630d92f0a3ff1a9c2585157834e455a2d6c5ad07ed32069f0939c8f971f2c0a94bef8d664a22437cc8123e520fe0c988a09037016c90e4799a7f642b23b3c5d709aa109a29dc4d526f505463b387aa8023126c2c083890c9e0544008800b077620643ab881710d621bc29d91ff0ce114e632791d882a3193c2c08563093611cc41c88370eb622245f74013831e04b41c6803d00ba0f8c24d883f0a7214c41dd881b0f321de400981510186020a41fc18f025a00f402e849b08e650a441f542b802620fc23954298f321de40a880c7010543961a690e4a84f0c6c6015425834a0d440e85157843641a48ab84caa84712441735421888e4402a0fc66505a947ee2a086048f27494c24b42998c9e04b48fd41e7853240e208cc12d186e14ac3c941138226079c08c541d86ca05c43c8541b84060d1aa0cc73d034e1eba867c22301e2433c59e44cd8a42455c2664339869a43940d2833898c7016c2af83eb18c5434686890c4a7bb1d3c9ee54178ca20cb415b5415864a504e35486ca8a4712ec29154118c1e34d639f8d352345503e90993c6a81b151c2a782d325695026a048dfe91cb259c4b2803091c723944718030857304c415c540b8ac20912864d0c91d4950267b884331f65501e7b684331f5d49d693a8210a80b10bc6835403847e0a228f8c4331d5d032601f824723e20322a00cfab1f2610c46fc53ff8aa6151430253fd8aa2150c302538f847e4e3a9fdcfef0ed94fe68be925924d549be1b6817924de4fde3548312857f0afc18753f5a2a2078a3acc75904a94fce01e81cb019d4fc62b382b321854fbe2c185a2a7db0dac1b682d7059926e610f8223137105de30a8176a7d708e405187548f5b08dc3d653e98a2e14641f783cea5af45b444b51ef893647ba8ebc56b23ae4b5a9f3c57724194f96220805101cd470e2b683e92385492e2b0924a97ff2ffc12353e38d4e12b29f0c68f0cfe155a1e7c58d079d06de0dd81b6a1970124865445f88ca117c3e353df8aea18129eec32514914f6e0de86e7068d4f662c69212a7af1a9c81a53d58c460f2423553d386a64c629ccc71f0e3a4e620dbc1b700614f4630d92bc88bf081422f84dea56f12bc256820b0e5a11aa890d1a70d4e4ada1bcd12106f14f3e8a98378a79b081426f5105837a44129e5c5df08991b7e36f86e30aad4f2641e8246a78f0404235458b8b161aac2ab53c5852a49629e1c2a124b130a61438c28a78318fc39b53bf807e22029dec5110a1a02ac2e4840ca7771d2c9ce43f180d60fc404b53b9809a0fc49bf52d188be4b429d8c5110a1a4ec29dbc4871a613fe62de8ff8a76b193c286850f08dd432e059803087431434287864f0742432c23753b3906e210a056c0ad01661f1a9d8c0a5080d06a6286850f025a11c2054c7c9015209bc0d487548573196415c45e58de2158c2f2440581f2101283fc22720fd4ebe33e868917d14eb61b686a90e6d40462f8901096cb02f45b246af80ea1aba9d5c5b10b56155a9d4c9c500fe281a357c59907a512ce35784b2a3b315ac8ec46638cce198c39b465d8b1e098a32dc65d0cb61cda9d3c6e50bb60d229d2c5b70c914e8e0ae816321514e8635286a30aad) (ReplayFast.packedGroup 6 0xe121d9c4f7119e12e447e839ba6ca0eea1c2cf9b09363dfa0e7c4eb1336069c0638fc50292425c34b894a80c34a7c1c98061039e1d3427984f509c226244d0899b070a0e6c4cb84031146376c4cf80c722be23121cdd45721c251bc4a288c50fb6267a1c2c3531296518422d41cf839e018427984f5070a116c1c181c10aaa00bc00e8327064a23640b482d1097225cc0e5812e870b0d4c3d5899509721d3409790e1018e23320e7c061105a1a8430a842f09e6073c3498948839f138427a84f3038200bc1c7801d072a125c0e7845b07060c9c0b441cf8382240207bc7e105fd018694f8393072a018407b899d1336086c88284eb12b6268436983370e760d443f787eb0292227484b866f0ded03de0308819096a03dc097c38f072a04bc24d8dbb20be37a2097c38f0722379482f8db681ef12d41c7839107260e5409780f702a2417c0e3cf6709363d620a8c39107260e5474c849b1d4d03de0e584b5071e0e4407b849b02a2124c707905f1c69054624d838f0722054474589711ec505460528391008210bc1cd8809102a102c2948533209e493c75140f7896a0e3c1c88395039e124c07b8e9d20be3d7207bc0a50396071c25a821b0a1e0e5425084a302a21cec07b8041085e417c1cd8eb51012413c40a881e81ef02941c783951d1e338c7ba803f0dda22048ec87b30a66205407b840c82a30e3c1ca81511d1e3dd401f856b26b222020a8c0a50a1e0e141ca8041085e0e6c404880f102a21ac20584070a5214cc29b83b308a619c43aa8d3702a1073e0e5838f072a38e482f8e14825f12d41c88395105a029430a8041085e0e6c404880f102a20dc435840b0a5214cc2e085c51e92086c287849b093a11d4663812d025e073c715879f092621947a0873b0ce118561c78391072a185240cc38f07220e4c1ca89a3220a13a4275895f131e26ac1a8882d0d4210bc30acf3509363cba030d29f00c218544ce89990b0b23bc25c85851301185694f80610c291a861c883951bb2126c6ef46158c2a12dc25a865391ce161447046158aaa150c2a8854b132e23a425d897d0b0b23ec1dd44cb818e2f6a1ddc38f072203d684783f880c3069c286929f0aaa150c2a8854b12a613fc07a821b109e248422d84a713422514368873b22520d9c30a80f911d2215c4318831097621343c78865283a132c03085850ca61a8440c83ba894f12dc10d81a7054a22c407888f311ae1cec30a84a71061213e42789a110cf0d4c3a1821b034e428c290814910b2425c436866f1315213e25b87ab2235129e25391788f570d4c47940f5834e0e141c78391133a22bc4d586d10f560d8410c8353105a213c3d287f922ba073c0e884cb08a600f40968e7f1e5e03d44048926909f200c4b047ab8da2069c286838f072224844a383670c2a03e447781730972085488687ab1302213c265849d10ce1ce41fb85b71351254e0d384c703824a7c28384c9133a263c34588351242251c4778215093d20d6201882d034e0d8410c834d12be1b74477909502e626a4306849f2276251c07882a1119120b61c88393072a3cec24d8f448993069c10d883508ab155401780250a8600ac2a8854b003a23a44718403093e235c49087430a42133442b87111056213422a849b0991127e201836721e2185407c882d2276213c24f84c8906b086c0d3850d038200bc1c7801d072a12dc4c4868b092e05240b491371242116c4a2832721e203e45d38835283a254a89bc4030436069c3a185211f8a215c063882b118a45041508944a15f100c8164fed8542251a712c6a90d8d387e1c98395214e2e944ad910513352e9610c81a7039d262e368873d0ded25de47684b71345172605285c904dd25ce1c883951c4a126c70f4971807e14e24b6c6a92355129e426850f0936128c25347ed8fda0cda480c38f072a24044c58995092e08640d389610292487a3ebc2090e6d0ae62b486510fae0ae23ecc6a906210aee098832d05761f64408496783620d0a04ac967071e0e4404a83dc924f15b4857409592ce0f6449380250a86152c00e809492d708d401f80a5226d0256664809492d3513c8fb496792ce417c7554967871e3daa4b1c0390567159c159824692af16f421685e6924f0e3c1c892df124d250615e8311061e1c94a0d4927974a249a472c7452635224e2c39310894b1c94385445b894a116c4bb802f004a00ac00e88fb1126239247dc39107262a22449c45b12ee224c275896c9127258c4b4897108b625dc4908941080643c4948882d1056255c4278857112623ec8a4826726dd224e449870d21cd258e22d84f512ed129649082ab08b625dc012801d005e00ac25288e589fe2392252c4a508b625dc3a38921128217ec4b1896d2522255c36e868b0e15258e22d945c91bb03bc45ec22502291296a37896888b723742ef845b11f60e3c1c9850112ce129445e80dd1be5129646e845b11f614044b385e312e613b44b684a512e21cec490894107220e4c112852110ae20ac878945512d123764b5896711ba25cc49089411fda258c060946f12d243c4201882d104a10e24b1c4a512e223744b9838f07220e4c5e7945912c6516e2db83f6a58308948c6d18d0a413fb622d88fb09da25b24b5c45b28b5237625289711242250430792c111b9255630790d2894b116c27b88fa88b7517c490894106ce)))) (q (q (q (ReplayFast.packedGroup 6 0xa8432982410a8a154c11f86a10bbe181485084fd0c3a1bb447a80c7119622ec45c860d069a43e2376c8c3018e240a30ec5df048208fc2a285530c0a428449d88b5123a23d448c834d0c391a8615086a128051b9e105829c8d4313dc97d465f84464e1a30ec223238a03a49a88607271d15561a7938a8a4b243c15088c1121e08f411f84f725f615544c8861d053a07fc292455591fe197c4c9890f0ca6261c3068217047e0a7c2aa896512b20d349a886718bbe0a2232fc62b047e1bac9ff82888ca7042c313938e8c67100c877461581ca17f4a0145858da64492187c325048208f4188830f0e3a0eee0fe9030837b06f41dd4555848208fc85045518c420a722a5c3930d921aa419445438dfa1c3437d4385870a469229bc62725a90ade12b8531056d14a600e868b0e4a40f452544c983c202cc87e44c3925624ec2f1893e894f1a942cd449f96ea22a45b343778e7a34141bb4455a5be114e22a845307b6366224cc01d0dc21b949d5445b8b0e1eb222acd9308a70f8c1f48f5a881746ec203c35116dd0eee120823f0dce0d2a08cc1cb02310ece3a08d3a876315bc30243958ad20e7a1c9c74b244d0e463a2931c871f1d3c52443859f9a214a15dc5e321d9074e1b081a718a5073e3548314833308840cc4151844a42d207cc2bd05bd02561a890a4805707ec1a440258de6216200ec095253e03e4012801d096e12d4470401d804a007494f863301f100961d8801d02a20eec47d802b004a0a9422d4025804a037c94f80f9096e23c4113906910b21e8400e802501820e4c1ca80dd080e197c46d910512ee069c22a41518776007494f80f911de0ec44d483d9004a23ec01581cf01ba101c10a81510bc626ac2758977034e127c7f64151803a23bc94f80f9004a03742038215039e03041c9839502a24414275895f1356071e39c88a482a3007494f80f912ee100c0e3905f02a1073e00e802501be263a015c99928ca239a00ec4f709e60094015801d26ca039a097c353283103e607c83b308b503e622980f9134204bc27a899c825f03e44d08905004a00ac00e84ff09d6039c4cd88fb0992265a07cc9050aa2152c2a1855511d2087c01280c1071e0e541a9894b01f2267434984970292074a07cc90506a61cf42a8854b0a861554474821f004a2414060802b003a13cc270898901ce266c8af8529033d03d632c82ba80c3130c24d81310cb24ecc239402f8ff24212012c40b01f2073c01280f500c20ab4097850309d6268c4848395071e125c017801d02d216141708999064e20d422d412f871e04bc0e78025070a10ac1c8945b27f9102e09781cf004a0e14384842b070a4ff41d8c38f0722516a097c0f9039e03d431940f9839e12dc25a88e1039e00941c2842b01ea150c2a880f90c0a102c01281cf070a150c2a8842b01f2181425a84b7093213ac1d888b1018e04ba1d8c8fb11ce132447640f9871e0e441fb81cf004a190c1c2402581f200941c78393089a190c1d884a700490ec607c802501ea073c29b89810c2a51bc4cc83b1071e0e448c88f5a8c2b0e3c1c986148a6f03e4338802481f3009407a81cf071e0e4429b80f9094e0fdc319c981097223ba253c1cf096a0e3c1c883f709fe1404274898511fa129c4bf453781ea073c4d484ff0a0213a44d6890b134a129e25a84b710ce248422d84a70ca512861338288893b1d0431c40f981ea1274350894706ce167401281cf071e0e441c9844d0dda2a244cc80f90942221429b44a191de128427f84e9042a26ac8ae89a28a6f177c29b86330e7213fc4d546ed8bbe0d9c2ce88c901de18d427f850109d222144d589091346085c8ae46a181ea127401281cf071e0e4c490844d0bbe14dc2ce88ef09fe128410f93d3135514de306860f1332515c4a3449d8b3a00940e7838f0726127429b93cb21a114de25b88b0893b16740e784b7004a03d41c7839311f611342ef88e709420e6e10d85c4804b03d40e7802f004a00ac00e849c81eb03d40e74385871e0e441ca83850a6e071c21886a11bd10e161c8839507360e142178e03093637c2350c49b1bc9071e1c7839107260e540e34537886610b4350439b871e0e441ca8f7309363d8207ac39107260e6ca37915f01ea13dc27984e10dda14dc25c88cf11da239c45883b10806031c6f64537873603d427986ed09c2457ca37897f0a6e25ec45f8403018e1a821cdc74d073613dc27a84f309c24ff4376879f097225fc4c289830a6e178c1c2840312f6515c87089430fb622fa3cfc8f1119e23cc47685e3070a100c473945721c2235c3ed88b08ddb00bc012802b003a25e425c88e28d430e441c983951bda126c6fa40f5871e0e448af80f4839f4a7c0e7467187220e3c1c983f70c2b190c22645c58c1a18c22e0c1fd0406466a29bc4f711f914a62f1899e894710bc7a341cf88a62414030839107260ecc22d84a3134213d427584ff133a266c4c484c90e86265c0e788c50202252c07f846c89470ab44a58353071e0e54349849705c2052418c8e1f22a6460a1d9c2a5076641644ce43b38aa2152c2a1855511d212ec1dd897c80c34a7c03083b3120a114e229894a894300bc012802b003a101c280849d931e12dc47143b380c20ecc203849d096e01841d9840708a6236224ec94f08a7059434990968817140c203d14d12110e161c88393072a) (ReplayFast.packedGroup 6 0x25a62c785b892cb2f7c49f8a5092bf0f8c608495da0ee10a24adc5170a320f3a4acd2150a2e14646768cd707da334460247cb808a1f2a4a9c29d0555254624d9014929f00fc8ec494d885633ba4a5cbe5127e29824a2c64f0ca2251463d4949848a1ee43db886b10ee251e33c8533201525168108c649243248455349438abe0114802493f896e12ec5ee493b808648ea49bc05b00ba322a499c64f0ca233a48108ca692631cb438f86230c3e1a04363492f8e764462495c1a70a1a03c47f290ae92432a4c54c491d8e9e0eec9fb49198c8a4f0248bc01720a51a4602491608d031a443408556921f49648be490b8ca2158c37885bf0cf222243e4905b185524260c68298920f15b48594905998a0b520aac15502f612ba481c73d25c9240639c85e323911dee3bd91f491ff1a9c36346398e7e18e247ec0ef0d5523ee2f18c0291f31d348de48f780e6363a47ac5b50b5e155a479c73f21cd23c6063902e8a9716dc2a548ef821200c2476c0e101ae207a357d25908d21aba266c1a704361332355c22521710556256917d0d560b42000c00100160552474c2a3248d239e11a922c8b53163c11e88008b4f16a429385a691c700dc61f46898b224e4200ec01d0d11238600e944091b7007498348d9803a320246bc01d27c1234e00e90ca8dbf007436f458b803a162a0dbc01d036d233e00e93f4919b00749d148cb803a4542464c01d26f9231e00e903c918b00749b848c3803a4e82460c01d221522fe00e93ae917700749d548b9803a404245bc01d254922d600e8be89167007483348b1803a46a2457c01d233d229600e8f8c913b00748b1469d803a1a72433c01d213d214e00e8dac8f1300743c4484f803a419241ac01d1ffd20b600e8fc6903f00747e44031803a00c22abc01d0aad150e1a99183223e150a40cc6a924b91d0e2218cd28ccf05cc3a1911689a3199c2688480900300747f185d927c11ff602191da8fdf1c7487047e5825619443ef479d843e1e723ebc2070fad0cd62a083348fc3088c1be449d8c1e12723d7c37112d11eae08094468a47088429147a9896a05da146c6a305191e7e19194528ebf15848a1470d844e26e237ec0b327c90afe0bc82be887f10fc9f346f38d464e52282c74317a113f630f8e94898704e49f64459803a0a2c17c90a887f7086c85143358a924b2a11dc23b0ebd0c3e01f920485ef4ce49e3428d8a924a820e8c3650fc906b60d692f4837b04043e341ab83a206ac06e823f0512177c15482a505f224ec48e860f122606f4601821f11a506f619a81bc835706f417c8367047e0a3427e88b501de0bdc111830f0a1a06ac2fd828901821ea44698241047a05c40b9891717de24c2187c1bd03a213c449942f7923a0a9c146c28d07f6244a146c2f905160aaa0e8c1bd09ea1c3422c828d0e1a074437e428d8e1a0a9411f82f9051a0a240608bdb0de50a3617c860f061e177c86941d183a2090411f81bd2142130c47a834d123107460e88917048208fc0de90a1123208f4760879f05f224dc147828d0f560c3c28582a712761cfc17b44c3854e2472187c227044a086c47c82a51165074611f81bd05f20c3c3d7896f120e08640e888c70552269c30787410986030414485df2632167435493728987090411f81bd21424b944ae41d18f5e0c3c4b7890703a22634120823f037a42844ae879f05f208f408780c725f6370c144828f0bf6269c26190e483a3090411e8219047e06f4850895d034a180c14480c103a2200c282837483a31e940e847af861e1eaa3d6c60f26a11eae88d891c8f3f1c34153870d05f224dc49d82a5116a41b43e9885f21891c3648e84fd0e1a0d3447a470da23624da30ac03f23b515565c6887a8a0b0c643ec44fd848208fc0de90a11231130e400887d10061e2c17c823f264a194c82e41bd837a14142618555123a24fc48c87ab05521e7c36985df127e141448e84fd126e089c8924555898606f428282f905160aac30a850511ee247449f89190e1a23d2261c505123a06f428282f9051615142a9823f0aaa0aac302828901ba23dc2618f4e8aab06f4154823f127e24643d588b50e7a15543fe886d0f5a0a242ef94448f5b22d417c80c121fd13f62a28553047e0aa427e80dd051213ec30244fd855213cc27e47ab927e0d3c48c479f85f20a2c11f8cb7051113f69b284fc8e1b25843fe886d0e7a069411f94450ca61eba0dec93f048208fc1a181b10a0a06f448e835311e906f62828241047e0d0c0d883450d9e06f448e893311ea0864a0c86532249141615285048dfb0fec4a846f387f622da282c2a70a0a116417c823f116a24ec112860f17b6434c329c5df23a9149641991088a0b0a9c27b84f309fb15142a9823f0c0a4bec1444459929a0fee12083270de50cd618c82410d1a0b82199c079075e16741d183fa85f3243c17c82a111690bde1b28241047a08fc7778ed905ee3b0217cc2f9121e0a7c48e42f985f2446c487833501e20ccc48782f909fa0d341a7860d127e23d428284591056215c862450589e224cc2018505125513f6151893a86670ccc48743358ca624ba199c52512310be627e893685ef0ccc19a82f705f241aa37dc74b27491bce34982e08ddb0e8c1fb46a1844e434a30ec223265113f627984fc8a4b090411f8343068a0814393938e89fb243c29282a3053e)) (q (ReplayFast.packedGroup 6 0x1e60280690042007c02b910107ea15cc24794210906124422484e90a0210f40038389037d116e09681cb007a1dfc0664389865648e4618838908e6116c2cf8f8f182e3dfa2cfce3d0ace04b402182470f66416c04c8cc90afa167c7c0918f1ded167e2b3838d0b7a25ac8da8dca88e73a747c5859f1c7d0e26195838908e61f7c7098eb31cba3ad47538e6d0b0e158c2de87e48fbf392c2cf8f9b1f6e380c783856b025625aa2cfc0430ace091c3dc886b0ace3e9c8ee8efe88e711cc726845b0b3e0e241958c171c46394c70c85bd0ace194409885870fbd167e7238e491b623884861883d0b3d11ce22d812d008625e4611849b1f2e159c12387b3106e167c239864f1df9308e1958efb1f3e463c634888292f3116c021812d07120cac4bc8c230ace091c4b587b31c0e373c82d918e92f3116c021812d0712305c2b3824712d61ecc4bc8dcc88b7384c752845b182e3ada618c33b0511305e6fe838d182e3e447218ea10ad604b44b54c17814a0e3424d8c171ca23ecc11a803f025a193ca154c239cae3ee47028f9d1f6a3adc096838b0ad625aa003c007180a0fd44af81230131306e33282d0982f3abc709845b88b63a6a41fc235046e396a003d239180a440421e84490922120ca10848f08560fd42b9836906de099411b8007055618ac6958cf91a4a344c6838587107d001e034810f199215f46658c171a2634ac32780071a49305e6888c511862342c5ab8d0e98231c8c39886c691173d5c6f08e850c2a3bc226ec4dd11152f9625c8be4911f190495e488b8bae10a21a0c34104fd20fe2de838b0ac6193c41f449986d6126439b40078b7a0e2c2b186771112223c44587b10f0221dc003823720162d7c6e14c09814a145a602c04d07ea025a22dc12d071616f47588db91cb6029401e864f0ac6116a06ac8b10062120406a81b717fb105405f4bfb837206d40184bf58ae60fd49e8804d174d2fa629885a097bb02ec2134bd18ade4dea5d6cf17032238da1eed33707b92e9e9e39384971b162c94b446d88321b8c9e6846c96df42442e8844c8b5b0f0c2d64aa78ada49da54cc45905392a4e038806d042106ce10281b31f7e187c2354a51993e0a224dcc55d1fa126b602589328f131e241d846b38d66060492e943f006222c40dc821091ef159c1224001800223da4d5c00122c11a4600086908b5300042d4468980021a2248cc00112312006000880093530004a2149a7800251224d2c00124e9268e000941e93430004937499f800233aa4cec00125a5198e00086628cb7000432d499b80024daa4ccc0012759265e0008cfe932b00048994665800219924c9c0011fb126360009198827f000409f489d800222724c0c001229d25ee000913e92bf000483a495b8002421a429c00110a525660009060909f0004427494580023f8a49bc001203d24ce0008fe0826b000409a473780021cda108c00104211cbe10c834d279e429a068c0010cc60342390c8c30d8d14660248d00853300040ea8fe08197003400280ca838704a40e181568107157c1cf40019a3a1c840008d2301060f9c14c40018002146491c8cfc8e5301a4879472181060f6c14cc08320be31d2041c0010e421cbc14c8ce101065084361408399c20a646978d291a3a158c041829919c234bc327800121b233f424d849118ae04b43948472920f4404361483f8f623fe23eec1cb0191145e861803f240514562a485410b710a662478ce08003145c14c800118090a6628b8c1b072e0a62000c48f0a2e306c00087dd1845000628b800106321c843978c1b0a2a1b2a28bc0010a2e34740c989811a5e31d449b91b28eeb193c48345179a3a12140008c7500722604249848f20be33a428b8c4d0eea1e546364517903620fc644400180023472289c7b50eb63262000c0010a2514561ec85148a272fec289866f0a2e1f7482f8c048fbb2fec2b5849109062fd460b80430c9e04b43948473093630249f48d230fba48ea394c64f106e42ea28bc7210e5e0f64361851592b6257c60445139846123c602829985320f6c4ac4299a0be2fea000c98d00023302104c295051100064c087290e42082439780010646144c33782990d8614ac32589450ca2193c2d789331326063c4c285151962324c1208b5120c623d4010897b05a9145628b8515204212045fe8c869327145c28a8c489267121c16b8cb08a27000428986bf1a5d144e390872f24610a6663a815980724762000c98102b21afc2db8c750072000414c905f1266476214cd05f19e9000663a859d1a5e000432780838906345a000c56b0072260433b888f0f2e1ddc2488299189e144c28c818f000228ac5178a310e26020a14ccc57031e0a620acc9810e421cbc3619177031e12146918159091e31ac63d91770abe42f24c6ccc11302144c58a85171152264c4c68a2693270c9c4c8cbad096e28ea4c7c44921312636289851716e612dc5ba498b8892026a4c0c3d907da0f8c691895b19f905666918159130232524c4c3d920bd261e672849692b30f644ac8d2312b630241f48cd6930b00e48d8495987b20f9c4ac498388664c9a4c0c771130125463ab8950930300e402d808692ff398c3788ff092ef0f8c4bb497d87c225da417c015105d25ee13e834892f320dc2cf43d78b1a0f5a4bbc49b12a248f48f349738d261b1a4b7c04b02d1) (ReplayFast.packedGroup 6 0x4c9c755483d839620f27dfc8b508d53ee63068b9895572aac5f1835317713ede2a791fa9f6b00648464f9f96d22df45bf866714513e7635b89a911ad3e6e24b82e7028a24142404f2f857a0d1277ec1fd03c52fa62ae8be889331d2c24c41d38432074a11cc21f047100461f08010919f06ac4674c4d87e63bf231ec63d18991e262e68788838700f40e143358a9e0cd2370c6e11e5d11b630f846c97eb2fd400345098cc2142248ec3251239132622284c8867f19a419f4f7b87e64f620bdc17b1ef5256e126895a8eb308dc3ac4f9180764b5a0e9c50d03a52a862e78aa08473183ca1340118aba0042054c23901511a8630686a09f1f4b248be4119808604624cdc5cb133522be95588ae9277160c49d41df83be07643484c89885632227c6d04b1f553e2e9fd8f2a859706d41654ed19da23c542df83989f0319b44334f7f892e0b8c9078f75998a33927b9cf5d0a9e31827b3c2790cd5219e0d588669ec7483c24b440b8f5e102c53f4f61892e13b42404e0f9c1e11327aec44d09d210a27acccef1ed533fe67f8b209ea737c47554f47a4a2398a543cb8b16d60d4c5434f458a0e134c24b48c1a55623027a0c48309bd0076628801d18210b2e0d582cb06913cfe0a082109e772c5483f8afc9e5f0b141a24cff99fe2c92783cf1707b63c7a67ec1ab11612ad65378b1906a62bf2535cab514d52fb667e8a1c95f72dac5f68b60956b2ad41a9834d15f529ae53d8a6b14d90b0e161834297bf2ebc5528bde9dff0b241a24dcb84320de25efcbdf06f31cf41bc4d899ea63a146c4926d1e7d1bd639e86f511312f1652184b9178936ee25c8be096b3141c24386df0cd90b2e13c82cb068d101e2038b589b3b207c2584b9f869a2e7a433c8671b75354e2188c089a9b088451e4d41918a372a5e9cbd31a9a10b46a94bd3886610bc6ce4b49817209fa3d4cb0316022b843d48aba95072a0c5b3835316f1295660f8a8b1a81009639d80250a41287e28d8b49143e1cec9479283269d291e52384b509762952523cbd3148d3bf6394926b27b13bee46193729def39ac7548ea51cca03d47414ef19186348c37f87369d6f02ec2114eb58de236a2759c21906f93a9e36d87369d47056c0b080308d670db43594ea19b0e3d2c1f18f3c9d3b3d2c79e83db1e65185e32486170c32235a74cc6931a451f9610187e5134a0b9a1ccc5650732179a6dbcdb7252a00c420b85569d2b481c123495b84ca256a747c74b0c821ae424c490f921e2fba745c71b0e4e192273fc6491a3b186468e42c9858a0b24194422f845e0492736c203017e20b248cc0bb18ad17de46589a4867f0cfc0a082d48bdf17dc2f786450c86230c64986ff1231398e1b6882d006208440a0831697bb060c1084bc1836e2f725c8c2e7216e0b525a4cbb317822e445e487a91691287e51d8a1f14851e760b8879c9cbb2864583831b15d1395e99d8bb69b6336c45834e499662287425b8b3898af257c62b4a0194024492723cfdd23b90fc602683f09b6f05ec6db4e439ff62b4a71fd0c91b7138e62bb92088a3f147c57f4e3586d60842715c1ab003a1c2a711c9fd143a28340978a169c431d1c32487272691387e39187350c91311e38e8c469c2b04d409f84969c1f135c2144909806e2422704ce9b1d560f8c6b44e0588824262701c3c5006137d6761842d1d8d2f4e25b8bd29be349147464ded835600c26f4cb7f227a2da26f2c6511d6134f657f8b21163634f455f4ddf9d5e36e42188ea49bb72bf489e8b149bb302e40184b11962a283c25b8b109b9f2c848498afe9b9b2f5488d8ba889a3134424b4dcb8e8e1c2a6e1c65b0cca0b9a6e0cba9227a2f526dfc5cd0dd102b60568c96871328641c48a149b7717742ab4db788f612ba6d8ca0d096e2c0a6d6c47d0a0d363e37286e111e934ee57b86d31671198e32d8663092d33ae396871f0d8d12ce2c684b2926f0dac39b893719d534de0af80309a5f3eac6d383e91edd34a66c283e91e2d335e3928cd69a47230c3614a1f946a290450f87a9147d335e2ee8cd6869706d4108813d0695347630b88d7257d060e00f81829a2f00041ea4d1195260972687c5611fcd342e66b87369a0b50bc01843918d520c8c1c84d018e8a26624e3c9c7136133fe53887f115e5271e18d89c699fb0c6c5764cf592b6098a0aad01702a933b62e68ceb8dc2155a674c2211369338e1b7868920993386267903699af1ac43568556998f0a2c17c86250c42330646b9286996f175c39b4197832e148a658c6b70d7a1cda0c1c027030532be3328fc2932326445d74ca79b063c241f48f12989f01046274c8b9b0e322c7a64c9391861b12645c3e51e7932262f68df2990f31d4392839099031b7463a4c7b817630b263ac68d18d71d143854c698e4a1c6c3624c6583be07641084c5783060842165c2cb0aad314e79e8d8707be3cca628c8c3109d313e2af8cae989b4ae44594c4999661b242ba88c2987f04e40184c238242046c1084c17982e37042ad8dbe982f15842b38e08980b41cc4464147840a082c0a34a0388a20b3c0bc81ce907b20f43dd4979817608424b5c8c3129703fc427483d807a1e5c3c090c68fcb04f40c1477f807e474c3bf47df903e12ba3bfc03f2859167e46b872088e711cc25c84b51406298c1a98a4288e729d4581835312950e2625a84b7141d))) (q (q (ReplayFast.packedGroup 6 0x1ba220ac41508992f060d586bd1cfe0aaa5bec2a124b21acc08e812306524d94047811f0a8606e41f8806b063206ac1448e6304ce42a405e844d1be6235c1df8d3c8d671a4c2a144cd8da213322a1c3f30a86429c35981b918be0ca418c83f307e215ec155806b01220124144829504ea3e3c6f446b3854249640918543065201ac04786b3023a047c1f990a703720fc418c807903560a2473180bd089a18fe6f98f9e8a8706e403583230a86426c1f98c5f00d6024402482ab1f6a0fc414482e704e20cd416a45438246047408f83f103720fcc7ff808f064615ec03581ab05120ae4018827b0172230c62b8211078612ac2ab866d08370b5c19a42b9826a04f417341b980d606ac2a1811d0246023c31f83290d520ae415092591cc606e408e811f0506106a0dcc0270372084220dc2a90d7a1aa40d5841b1cd9107637985911de1106e221910c85730fcc31f83290d52292c361928705d6150c0478123023a047c154810f03560fc403583d905060a8492c86b31cc602740138fbd16fa10ac62e87f5037a107420d8bc1241a08442ac8541060a120424b89ad03820ae46e38cb51cf9371e72380c91b8e37241968aca9c8f39a474b8e611c8e505a15cd05f05712df631f83290d520fcc3618543011e01ac09181ab023a0a8492c8e631f7a1acc1419365023e0fc418c8e89092e406418b8b7d088639b2744c543011e18fc194806b0246047415092590d664d9418c89ad0a022df231fc69303560fcc943863f1c5317cc843463f8a860fcc0478323024604741f8806b0c7e0b5c1f98fff07b2023c141834500d60fc408f811d024618fc0b28a6b1d06417c7768f390c2a375a542d3271da918fe7ff81ab05ce04f4018908b1ec516b67068e7d265e3a222a1c3f307e201ac03c89171f6a024484d804905063a642a182ab0b5a13cc03c83f107e6245c7da806b2136024402482831d32150c15585ad065206ac18c863f1f3a0f0c6f4463f8c7e15241e18c608c7f17d430081ab25261fd455084688b5b0ca431f90a70b5918fe35486bd221916b635482eb06324a1c7ff8a4b18ba2a142d6828b07b218fc6168e3f211a38a42b090ef0f66416c82f8f711de6505c76e4a8586060a74102904d06924bfa31fc3bd083211a22d6c3af13ba2da45c090cf1f3e0ef45bd45439d3201ac04880490066245c0d585df07e60fc41ec83190e9618fc2fe85fb0be217e42a5865b0aae19bc2be85ad077e421479884f70a8638fc91d908c8a872da45c1854315093cc618c8de980f2199a5beca2916fa2dfc25b8de89d330a0c035909b07e60fc4191876d1d320aac3498cc705ce3ffc24b829d241e08141a44e9983561d2c2f885f91d310ae67358ea905723ac265acf351dda3ce46eb8131007e32d2743ce3f20be29ac7994e81a6a636d47408e871cfa01048634ed59daa0c3c6eb4e29a0be3ce47148ed519563cc2877cdaf048d105620a840f21dd453e38286ff1a15453631392f0a2932d942344dd9860a04f46ec82109dfb080c77e5143855241cc84f514188ce4f1c30f8a4c89a7134c24b513f88ee315a89dc8f504f20b52731c6a91cc544de854827ea267465c16a4a9f953e496266bc72d19ad3cfe16992b9133d04f609e8f3ea24b12ac1fb511f8e9a504a80fc3290e9a1aa436144d18d7e1344630901f12b1446685488d693bf27844d984b713bd2e165c48a31096e2e1288bc25b094d06e618b81b908a144364d49288a2172b3489e8ad89b832dd451384b716e5291e5238dc0a0ef125c3c984cf20ed38d60a0813d1c6a0b3a269c4d3090110663c984970a9e106424051099d1a47c46dc51058e8a1b12878c56f267e4db49e350218d9233ac8104835906a1b22753c7491d4d32de21f90f11495174e2e98cb69983174c3118cc0a1ff12147f74861a5aa218287cc8b5278d43c6345843ea1df0fdca1a87f509aa1a22872d44d1ce942fe11490b68337066c11090be8ccf2b5456c8a070cce2b32846cf6d211a3e5286cc3f117e9432e680832899eb1c047ff4ad3933233d21cdca6715a62b6c1cd8ad8969b12dc11085c5169943260d5884ea18f45b48aa4a47948e2f5285dc13926111ace359824117dd42e67098eb1265e3a32859cdad092d42be9a68b20a15317642ea8cb0a14f4a1c3a686c91ffe266419450a586da1aa44d44c5d8a7a31727cec6bd1f39428e2ff8c929b5f011c6d7509fa0ba0ec284bc711224942563a28c929a170db46854d058c0a141c2e68d04a11f4654644508d885e37ea379c6f311b534160db80bf1a0921864308736a10f17fc7785085a5aa109421186e3196141d67618dc5085e3b1a839c0ff134d419e96a87670e6d2fb65f68b0a86770cec63bcc7705a922be35488aea0cb151c29f854f16dd41865798aff069e2c9282ec5470a7e16e2829cb1d0972284281ed29918c136ee5238dbb14ad40861f993c6a03f150495e4daf807e010c6d7501583622d22808d0ab18e93ffe392871b0d853fb67f692469ff72d949ed92469ff339346fc81cb1e953fc639687270cda22d27f6d3db206d3386670844c9fcb284c573831b16013f8e1a78af69fc3282c1a78a1c9fbb2afc57f8b23142208e45724fd9892e318424084eb07613f462b081e4972f0d4c5cb4fc9839e4ac2724ce4906f236c2778c7451de13f1e11f8145241e09dc0184fc59ed6) (ReplayFast.packedGroup 6 0x2c64537902d16251eae58c835314dd1e760b2879d05111cce39982888f3b078c399c33b05cd18f661882e6894f2d34173441d83720264154935d094e1afc35b86bd0aea26a431e841d27be1a4c33f832926c61eac87f8cd08c7b129c349832922fa1afc31e848f07b918f618c81b901324d943ce44a7837202641549255094e01ac1f89213012e012c5278aa10c7a317484f9217250e06f231ec06b012e012c1f8809924aa2a841549213149e4d9415082830bbe047c087842b0c0214049b68ab306322a14399863d19de2d1e1f38eac950b2d1c5428e5f1b6a028c7404b47954a22a45d88955168d293e2ff936d1495129e0dc84a7143f111c71c479d9622376a269d1c716f10e961d28b93175e293c552879c894f06e404c9365094e45f41918f30894f0a0c2ef81b90132048c08f82a9021e4d8492a935d06320ca4253859d0a2a4cfc87886b926ca256436784d327c64a5c019804b05ce2e4490790ab0656427c2158a1f1ea633bc5cc8de71dba14cc6024a1f95662f7c4548bb10b8a2eaa269c6cf0132048c08e936118ae0cfc17381652286177c215860309a619ac445c4731d3919ae7ac8eaa89a72acc7e28bdf11522642253c1b901320a848e58329050649549ae93651ffe4a1c9e384a70de6134c35393e3252e022c025820305ce0d2490744d387ba0ca40dc80990506048c08e811f26c2495418c8c5709a60b5c0b28345037e13a45238c2d1d0d134e173833509a5152e37081be874b44f450f41df9e863a0c6a98ddc8373077c0dc86bf0573123c1fb41df874a152c44583a506521aa415c8fb5055619ac8d3874d214e07f41fa85b50b5e077c1388297052a267c18b466b83720e94194917d1e61077e1448fb500921464828845924a21544335849703be20ba445c3a50a960e9444585b513360ae40d585af0aae0fd414383d916fa426c465882e96fb192c85c8919a0be2e62445c2b905060aac4458fb5123125f6024905115310e961d282b91f6a245c0d581b906461a9c9f193bb252e022c155804b009a012489285b50b5e1b045be828912fa0b9a5bec99b258d2d66324904125a922e61a78af2911706e41fb43a5874a22e427a83a509ee1d3444582b91f6a0c8c48b81ab03720aac8ca8b5907ea16d42d786b910c225445be82ab03560f6417390fd1be60a2413a88f51783192c5cc93271d624c7c6dc4b999bce3dc44a78e8c96b3469c0fd874d1f6a4a1c7ff83f72316268ca1143a5874a22e62db874b0356347442a864907261a8c45c489ba11a199e9a19074874b199c15c8fb5122e06ac15583a505ce232c119889d0a52226c96143a585720aac3338fb5035606e45ac8bf5009a0e946638fff01221164034829d094e09d4173855711864bda5acc2b90556199c44581b907ee1b0435c895105ce16bc2da89170356232c87e8b59051209d447a46678356199c3a585b71a3a215432486651171288622c85508ccf222c15c81b90ccd25464d483b08ccf0aac8ca82d706463ed40d583d916fa120c5fa804d250e024422c8069053a0a0c14085ed04e20b543258a212802199c6ef856712a200fc0218db292a3091c8ec87b31f4e3b3c4a88f889443199c5108f4d1c5a3a0c49d8ec0944342bc5104b7d85ae0c8c19a83f722763e6a445c4f311152d36191901091170e8c4454a219bf239347d68b571f41222e44582d705723ed481e497da2760a5c3324919809a024422c928700d20a72467c03f2685222e0dc82b905ce232c44583a328b5232e02581dd03ae26aa445c2ab00963ed448b81ab046626ac1d184e9037e0fdc6c7889a8ccf3b347d78eaf1276394220acfa51d9a3ebc781897d1f0d0ae615c8329011e06ac091811d011a10543548dd90cce080c18b8295202643d2333c11d02460ae41949365063201e410881810ccd1f966f28e6a8573048c08e8415011e02340dc81ab057200c405c821106461f949f181ab006209ec7e382e7252a122c47a83f6882b1054359c11f051116b62a390890aa11056141808f011a06ac091811d023e105446781350062124446581b9017e16b41fb463d9dba3a341878de68b5b110c2e782a90a060ec220ac2830829150e7d08ee11f2603d478044158356023c08e811f055206e420a8bf50a861a9c0459297196e4c822a1c415074606e45fa92871ffe15dc9b281ab011e023408e811f0552150c19486a91a0232dc6824543823a02340dc841517ea0e8c1508577011e048c1918543023a4a1c9b281ab011e023408f82a92396129c3798d048a8706ac19182b9123200c220ac2a1037206ac1fb82a9133623d432586b90b5e16d42ce93651566177c0478123023a047c1ec84150c0a231c864894b1dfe181c97180fd0b5a36bc82f91d91e7103f607e863115f5105615481b907ee06ac4cd88f5252a1ae4360859d011e0234091811d1c2a00c49b28ab30bbe047c18c8603082618f439b86650d9e363c20a8e49111510565598a97152a17145cc913d21ae183c5a68a2083730fcc0dc854316fa10540358091009206ac35983c322320a22359c6bd0d660aac144914d04ea09c4658865b19ea13b437446b3a43a192220ac06b16fa02440248fb50a861af435b81b907e60fc45e086b306520a2414a827504e20a5c2288cb10cb62fbc18b81fd234e10549b986e9196a13546f94cb584ce33fa20ac41519ea)) (q (ReplayFast.packedGroup 6 0x16dc06c85ab0b62190432381ab0b3e01bc04d901b00e60e2468c8f270bb60394a0085d70ba626645518ac881cb2c8457f89cf157e284403f838480e71a9c363848923fe05fc105820d0df501be15481ab05460a9c2db80d90b6216ac323859f0c82039468c8f270bb6292c22a83cf07aa496427e802100e601bc0e787c72562175c7c689452446078420c40e585460a9c2db864701ca0e24525c6a727f21b1c523c6931591176e5718a47159d03960d585b701b216c42d586470b3e34a41c48b0d0d4e219c65e85d281b3039424881ab0b6216ac323859f01ca10ac2db8641054e2e4c2ed84550712292c68c80d915c61aa42e94b938d4e124c3634aa38d6a0ba2268c20b23fd03962d580e50ae616dc3208647054e0a8c0d583ab0b3e2a8c5c984d107122b2468c86a9256a12644cf87f9004e2302268cf270b6e16ac0d580e50ae6191c2cf83ab154613445c9c69305d12a8e35386c7091205fc27e8d9c8bb70f541e7806f08221f1a205c5bf12c503962db86410c8e0a9c0d585b10b56167c07280d90bb6175c4cc840b159103662d585b10c82191c0d5844d01c60a0406c8aa30d8e12143498d9d159e11549c083ce81cb06ac2d885ab0c8e167c32080e50bb61c96222828888171a4c36386a71efd039621582a70c56113414080e509fe2a8c39286c70d26102c6538b928ebb1bc43ae49379b0a3c7c7928e2700263752433cf8b1e2d1c960d5836b126e1c94433866506892e4e7688f08972300844c64b7d88623c8a5a6cd85031e389a374c5d90dd12c4658c88a31625200611f880095471c943518866953f163468b4a9399d615c495e4a858e6e18a64ca86288e6739646b087331ccd293e8568ce30aa1292e73c93271e3128b63138a2c948f1aa44b94a3b9ad60f9474f4a2d82160a72358d26b041641343588314944344e42ab438996220e2425d84b9165909f613e8a20931b007c0df8a9292e34ad483e45d18ba21d3c81890a50056268a487c8f50baa17644a24907953e0ff2445c205053919ee92c83f88ceb19ec2958674907b059c69b4819916a06f23fcd0f3004250323cec76d24c2022a399ce7312ee39da37dc5d30f8d1a567f7876d095a12bc2cb92608c7f12d425d8a2c8c7b183c86a46158b1a16e2268c4d11b8114160a0834889a32b6425d8a06895704f416944a7998a40a2116c22d08e71d3c818445196fe2e0435589dc883b22d423243938a824c2a0efcb61069e2e2a0cdc19b06da0ca4349819b041a1cd4391841d0726047c0ef8289249206f468c91cf21c2001c91c8cdd1be6022c268845083bf066c20e83930e461cc4483811f0552066c106873519ba12ac2b7936d1a32022c9e384a7023e346439190e108e60aa40ef8cd309d648320efc1df19b911ce23984d187b236ea255ccdd0bbe12ac1ec925509a230cca0285cf24a631c469589711a2513461b6836f1fb912ae66e82650956010463893431a3d12ae13284ab184d0e4e398836f01320e4c15544ab808e4d0c61e441d83361cd4391873106de107408f84ab0512492498981bd000e1b0a255c19b06de1cd420e82a90856180468c91cf26da2fd466e8473094f0f6c67c447399ba11469938c70883b026415585fd0df510563468fff18e90e9628089ac86eb2f645d483531545077e82f8e3e83732c6457e834f15e1066e0dc80990246047408f936124aa4d7420e819b0d6e077c1ba804b05ba44c47a3832886eb06e49b08099023e0474091841d0336077c35e86b70d7e0a8492a83190d2619fc345868f06520dd489b828886eb494404b804d00660264150890f26ca047c9ae90bf27b6141c98985d30aae15f4283842b06ea0e9479991671e990e962398a8286eb3d2c1ba8a8683bf0b642848451060a30c4108419b883a06e404c82a10246047408f936124aa4d740cd83290d52077c02589ad226220b44c683a51e8d077e0cd83290d5210740dc80990542048c08f936124aa4d740ef804d0062257c9288c31074b0b4c2a7914483bf066c194841d037202641508123023a047c9b09255092e0e9423b8819121e42fc0ef43a5837202649b2819b083a047c9b0925526ba0c6403c83a520ee18fa1d2c2a9262631847b984d119821524a074375a27a2b320efc305042230c40df419b883a06e404c82a10246047408f936124aa4d7418c832326ca1e741ba804b05ae22740188289040601ac045819b094e2fd41d6848b250e2e9c0ef86951495077e04c811f05120a847f682672396043c1d28d3d280211cc0ef8414874b01e458883a4894f12ac5238dbb094d12ae8a08c88833749549ae9361009600c40358099023e052409182a10f3a13fc248842b0132047c9b2819b1116129e7558cef1ef23bd430a8dea83372c5404c82a900f21414588913d033628ea1bac41d03724d8425381b924aa4d8404c811f02460a8420e83230f3a4d9408e935d06ea12ac02680310e66257a255c4970a0e3d1489f4375837249549b08099023e048c150841d06461e749ae8375009a00c44af863d09d206fa1bac1b901324d9420e8323063202649898401023e13a424b842b24aa4d8409182a10f3a2acc08e935d05120b9c3998ce10bb60cd4672895f04224f5404b84ab0aae00cc2ac83751d3a1fe46f88cef048e38dc41e8de68ff33aac67782471bd620f471d437595fa1eac1ba88030ff2) (ReplayFast.packedGroup 6 0x106e0d588f50c96345c5cc8cef26823ac21decbef035603441438c7d0372097c07e810d0ade1afc14182ab077a330428a888f053a0814105808b0a022a0c1918f9b1f86229c53543bd855606ac068828718fa06e412f899b01fa04342b7828307f213a428081ab11ea192c51686b90d7e0ef420d823305ce057c0b38a990e4e1a1c978866d003e136400043bd945a10ac5fa8329105e3e3c1eb425f93361b042b7896907f249643a183bd0f1106e607e80d103560a0c143831917de097c0dc81ab07fe2ec46ed88c9289506e615583ff198e2ec414e81ff119a42dc0dc425f97de177c143828301a203f463e81ab06320ffc68982a1194a496468e83291a22097c34988c904264f1c7ff8aa5069223bc54b4d1d86460c0c1a184d29a2703445f7828718fa06ac1558cc71a261a4c7ce83290b32445a689c0d107fe03f41418fff1a260ca43b68d1d14d614040b28c5d1f6e1e747cd4d1d8dc20d141a482d70406022c7cd4d179ad2417c6c94d1386460c0c1a284d294ff397c76d8d7324963b5a4d5ca6b1297331428348ef91523ee486947af91522b32203c7af080e29fa42acad915aa281c25b89aa8e871db494990ac894738dc82f8e12820b041447740fd89ea03f219ad1df0ce90c5e19382aa855f06ac130c5f30bfe3bea0b4c3030cd903f614380d118fa03f40d585f30bfe230c9b9888f134d03f60d585f30bfe230c3a2868b0c061bac0688283050e177c1ec852910aa1bcc46d84eb0a06167432583f918fa098462886070e860abc15082a5262a252c9388eff15660ca418b90bb066a05a401980fd09462c8457f90af21250abe0d584eb01a20fe42ff85f30e8a1a2c42a82870de631f462887430c0e236c325859d07b2180c3758d131c7e0abc82f8cb11ee1344e5908b231a72273a3a1c45d0e85128e7998cd1094534167ba901899ff1c7c2cd4cf99922300a67ac60f0c1a2b02671c95b11b5128e2518de299a30e542b49192998315bc30a41dd83ba075c10847898b1a41342b7829b215a09843e384430f1132de6a5849b1aa1232698a9043194a08a44648210996b02fc40f4cb18ad61d841234bc19f2a0fac6cd42618eda09846854bb394e22bfc93e8b228cd319a48cb4b5596d62d545a28a2f04722e225cfcb9f17652d1e1058fbe9447288c519834f1449077e0ef8b6a95432ce47f18b0693572b6c56c89c5156e183ca314113818e044a068c0d1123341640cd48cba572370a068c0d111370c940cd40d181a20f64284454b968e3a32284d0cd0335034606884dd854a066a26cc54b090103460688451864e066a1c9cadb15b2271455b84cb14cd04364cd83b081a3066c1b48fb501a2232c4b740d183360da41c0810d078e0dfc7da828708a213b40f18503040a034435389512739034624b80d107263d82228c09903360da41c0810d078e125c80b89171542215414f91cb06fe3ed403c81ab05060a1c26c84eb11b642843258479037e315c0748451123238fa26cc099122e2a8424b819b06d23ed403c8dad1e8a141c4d584770066315c07484511c7e226c4cd88f4878f1adc886410d833602641b481ab050e10ac086909b078e3e745e088e0878701046dc410d835617d4215819b053e472c04c838106fe0da448b8fb5050632c446b86bf0a1219fc1e383f701220efc1e1868900660434962821109b213742408ef7264e3db49a18ec2996306ac215828710aa329e470864b17e930f671a82d0984f46543b68a2c980b28b43b68fda97eb42e49938b9897df3ccc82f8e8297430dd46e64aa9976e2e845544bdf8dca3cba589cb130bcd2f665658a67069a2b3237dc05b0b061bea5e2ca6d018e272a5d8cab51e75288692685e892f725ec510499f8272267a484c55d12112ebe33087d88bdf07f47e442858bde1a2c14246178356185a1eac7c7083a04241ea4bab80fe089485a85228dd327644e5834f13910cf619e86e889331d2c0d58499133d271e4e389ca975301fc5064ba79e663d0c2168f4e9727078487e4b5b939626f41a989d896273ff41ce48b995fe2c948cb88b89547082c736499d933a1132525cf17264e39d24cec4e9206d01be03781ab1323190c2f88c48926f26445e284bb096a2902399c2a324b11bee84185a28bb730ec95645d785aa483ca1e406f80de16c63a58eb90c910ace1f5905e80e72674073406f80de16dc2d885ab00e6175c00a86fb056510663ec8ac8856701cc03785b70b62175c02982b30ea20a9c7ef81fd039e2b2424782e880e701cc15985b700de1d4415182a724b211542ed407380de1d447ef81fd039e16dc159806f054e2b8c69784550ea23f7c10081ff09ee190415185ab055213cc27a8a4b25622fb41ea83cf002a007c91187c700e61d9c4a294090de2361c1f48f32856716ac2d885b700de10642eb801505661bee151903885671064159806e8baf13cc1d642b38b6e263c2d585b10ea23f7c0fe81cf035618ac279859f0922120c24786fb075a16ec2a78d43002a006417483d505a23c9c3998f2b126e0aca20cc06f09ee0a9c2db84f309ea138420c8b0d266603042eb46fb8d4e448424291aa8baf2c4c5378afd025e2c6220ccd291e4d0e160c881931ab108364fe80c71c4505fe1708b5b05d10396059827b0bb9036603a88c0815b11e424b40738856412c91180ad01cd01be15482a3054e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab495a45bb849a099442944c597062da41a78b5c897b183ca3344af87ee0ffc035909a88ff3ac482f8f7088bf33b41a443bda0be3c6c6e888cf1d790bf673a905f1e2d03a693884ac805f00bc27b802f09e600ac0748577075a406c01782830e9a117c985860518ba3edc85282fd065108e65148b5316d22d0c11c8b8085fb005417381d105562d44445913881d300ac1d1845f005615dc30280e9005e1d34852832885f712bc726427da09a42b414e41d18032014c34240e980560e8c015845f0aee181462e8fb7074e03a424882e706461a9c3ce817b055609f42eb40e980560e9c2bb845f0c0a17342dd8fb718ba4c2c21f83d9005e146c1418287072e177c18c80e906560dac6628bdf227204dc1658ce51f86068415684510e9a23e44ac82ab1a86293c4d4828b15321a6412682fb14fe09ac3e787c910921ecc17e81d1077a11fc0c78d8b1a8e40346b1447f9c66383429c8e2e877b38c47ab88831d090bf66c484c5261a0bf423f89e885fb22644fb82fd13f50bee6a187a3077a074498682fb097a24140e58627031e32da313ce071b7a14e470044bd976a2ef45c78bc9153a1e645e142fb85f6228c5f38353155d0bee9948c030ffe18343f182fb15cd07460e88c91042e27fa0e8c627097a28fc52081d11469189e51c8a5d03a2297a25ed32918061ffc30687e3146e45ec52d43bd9a86189c42184c5097a4c341de884b120a031c7ea490595360744546484b9096228e45183531675228e5488aad03a303c40e8484ba652300c3ff860d0fc645ec57348439086212c3e487bd04d62e8c1248e1c8f471e8c98688a313e227ac4f189ed13e6144430683650da21ce48a548a3913227044fd4899a652300c3ff860d0fc627948bd89f88f4726ec4da8353135d189e70b8e551ab6492c72044af9f4204b425740e9805615dc22f86050b9a3edc985843f005e0a0c2ef831912560b9c15683230e9a23e415582d506de00842708ad30aa203a45358cc712422bd410b87a3018e2b940e88b1c8a8738b47a58d87031e189a257ceab1bf22e5c7d4447f913227ca22fc4f5005f00ac143802f08be140c21f828308fe15dc18c892b03723bf4223848326d2127c90483ad261631747db85cd002a00643e3919707a60b4c2578ea112ce150c31f81de88ff15dc0b285010a060b9c1d686051f6e00642e6919706460b5222fc02b005e11fc14181ab0aee0c642238483093e48241d68015114610fc9b48507261631742e68cc508be101c1e98ea0914700ac2bb844724120a1c2f987031df64cfc63e895888ff00ac451892b05ce0a0c191843f088e4da42838fb70b9a11fc48248a3805600bc2bb8603075a006490485f312560b9c14381ab06463bec63e90ab135500be1418287005615dc017843f07464c2c30285cd114624ac0dc848305560dbc2a889590336241a495c4910055228e015802f0746228c141892a8ffb04dc20387fc925715dc30285cd1f6e10fc248942f0a0e331420382d30ffb38b47778f510ffa3a0a451c02b005e0a0c2bb832308a20aac1b783a3074e4c2c3028c5d021a0ff43b68551153205ec8264631877e188c23241af835e02fa017c02f0555189e7418d871ea22f34760402f805615dc0d585f311860dbc4d388a50c96189c381828b05060a1c18c8eff0906124430185770be606ac46189a70c0e177c943859d07de4f8c28184eb1566334c5e38631005e3a0c6ee894f1ea100be554802f12562ac2017c63519f222145e58b9b005e2efa318c8a90c62291244cc9bf13e227b445189ea85fb324444c83790ffe200c36887e310520bf421d8a8f018e279a3ccc3650f31331e535892114f229b432f8a7295f7434c57d4bfd97fa30de01e80431b712ff6709803f1b652f362b58984976742ec81e4bb1803249a25d1ce11112a382a5cfc10508d52e661b582cc8ec333bc74142458ec209125cbc561186d234e0d58c3b11a5020601c808097232e4481c4aab9c6e393c1f58d58954b363c1a349d19af6476c6cb49aba67e2562495cba3179924864de89d113b2275c4e788a313a523be38890d29193183c5a248b194ca031c55f45f782c217da3ccc17112551e263a68d228e5f07fc8d346878e7a1cba292c6271a15106e06b80e1006106e610281ff03c503f680b849681a3299c06389c48057034407e81b9083600ac26cd2dd09b20f9c1f68d9289b33db41f48da4883713cc3a6810d21c23232015cbef037203f4068828320b20ffc27b8a8307a200ac16c813709e64a22015c1b909ee03441ff8bef01fa41641e88283234e3ffc01543d192422e7c5cb832b06a224821decb1b155618345d9430f8eda1e64243934a84bf149444241b981a2097c0dc83d9061d06e6068828718fa097c4cd80fd021a1afc0dc8327159e10ac20d425f83720c9c068825f25ba0ffca25425f81a206e41ff8327159d06e606881b907b2097c187ccc108a9097e0dc83d9050e034407e828319e2097c1de82ab021e4a2c93d933507b206ac25492dd28960c3c464842b13550ef65168cc7053a082c08383d1286e05ec2588a99090e015212fccf107b21db4191944b25b906e614380d118fa03f40d5828303721afc2b7810d1336097c5f783bd262a329428084d91982145444785b9150601dc045895906463e6c7e1815f02ce0d0c458803117fa1f0a26cc42b0d7e) (ReplayFast.packedGroup 6 0x35462b891d03360a842eb442991ae1ad435d85d28053154c0148428817b0aa405e44178356022c033808f0b6a16bc6db43a58b7e09ba187cf6b1bf23aac7fc856d03c90a663ec89f683af0da40cd81d706d2066c1b689fa81730e9405c83690336075e3498c1081730a9405c40bda4aa417421440b98246047c0cd811d026a0e94209842b21b2167415480bd0532315c05c83d91ea6495482e91a71c1e177c0eb8cef061e3c1c78c430f85520c3a14cc1ab023e0a84394819b21b2012c0e787d90d5220b416082db1fa623d467593790b6a105c14c85f50bb902e605e81ab0246047409a83a50096104c08f859d0552315c8d3847915c6023401885f701720a242ef830e88f3066c21590d9149502f60d5811f0096104c86c80bd051215bc2fa8b8d0b164954256847911e902f61418ce1089a02f43ef46958d2a44ac25643a5824604741d2836906da47444fdcac91979104e08e846b0826162430f89fb011e023426e90211bda00b446b47ed96722bdc53b87ed12c127ee284811d08d60aa454949f9a62e1272113c227176e087c52b4227844e3532122c56b048927de9f18c5691b316d446c4379939627646488378839b085c06381cc93e7289c5ba8b7921d62dca4f8c05313d505860d5816282b7056c0b081dc93df1bc48eb49ed90963dc24f5c573075927a662d802a93cf08a465281e292ab15dc01545918b2240ea2f5c2a912da0aa45aa88a9144a2cfc1108954867b199419e87368a6b50c45b2452d8a6a14b42f549e58b06095a4d3d05d0a9a15bc99f909f1186269a0eeccfd03b9278e9a28e8c8d332f4c34c45858e1216123ebc6dd18d50d0605c87d70bb20d022a6c54d0a8a16e24e0ca811fd526fe11e80750061117e0d5845e9377158c2f58ffd1fe926d626c91e908a926be36485151fb126ae46191ac89af135c75b49918a5231aa4c6cc011842476c5fb495d99720a7451692d88f531ea46ed41438286136e05d84db12b925b65b688a917111ea64b6913d0f5125b65618b2d15d205dc5934967962e178c58c494f94760fb41f08d6692932c3c58b8a6f16222c32386c1012281191638686448d871c34361821d13dd215659b8b210bc62ce23fec9cf13ae178c4ec47f5959a446c56c467b8e5219ea373d01d060e4f6a361c70d0c8a290a358c2a7033646e2356c16521f91a666ca8d910862352223dc02708f636720aad17d02a919161128ce88ba32e6460d45ad970e12dc5c540bfa41a02fa2cdc6ad0115141653a8b031b962cc21c0c71d19fd02d613f8b49016a2f720aec15d0b750c3e5598e5d1fca171492f42fb87ae0fe200ec01d05f60bf62fe869885f7007417d82a707020bf41b483c685fb007417d82a7005615dc1c0829f0bbe06ac19382fd0be6348c47a83ef20b24a5442a42fd803a0bec153832707020a7c1b485df021a1b0c353905910a90bee00e82fb05fa190c0cd848f07fd0bf617d868b05fa0bee00e802f02bf17c42fc81ab0c8a190c69140f585f63d2a00ec0f5050606ac34988df0b6a16bc17482e10c8633ac608816502ce057c00e85f511c2230c1de84e90dc20b048d5874f04660aac54c898d0cb900760d580f511be16d42d7869319d630440ef82e902be4de432182e10c0a174400e41df8be6314200ec0f511be190c15581ab0b6a16bc3498ceb003a0ba4141849108d21a4c174816719d6057c54c909d061e0fe200ec5cf003a483207ac1df01ea18042fa81ab0e9e0ef646186cb0b5e167a0a3c29d028e2a620efc1df035603d430085f5118617f41558603050e0a0c33f88d711ea2294838850107460f64282829d0b36081435883491592101c1de8e6e8a0b166437641df835603d430085f50bfa0aac14382830d9233ac2d788f50746192c21583d90356110c280846903be0fe48608bf483bf09f43a186e7256503d60d5899103be03d21c9c643189103d607a868b01ea0bf62ba930b05560dbc9ef85cd128a483462e8283090a123c23487f507fe47fc7f7820b0b5903d607a86450bf217c432181ab192502de05b8fbe81eb03d40efc74f0706292414f839315a103d60d580f5026f17cc2ff87450e4103d67db8c5d050e0a0c2ef81ab0d924de42da88f517a2252407a8cc50f4604dc283896d0a0903d60d586c911ea4de4155828b07b2077c564850505fa120c07a41df8d92167435491ab03be1ff480c8fef178e2e1486889de8ffb4fdc77e87fc92931b245e881ab1f6e23d42da937919d63174155836f129233143d18349026e141c41782030a0a1d3456981ce9293121c248912312922b2407a494999d63fdc9fb87d9041605f484e87c7257524ae5658add069e2b32490c561185d214e55181ce8d071a0c37f870519c516162f987072145077e4f08a2f043a2e2c5b58b6103be161214cc54f10a5081e103829890971bc442548d3a446234a19dc0b9067522be19188ae821304248ad490786d23a9a482c0dd217d23e61208c3e9147198450148998dbe3d020cbc4bb032d214e2a38b6e853307ec14c484b8ac62522421c7451c55201e20e8467058e04123e7c86b0ce91e8e67691968f330f045cf46ad8406082c65a4699874600aa07aced31e463c3c79280f51dd51a1679993271d0519a600b91e282c7058c0ae80308a0b0b4428282ce81c704e440386690599015607180548c4f452451645d78a92)) (q (ReplayFast.packedGroup 6 0x122e64684ab050e124c3958731050214942b98c11098616dc2d5855309163e02292c723050e124c68c8731018233745f88c7120aa1b1c023911306d2066c6958a8b131912ae3918735050e19221fbc56d07d24782185c7390e820d5a09dc297027505a61fb830b0956093413287030e0e256c0d582a90d720a9446d802b20e60ca4241816889571c1c1fb856f035617cc1de43f7861606ac3838703011a17cc2ff83fd0e864964292876c86171c1c2ff81ab0be60ef428184f5054a2acc2ff87070e06177c04682a907b20c64015849107ee0a0c1438c7d194a2654185845f12b2181c2a18afb12d90fde2ff85f303561c1c691430b83560c2c46d408d89ba0232185c0ff1b85023e01f888c811b023c046811f00520f6473a8ebf1baa233c79442b9847a04f418589790061048e5fd9078823b3cac5be8dd4811f0a84014925905721b22046c2a503560c6401488df063200a48388eb915922664047808d024604744d0803105421b248f5867f091e0fdc92c87d91f7a12aa30cc9c515b22b6c5ed8ab6860f1c7418385d08a0b1d3c1928e24894300741bcc68d08f2321a106c0c10941080632182a9035617c462483190bf21e2424788c30ea217ec7ef820109ee41642ef8f9d09c21214349861922421cdc04c86cf09b22a0c106837889730f7490b84d8841b14141068afd14022c62106d05309720832419c00b00f63f9a3e7cff50f9e203a40dc10f0d3a015c7dd47718ebe06343b8433f8612308c181907d067e0a6c4ac47cd8b9a25123e5c56b0072091a3b8c77101111d1e01b91d68d9b16341f785b88d6700a41f9937e8d2b190c660462987d2206a289c01d26790f962b08c9507ca144a2fbc6a9220917ae3208b9e8baf1b340048f908b37063c1f487ca8b17326484088a08aa7110404d453b94ce0d4c56644db8f9a1fdc1ad44ada1ba41b208ac115117a1b0a23dc47b1c051296140895288f306ac23c442997022dfc5bd871313b9107e00e89a6882f06ac4638c7488271d1c324437b80fe273a187c5671d290bee4ae8fda84f715cc4b441f39afe35e43788d8083d722ec7ff41dd8a8214f462241d7855609c461341bb880243da0c4c73b125e06248a341b790ba07c486d418983e207ac0f98188835f183447d40b99806200c3c5883324820452016c2fb07fd00a601483f30a1200b401483f324723dec1e5809700960aa49b6857120ba495486c8ceb0f2606f2016c02d00520fcc91c8f7b0796025c025803305524db42b885590a2a4364091811d085623fc3a782e9159230f405c9005101e21ac6778e7b23ba399a05cce711e3a476c774402d80520a846264029817200b486c802908a23c9c7838a4a817f24c42354029817200a456840b9805a02e486c811f09ba4cca05ec71d094902e605c90d9035615bc154802b0be626aa05cc123234e00a42b782a9050600b486c811d023e4ffc1d8909f241a4c2c2e6808f011a00ac150859b0e52214c05c8cbd128902e66088e150062315c0d781bb0a0d00b601681ab023e0a8439482a50ade00a486c82a9017a02e435a86bb017e1a344a8920d19ba501461940bf8d761ad42b7831905521064564866106da4294459914f12a102e609182a10e5200b4152802905520a0c18c811d19d630449bc80b908322b2409e86a9039e340410183b10692503205cc2a9063200b42b78ceb278e00a4091811d05c20ba409c80bf18f648343a280b8817f0c6401682e900960b8409c8c11055215bc6758123234e06ac08f82a10e5200a4141811d10a6166c62b92c5134e077404685af036e077c28340bd824600b40d5811f05421ca415280290ade0aa41418319023a4ac4568818306da268435481cf05d2239410180bf113900b6016802903ae1aa405e41d785421ca418c81d7005200b4363874f25622b4409181ab182204744d081cf0406019c18882c10d660ba4025889d012e09ec47a41d7805200b40c1c69315a102f615292b0805b0c6401490d90246047408f8df3017a15c40c187290d6a495c0eb846b2282162430f802d05334aac18886610aad00b6091811d0e6a15c415492bd0c3e1aec18c8c57005a0ef20ebc6bb0d6a0aa429d81d705320da452342998ba62a120ebc36d1332174c31441839be60c641b79195211e121426b8695042214ec14582f906de15c435a86bb128a419c14d88a50306198418840bd8542047c86c8df3063200a40918ceb278e135c05e90d9234e37cc0eb81e32865075e18c80d5a6f231aa05ec029023e43646f9831919d64f1c26b8c110246047409a80b90e8a047409183190052047c86c8df319d64f1c26b8c11026a02e438e895f0096025c2da85af234e4de4394848727c60a6462b824111f202f420f84ed0aae4be44d640bd8842141c53e854f02ca0b4a05ccceb26f2304447f899918ad00a686c811f005211340d5856f0bbe14040eb80b90856048c2ce91a7017a1afc35a86bb0e1226a415284850d260ef49f18ab30552043c1878b85126e1d0431a8885110e217c4028521150e0dea05ec123234e436408f8029089a15bc2ef80b9055202f49b0905d12d200ac4d7822d05d20a848be8155083217aa05ed0d9023e00a422680b908560f642d78ca6805313a40eb80b9082640dc05e8029082e16bc21480d488f3231c63540d5811a023c86c8123023a125c5d98e1509b6) (ReplayFast.packedGroup 6 0x2640af81e70566057c154801d0bf60a9c1828b1915fa2c54976911b069e0c6457180f915e10c1615480990c861362159c15f055200743218165055202640f3c4d9159d057e247815e82130aa400e4105922e4c3a074c491000e04e416b81e70932041409d82830d7e4c0436086cd08c60a04074810903f607f41bf83d905560ca447590e1105e11544da845d22de11342834109800e0a0c35f8105260204e416b81e7093204ec2ea86c10d9a0a0411f80e903f607f41bf82ab11d6438433492e1059223d45418723090e1b0c1c482b281d304e416b81e70932041409d86c10d9a118c074845d08c20fe408485151f85041600386c105ae25644cf86dd02090426182830324e64bca082c00705ae04e40f384c3133e1b9c19e40e9800e0b5c36086cd08c60a0409c81e7093208fc2ea813b20ae0aac19290171f860cec28a8109020a03a44d247238d7e1c8c6f14499800e190424c47239bc21b046da856b05ae1b342318d470072091c3dd87d1151612446eb46cd800e09c414b899e88c7001c014819b2136226c1bf833b12bd0416231810500a60fe234ac5f90c09192600e8c5a894f10cc378893a86bf010c1af436b800e1c242b8836a87730ee48fe448b87be4baa204c5730d990e2e2b4864886df0a6c879436ba5124c2c3e643698d264c8a159cf371eaa260c742420f894e0a22079c4070955001e079800723d503ce9198007800e083c82180f284cb15ac65140f398e209940038c332186159c079848f0906340c69542659a4a190c646424d87160294204420fa1b203ca003cc7106d603cc1078735056638143e38007213210ac62d8265049a0da46068d251a0e16f4252862b12c50dae07982b301be4262159cc7101e60dac1fa8c0d06de0acc1438d2486df0dac1ec82652662043c2db8c8c86d70dbc70f82b309160f641b58bf304ca323408793431a7e4cc460e436b86de387c1b5436f850e0aca1b6c56713090ace159807918fa0acc03c90430e6a1c8c00e93a4856703cc606808d07ea0acc1b5c08d19190ace00e8e1e81e703cc68f836b19ba0acc638436b981a3374079836b135a319c66192191a310dae079831923d501be154806f0b6e0262079cc7106d603cc619436b8d2a1afc34a89ab19ba0dac0378c4b0f761f446778869124e10ac60f8c0b0b9e4a221b5c0f306d60db41b783691342190c14492471be611349588cbc8d2b03cc66e836b06da0dbc34a89af005226843218289248e37cc226932707b248a45d88c7705c22b424d7c69513563374610806f18961ee44358cef086610bc60f8c0b17a21bac33a4695935633744d686951a3126b61b4819a8d2b30849df87bb20be33bc3e883d907b610cc603869514a926ae66e921b1a3126861b7836900520aaa079c0c1091603ca4b8c58f12e126364ca86ca92f71d04759497980d244c4046909a92ef0554682496d80b625b4471c3ed11c525b684089b892d70aa450d495d89063d224adc3e91e95255e2189006928f10cc4a34955899e2d92055c32d01560e924a9c12d1381254625d8da2929f379c0e58f32928f1bc42b18946927724ec29989ba81230234048493b8ac619e4858886892631f2482d8651185524be21e8ffa87931a2c4c840378792384c01b8d688a5306ac28385290d161664635491d8c1e0a4a47dc323039d236e06e89e6919f0a1c30185f32512269c3018e3906d23044821802e9167406c17448a18b020f842d2489d90d622aa443c5672791214e7ca842d1eda123c7d88ead0ace12442418e4f19463e8a411c18f02a520762b38ca2900f04b491f8ca88d874ba47f782d08d071bc433a44c3898632ba091c1ab024504ee2ea813a8c5315944ab4427807618a217dc10b05f50d2e1b5834a8047008c21345ff847a1a0a103c205040d0c1e04688408587180c2ff41e78e5a0c1a036c06d03cd06d60da82c28c8b1b0c28d86448677050419d47f9805202622fcc5f912a90f5645a83d48f331fe483e42418482201a3c4c56516251da60d5897a884f00543cc442183562a9205bc427016e10823a1c94f1d591a3e04683fe8d1b2adc5338a0715b62b64307821521a918c629d8adc855f0abc0b4c6bf02d117fe586801d0b331a2c0b445958b5e25aa232c2a717ae0a942ef829f1696183c82c8bd713ea519c5ea444f8d1e16d436443c98072010c6ac41c38252304c0e141278c461f1c0ff8465079216342cc8631234e049c1c48fa91d96393449d8eaa824f049c3118465079218c43e381ff079b469c1c441d787da366a093c62308ca0f341e4868d0c6226d42ca858d0a7a113c7558da31f523e4c7268039024e37e404d842b05023b842ff9242824f188c23285991d96016c7c9838b0b1a3ea42b08039046a06f42be8549014a091c3d987b50f7e1d543ad9187024e04ac09685a105d63c047d0862b05a2483c19381d6822b089488781148b2b188c23285950b1a06f42348cb30d961d3c15547318e623ab42af8e8c8e6315842b68f6c8e571cac3a0873d17c51cae5dc873917751a3631181bd0c620262324c3df19421da444b45d787d6157c2eb408fa486207404745ff90461ef412445aba60a3214032806718c9154e1268265244601b40388c648a4b32e4516938d12b912ae7898ee71b063aec78889771e15122e249872b0e46122c06e82870e160dac1b48a6b1995))) (q (q (ReplayFast.packedGroup 6 0x283c5028a15071205dc504440d943a286c2f18a10876f09d415543b58faa024a1d0c29b26ad0e7e38286cc872b47bc7eb88a080671ad42e98032850b06ac1c39105050a02f21c3c1ab0c863502186c53d0a7e2362176c59d07f90aee38f872d12e5093e505831b15bd086e967863881b3007c06c42078072355a0fccad9040e2b5c10d84f103f22b7210dc20715ae2b6456d8ab71226299c47984cb10ae21744e2904510fa086c56e86db0e8a0a94566910b0fea2f6424e8319159216744cc8cc50bee099c45f8e4284372b6c56c8ab70c1e299c10d9450840f2b6456d873f0a3a217443e8ab70c1e07e456e87450d1643b431c85df0b3a02f45a7910515960c643b5910b054a27120fccadb156e183c15d41f78ae2213c2dc41f5861a165c1318021121d07be7e691a2822b03bc08a41e985160be44524005800a41aa0d4c00522950656002941c82d700140b54133800a07e2098c0050f1d040600287908127001438c4045800a2192020c6c518d21aa489940338ae2196c2ab40059a3604cc0198045000a0fa4287850b031e12fc423880f073e15940498041050e320a002c093000a2fe2049c005181e00cc09983e9031e06a2002c00500d614640204005800a33ea019cc55026200cc049848d18a9024e62a81e907d231cc8d08809106e205401981950ae2024c0c98041009e0014288850d0a1e06ac68a8cfb197e11c423781010b1a0b7400685330c9632b4103840d0aae3fcc9d38d08832b065469041e9832a3484607819503de001467d83f303d107be60780291a4107a66078005230201ac67d4093832a0104027800503d20f641f48d2119f6303c0358029012507a663981a98a1e142c42291a0832b486463940838dfe1b9a002c0051a2a1214019400582661444286850f1a360f6c0ca847108de001404141958a22143c41c883b102e203c1da83b70a4e3352041c00b0a5631041db4041806601042498c54808300cc02084851a29010661a8133008200cc0d4883b101e21a469385750e1207a42178d0926f6190c69080831a3504ce66f848f006504c6019849519bd040632c813119ed020e1f38082806700cc6938d2d0202337c09981951a2904ce080848319bd040669680331a4e158c0998c3518e6011c080900510261ef4125410183ee3454215848718aa417c44183d90f761f4408081ef03ea16ac60741ef83de303c1f48d1a820310b46848c250a8e10ac267904905ee04049c98d1b132a2a2c0f78c0e83ef011c44393b483eb158c0e081e118aa166c68d41ef885610b4684811f11a507a65538c72826734b40198d2718e607a466f80410ac610cc80288130f7a04cc68a8883090e31520f4c13309063452099c13319be06562488c55103a31ca099c04108660e82047c569072a413c405853110e100ce1438c35199a34b4047828705da00740198c73050604cc68d93bf0f761f443d988150a1a326c66f8c55277a2a2c08c8d09181e34542e7922924a504ce9df87b3106e04cc9da93b6826705249df87bb10921ecc41b82830a1e142c9da8195026613020cac48719cd04ce9df87b3106e4ed43dc87e910d61eec3e887c9007e15ac0f481f503ee0e1c54591db23b219d42998c9b01463ddc0998351032a445406441338f9200fc11a871703de07a40fa81f7014609b47bb8351069e032408b87870f0a04cc82287550526093c18e40338a1a15dc90483ad2036120c019862d10462fe46218c7f18f2063c4a948238ad6208c7168ca3199d208e9df87b30f7620dc3cb93b518b234c460a81cb104518b661485391871110e2b58cd885db10ac61a8c73277e1ecc40a93b108863422047cd2d050e023c2158283021e30d4639856b0f4e326a047c283021e0a1c696851105da30d464d8c730c5a342466f842f011d0bb6696828705da18b6141810f186a326c6398ccd014615ac3ee849118a90bb61508c730b9e50a4154828705da26846968c3519be34849df87b50c5a1d6c67d9259191e44bc68d42ed8a22143c285808d262a08bc59693d7164d0ade17682b690a7214c7d749a3850240540f1479b84464e220cec07f043a216c42e879b1f9606740f883848003000464b457f8afe0c024bdc91d208e25ea4c6cdc508663b32003c0071319165600385948573001c15c45ab800e16aa19fc007067d107e003841e82b7001c0ad49a1800e269a19ec0070679077e00381de816b001c05a4073800e01ca4cfc0071721232e00388ca821b001c086499b800e38a21e3c007078d265e003899e932b001c6324993800e2a7a400c007100104f6003813c930b001c79f4861800e21822e9c0070ba5260e0038ad292df001c778495f800e315a4acc0071b85198e0038662928b001c688493b800e308a000c00700011a4600386908b53001c2d44689800e1a22499c0071265249e00389a8921f001c4d1465b800e196a475c0071335226e0038996909f001c4ca4665800e19923e6c007132504fe003813e8e6f001c4af4735800e2562391c007109d1b9e0038944826b001c09a46cd800e1cda108c00704211b0e00e82888c2b25bc860808d26c1130e1f69262893301ac9104463800e08fc487445d855a19bc0a482e6870b087488e433ba4b24d1c9e340b98446183407880b90c390c163ed81ed15750ace1c292da83cf136430a845481f313dc32182a9003a) (ReplayFast.packedGroup 6 0x43207dc0fb03561c7c2e582c6824b11c452540fb855216642b7937b037a0afc04681ab0bbe02bc1cd822901ba279c98a8ca5024a226c07d816287371674154839a857f0afc2f981ab07a90afe0d5808d057e119422385f507f2163434042bf83560aa42b782a5011a0a0c174849105420fe433d858d057e0a1c98a8ca502b6117c0bf8fb708560f64535868488af063c5b14113a8d2044a201c40308ad165675793271edd085e46186ca838f085c06381c68b13258481f902c8ad3227c8b582908ac71aa43498323235515163a582870c2e317a071d3dd01c512fe22983f91b81038e07480e28973261c17343018eb20c02236c10110c50c362a2830c83eb1c740fa44658c860daa227c5672005001e3528006879306ac1e442798dca09e220cc5b70ff1036600a80d8840f011c103413b8c8204ea011c0210045070e05081c287ab16d42ca43bd87b212e21dbc3190831056e0ad922486f30f644da42e383561e8a163c44f07790b1684b93508587286c4eb807f162d0aee9d48ace84c71cdc048423984ce194a113c1b1057a229a0d6c4f714e102fe0d582c304c60fbc24193e309222b443499379057644041d383b70b6e06b438e874f017e23d433682c705820b145cf92b107aa236c113935f05c502fe0d6874f0586098c1f7848309222b443498051057644041d383b704720de42db80bf07aa329446d916526be089c1e9911b14790b8e793907f1cad089e1e98a56835b0b0c13183ef09064f8c2488ad10d2601449bc82bb074e0edc11c83790b5e16dc2b9859f133202fc1ea82a505c6089c39592b1055a3c9c72b837d0ffe200c3f1885f0a422f848bd8b94817f02fc5cf846d03fe06b428343d5892216741e98a5914ae294c38989b6876f0b0c56882630b5e16dc2b993650e9a41648d38491035607ec0ff848f057646ac2cf916505560b8c1db81f505390f4e88082b2824f22d409383d48587098c2b982c30d2622ca161c263220227c41598a2884c7060c364423982be0a0c2bb85df050e08e400e901b075a00541618c5d0c0a10fc2e683d3055611a42328263139e2c8c57f8b1b0cbe41845ef8ad088cb154410281b9139e2c8c57f8b1b06924d7c32f43d3847200742ef829f08ca41644e78b23157e2c84112863d09762842161c577047200740d588cf0be60b0c3a487091a450b0e2f98239003a233c2bb81ab0506177c15582c30bfe00bc84a42c3945a13d45918aff16421a8458d4239850e06ac1418577021e0a9415082392412406c6529225058641e4467935f097d0b0e2bb83ad002a482484f930b18ba10fc0de845f11320f4c9af8c8b129108e61ec82c30aee10fc0468ca518ba226430285cd08be3edc9859315021e177c057856311d61b9c11c86a9062a1e641b48506847305fc11c4563a0c212fa2abc56b0ace3eca0e3c5e3038d041608f81048a8f3b0c4498f5a8a7305d4862452b84ce19c2293cb6716ee27e45a0451f8baa176439a451d8cfe118a127c24f15dd0426084802a8a2309c4144450f8e1650ca13cc27906890f0e1e18047007e379a286c45111bd0f0e1e18e8c84234a1c30f862311ad02ee8db80bb0421142e366907110021b1a278c6a9057a250496682a112e241c2268d18b04e2222a267c6a91181067625d819d24cd132e4b38b0c8983249c34a44bf9bba3a0c7a6932b1db1107624786c88823104420e4097812e2a2a25ac19123d9109e1f6896c812f204c3bc84268123024404b43d58f8e13441ea42b3a5b60acc5a6439f8dfe0e7a23ec0470a7111c60e78ac888df189c14a8c26816306ac2c287070e06213c2b781ab0e1202c215fc8fb02fa0afc21bc69d262910be3e88a8a86f72c341bd8a10882f2dd44f08b4517162e2451780ef10421e341c243f593b62db459f941116d50cfe3e1884e85932b24079423794c212d4531414f807a08dc0a780c311cd08de3ca87b92381077e08f8690827b3ac47098eaf1d061d7475440ff846e45ca058cceb03bd02be3a690e1003901464c78051050202bc07f83f507de15cc06982a1092206ac08d812105520b9c174833f027a00c45ce8077040616bc36088cb0aae44e416a40af931e16dc0578649082e263a057c491015e0c9c17440af815e263c1d18165003a0a0406b898f0b5e10bc07f83f50ae60aac174803705161ae436088610162158c12086750cee1bc4327895c8483222444887c90f7a091c75288951cc902c67578f971dca32ac72840af931e0e8c05881ab00a215cc37e80e7015e16bc44c8506816301444c783a309ee039c05780b1244630ec37e84f5003a41640d583f507b215cc3a6849105ce090447a913905aa335c94e424185ce1b84160865d14d6150a07fc0ff0ae6263c1f7824101fe263c1f791950592515418b42c98ae601444c783ef01fe0b240d584410dfa02cc0b282e7058e22d417bc7670e690b260d591950bd60c5a120c05105d20b84120844101661ab207fc98f07de46541fa857315124f1c220872d0b120bdc8ce871f0e5a0f64363832720c606ac18c871f21c203fc22087270e5a100415480c1072e22d423e84ed0cda2acc16b82c908de10dc2a18827152e2a5442e906888df42bc28f4449866a4a6a217c2871f66394c17382e9131e3ac42b390d91b520f641f78f891f5a01740c7836d235e3b3c08784490b1e154c5a841779426)) (q (ReplayFast.packedGroup 6 0xa8419f80e705be0aea073c149092a499497684e702d102f62b886bf15c60edc16f849503cd02ce33e81e90e4501ce153819a80e3364c0c68e36803f007c27f8072803f01c4059801e80e315040c08503017a01c416940bd8a8215bc05e853f047a25c415188f501a902ce14a82a105460a2c0ee856f051215cc29f85590a061bac03a84ff0306176c01b80e701661e4a073c24108fe19e432887e520be3bca038c4ff01cd007e2a081810ade4c0405e82910b1e140c879907d004201c41698313003e267c36d90ca803f15bc05e907d0a820604879802105a601c418983190a7e007c13f828926020a4403a8121021a0aac27c85b3093d0a462c78503053e241c879907d133e0084038837f22e901ce14882e100e60a7c190907c80e70a44170830905ce140c2b781810a7e0afc08682950512013c03984f501f10436086801f0aa6451215fc58f0542418a148c181241615bc05e85410a06039c47282d281cf15bc00c8027004243cc64f82a101ce0a220c0c53f0ade163c36e884280eb0f64130827b07b21fe41ec826108aa32e43b680750d5e060482e91ff184a2942130c641070e06ac46286e6846f363c83841b78636437a0cbc2250a4606dc0cb42058e7646320b5c16b0ff5080611084bb2659043615590f3268e104a07ac9370dea00be4b28237127e2f92015ceab1ad2384c7588ead084e396a00ecf6d1d8631bc6c9401b803a1d3400d802b09e60f1c82c802e80570a9c32185fd003a1d4407a85fb03363f7c27b8283040207ec0158f4b14d60d0c1a482d91ffd00ae07a801d203e18c42479335159d0076086801d091e00aa086c01d02e6006c2ef802f053e0c5c56c8ab7097a271207cc37f046500762fe85fb00360074086828301f202642838cc502be08147418f33266a417a102c2a714d50436321801b003a00ac22389a081eb007400dc01b0552111c015401b81f617e4154802b075a006c80d820513d2123c24189a1250e266c08680fb27c60e2407a4205855200ac22384f50fde1d3426040d581aa020e3a28205267a4cfc35280830d8d08160d58584828309c45164135840a07ec09a814105cd09662f184db074908ae0469056842f361c7a683ed1e95078e3a7821683b31d3c39041ada4b6225a0c1c1ad0092060c82c80291f6a245c04882ab08b2039c0338994835b00a448b81d90ff20fcc0c1905900520aac8ca81ad00d20e8404881e3084a108c371874d1305078e0d991011be6078a0d6c1b30306440412c8df3045606b212cc7f907e6060c82c80290556465429b85ed0e5e0a72115c1c103b2060c82c8029055606cc8808df304563c3c82c85ef234d08ae288935e83b324640c1c18304b2041411581d903bd0966014818305560a040d58fb5033608a60bd897c830700a40d982291f6a060a114c02907e602620d9c029003a44040158228830700a404c9101030637cc01481ab04b2153c3518a4d122e1d9c9298425256e465439482ab03661d3c366846112be0dfc1634259a202060c6f985b50b5e424414441b38b6a0c9435485050622073c3308b468307060c0d9809100ce00a404c86b3003a022c23c90af1f563eb47a586f1164906ce0d981e2845341741d8933d06d61d1435286c683c700a404c83d91422012c88090e503c62eb40c893271c25078e0148229013106ce880804b0ff2012412c81b303c6012401481ab11ea147c36141e38d7e11e485941b383360dfc1f980290b3a078c0dc81b308ce4e7c214425980520072114c3d921b23f12070c0e101ae22ba0b9c173161208a41838a788453098459d8291166e461442e8fcb02e62c243a7822913ae089449e893903562b6c3098327053e2be48188ac503f603bc8b28117058e0b0a0ddc0c1037505ce0b982590a0229e212cc26116760a448838b3682f71884675862511ad05ce1308b3b0452275c1488b37044a2c8c894885d10c63f2c402817314f2031c0bd8961161105ee11489d7053e237456241738356286c15f8adb02ca13b459a817304b223b40bd808b078a106a15fc29104522c5c59b82fd14350966263822913ae0a4459b822504c22cec591912910ae20ac56d81651dfa286c0b993d7057e022a0b9c6930452275c1488b37044a098459d912910b61f8c59784b902e609641e988de860f4e7c56d426185222cdc34582290356286c1308991162e0bf604c82c312a1098627f841f04c10afe1d7840316510a4614884f714f10a4627984f51676416415f829116690afe11489d71646031c584812f16750a461148b2320b22c244eb829115f241ec1554291818e240a114c2bf26ca25ac59b82fd04523c9c25b8b2f0d4e46b414842fd86e20c6492f8adb0d522394148c29116750afe1528b08855f1a9c23d429186e2446c454834f24be2b6c2788af884b30c64191869315d60b9c34f912c84530c649b288a9166d08368618c951f5d05fe822820d052105a658c8af114de1a1c57e4015802a007c12c88c082c703ec00e410d85523edc62e80fb0aee10fc1d68819250104260bf82ce81f7043424780fb02121b22086c0fb0d1d042604680fb07fa042424880fb060e043404682a911b60abc2fc82a124b218141ec8543050e0a94652916514d5043607d808d07fa04340d586ff0e0a03ec34486f2821b03ec15486b70d7a0c1c26040fb81f605a407d82a905fa) (ReplayFast.packedGroup 6 0x21ac0a38dab1b1a3c146bb80ab1b3d051e8ee81f30ce904ee15287f9064e006c059802d016e0a046a182bb028e04ec21585350d31051e6b18d6d1ade35946a284a71aa904ee67789d0821705cc56c8ab7122a244429c40e983c24ab2059c02d01660c9c170813901d20a042828327054e00b4170810b0a2a1d3c81881fb05aa04769bc834882171d3c81881fb03560b1c2a791650a0a0b52074c02d01660c9c153874f206207ec1708139045a518405b81ab0a0a4de467588ff121e213c33291650a2623d404c80e90712368c7c6837a81d300b405983270e9e40c40fd82e1027233ac282890f22ca06ac33288f528c202dc21588ff071219aa071cd871ad236a44258da68167038c3a7838f11fe40c40ff882f07060a9405b82a7053e430407980e9016612fc67583d709921f1a079c5df0a26058c2c68acf08a61a32074c0e30e9e40c40fe838f105e0a7c87982a5054e23fc1c180b703560a24079811d107e03a40b98915156e271429c8ad881e743044179065058e0de456740e3854a02dc00d80e320b20a9c14f80f30512042c280811d9ff604366f98ad08217006c15280e3016e4164153829f01e60a2428f86b90e9e19a413f93db2876141c334827f21823d74243810b0576364c6d48d6908fa3682085c1ab0b6a10847f8834081d345fc4cb836f039d038e09c80e3255a006c074828881eb0ba4073c2b3140d02de153829f01ce416419382a5016e03ce0608618816f039c00d80b7090610249f1832520b21ae419384910e9e0a940d5859d0512147c1bf80b51346363c366860714ce3fe44ef8b851a722b6205bc48301ce0c9c35f801b09224364152857313160aec05b40e7892200b407382a70e9e15cc0d5872120ba0e8c1e98a0681cf00b405ec49105d102de6d38d871b5235646a78b571b4102ce0b9859d07062adc4e2941115b101be09987d3123901862f190d0806709cc54c402d805a1afc037402f81de1f843cd817f0ff500b6016802f0d7e0e0c3498ad8805b16742b8802d0d7e00bc1c186bb2062084c0ff80330a2a16e42c681fd096606ac0b98389265a3efc67a40338d7600bc35f903103fe084c01681ab0d6a167416385d3006605cc67a8f5e8067187c3e3402f805a0aac05986b50d761afc2b8802f00c24d94019888f0b7207dc28a858d0d9e02dc2ef839f1b7e13bc559866f0d264674564840701ea3c9a05bc571005a02cc155802f00c200cc2dc858d0d7600a483e86bf016e02f419f84ef0d26122445182c8817b1ad435f91ac816f1aec0178061005a0aac06f8571006616e40fb844d09aa1c0419f403381be06ac01486bb0b5e058c1d1844d07f216440194061891e00b415580b700c206ac35d85af0e4e00cc463802f016641f452381630052043c35f8f271b0a1a4c43380e6816f1ad435f91ad0d7e00b41558029016e3614793806102c60f6401780b320fa1a4c05e84951c4e063c5118ebb1e2a0db473740bd805a02cc83e82ab005e018405b86930d7e00a46c28f2702c6043c05e80e7898a3aec78483f71cdd02f637380290d7e0fe42c88866816f02cc52340618166291c35d81f7016600b4155802f0ae216e405b907d0d2600a42c686bf1b0a018436d88a309a6121425540b78d6a1aec35f91ad067d00be0d5802d055600a405986b50d761afc2b880bd111e16e40fb905d0a2a40742c686cf0dba1a4c5648d85005e119403080e7035602dc4338b7081cf119435f8571213202fc05b811c80c31afc79383e31e3d00be793810f0856037c017926507c612542448f211ba63c2c22d8e26805f4d94793802f27c61404541848900c100be337802f126e039c4828a8306ed039e0a489f2817b06ac01682ab016615c42d78d8f05961b9c05e869325dd02f61a28347050204ec0fd822a816700b435a86bb0d7e15c495580b30b5e4ad4330846311ea249c2e98693017a0aac9b2881901ce363c8cb8cc50512037c29440e7930a1e640bc8314817b1ad435f86bb017a0eec18a40bd8d6a1aec35f8799206207ec8b240b38d6a1afc2b88969062a05e40be81fd0ff21aec955802d206210dc155406198a62b3a016c6b50d7e15c403080b3005a25a43ec831504160a7413880e6805b123c2b886bf00c200b4059c1e905362eba016c061017a1afc35a801505160be42d780b301e61a4c37386bf046e14649bb802c81e7042c3e340bd80c21ad435f8163017a0c4414d85a9051102f60b1866108c60a22059c28b05f21ad435d86bf0ae200cc2e9829b0531018614582f90d7e02f40308d8f02f61b9a030c0bd0b5e15c4030936d232a02cc35a86bb0d7e04ec28540b38d7e0a847da828b05f208a436140618ae21ad414582f9017a16bc05982a10d760a7c079829b0b5219743ce86e70cb6008436f82d5090219743b686bf07b21a4c5648f271b0a0434713818f14463c4478580611dcd0436417815d0d8503ce05e86bf053e15c435a828b05f216bc05986bb0d26147446b817b159247e451685510ba63c9c6c2820b021a09f40b48147119a03ca0a3c163053e389c0a3818f074e01545088a231e1905a624483f8821b1ad424284b0817b1afc14f85710b7225a444780bd04e20a740ff820b0966291c1e68f26817b1afc2b88969017a039e34988a2817b1afc3fc829f0ae21aec4b486b5017a46b435f87f91b0a0a7c2b885b90b1a)))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc6f383c30de232c4299864f21d23da421589551be5006600182831db9000e7998e8d00323dc401086eb00063db419a940a8007008400c80031ede190c3758f711d1a13fc0d98d93066a1f2a010c0031ede00841438de680433a3400c8f710ad6000c7b7801b1e2e336c01f80a3277e1ecc3dd87b90f6a1f243c0886b0fd21d6c0188f77102209a429785330b86171c0108f6d0ce6168439c81a90c6e221443f8829208a10d4067888d06a6227c179831c80433a3400c8f71277e1ecc3e4803110223d94010800317a23dba018c02102e60cb477983310656008474680191ee24efc3dc87e910d61ecc3e480a30ad6000c7b7801b1e2e336c0188fb702120bac18e80710c1e1824136407186e60d3c0d4864d0ce500c674680191ee24efc3dc886b0f761e04051803f0856033c1a8867480433a3400c8f71277e1ed43ad803f0ad6000c7b7862b0c863db405b85a10b061ccc76140199d1a00b47b6873128161ecc3da87c90eb600646f380211eee14bc018862b0b4100c60018f6f1d1a00646f380210e1200b47b6940b0f661f242e48f650aea4dea010c0191d1a00b47b6940b0f761e5c195832d1de63fcc71b894f1c6e000c7b7801b02a5006600182871edd000e7468019004200c46c98f330a56047c0018f71005a3db4a0587b30f9220442648f64800716fc2b386f100e21f241378003013a091c3dc87b70fee21dc1ad900b038210ac87e40718de21fcc43a835b20160704215810480d7194464e8931226900c67998e8d003200e42b380711e2e091c3d987c9102200c42df826b0c1e09bc053809d001e00243dc87f720b61efc3ab802100d6379c0278cdb061604ec779813901d2051429882571d86101414989bf208a0ee47ad41459d1a00e42b382470f7221ac3d987bf009e08d43d881451eda00b44558f70828b27942c08ec3137e3d6a074c2eb1f8203a209dc26f014e0034004826b18560ad415b82ef0cae0ed414940e99d1a00e42b382470f7221ac0ae8f7080e33a3401c80210b7e159c799807105ae0b741238ef31ee224c43d9407180423a3401c80190b7e159c0388f71005a3db464a87b30f921efc135828b02763b0c3e082eb1f823bcc128848d1ed101c6010806b1bce3ccc0f0804f1d1a00e42df88810f6624c48e68ef280d73a3401c801923e61f243d98c951eda00b44408f7080633a3401c8021003216fc2b3824712c61ecc21587c923e609bc6f3809d17260aa40b94021803216fc74685671c6e010c01080311e2e01c412387b30f9209bc00691ec806338dc0188f6d0042364c7468c950f761ddc00c85bf0f661f24137800911c63daa018c319003216fc74685670b3a00b47b888830f661ee43db87c90fee21dc1358f330de217941af83570c1e07241d940219d1a38dc02180190b7e159c01083191e66091c3d987bb0f721edc3e487970fee21dc137826b001a0a2c018859d005a1ca47b88ec30de217949158157051e0d5c10a83b28063006474680430ace091c3d987c923e6379c024803100d60242018ce8d008602da010ce8d1c6e010c00c85bf0ace3c5c12387b30f9247cc13788111bce0024006809d1eca00840168f6d1e66047c01881c1088a234a018ce8d1c6e010c12387b90fee1ecc3df8fe706aa052418d89e51d8500860d580491d1a38dc02182470f66416c3df8f7102f248447b48ef3028a00c403580690a8e0bac174901680330cac0a38019004203a40bc8f6905d240620bcce8d1ee2099471b40e980323dc47468147065604e407482d50c963ccc378824482d301a404840e985d603a20aec6f10cea3dc2074ce8d00323dc40108f1711ee1edc43b87b90fd208e46f385bf1e66402c21581e1020a364c7b58193063d00860a382391bce008409c82d701d1008671b80191ee2051c19580211ed24064191920e80433a3444187b910d632a47994019828e0cac7468567005a3fcc3308f6d1c6e010c0ae8f1705b2480416982cf1d86006401082eb048e1ecc3df87c10122364a0aece8d028e0cac7f98e37008600b47b6875f0f761e5c2428f6918da3daa0a9c153175a3daa0a4d05100e1051e779832d1e6504ee7b8802d1eda3a3492c924b1eb504360c381851e2e066c6c9410b8146096443740fd814645a48f240f393962ea457e40b79eb63db41ee9278816b3ab47588ea91cea242470940b383424a8c61840ab853e02ac0168504815b2e244648416815702ac15380ad0ff20e3c1168383016600b405b80f302160ba407e80b481e70ba4079410b854e02ac11680ad005a02cc05b838f0ff20ba428a82bb1b26361c6d48d591b4e35d4378890b0f9e35f4215902718760b42056c0ab053e058c056874f206207ec210802d01660b9c2da838f070602dc0d5937919d6076405a85dd0e4a143a05ad247050202d2056c02d015a042c282920e821700b405980b7092d02b6055802d0b6a16bc3a7903103f602cc05b81ab1b1e0d247b3849681570a9400d80ad01560a2205ac44d021902ae19380ab053e16dc06090590c3102b605b802d015616dc0d5851f11ea02cc14f8327064a0dfc05680b520b203f608589c481570c9c19280b3005a02dc07e82a5064e02cc01680b7054e04ec24b905d0ff2006c15d90550512309405581470292358c6b68d5f121635720a4c207048d051e6cb8c4b1add02ae3d987b90f92) (ReplayFast.packedGroup 6 0x2c21580a7013646fc2ac811f1ab235a46d48ca309063682018c03100ba047c2158029072e002c15483c3054214240348df31c7e42340588bcf18ba0f9c87a866680d3002c92a8509054210ac034808d0b9e30b49ae842b00520aa441a842b055214f4311896f18b902361cb9109131a312c3da875b072e00a4a03912f1f1901a60349039067648da035c54b1d550176018805d0052002c28486c880bb00c4249811f0052043c3b08cef1b723ab470981cb019a1e0c4098942806300c46b4802d1b4a48646d1403180620e5c02e902719de35a202ec0311a9e36a46b4856d021e0a0c6ba8d8701461f746ac847d090e3682018c2871ad2369c6d4805f008e1122005c08d0062002c6d283fd278635c42c18d6907b22482005c08d01f600c46d3800b050235d42df8d690ace361c0d580d301b600b46d4806b1afa01741f7805112ee368c3ef8d9915aa126c6d0405d811a00c40ac8d688063002c06980db00620a8408d8121050206ac02e813f0d3a06ac07d8003029e00ec04683d9021e0fe41ff867b075e1f341e083c5005a050c04b91e1011237d4993409780063abc7418eb113c625fa02ec0fb0062000c0a782a1011a0fe41ff867b075e00b40a98eaf1d523aac7418e5b1d62201c04b8e1300ba39d20a9c0fb07b2043c8f080891d923b0476786f10ee9045e0878e5b18c63ab202ec031000600ec00580dd01b603ec1ec811b024224cc16e82d708fe417c7578e830fca1bc46684031854200c402e84911c250176018805d02ae0aa40b9800b01be037407d8a05081a183c15284f5156628647af859d082a281a02ec0fb1d5d00c61ec810f0062403c04680fb07b2043c02b805d00b6045c04484571d9500c61cb808d01f60f64087803123c23eec02b8117014e386208bd25921e60ff2044cf8724b23b32018c5570ace1254728400b811a03ec1ec810f0542054c0ae800b1ca235642b391e11f76386402e92591c79002e0ae8117011a054c01b82a101f60f64154810f0016102492c803102d21eec3bb80850112016c0c78eca80630234150800b24b2045c154840902ba054c01b83d91b4a4d0c6b8400b82ba045c0468153006e0a8400584831b4205e40188da882f3023407d881d1b4d002e07d83d9021e05e42ab82471f7633cc3d9800b00ae0174762818d20b63c7c7c4825d06060bac32a8ef882f302340184169848e083460b415d822e02340a98037054203ec0878eaf1b7235a4709815d0ede1dcc3be8b5f1d4a10f42418ea9071a04b40158e9b00ba4fac732823f125e17b401086610af243e2015c2a908124964247802a82bb02346b483d9021e02240abc18f1d55045e0468153006e03ec1ec810f0006045c0ab839d10261e0c0ac8db91c2603340e58e8282b326240014157800603ec1ec815682a703ec1ec84910006054c0abd05f2211054e0a980fb0922045c1e1800307b20e742ca9327101e20346dc8eb110d621dc4a38e8282a70234248802d07fd053e1cb90550aca157c0168fae829300b46ff4147854a4d946e7414591de009209dcbed069e093a08cc33d05cd045e82a802d1d25043688f86a9005a46aa074c5e30589033e03f819681973d343788fb0816f3d2c3788fac814f124400140a59b0e3a0c7a88f490c9e056204fc55b1d5d01c62d68a3280bf369c75a8d8680433ac46b480211d0500c601683fc8043384c75488071d5500762a28288801b01340b44003806200647b780210e623db40018edd1d1a0a047998de721861ecc3dd87b90f7e1e043fb800d05160a5400e81731d8601e4317858304aa094c004800b00ae017c0078e37129e4fcc3ee8d0f0bc606dc1ae400f80960242006c00f001a10ac0018edd050200646f989551ed20f0c7998f6f1d1a124c4f78f70801f003421580031dba0a0400c8df312aa3da45b284c71d1a379c79981191c6d003600c8f6f1d1a000c76e82811bce430c3dc87f70f761e0479980210e62336c038844d248e0cac05b86ef014a38dc4a793f3019a0d54004800d001e027c05083710446053c08681330262200c3c280a706f902de0018edd05020064038844d248e0cac06580b7019d032e74680031dba0a046f380211eda3f440018edd050202de4a78e37014b3ccc00c8f6f1d1a124c4f6407180323dbc74680031dba0a046f390c30f761e043d9883700423db40388f6516ca3fec26380b71fa2032c05290e912aa14cc23a8f68816f000c76e80711eca491c5b280191ede3a341408de721861edc43b8235016e17a42968b25157e139429c8b20819f043c00c8f6f1d1a000c76e82811bce430c3dc87f71e6600c49ba8358816f000c76e80711eca3fec5b280a509da29c2053c117070a0ac2052c0031dba3ccc00c8f6f0de23dc4140894f1c6e0b6c568407180323dbc74680031dba0a046f390c30f6e21dc3dd87811e6616f4052900b27e63dc42498e36803b0084001801d1db900c674680211eda00c46c9862b0e62000c76e8c9507ca1ed47ad875b278a3b0c26c93ee806318ac0018edd00e223a4140803080e318ac0018edd050200c413b8019004201c40018edd05020f0c74680211eda09243da875b0c56379c00c82a91ede1cc49f8852f013b30642d1407188561d2c5ac403180323dbc7b285bd1d1a379c6f993f0803b0a2c14a801c804300b47b88e8d00063b7414182811e66)) (q (ReplayFast.packedGroup 6 0x15c0c78df880af47b42b0802d1bf5013626e93b8807304b42448df6800b03bc04980050faa0bc444f4033898636641f08da4805717c400d81ab0725009e013801b091e00a60d58136804f057c00d848f05ca15dc2ef843f02c600240d58447143e120c7db80270d920acc2ce8a31136628bc09382250b8a28aa013c1630036287c9b48483091e416427b82e504f2101c05240218b264a1a00bc7af15b1004e0138017006500460b6816f0ec500360d2813280171bc4187400980260024006801105420a94005802100064d9401483e907124bb49fc8ae2805300b41548ceb26ca000c0b9859d00524f1c6608f8d0cd500a667a821b162a2b0c5938b0707be097c24e40218026002c006807900220aa4004854d20ba00b41509315081215cc2c988c3278e46ac13d81cf072e029c20482b3011605da009c00d00f20044154817300160024016859d05420a9498a810f06324d949768013072e102413d85730b26029c762808b1c1233249e383890afa33d47d68ecb1bf239343d4802911f607e2009c00b001a01e400882a506324d94976801b0006496c1f48f8d19dd002600487310006003400882a10016043c009802107d62af4015926d254e47849938057131a0224815833b080a2c3a015c0031b723abc91785d68043004c0088009280e3ab46778002802700243988003001a01e400882a1054a4c54652800b0552043c2ef801b050602c4010927b07d64a2c25480130f4e10ac62e4021855205cc5078afd157a087c3d687ab02b62b3a009c00d00f20044154817300121cc400182a50016043c6fd8ead0c6a3ca47718f4d091622143d380a301923e1442f908d03824f0c96888f314d618c44a0822f1cb900260068011001200ac1cb80a71c9e3ab403c803702d21eec3cb84831f4604b44568fa8801300340048013192a1eec3bb8561021e49b4150802b0112016c7d588e3004100ae00d841c80270e5c0538eaf0036123c24180b480130e5c053800d00f20044150855b0012008401c8db909063aa40158e9b00263aaa01cc55b001210ac010800d055205cc2f182a1054a002c087803915fa2af426587711f764784281805912f629ba01cc3ed09063e843a3848f1f5900861cb80a7001a043c709926d1c7a4f0c70c8e4d07da4782004c00d00f20e5c05380370022043c0108e131b66325428b87bb00121ddc04283ed1c9900860068011021e00846dc8c9524da1eec6f787772786371402d88e31bf10086006800b054a008401c8a0f161a063427992ec80730034018c3ed1d5500862ad800d021e32547e8877f0a2e1eec0e580090eee238c0a3843d1e85004600880df001a01e400582a1050e3abc01892590072008408b8002804346fc2488483004100e600880df001a01e4005909924b6003400580df2132000c01d82a920ba00b400882871d060a0415280d301ba00e2018c011050e3a0c14082a501be034c06e800d00f2002c1548031213200b482e80031d2200ec01cc097041e1d9c63583d0806300447418281054a037406d800d00f2002c3a18031156a4d9c0919079040601da018c00b01ba037c152828700223a0c00680790e8600e40d582a101a6036c0268031000646fc55a87d726cd0136090893b105a251201cd35f16e232041ba4031872e278c38684d68023037c00680790016043c00880311e9a49b42b08f3d27863b0410b91e080634264001921b1e9500460d580df01ba003400582a5023604841408287002232542b087b910d600c49b38ab510361b741a5403187d60fb400191bf1f5a1a0c7d54011855205cc15080dd001600445378a6513fa183c100936514ed00461548173050e0a0415282a1001a00e406f800b0022181c307860919ea2aec0de834d1572090c10787b320ba1f241358ee280230a1c15282a100222aec1a9834d158e2ae46408ab680230aa40b98fe9054a00449b28b0680230aa40b9828705020a94006803901a6037406d800b021e0d4c1a6849d0432090c44283b30f761e943bb81ab002218c45358bed105a1e7a008c0110246428483c80570166063404040118632093c5ec9367099e01d41c8400d801600c40018011001a316c06f91bf00ba038a006c0110062029c087800d1ab2353c0268d691fa2018e0e58d86809b00c4154800d02e6353c00580a71ab20a8415280110006043c6d2827b005a10242b98cc90b2635c46d48d990afa4f1c0318cf51ad200a601e856b17fe1dfc3d381e526de072c6868b00801b00c4001805d088e0174014803100060044087800d1bfa3abc7d785610efe10f47cb400d80ba00a401880030022043c21e800d1bf63ab46048f94801b00c4001800b0052013400680310006002c014804d011a00c405380030ab6017421e8011021e1dfc7e88e4503963d0a006c2a50a12003404880691ce902361528509001a02446ea806980ce237c238405d802200c4001800b0a1202fa008c031000601740348483000610ac00592090af238e4880808d1d5a3abc7558eb11d52004404dc3f11d350236001842b001638e490485790ab244040538bfd048e02347288e4d1c9e394c725801107e238f2046c08d1f42328c7d6408d8f6a1d6c3dc886b011a3e947d18fa70cee19d42f18be8811b002c0968443096a142479640698062000c0538d591ad2120c6d0848f04ca36a202ec0310006) (ReplayFast.packedGroup 6 0xb400e82a3005e0a9c01b81ab007e030401d82e9008e013c7478a6a809f00bc215803f008e04140018bef12b6361a023c00b005a0074015802f006e10ac15382a3007e030401d82e90c82035c02382f7174d011e27b800b005a00740178037054e0a8c01f80c100760ba40d58e8f001600b400e802b005e00dc15382a3007e030401d82e903360c641548aa111521ac458580f300bd00ee1548ab7159a2b744e280ef04461cf410290fb15b213dc318403784c2002a017c01d001600ac01b803b008e1904323802f00a2256414480498356147c45d402f854e0a8c0238319006e00ec005802b21b20aa43158ad1138a2adc56688a915b213e427d8add0c62017c39e8e831e9e00bc3088962808f00dc021c03b0016436400e80f4806f000c677802b1d5e002c0168003003a18ac7588e830de200da00ec00b005618ac00e803900ae00b40198043010a000c0348eaf1d063ac43788a208087124401fc02b000601a4884401d810a000c02782a9001600ac26481e1003a3abc7d58c4b0f761f4401f93271a5e0f6c3598f86807f00ac001800b08560414016903315163eca00ec1e1055213240428003001600ac00e842b085a4bf44f18105189600b46cd87bb085e3e6200ec0850006159415484c9009e18ac01f85bd0c5221e443d87d10f7a312c021801d0005010e001800b0c561acc7a98398807f002c7528f93264e470c1ed8d9b0d663df201dc02d001500de9aa8a20806700fc01a8d68803b06b46b4400b801600ac00e4031998a465c283400b80560a8c0058faf1d5a159c1408069007200fc12387b710ee00c47ca924706561ee43fb80031e9a029c72781cb06b6123c06540318056002c7d7862b0802214c803400b8546002c01c802b00b200c403490090006015c01984831b42123c2218da88067002c01c80310056016480487b50eb618ac01b83ed006601dc03a40338b3a015c01940378062002c2ce807300d5002e01d803100d618ac021800b085600dc0238e1b08163562023c037001610ac2ce803b006201ac31580a7072e020201bc00b085600dc018859d0552029c1cb8049264d00de005842b008600ec018806b0c56386c2df844a8017010c015803b006201ac02c862b0016041401b8e1b0b7e38b402e8e53008e123c00140478b3a010c0058105006e0aa41cb8049094500de0ed81d503bd002e01d804300161674015803100d60164154862b006e011c1cb8c4b01021ed4216875b27de168c2be806d09923b1a01bc0310056016431580371ab2091c1f287b51c7a1d6c39993ef1c31011e001802b092a317a005c0310016011c0538036801700c4035802b00b218ac12387b710ee016c005800280b701ac2ce82a90c560e5c3148bc109922aaa021c59d00b6010c26c80430006417c018406d8aa640e2021c02b00b200c402182470f6a1d6c315806b00b600ec15387b710ee01b421585a7001716741ec91bf042e002c6d483ed1f5901b62ce802b1c4200c403580591d160aa4315806d089e1bf422088b91db1016e01580590062010c12387b50eb60aa4315808707e2016c04e40878b3a00c4154800320be012602483d926fe0f72040cc4b0f6e21dc993844f251501b6803844f1dbd01762aa85e480770a04018806b0056167402c862b0072015c80487b70f6a21dc3ad89570076168c297857d0bce10ac02e806d00e6366a036c5ed0c361ccc036846a80bb01ac01880390056167402c90090c561ed43ad805727de01cc6b8403b806200e4034802b0b3a016403590090f6a1d6c3dc87f70006015c31580a7007623a4195821700661ccc02e83ed1ae201de2c185a080bb3fe41ad848f016d00ce01992e6807700c4315802b00b201ac01c90090f6e21dc4ab805703ae3e4a018c0310072015c6b4803500d600ac315803b23e20fac3c4852f189d00ee0018e83006200e401d8e13039600ac02b8d69006a0164241848f027900ee015803100761244884403b814e3a0c01580571ad201ac02c862b07d6225c40688772002124c75840318b3a00ec018805d0e8500c603b800307e200c46b4407787b216741cb8d33093249ea01dc59d007635a4153802b188e02040cd8e7480773aac01d8e1300f200dc0c7802b00b218ac03b8e5b0e66162c74d403b807602161cb80a6807701ac1408e650b7e00ac154862b000600ec3c484c913c501ae0158eaf0ac200ac3158fab010a00e41518057007e369c1f6824907ca01ac3da40858b3a1512040c59d063232ca03bc3ed031e1bea039c0390c56430c3da875b0ace168c29793f10f761ddc03480a7007e01cc03b8b63010e031c41940778c5632649f782a3031e3e0c03ad2591d9501ce01c90c30f6a1d6c2b38057054618ac6ac8e4f07ca4fbc71e92591c3101aea1c808880d30e5c02b802b0072417c67784331a5d015e20c807300ad0176755806b07c2026a02dc57d21ea243202cc561013d015e01585b0809b272c88d89d4807336e401c804d00ae37e2026c149009a00ac6fe862b00720e5c1e18db91bba002e125800b0f7214cc44e404d809a00e46fc8db92436353a026cdf91b7200e40268057a43237ea026cdb9007225340c14039814e36cc01c8dff1b72220c2218df70906379a01ccdb9014e36cc02680391bcd01366f38c3700ae01646a78df90322375435f804d1bf637bc1f0927880b3))) (q (q (ReplayFast.packedGroup 6 0x1d3c42086ed0062035ca0a80a501260efc331850d0ba2318413c808880930c9c003402ba30a216443687a110ae1fac3698351066e0254837845d000f001c0158acc802301e40244007810a001c06580690022299c0f68ad0800f001c27a8adc810b13cc003402ba0b2001a008c4f7000f01a40008add010a2adc56c82250196183ca2880070a022b42003ca6715b20894065860f01de0d9c8c2800717b623f4a33885710c6031406185e1208a2454488802b113e00445034017802e052c1fd408595b2032c14f8acd12ea431443188050002187418c892b006a449c0514035a0e200b49bc4017a18a21643d08225002e053404a4005a0d2215c82288630c1e434c7af873f17b623f4836889f006a042c1978331017600140c5831f0fce1f0203bc0c7258100c69cd9399061a0212013c1bb0b11001630780ef06ce00c400240078c1e34e2001c019015e00740038077005a1cc400d84d9090a124c1598002800f0a0c00d9379004e006c17082e90272006404f856f19d6469c3a6810d000e07ec3b4890e80ef01dc01340d584ea1542069c16b21c500860658739016618ec2348b0508021332001c0030946417c85e8ea88017002c01040d18016060a065c00b02e5032600580c8817f002c42a40b1801602c205ec00b0a2902d600580f8815301cc13140a38c621fd2041c073057101d6005907b00e901be2b1846e80930ebc17640298c1e03bc1b3822524fe00a431e9411015a215c431807b00fa4114836889f0b7e028c00880a900561dea008c19502621f0400887c4805703bc015403d830a00f4098402b834a068c2b4401f81e218ca00bd0c510b221b43d088570fd6218c39d83630df20cdc0d294250da61fc406186f70ca208ec05d813101da03f2000c68b002e000414280b501a9000600b8503003613d406e868b09fe01bc63586d90dae320498084eb08a20c8c193831900563ffc05f80cb08de007c009804900021154976402b802e1a2c037802b18d6320427f86d726f23ffc19181d113d5005e037868b005631ac7ff9379015613d418c80168057006c0158082816f22c403640b3801601d2019c53f0065022e39681f480df058c1e440478a36034201ec03d038500fe00c8c88807301fc0c440338a9e036a018c36705e60bd40374019804e00fc00c802702c600740238601050e0a0c018802b003600b44b4803924d600cc2a484b30212080c08e403382c6022c9598033051900c60188026815b07bc45e40318062006400d85f50c0201c2018c02b006201d2023c167008d00c60b1801d05160064215802b00621a4c01f856f079e25a403b800319de3a6c72d8d6907163ac203bc693003602f2018d195197200c2038c69301c500e600d82e1004d00ce101870f00ed00c61418a2c804f058c01880710032009c01c856f005625a400e842b0066006c675828320ba038c03a829d0416079c0924027872e029c0134071807200cc015801b015e46ac352933c8073027c019c01b006615d401c8019005a17d407a40338e1200b4141801b20e200c40b1801d068a2b3c4958216806300c401982d10a924bbc015801b016e1b2201cc231007100ce09c801b02c60074073403182c600cc018403980361d4c818403380360432018c2870062007400c802b00360a0c3008603020216744b481cf24d6080c0fe820b132633ac9bc850513020d240598039015a00cc06980710c7e471c29340d38056006c7938eab1f5a368c7658f831e96034c2b58ec50b0e071451141018062027e00d86c880630064015801b005a198414190711d722664a0a808b006249ac1c0852500e900c612d8074805305448d140198056006c00c802902c6427c36440298032006c0144019891e15d4015802d00363ae40b1809f241a31741439071050600643498105021e0f74349857500564834141801b090a141c01884df020207ec239410f8d2600e475c93830d4e1b2c3a7810f17422a0c8ac410fa7060ef43e3820b23110416015920d0c0a317400d8eb9071e0b8c08083dd077a4e0c3e384fd079605840dc410189a62fba07dc155176503e6055807481770d9c0778100805f113405d8e0e8013002401740f3801203ca056c009015903d60d581e281c706ac0ec40df83560aba06ec00901f1036e0d5841081af06ac10840d380120fd2068c009022903360d58ea28197002418b40c98012129205fc1ab03d502de0048512816b002425040b380121912058c0090ff9029600484ae813f06ac4cd409d835620f204dc0091789026600489c6812f00245ad409380123ed2048c1ab11e902360d59292811706ac47040898356235a043c1ab118502160d588b68103002494240778356207a03ac009055501ce004823280db00244e1406b8012273a034c0091389017e00489bc80bb00244e5405b8012272202cc0091399015e00489d480ab00244d8404f80122762026c00913a501260df86970269011e1d58054803f25a4016801e808b13ec4fe400d86c60032021c219025e16241a98431197500fe00d88de8077103c2c48b32806f05c434d80450cae0bfa017c6e90099007600480988017002c015801d006e0a9c151802d0c82191c01f8043063200ec144802f09ee011c00b403b8182014401d402f805e0aa401c80d100560a2401f800b0086191c320801d008f2564024403f8016) (ReplayFast.packedGroup 6 0x9c4836800e800b004c001821f0042070400080232236032c0048005001e001c18c831b004a00a4354801501c20064016829504e6073c0668efc805b1aa400a80e10511009606592350362089c1389127114e2bb40da86cf0e36178c03080250b3a19bc02040098026000c000821f0042008c00380090132089c0594023819641a443188052652000a010c0070026000c10f8001019602fc5908b3900ae07b405982c514ee2a840d8822704e20d0c72e8ae9055a300c30e81710e2a03da00fcb21125a008200dc0ef053e003a009c01f0196015400d8a19002623544688001143a008c4fe91850056282c013c29f02ea003a011c011003f000c00d8a1900022874883801f13f9006e82c84f5143a000c0118163003613ec4fe84e3142e009c711401b800613d400d402389ea000c011801b943a032c02a8a1103da006a011c0cb00aa283c00184f5143a008c5f58a1309c602cc50b846909f610042c489fc8047000c27a8a1d06a6011200dc4f713f9005e1d4857a802708941108054801f02cc00790591585003e059801b001e28142768012801f02cc0008ac700360f64036822501961cfc532918510b22094502800f157e02dc00b94510bc610ec03e871121a2023c012401b80da032c39f8abd00362994502801d222201fc03180ce803700045638abd00da0e3c50283190071004e059851b00022b1c008800f0a0d00469cf8006801f01b4065821d14ca441c8c2800310ae2174015882b1f962ae400880311581002e007800b07f200b40428023015602cc01a9127005a33ac00d8163027200bc0098033059a1aa401b40338046059400d402f8b760822011c007003600cc09c802d19d600d405580b302c6002c0b38459004626fc04e80df053a134426780c907822674487874d005d008e00d8167006600b46758035015602cc2d785b502c609cc009828900461e74072808c806f04e41b4816101b20b32017c0010b5e00bc826829f005a33ac00d816307b2002c283807500660824144801301aa0244003809d05820f0401f8029149500ce0168084805f003c00583f88053000c72e813b2235008e005800f07f202cc0168ceb0b5e413413e87c7053a309c011810d0105006e0168068801f00b400583f301a2003c00d80fb00f1006e2808614801f006c02585b5005a0fcc068802919d6058c0058979001e019c032850109e602ac05980730152032406a802e805300cc8ca80e30165006e01682e8801700b4005801b00024de401480b5224e462c83d81fb234e0e8c2834029a1b2006c0558029006e02cc00d85732356021c06a808b092201e201bc003000200dc24882b2806f28647f0911a8053006c034801b015602cc083810300a623e4042401b81561afc0058163072e1b040598029000e014400d82888053001c05382e68037147c14b86650121002e016849100d2001c35c86c1015612442b9805100020c8c05e800b00360a2405982710232074427483ac8027004c0594021819624a40358029157d007e001801f063222a200fc369000d00463898b3d0022409200bc2250225000e06580011616005c57f85e3003e03cc00e8002803f0174506821d0196005c57f8021160e41a442b884d00022c2c2f190d1028a157400f8aef28a2182c30481c714da246c48f83d922e2193c36a84ed1609008606580011616017400f8aef002e2bfc0e384f714d9005e28080cb00ba247c48d8a0d003e2bbc0008b0b14da29ac02381a50e72005a00fc075003e2c12001c0031b4d007e02e80cb00422c0401b8b0709ea13dc5858a6d0da2007c2798afe806f032c0108b010c1a01740788a0d043a1cfc5d58afd006e29b403b87130d5620c41998afe806f032c02e802116022834306821d0149008602e8a0d043a032c0108aff01122c1c834885d10fa00dc53685031616178c48090d1028a2aec2ce866f1ffe449a01bc05d141a0874065906910b21e8439f81a71f9e01dc0e6818d03e2063c01b8f2681130174065802115fe283410e84f509ee2c2c536809b0e72178c182819f0a7609c42b18c05080210e4428902c80430084023c4f3160d008627f8b0b0a020084536403781e6017439f8089006e4b0428d8db100ba03bc0788046806f001c02e91a310ba21f442d87e310ae0c6439f819904420c8c5708037029604ac53682ff0a02140c38a80a28113017418c873f012602240cc409380ba044407982210e7e146c6d88093013e4d6c8be8b01075e20c204fc51b01e636c4049805d02220304110832915c20d9404f8b0101420296281850101472c2ca288afe81431a4c02e81110a360064536809b15fe0e8c27f84e920aa2c2c58286d126063d7c1ca9156813f1a9c112873f255e40d423b8b050b8229b40d3846d21cd024e6d8860f0c1a011e0238aba8113063c8d18863022208940448129032a001c1918ae08113063c8d1885d10fa216c3f18857006e0c8c0034047a72e2c0201bc07b00fa246c48f822506322b841b28047022204c405087630f8a21cc01b9411012634d201bc36500f601f4822873f033a089404f860f011218f448e80370b7e156c07f409f8126027a023c07b00fa1cfc0ce8225015a011c07587630f8a21cc049932d013f18dc2ad8c6f0afe1692049c7150c160c02044c4ad23450216170800680f30b94003406985d2001a018c3a30156)) (q (ReplayFast.packedGroup 4 0x25458f907b15e5007e0018013043e002400a80cb21c6200c3c58005204a2c6c56884e100dd005607480ca801b02cc0098003043e0004065863114d609c4011800d06a629c453485e3063605c46019329035e1c543ff8a730fc6440c0a0400d800218c453580b304e2008c83d80090006032c5928bed017211bc5954009800a13dc00180050002013c02f84e1009a010c279806a800b00040098005002a001c00f8b39000629dc4b087fb208a200c3d28353126a015c10f80cb00422ba40b8800d00123314599812f0b122e940e98cbb018a052c07680f10499003659c89611006015c0658d3b15ee0ce4006826701de03c40078c27164d008600f8b39000629dc4b087fb208a0d4c02b842b043e032c354832300421fb469d8af7055a069419c8ff701a6099c07780f10016003c3b28b2700760bea010c0090045007e001821f0196008418d8007004a025c00f902321c50096001821f01961d04290897510ae29ac822800900462bb48838a6880470af43cf820306850086001821f01964ca4401885f003f000c065821f0e82148200ac501000b000c00080070042001459292a9220e4ac4538801520c2446a00ac013044e4a34857801e800b00840098003043e032c000906910ae411488d800514d6025c004894a8017002c46f400984ce) (q (ReplayFast.packedGroup 3 0x16458c8a6f124624948c2802b004e2bc2004c0010196002459c873f0021002600180cb0e720044004832715b1002600280cb0e72004453b8013001a01fc001874f0032007456c829f0156361c818800f06a207ec3ed8af722ca00245904011801a000c009801b1755003600180130102006400280010196013c02b805f097600ac02d829f001e02ac31e80b10092001c3a7903103f64594004c693002e01c2002c0110007001427b800509e600240098003043e0004065800d21c6200c00a8a7b11e22c9200ac0030026087c004800d002a29c449689290196438c40187a50ff602cc1b0902f003e01ec088803d174a) (ReplayFast.packedGroup 0 0x40018007064e002a000c00320b2004c04080050006000400480cb162a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29087 : (runProg 6 (evenMask 217) (s29087,get4 s29087 0) p29087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4911 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u86 Z2798 86),(R Z7022 u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R Z162 u20 20),Z3829,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5104 u26 26),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2135,(R Z6222 u82 82),Z2135,Z2135⟩,⟨(R u124 Z2995 124),(R (R Z7240 u82 82) u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4156,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5260 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6584 u108 108),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u110 Z3209 110),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4576,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1650 88),(R Z5556 u26 26),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2597 49),Z6817,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z7775,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z4958 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1918,Z6026,Z1918,Z1918⟩,⟨(R u127 Z2847 127),Z7099,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5145,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2197,Z6402,Z2197,Z2197⟩,⟨(R Z3042 u60 60),(R Z7263 u82 82),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4212 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1421,(R (R Z5281 u20 20) u84 84),Z1421,Z1421⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6643 u40 40) u104 104),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3251 127),Z7654,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨(R Z1737 u42 42),Z5676,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2669 u20 20) u60 60),(R (R Z6863 u40 40) u104 104),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3452,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R Z6102 u82 82),Z1957,Z1957⟩,⟨(R u88 Z2892 88),(R Z7140 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z247,Z4014,Z247,Z247⟩,⟨Z1265,(R (R Z5214 u20 20) u84 84),Z1265,Z1265⟩,⟨(R (R Z2265 u42 42) u60 60),(R (R Z6468 u40 40) u104 104),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u124 Z3115 124),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4328,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,(R Z5421 u26 26),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6710,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z7704 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,Z4765,Z671,Z671⟩,⟨Z1798,Z5731,Z1798,Z1798⟩,⟨(R u49 Z2712 49),(R Z6915 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z966 u84 84),(R Z5046 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2019,(R Z6172 u82 82),Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R Z7192 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4084 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5236 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z6544 u40 40) u104 104),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3163 127),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,Z4510,Z502,Z502⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5528 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6752 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z7739,Z3324,Z3324⟩⟩,⟨⟨(R u110 Z715 110),(R Z4822 u26 26),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1826,Z5803,Z1826,Z1826⟩,⟨Z2755,(R (R Z6987 u94 94) u108 108),Z2755,Z2755⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,Z5996,Z1894,Z1894⟩,⟨(R u63 Z2808 63),Z7034,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z166 u20 20),Z3842,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5112 u26 26),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2170 106),Z6256,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3002 124),(R (R Z7247 u82 82) u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4176,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R Z5265 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2401,(R (R Z6603 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u110 Z3220 110),(R Z7633 u94 94),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z569,Z4600,Z569,Z569⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5581 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R (R Z7781 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R (R Z4970 u26 26) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z6035 u82 82),Z1923,Z1923⟩,⟨Z2855,(R Z7118 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5161,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2214,Z6414,Z2214,Z2214⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4217 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5289 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),(R (R Z6648 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R (R Z7670 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4712,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1755 106),Z5708,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2673 u20 20) u60 60),(R (R Z6868 u40 40) u104 104),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3460,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3730,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5013 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u110 Z1968 110),Z6120,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2906 u104 104),Z7150,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z268 u22 22),Z4036,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,(R (R (R Z5222 u20 20) u26 26) u84 84),Z1274,Z1274⟩,⟨(R Z2317 u46 46),(R Z6498 u94 94),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z7377 u40 40) u104 104),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z459,(R Z4388 u26 26),Z459,Z459⟩,⟨(R Z1497 u94 94),Z5463,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z6721,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z683,(R (R Z4772 u20 20) u84 84),Z683,Z683⟩,⟨Z1808,Z5742,Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6961,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1044 u22 22),(R (R Z5060 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2027 u104 104),(R Z6194 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7217 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R Z4098 u76 76),Z300,Z300⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5243 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6548,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3175,Z7568,Z3175,Z3175⟩⟩,⟨⟨(R Z506 u76 76),Z4524,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5533 u26 26),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R Z7748 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4850,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1833,Z5874,Z1833,Z1833⟩,⟨(R Z2777 u22 22),Z6995,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,(R (R Z6004 u40 40) u104 104),Z1900,Z1900⟩,⟨(R u63 Z2821 63),(R Z7045 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3849,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z5124,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z6268 u40 40) u104 104),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u124 Z3006 124),(R (R Z7252 u82 82) u108 108),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z354,(R (R (R Z4197 u20 20) u26 26) u84 84),Z354,Z354⟩,⟨Z1389,(R (R Z5271 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6626,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7637 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z581,Z4610,Z581,Z581⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6840,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3405,Z7796,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z794 79),(R (R Z4976 u26 26) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1934,Z6070,Z1934,Z1934⟩,⟨(R Z2880 u40 40),(R (R Z7123 u94 94) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1251,Z5187,Z1251,Z1251⟩,⟨(R Z2238 u108 108),Z6428,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4230 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,(R (R Z5302 u20 20) u84 84),Z1456,Z1456⟩,⟨(R u49 Z2515 49),(R Z6655 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z7689 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,Z5714,Z1770,Z1770⟩,⟨(R u124 Z2684 124),Z6893,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3467,(R (R Z7831 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z5020 u76 76),Z935,Z935⟩,⟨Z1989,Z6138,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1285,(R (R (R Z5226 u20 20) u26 26) u84 84),Z1285,Z1285⟩,⟨(R u110 Z2327 110),(R Z6522 u94 94),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3127 63),(R Z7423 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4410 u26 26),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1510,(R Z5510 u26 26),Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6725,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4776 u20 20) u84 84),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1813,Z5751,Z1813,Z1813⟩,⟨(R u113 Z2733 113),Z6972,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),(R (R Z5064 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2105 u42 42),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z7228 u82 82),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4112 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1349,(R (R Z5248 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u110 Z2384 110),Z6562,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3195,(R (R Z7583 u94 94) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4540,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R Z5542 u26 26),Z1606,Z1606⟩,⟨(R u113 Z2569 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R (R Z7753 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),Z4856,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨(R u86 Z2783 86),Z7007,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,(R Z6010 u108 108),Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R (R Z7061 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3866,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),Z5138,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,Z6314,Z2189,Z2189⟩,⟨Z3018,(R Z7257 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4206 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R (R Z5276 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7647 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z588,Z4636,Z588,Z588⟩,⟨(R Z1733 u42 42),Z5655,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2636 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z7802 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6079,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7131,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z4002,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),(R (R Z5210 u20 20) u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2251,Z6446,Z2251,Z2251⟩,⟨(R u124 Z3106 124),(R Z7290 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4241 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R Z5309 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2522 49),Z6670,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3266 63),(R Z7696 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4747 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,Z5722,Z1788,Z1788⟩,⟨(R Z2696 u84 84),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3493,(R Z7848 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,(R Z5026 u76 76),Z960,Z960⟩,⟨(R Z2001 u40 40),Z6147,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R Z7176 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4068 u26 26) u76 76),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1318,(R (R (R Z5231 u20 20) u26 26) u84 84),Z1318,Z1318⟩,⟨(R u110 Z2331 110),Z6538,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3152 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4478,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1524 u22 22),(R Z5521 u26 26),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2541,(R (R Z6741 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3319,Z7733,Z3319,Z3319⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4783 u20 20) u84 84),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1818,Z5760,Z1818,Z1818⟩,⟨(R u113 Z2744 113),(R Z6983 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3557⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R u86 Z1058 86),(R (R Z5070 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2112 106),(R Z6211 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7233 u82 82) u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4146,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,(R (R Z5255 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u110 Z2388 110),(R (R Z6574 u40 40) u104 104),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R Z3201 u46 46),(R (R Z7598 u40 40) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z550 79),Z4556,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,(R Z5550 u26 26),Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R Z6807 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R Z7762 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),Z4877,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5963 u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u86 Z2792 86),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4917 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z5990,Z1873,Z1873⟩,⟨(R u86 Z2799 86),Z7025,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z163,Z3830,Z163,Z163⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5105 u26 26),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6227 u82 82),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u106 Z2997 106),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4158,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R Z5262 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6590,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u110 Z3211 110),(R (R Z7616 u40 40) u104 104),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z562 u76 76),Z4580,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),(R Z5558 u26 26),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2598 49),(R Z6818 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R (R Z4967 u26 26) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1919,Z6028,Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R (R Z7100 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5148,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2198,(R Z6406 u94 94),Z2198,Z2198⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7264 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4213 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u124 Z1424 124),(R (R Z5282 u20 20) u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2479 u40 40),(R (R Z6644 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4696,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1749 106),Z5702,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2670 u20 20),(R (R (R Z6864 u40 40) u104 104) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3455,(R (R Z7820 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5008 u76 76),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u110 Z1958 110),(R Z6103 u82 82),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u88 Z2898 88),Z7143,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z249,Z4018,Z249,Z249⟩,⟨Z1267,(R (R Z5218 u20 20) u84 84),Z1267,Z1267⟩,⟨(R (R Z2266 u42 42) u60 60),Z6482,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7355 u40 40) u104 104),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4332,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u94 94),(R Z5422 u26 26),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),Z6713,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z676,(R (R Z4769 u20 20) u84 84),Z676,Z676⟩,⟨Z1799,Z5738,Z1799,Z1799⟩,⟨(R u49 Z2713 49),(R Z6921 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R Z5053 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2022,(R Z6182 u82 82),Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z7194 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4086 u76 76),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1337 u94 94),(R (R Z5237 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u110 Z2376 110),Z6545,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3164 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4516,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5529 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7740,Z3325,Z3325⟩⟩,⟨⟨(R Z718 u94 94),Z4827,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1827,Z5815,Z1827,Z1827⟩,⟨Z2767,(R Z6991 u94 94),Z2767,Z2767⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,Z5998,Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R Z7038 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z167 u20 20),Z3845,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1129,(R Z5114 u26 26),Z1129,Z1129⟩,⟨(R u106 Z2171 106),Z6260,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R Z7248 u82 82),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4180,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R (R Z5267 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6606,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u94 94),(R Z7634 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z573,Z4604,Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5583 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6836 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z7785,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R (R Z4971 u26 26) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨Z2859,(R Z7119 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5162,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4218 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R (R Z5291 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R (R Z6650 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R (R Z7671 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4720,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1756 106),Z5709,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u124 Z2678 124),Z6883,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3462,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5015 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1969,Z6130,Z1969,Z1969⟩,⟨Z2912,(R (R Z7152 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z270 u22 22),Z4038,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1280,(R (R (R Z5223 u20 20) u26 26) u84 84),Z1280,Z1280⟩,⟨(R Z2318 u46 46),(R (R (R Z6506 u40 40) u94 94) u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z460,(R Z4400 u26 26),Z460,Z460⟩,⟨Z1499,Z5464,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6722,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z688,(R (R Z4773 u20 20) u84 84),Z688,Z688⟩,⟨Z1809,Z5743,Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z6962,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1045 u22 22),(R (R Z5061 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2028 u104 104),(R Z6196 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4100 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,(R (R Z5244 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6550 u108 108),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3177,(R (R Z7571 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5538 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6759 u82 82) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3335,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z731 15),Z4851,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,Z5930,Z1834,Z1834⟩,⟨(R Z2778 u22 22),(R Z6996 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R (R Z4929 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨Z1901,Z6006,Z1901,Z1901⟩,⟨(R u63 Z2824 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3854,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1154 u24 24),Z5128,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6272,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u124 (R u106 Z3007 106) 124),(R Z7254 u82 82),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4198 u20 20) u26 26) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R (R Z5272 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6630 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3240 63),(R (R Z7638 u94 94) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z585,Z4618,Z585,Z585⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5613,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z35,Z35⟩,⟨(R Z810 u76 76),(R (R Z4978 u26 26) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1943,(R (R Z6074 u40 40) u104 104),Z1943,Z1943⟩,⟨(R Z2881 u24 24),(R Z7127 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5189,Z1254,Z1254⟩,⟨(R Z2240 u108 108),(R Z6430 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7281 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z429,(R (R Z4234 u20 20) u84 84),Z429,Z429⟩,⟨Z1464,(R (R Z5303 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R Z6656 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4737 u26 26) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z5716,Z1783,Z1783⟩,⟨Z2685,(R (R Z6894 u40 40) u104 104),Z2685,Z2685⟩,⟨Z3488,(R (R Z7832 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z939 u20 20),(R Z5021 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1990,(R (R Z6142 u40 40) u104 104),Z1990,Z1990⟩,⟨(R u49 Z2926 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1286,(R (R (R Z5227 u20 20) u26 26) u84 84),Z1286,Z1286⟩,⟨(R u110 Z2328 110),(R Z6530 u94 94),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3128 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4448,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1516,(R Z5512 u26 26),Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z6729,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),(R (R Z7724 u94 94) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4779 u20 20) u84 84),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1814,Z5755,Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z6973,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R (R Z5065 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2107 u42 42),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7229 u82 82),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4120 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1350,(R (R Z5249 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6566,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R Z3198 u46 46),(R (R Z7590 u40 40) u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z519 15),Z4544,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1619,(R Z5545 u26 26),Z1619,Z1619⟩,⟨(R u113 Z2570 113),(R Z6782 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,Z7757,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z736 15),Z4858,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1854,Z5958,Z1854,Z1854⟩,⟨(R u86 Z2788 86),(R (R Z7009 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,(R Z6012 u108 108),Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R (R Z7075 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3868,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),Z5140,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2191,(R (R Z6323 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u63 Z3031 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4209 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1400,(R (R Z5277 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2454,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z7649,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z589,Z4676,Z589,Z589⟩,⟨(R Z1734 u42 42),Z5659,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2645,(R (R Z6856 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3434,Z7806,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5002 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6082 u108 108),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7132 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),(R (R Z5211 u20 20) u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2260,Z6454,Z2260,Z2260⟩,⟨(R u124 Z3108 124),(R Z7332 u94 94),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4242 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R (R Z5311 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6678 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7697 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4750 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1789,Z5724,Z1789,Z1789⟩,⟨Z2700,(R Z6911 u82 82),Z2700,Z2700⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,(R Z5030 u76 76),Z961,Z961⟩,⟨(R Z2002 u40 40),Z6148,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4076 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1324,(R (R (R Z5232 u20 20) u26 26) u84 84),Z1324,Z1324⟩,⟨Z2339,(R (R Z6541 u40 40) u104 104),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z7441 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z491,Z4492,Z491,Z491⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5522 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),(R Z6743 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R Z7734 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z708,(R Z4815 u26 26),Z708,Z708⟩,⟨Z1820,Z5775,Z1820,Z1820⟩,⟨(R u113 Z2745 113),(R Z6984 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3559⟩⟩,⟨⟨⟨Z146,Z3817,Z146,Z146⟩,⟨(R u86 Z1059 86),(R (R Z5072 u20 20) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2113 106),(R Z6212 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),(R Z7237 u82 82),(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z328 79),Z4148,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1362,(R (R Z5257 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u110 Z2389 110),(R (R Z6575 u40 40) u104 104),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R Z3202 u46 46),(R Z7607 u108 108),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z551 79),Z4560,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R Z5551 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2593 u82 82),Z6808,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,Z7766,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),Z4902,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1868 u108 108),(R Z5964 u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u86 Z2794 86),(R (R Z7019 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,Z5992,Z1886,Z1886⟩,⟨Z2800,(R Z7029 u108 108),Z2800,Z2800⟩⟩,⟨⟨(R Z164 u20 20),Z3831,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u86 Z1112 86),(R Z5106 u26 26),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z6230 u82 82),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z2998,(R (R (R Z7243 u82 82) u94 94) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z341 79),Z4168,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R (R Z5263 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u110 Z2394 110),Z6598,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3214,(R (R Z7617 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z567,Z4588,Z567,Z567⟩,⟨Z1659,(R Z5574 u26 26),Z1659,Z1659⟩,⟨(R u49 Z2608 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,(R (R Z7779 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R (R Z4968 u26 26) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1920,Z6030,Z1920,Z1920⟩,⟨(R u127 Z2850 127),Z7101,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5153,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2199,Z6410,Z2199,Z2199⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4215 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u124 Z1427 124),(R (R Z5284 u20 20) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6646 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3253 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4700,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1752 106),Z5704,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R Z6866 u40 40) u104 104),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3456,(R (R Z7821 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5009 u76 76),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u110 Z1959 110),Z6108,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u88 Z2900 88),(R (R Z7145 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z258,Z4028,Z258,Z258⟩,⟨Z1268,(R (R Z5219 u20 20) u84 84),Z1268,Z1268⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6494 u94 94),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 Z3119 124),(R (R Z7363 u40 40) u104 104),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4348,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1495 u94 94),(R Z5427 u26 26),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6714 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7706 u94 94),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z677,(R (R (R Z4770 u20 20) u26 26) u84 84),Z677,Z677⟩,⟨Z1800,Z5739,Z1800,Z1800⟩,⟨(R u49 Z2717 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,(R (R Z5058 u20 20) u84 84),Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z6184 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4088 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1338 u82 82),(R (R Z5238 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u110 Z2377 110),Z6546,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3165 127),(R (R Z7472 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4518,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5531 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6754 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z7741 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4830,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,Z5859,Z1828,Z1828⟩,⟨(R Z2775 u22 22),Z6992,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R (R Z6002 u40 40) u104 104),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R (R Z7042 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z174,Z3847,Z174,Z174⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨(R u106 Z2172 106),(R (R Z6266 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u124 Z3004 124),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z349,Z4186,Z349,Z349⟩,⟨Z1382,(R (R Z5268 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6618,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7635 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,Z4606,Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5589,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6838 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z7788 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z792 79),(R (R Z4973 u26 26) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1930,Z6062,Z1930,Z1930⟩,⟨Z2860,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5169,Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R (R Z6423 u40 40) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4219 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R (R Z5299 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2512 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3257 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4728,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨Z2679,(R Z6884 u82 82),Z2679,Z2679⟩,⟨Z3464,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R Z5016 u76 76),Z917,Z917⟩,⟨(R Z1973 u104 104),Z6132,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2914 49),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z271 u22 22),Z4048,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1282,(R (R (R Z5224 u20 20) u26 26) u84 84),Z1282,Z1282⟩,⟨(R Z2319 u46 46),(R (R (R Z6507 u40 40) u94 94) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7381 u40 40) u104 104),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z470,(R Z4406 u26 26),Z470,Z470⟩,⟨Z1503,Z5482,Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6723,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4774 u20 20) u84 84),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1810,Z5747,Z1810,Z1810⟩,⟨(R u113 Z2731 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R (R Z5062 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R Z6198 u82 82),Z2029,Z2029⟩,⟨Z2961,(R Z7221 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z305 15),(R Z4104 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1343,(R (R Z5246 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6552 u108 108),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3184,(R Z7578 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z513 15),Z4536,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5539 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6762 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3341,(R (R Z7751 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z732 15),Z4854,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1838,(R Z5934 u108 108),Z1838,Z1838⟩,⟨(R Z2779 u22 22),Z7001,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1906,Z6007,Z1906,Z1906⟩,⟨(R u63 Z2826 63),(R Z7047 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3855,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1156 88),Z5134,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2182 106),(R Z6276 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3009,(R Z7255 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4199 u20 20) u26 26) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5273 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6631 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7641 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z586,Z4620,Z586,Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5621,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6846,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R Z7800 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6075 u40 40) u104 104),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7128,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3982 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1256 u26 26),Z5191,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2247,Z6438,Z2247,Z2247⟩,⟨(R u124 Z3099 124),(R Z7282 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4237 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R (R Z5304 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2519 49),Z6662,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3261 127),(R Z7691 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4740 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1786,Z5719,Z1786,Z1786⟩,⟨(R u124 Z2687 124),(R (R Z6906 u82 82) u94 94),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3489,(R Z7835 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z940 u20 20),(R Z5023 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1998 u40 40),(R (R Z6143 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2929 49),(R Z7164 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z277,(R (R (R Z4055 u20 20) u76 76) u84 84),Z277,Z277⟩,⟨Z1287,(R (R (R Z5229 u20 20) u26 26) u84 84),Z1287,Z1287⟩,⟨(R u110 Z2329 110),Z6534,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3140 63),(R Z7434 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4470,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5517 u26 26),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6731 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R Z7725 u94 94) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z702,(R (R Z4780 u20 20) u84 84),Z702,Z702⟩,⟨Z1815,Z5757,Z1815,Z1815⟩,⟨(R u113 Z2739 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),(R (R Z5067 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2108 u42 42),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4122 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1351,(R (R Z5253 u20 20) u84 84),Z1351,Z1351⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6568,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3199,(R Z7592 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z524 15),Z4550,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1627 u24 24),(R Z5547 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3355,Z7758,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z737 15),Z4859,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1860,Z5960,Z1860,Z1860⟩,⟨(R u86 Z2789 86),Z7010,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1913,Z6018,Z1913,Z1913⟩,⟨(R u127 Z2841 127),Z7079,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨Z2192,Z6338,Z2192,Z2192⟩,⟨(R u63 Z3036 63),(R Z7259 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4210 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u60 60),(R (R Z5279 u20 20) u84 84),(R (R (R Z1416 u20 20) u26 26) u60 60),(R (R (R Z1416 u20 20) u26 26) u60 60)⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u127 Z3249 127),Z7651,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z590,Z4680,Z590,Z590⟩,⟨Z1735,Z5660,Z1735,Z1735⟩,⟨Z2647,Z6861,Z2647,Z2647⟩,⟨Z3437,(R Z7810 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5003 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1955 110),Z6090,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2886,(R (R Z7138 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1262,(R (R Z5212 u20 20) u84 84),Z1262,Z1262⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z6466 u40 40) u104 104),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3110 124),Z7333,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4243 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R Z5419 u26 26),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z6686 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4751 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,Z5726,Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R (R Z6912 u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z5033 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,Z6158,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z7182 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4080 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1330,(R (R (R Z5234 u20 20) u26 26) u84 84),Z1330,Z1330⟩,⟨Z2341,(R (R Z6542 u40 40) u104 104),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4498,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5523 u26 26),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z6749 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,Z7735,Z3321,Z3321⟩⟩,⟨⟨(R u110 Z710 110),(R Z4817 u26 26),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1821,Z5778,Z1821,Z1821⟩,⟨Z2750,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2750,Z2750⟩,Z3560⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,⟨Z1064,(R Z5102 u26 26),Z1064,Z1064⟩,⟨(R u106 Z2115 106),(R (R Z6214 u82 82) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u124 Z2992 124),(R (R Z7238 u82 82) u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4152,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,(R (R Z5258 u20 20) u84 84),Z1363,Z1363⟩,⟨(R u110 Z2390 110),(R (R Z6576 u40 40) u104 104),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3203 u46 46),Z7611,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z555 79),Z4568,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R Z5553 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R Z6811 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3375,(R (R Z7769 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5968,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u86 Z2795 86),(R (R Z7020 u40 40) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R (R (R (R Z4923 u20 20) u26 26) u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,Z5994,Z1893,Z1893⟩,⟨Z2806,(R Z7030 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z165 u20 20),Z3832,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5111 u26 26),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6244,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u106 Z3001 106),(R (R Z7245 u82 82) u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4174,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R Z5264 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u110 Z2398 110),(R (R Z6602 u40 40) u104 104),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u110 Z3217 110),Z7621,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z568,Z4590,Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5576 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z7780 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R Z4969 u26 26) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1922,(R Z6034 u82 82),Z1922,Z1922⟩,⟨(R u127 Z2852 127),(R (R Z7111 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5156,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2204,Z6412,Z2204,Z2204⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7266 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z406,(R (R Z4216 u20 20) u84 84),Z406,Z406⟩,⟨(R u124 Z1433 124),(R (R Z5288 u20 20) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2509 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7668 u40 40) u104 104) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4710,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1753 106),Z5706,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2672 u20 20) u60 60),(R (R Z6867 u40 40) u104 104),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3458,(R (R Z7822 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5012 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u110 Z1967 110),Z6118,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u88 Z2903 88),(R Z7147 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z262,Z4034,Z262,Z262⟩,⟨Z1271,(R (R Z5221 u20 20) u84 84),Z1271,Z1271⟩,⟨Z2295,(R Z6497 u94 94),Z2295,Z2295⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z7370 u40 40) u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z455,Z4356,Z455,Z455⟩,⟨(R Z1496 u94 94),Z5454,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6720 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z7711 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z679,(R (R Z4771 u20 20) u84 84),Z679,Z679⟩,⟨Z1801,Z5740,Z1801,Z1801⟩,⟨(R u49 Z2718 49),Z6936,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R (R (R Z5059 u20 20) u26 26) u84 84),Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z6186 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7215 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z295,(R Z4092 u76 76),Z295,Z295⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5239 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u110 Z2378 110),Z6547,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3166 127),(R Z7567 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4520,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5532 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6755 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,Z7742,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4833,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1832,Z5861,Z1832,Z1832⟩,⟨(R Z2776 u22 22),(R (R Z6994 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1899,(R (R Z6003 u40 40) u104 104),Z1899,Z1899⟩,⟨(R u63 Z2815 63),(R Z7044 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z180,Z3848,Z180,Z180⟩,⟨Z1142,Z5122,Z1142,Z1142⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z6267 u40 40) u104 104),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z7251 u82 82),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z353,(R (R Z4194 u20 20) u84 84),Z353,Z353⟩,⟨Z1388,(R (R Z5269 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6622,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z580,Z4608,Z580,Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5602,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6839,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3403,(R Z7789 u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R (R Z4975 u26 26) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨Z2870,(R Z7122 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),Z3958,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1248,Z5180,Z1248,Z1248⟩,⟨(R Z2237 u108 108),Z6426,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4222 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1455,(R (R Z5300 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u49 Z2514 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z7688 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z5713,Z1765,Z1765⟩,⟨(R u124 Z2681 124),Z6891,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3465,(R (R Z7830 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R Z5017 u76 76),Z934,Z934⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4052 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1283,(R (R (R Z5225 u20 20) u26 26) u84 84),Z1283,Z1283⟩,⟨(R u110 Z2326 110),(R Z6511 u94 94),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3124,(R (R Z7382 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z480 u26 26),(R Z4408 u26 26),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1504,(R Z5509 u26 26),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4775 u20 20) u84 84),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1812,Z5749,Z1812,Z1812⟩,⟨(R u113 Z2732 113),(R Z6966 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z5063 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),(R Z6200 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,(R (R Z7227 u82 82) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),(R Z4108 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1345,(R (R Z5247 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u110 Z2383 110),Z6558,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3192,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z517 15),Z4538,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5541 u26 26),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6763 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,(R (R Z7752 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z734 15),Z4855,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1847,Z5951,Z1847,Z1847⟩,⟨Z2781,(R (R Z7002 u40 40) u104 104),Z2781,Z2781⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1907,Z6008,Z1907,Z1907⟩,⟨(R u127 Z2834 127),(R (R Z7048 u82 82) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3861,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),Z5135,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6310,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z3010 106),(R Z7256 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4202 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5274 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6632 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z7645 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z587,Z4628,Z587,Z587⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6847,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R (R Z7801 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4983 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6078,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7130 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3994 u26 26),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1257 u26 26),(R (R (R Z5208 u20 20) u26 26) u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2249,Z6442,Z2249,Z2249⟩,⟨(R u124 Z3101 124),(R (R Z7285 u82 82) u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4238 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R (R Z5307 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u49 Z2520 49),Z6669,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3263 127),(R (R Z7692 u94 94) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4742 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,Z5721,Z1787,Z1787⟩,⟨(R u124 Z2690 124),(R Z6908 u82 82),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3491,Z7842,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R Z941 u20 20),(R Z5025 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1999 u40 40),(R (R Z6144 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2930 49),(R Z7165 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4064 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1317,(R (R (R Z5230 u20 20) u26 26) u84 84),Z1317,Z1317⟩,⟨(R u110 Z2330 110),Z6536,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3151 127),(R Z7435 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4472,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5520 u26 26),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),Z6738,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R Z7726 u94 94) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4781 u20 20) u84 84),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1817,Z5758,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6982 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨(R u86 Z1057 86),(R (R Z5069 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2110 106),(R Z6210 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),(R Z7232 u82 82),(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z318 15),Z4142,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1355,(R (R Z5254 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6570,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R Z3200 u46 46),Z7597,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z531 15),Z4552,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),(R Z5548 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),Z6792,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,(R Z7760 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z739 15),Z4873,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5962 u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2790,(R (R Z7016 u40 40) u104 104),Z2790,Z2790⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R Z4955 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1917,Z6022,Z1917,Z1917⟩,⟨(R u127 Z2846 127),Z7098,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5144,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2193,Z6346,Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R (R Z7260 u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4211 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1418 u20 20) u26 26) u60 60),(R (R Z5280 u20 20) u84 84),(R (R (R Z1418 u20 20) u26 26) u60 60),(R (R (R Z1418 u20 20) u26 26) u60 60)⟩,⟨(R Z2477 u46 46),(R (R Z6642 u40 40) u104 104),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3250 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z591,Z4684,Z591,Z591⟩,⟨(R Z1736 u42 42),Z5671,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2668 u60 60),Z6862,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3451,(R Z7811 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1956,Z6098,Z1956,Z1956⟩,⟨(R u88 Z2889 88),Z7139,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨Z1264,(R (R Z5213 u20 20) u84 84),Z1264,Z1264⟩,⟨(R Z2264 u42 42),(R (R Z6467 u40 40) u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3112 124),(R (R Z7336 u40 40) u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4250 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,(R Z5420 u26 26),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6702,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R Z7700 u94 94) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,Z4757,Z669,Z669⟩,⟨Z1797,Z5728,Z1797,Z1797⟩,⟨(R u49 Z2707 49),(R Z6914 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R Z5044 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,Z6166,Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4081 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5235 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2347,(R (R Z6543 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4500,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1553,(R Z5526 u26 26),Z1553,Z1553⟩,⟨(R u49 Z2544 49),(R Z6751 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z7736 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u110 Z712 110),(R Z4820 u26 26),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1822,Z5785,Z1822,Z1822⟩,⟨Z2753,(R Z6986 u94 94),Z2753,Z2753⟩,Z3561⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨Z1075,(R Z5103 u26 26),Z1075,Z1075⟩,⟨(R u106 Z2116 106),(R (R Z6215 u82 82) u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R Z7239 u82 82) u94 94),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4154,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R (R Z5259 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6580,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3208,(R (R Z7612 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),Z4572,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1649 88),(R Z5555 u26 26),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2596 49),Z6816,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3376,Z7774,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z744 79),(R Z4910 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5970,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u86 Z2797 86),(R (R Z7021 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29087 ok29087)
