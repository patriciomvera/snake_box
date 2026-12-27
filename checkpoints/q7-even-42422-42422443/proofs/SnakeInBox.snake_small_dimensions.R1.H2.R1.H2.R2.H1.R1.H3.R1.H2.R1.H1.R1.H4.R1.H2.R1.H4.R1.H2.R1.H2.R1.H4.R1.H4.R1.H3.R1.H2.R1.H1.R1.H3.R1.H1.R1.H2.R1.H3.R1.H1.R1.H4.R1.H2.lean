import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s32800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 303139) (lf 9298240000213807661152) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 1098987168514957382) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 909818389160312868) (lf 16846315731) (lf 16846315731))) (node (node (lf 92918464454789) (lf 702640711539064848) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772115115) (lf 76972189941772) (lf 15772115115) (lf 15772115115)) (node (lf 14430036119) (lf 891787497707962376) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 882796790993518630) (lf 16846119099) (lf 16846119099))) (node (node (lf 87970662170764) (lf 92369446043676) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957911) (lf 108858027065380) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 7453151215494289850380) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 1044938474622779440) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 9150512897748741242926) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 882803389875388466) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 801722100888141844) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293509) (lf 8117450201319434911804) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 1004384089891045384) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965257) (lf 127556167467088) (lf 7583965257) (lf 7583965257)) (node (lf 8121147447) (lf 127550328537124) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 860278798225293332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733373595) (lf 9002776794681489833992) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549853) (lf 8117414160427787976742) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161436819) (lf 981870486714122268) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 134148203995172) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 1098955282677268492) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 1099005860212703280) (lf 3375385) (lf 3375385))) (node (node (lf 88521223348365) (lf 13825065032) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 1004411580903374904) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056427) (lf 828743699055116308) (lf 2056427) (lf 2056427)) (node (lf 3244369) (lf 8560181070686570725444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 1597512) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 1004411577682149384) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430134419) (lf 1099005860212703327) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 1044936275599491108) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720901) (lf 8265069165716397735952) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 891817739512496148) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321693) (lf 7231952413996934955016) (lf 6510321693) (lf 6510321693)) (node (lf 2105591) (lf 1098971775351783466) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 117659019165736) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 1004423674323501094) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908965) (lf 990868890009862156) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 909824986633027634) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 138552827412566) (lf 270351) (lf 270351)) (node (lf 57729796874249) (lf 990895278490615868) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211023) (lf 828743700665794580) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 9003056051943247773766) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 105012756086796) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810581) (lf 6567707497755597504520) (lf 1810581) (lf 1810581)) (node (lf 141303956185273) (lf 1098987168514752548) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892968591) (lf 12482723864) (lf 13892968591) (lf 13892968591)) (node (lf 7852154901) (lf 122606686879780) (lf 7852154901) (lf 7852154901)) (node (lf 778331) (lf 8560181037701221892104) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 846774590507466800) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378259) (lf 8265123222106065813544) (lf 1946378259) (lf 1946378259)) (node (lf 12685107357) (lf 107764957872176) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 882782498147827724) (lf 16040911047) (lf 16040911047)) (node (lf 3178801) (lf 8117450199120411656248) (lf 3178801) (lf 3178801))) (node (node (lf 1237135) (lf 1135024762163740744) (lf 1237135) (lf 1237135)) (node (lf 6241738765) (lf 1004423676336767044) (lf 6241738765) (lf 6241738765)) (node (lf 62129454063665) (lf 891794095449096212) (lf 62129454063665) (lf 62129454063665)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 14965792804) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 122609103142986) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 828755793682972708) (lf 2007157) (lf 2007157))) (node (node (lf 92368171745412) (lf 9297861653864642740240) (lf 92368171745412) (lf 92368171745412)) (node (lf 1400973) (lf 990896930777956364) (lf 1400973) (lf 1400973)) (node (lf 16711950551) (lf 1044909887320260616) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227619420) (lf 1044926379994775590) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1812111379) (lf 95667980976156) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 122609103093796) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 9002677717688710758412) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 107757508788272) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569869) (lf 131953610063926) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 909832140035276850) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 891794094777729044) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424585) (lf 8117459208518689669180) (lf 3424585) (lf 3424585)))) (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 747672311309844488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965201) (lf 134148203995216) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 882803388063301668) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624500363) (lf 117657408552976) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688721) (lf 1004396185324437524) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 882780298319101960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 882796791798988838) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946329107) (lf 8855446047466539712540) (lf 1946329107) (lf 1946329107)) (node (lf 8120639513) (lf 860285396503117862) (lf 8120639513) (lf 8120639513)) (node (lf 1925315) (lf 7453232280287582666764) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 828760193340211250) (lf 3490073) (lf 3490073))) (node (node (lf 121508719763613) (lf 16107044936) (lf 121508719763613) (lf 121508719763613)) (node (lf 1035941177349128326) (lf 990896933730746424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 1098959680723877908) (lf 16040943787) (lf 16040943787)) (node (lf 3293523) (lf 8560199085085080240196) (lf 3293523) (lf 3293523)))) (node (node (node (lf 882786900221427845) (lf 14362894422) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339370061861) (lf 1044940126038065160) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092909203) (lf 6789032397843495747592) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 103359462211620) (lf 16712130805) (lf 16712130805))) (node (node (lf 702640716170477700) (lf 9298140877041540218896) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089971177395601554) (lf 105013293219860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103322218715) (lf 9002839845076273135624) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 6936804527508742930474) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 136350717116456) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 860288695306485802) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876165) (lf 9002812825677532119052) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 1098976173398556722) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 138553095848026) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 891820491177246788) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 7231970434992514236436) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 8560280153176907939914) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 1008919579315667022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 1004400582834143244) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443482309) (lf 7305577260705321746440) (lf 16443482309) (lf 16443482309)) (node (lf 2056315) (lf 1098989367538040868) (lf 2056315) (lf 2056315))) (node (node (lf 26939175854089) (lf 14630469656) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825508373) (lf 6375735332) (lf 3825508373) (lf 3825508373)) (node (lf 1827035) (lf 9002920909869565952008) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 846777889042399280) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107127827) (lf 9150593959243499175976) (lf 6107127827) (lf 6107127827)) (node (lf 138551150198940) (lf 6375997488) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 8560181039900245147660) (lf 15503777959) (lf 15503777959)) (node (lf 3326257) (lf 8560181064089500958776) (lf 3326257) (lf 3326257))) (node (node (lf 8191210140627507527822) (lf 8043744299713359953998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241689613) (lf 1098986074036666436) (lf 6241689613) (lf 6241689613)) (node (lf 17248952553) (lf 9002920916466635718676) (lf 17248952553) (lf 17248952553)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 107764958093380) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465169) (lf 1044957722653294666) (lf 5436465169) (lf 5436465169)) (node (lf 16712114419) (lf 97859890708516) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033271307) (lf 7600815242275805528080) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 1044912086343999500) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 6936723444023752441864) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020088513050675216444) (lf 9002812839971183280166) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10134659219) (lf 113260167282716) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 115455096930340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 828739301008506892) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 108857020432432) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 12482838586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 1044940128856637490) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579048063144) (lf 1044916484390027284) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391821) (lf 9002920938456868274236) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 1008901984982138926) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 74773166424072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901350691461298454544) (lf 1098993765584724050) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 990889780730806308) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946263563) (lf 136349106503696) (lf 1946263563) (lf 1946263563)) (node (lf 11216124826914795094032) (lf 1004400583371014164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 990866690986606600) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 891803991053746214) (lf 1056863) (lf 1056863))) (node (node (lf 10537312403) (lf 100066832859176) (lf 10537312403) (lf 10537312403)) (node (lf 136351858475176) (lf 1004406082137194534) (lf 136351858475176) (lf 136351858475176)) (node (lf 8929278100447367282850) (lf 765688907835981836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 8117414167024857743410) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 123159127523406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 882810542942093372) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980517099) (lf 7305712375291212873748) (lf 16980517099) (lf 16980517099)) (node (lf 3539287) (lf 8560280149878373056580) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 1099000913752653832) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728709) (lf 630578719991365640) (lf 1728709) (lf 1728709)) (node (lf 16712130745) (lf 891820483057057828) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731956875) (lf 9150666003643397701648) (lf 9731956875) (lf 9731956875)) (node (lf 3825623077) (lf 990873288258060308) (lf 3825623077) (lf 3825623077)) (node (lf 139103053766813) (lf 8117414143935113560072) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 7305793452179133595690) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 1008898681950765096) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 990885382885965866) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 8117396131735627300876) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 7305757431078695960632) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 136355548954736) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 909834883244310596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 8117414150532183326740) (lf 16040943823) (lf 16040943823)) (node (lf 3178857) (lf 1099005860212703312) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40133852274697) (lf 1080987066810892384) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 882810539720867852) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 8559955857719852957704) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 134148203872292) (lf 16980599027) (lf 16980599027))) (node (node (lf 44533509398537) (lf 16912449560) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852236837) (lf 105015708942372) (lf 7852236837) (lf 7852236837)) (node (lf 12987084341976450695248) (lf 8560280116893024223240) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018097) (lf 101160438923312) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 11677532206) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 127550328922160) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 990868890010124300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 8560199078488010473528) (lf 3522871) (lf 3522871))) (node (node (lf 6509830173) (lf 9150593980134220103758) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 108864469598278) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 1098959680724140052) (lf 7852679219) (lf 7852679219)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 1008895936393117712) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 134153237332063) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 115455096930384) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712114405) (lf 108856349163556) (lf 16712114405) (lf 16712114405))) (node (node (lf 9597722763) (lf 95667175669776) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1099000914021089292) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961290) (lf 7231889363602151653384) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598973) (lf 8560118003799113007142) (lf 16980598973) (lf 16980598973))) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 122610311200804) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 76971182948364) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 115454224498736) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 136351925076026) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 860290895269298232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621449384) (lf 6567806583544469602324) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440975) (lf 8560280145480326545468) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630683653) (lf 13087752250) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 882810539452432392) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512451469747699730) (lf 1044957723861254236) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 882806686598234148) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 1080943082922901520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 1004406080929234964) (lf 3959873587) (lf 3959873587)) (node (lf 8389369947) (lf 7231925392399170682888) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 8117477210822571278374) (lf 974959) (lf 974959))) (node (node (lf 1677910023) (lf 837761894499958824) (lf 1677910023) (lf 1677910023)) (node (lf 16644513960) (lf 91265841102886) (lf 16644513960) (lf 16644513960)) (node (lf 7047258149) (lf 882782497342357516) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 8560172053591711318066) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 119861129461846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 909830485197799484) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072817) (lf 6936804515414115024916) (lf 2072817) (lf 2072817)) (node (lf 3318163) (lf 990900775847329862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 105012755988492) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443400389) (lf 666607514057605128) (lf 16443400389) (lf 16443400389)) (node (lf 16712114409) (lf 1044942872669356068) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222795) (lf 92363808899096) (lf 11745222795) (lf 11745222795)) (node (lf 4094058517) (lf 1098983322371915796) (lf 4094058517) (lf 4094058517)) (node (lf 16980353181) (lf 882780299124572168) (lf 16980353181) (lf 16980353181)) (node (lf 1827007) (lf 8560181056392919564330) (lf 1827007) (lf 1827007))) (node (node (lf 10330428896601853558792) (lf 8265069178910537269288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124061) (lf 122607492284464) (lf 4094124061) (lf 4094124061)) (node (lf 16040927463) (lf 8117414146134136815628) (lf 16040927463) (lf 16040927463)) (node (lf 3195179) (lf 9002857885863061717048) (lf 3195179) (lf 3195179))) (node (node (lf 1269911) (lf 1008919572671742024) (lf 1269911) (lf 1269911)) (node (lf 6241787979) (lf 122608700489796) (lf 6241787979) (lf 6241787979)) (node (lf 16040714415) (lf 7453367392674450538516) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 79169669234704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 1004411577950584844) (lf 12550791339) (lf 12550791339)) (node (lf 14430134471) (lf 801715503818375176) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 1099005860212703268) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520417976457) (lf 1008919572671741976) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 107764957872164) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450596896) (lf 666609713886167052) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 882808885621522480) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 131953073193006) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 860288695843356722) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820872) (lf 8560280119092047478796) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3547567) (lf 8560235107285029503032) (lf 3547567) (lf 3547567))) (node (node (lf 10805813393) (lf 8855446079352376918102) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 1004418178912763974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 91262686642212) (lf 16443662547) (lf 16443662547)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 319523) (lf 105012488036360) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 1099000917913403462) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 91264834125860) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 7895909104260166680592) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 122604942393356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798001593970114710) (lf 909801896485879816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 909818389160394790) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662170760) (lf 756690504137375772) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669491) (lf 122608834625572) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 666609716033650700) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1098981670956531760) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 12214403126) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 1004410480989077554) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 828743699055018004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 8560172059089269456956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 1008895937198424092) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 105012487553032) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416017) (lf 127550328922192) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 134148203610148) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 837748700360425488) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 747678908379611156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139035) (lf 801715503818473480) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980549821) (lf 8560136018197622521894) (lf 16980549821) (lf 16980549821))) (node (node (lf 7748434236364146507923) (lf 1080949679992668188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 134155384815652) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 6789149493632830849036) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 6936804531906789441586) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 14362001480) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 909832140437930040) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925323) (lf 846758097833033748) (lf 1925323) (lf 1925323)) (node (lf 3162451) (lf 9002902928456405270596) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000375941) (lf 13825761358) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 105012487913480) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309248211) (lf 5460866824533992112136) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259417144) (lf 1098979471933243428) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940485) (lf 8043744265628499492880) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 1004411578487455764) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057693) (lf 7305739390291907379208) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 6789203553321033809962) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 119858042454056) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 1098983323579875366) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443580645) (lf 1098955282677366796) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 123159932829786) (lf 778273) (lf 778273)) (node (lf 12101532530700077023240) (lf 1098983325056270396) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7584210991) (lf 8117396136133673811988) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 990902974870585418) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 123156241842248) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160329) (lf 76972189679628) (lf 128105521160329) (lf 128105521160329)) (node (lf 2007237) (lf 6789068426640514777096) (lf 2007237) (lf 2007237)) (node (lf 17249018041) (lf 111056043720740) (lf 17249018041) (lf 17249018041))) (node (node (lf 7600842263877932630150) (lf 589848) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094107685) (lf 105014769303588) (lf 4094107685) (lf 4094107685)) (node (lf 778327) (lf 9002902895471056437256) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 882803388063301680) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946378251) (lf 8855419032465845207080) (lf 1946378251) (lf 1946378251)) (node (lf 16980091067) (lf 107758515421232) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 8117450174931155845132) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 8560172056890246201400) (lf 3211569) (lf 3211569))) (node (node (lf 1564823) (lf 1008926169741606984) (lf 1564823) (lf 1564823)) (node (lf 6241787973) (lf 1044942878508122180) (lf 6241787973) (lf 6241787973)) (node (lf 13577380161132323209296) (lf 8560181044298291658772) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 12818571300) (lf 1466531) (lf 1466531)) (node (lf 5436465225) (lf 990902981514461258) (lf 5436465225) (lf 5436465225)) (node (lf 8389599349) (lf 846770192460890148) (lf 8389599349) (lf 8389599349))) (node (node (lf 92368641532038) (lf 6420223621556246741008) (lf 92368641532038) (lf 92368641532038)) (node (lf 1548429) (lf 990868890211549196) (lf 1548429) (lf 1548429)) (node (lf 2040033) (lf 1098953083654012936) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619388) (lf 1098969576328527910) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3422724115) (lf 100066027552796) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 12818448420) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 747674506507878412) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 990899676335603760) (lf 3482023) (lf 3482023))) (node (node (lf 85835946946058649289785356) (lf 136351656640566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940559313576148996) (lf 105015306485810) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899561) (lf 909808493555646484) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457353) (lf 8560181066288524214332) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 1004393985495842824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192777) (lf 990907373118521426) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 891810587452260388) (lf 16712130743) (lf 16712130743))) (node (node (lf 7453250302387237781643) (lf 119856431841296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 105013292957716) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675162) (lf 891787497708060680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 8117450189224807006246) (lf 1056891) (lf 1056891))) (node (node (lf 1946361877) (lf 95668786282536) (lf 1946361877) (lf 1946361877)) (node (lf 66524279021593) (lf 1004400584578973734) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925283) (lf 747674509326467084) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 9002839868166017318962) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 16643981384) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 1044940129259290680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 6789203541226405904404) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 990899676335702084) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1105927) (lf 14631067738) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 1044909887320743944) (lf 26940786647049) (lf 26940786647049)) (node (lf 133605361344659) (lf 6936606350433440595976) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554745) (lf 990895278289027108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154255887) (lf 8855446040869469945872) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376418857106) (lf 81370236452884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709890977949) (lf 7231970428395444469768) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 9002839863767970807850) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 138549740404776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 882810541734133802) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 7231952416195958210572) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 9003001997752602951730) (lf 3309861) (lf 3309861))) (node (node (lf 778263) (lf 131956428636256) (lf 778263) (lf 778263)) (node (lf 129206509461643) (lf 891820484734795844) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 7305757411287486660628) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 1098993765584617552) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 1008923975214694486) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 860288693293219852) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832672917) (lf 7453151213295266594824) (lf 14832672917) (lf 14832672917)) (node (lf 8389615707) (lf 115454224498724) (lf 8389615707) (lf 8389615707))) (node (node (lf 26939175837705) (lf 15033171992) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204069) (lf 14965669924) (lf 7852204069) (lf 7852204069)) (node (lf 1827031) (lf 990866690986868744) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 882806686598234160) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107389979) (lf 9298167911833444024360) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 122609640030256) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 909804095912099852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 9002902921859335503928) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 8265105228598277226574) (lf 1318945) (lf 1318945)) (node (lf 1495245659191197764) (lf 1098986069003329604) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 140753663541480) (lf 945837291111841812) (lf 140753663541480) (lf 140753663541480)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 89619861536784) (lf 1138823) (lf 1138823)) (node (lf 56627600613383) (lf 122608834625599) (lf 56627600613383) (lf 56627600613383)) (node (lf 53331750412361) (lf 1098989372571549770) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549875) (lf 101158828245028) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885804043) (lf 8264898028930557345808) (lf 2885804043) (lf 2885804043)) (node (lf 26941189316623) (lf 1044957718492545036) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133398278171) (lf 747672310303211528) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025498824769596) (lf 6936804525309719674918) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 122609640030244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 846753699786424332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 1044943972181000240) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 113262180548666) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 43435608825863) (lf 1098983324385181746) (lf 43435608825863) (lf 43435608825863)) (node (lf 1080992019110461608) (lf 1098959680723779604) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457357) (lf 990895278289190972) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 12215148598) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 122604673695752) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 1099000918718709842) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1044932977064558628) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957189) (lf 138548129792016) (lf 1140957189) (lf 1140957189)) (node (lf 1369155862660497424) (lf 860288693830090772) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6510321755) (lf 1044909887320358920) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 8117459196424061763622) (lf 1007735) (lf 1007735))) (node (node (lf 10537312389) (lf 819747495990444072) (lf 10537312389) (lf 10537312389)) (node (lf 16644513974) (lf 1004410480183771174) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 9002776796880513089548) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 8560136024794692288562) (lf 3440925) (lf 3440925))) (node (node (lf 8117288054694580748428) (lf 131955220676686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 882808887433527356) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974507) (lf 801722102901522452) (lf 1974507) (lf 1974507)) (node (lf 3359067) (lf 9003056050843736145988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 860268902083624972) (lf 57727112224777) (lf 57727112224777)) (node (lf 2007251) (lf 8117197971152999383048) (lf 2007251) (lf 2007251)) (node (lf 141303956283625) (lf 909834881834975268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956871) (lf 9298239956233342550032) (lf 9731956871) (lf 9731956871)) (node (lf 3825623061) (lf 1004423673115541524) (lf 3825623061) (lf 3825623061)) (node (lf 16980386013) (lf 8560136001704948105224) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 882798990822244394) (lf 2023615) (lf 2023615))) (node (node (lf 84626873552489231146975240) (lf 1080956277062434856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150619963546) (lf 1098983323848310826) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 9002839847275296391180) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 7453331383668640809016) (lf 3227943) (lf 3227943))) (node (node (lf 1319055) (lf 138554572243056) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 1004413780731969604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 8560136008302017871892) (lf 16040943791) (lf 16040943791)) (node (lf 3211625) (lf 9003002015344788996178) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40134926016521) (lf 1135030262339436640) (lf 40134926016521) (lf 40134926016521)) (node (lf 58827026554891) (lf 882782499154460684) (lf 58827026554891) (lf 58827026554891)) (node (lf 65426781003847) (lf 9002677715489687502856) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 990907372917112868) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907356971112272592904) (lf 113254932742168) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7852236821) (lf 122607894986788) (lf 7852236821) (lf 7852236821)) (node (lf 12986944728738600452128) (lf 9003001974662858768392) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018081) (lf 990893079265738800) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 117659421818926) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 134153237332016) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 1044912086343876620) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 990893079265935416) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 9298167932724164952142) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 108858027147334) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 8117513229723985657876) (lf 7718199347) (lf 7718199347)) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 1335320) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 860264503768612872) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 120959097602128) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549861) (lf 111055640854564) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403029131) (lf 100065222246416) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 105013292859412) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357895706) (lf 7305676339897124077576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 9002839861568947552294) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 127556167467044) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 945832893064970252) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 120952453726256) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230805) (lf 138550948364346) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 882810542673657912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7231889370199221420052) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 9003002003250161090620) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 589859) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 882780300131205128) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512453668770955282) (lf 1098999263142862940) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 891813885987192868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321394720907) (lf 1116971880478736400) (lf 86321394720907) (lf 86321394720907)) (node (lf 3959840787) (lf 882810540257738772) (lf 3959840787) (lf 3959840787)) (node (lf 6241869853) (lf 801715505831755784) (lf 6241869853) (lf 6241869853)) (node (lf 974943) (lf 8560199068592405823526) (lf 974943) (lf 974943))) (node (node (lf 3691192343) (lf 8264979106917989695528) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 122606687223846) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 909804095509233676) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9002893911361545863218) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874309) (lf 105015977574460) (lf 57729796874309) (lf 57729796874309)) (node (lf 2072805) (lf 7231952420594004721684) (lf 2072805) (lf 2072805)) (node (lf 3375457) (lf 1044943972181082182) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 16644333688) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 76972189581324) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443400341) (lf 6124985639985762959368) (lf 16443400341) (lf 16443400341)) (node (lf 136905641238713) (lf 1098986069003108388) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706443) (lf 11677319192) (lf 13892706443) (lf 13892706443)) (node (lf 7852236851) (lf 1098959680724262932) (lf 7852236851) (lf 7852236851)) (node (lf 1135030266232520860) (lf 8560172030501967134728) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 1098971775352045610) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345598984) (lf 8855364989270316662824) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 105015708942384) (lf 8389107771) (lf 8389107771)) (node (lf 16577798375) (lf 9002857861673805905932) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 7305793459875714990136) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 1080977167783411784) (lf 1269903) (lf 1269903)) (node (lf 5436432397) (lf 945863686705791044) (lf 5436432397) (lf 5436432397)) (node (lf 8855513644349823500462) (lf 882786896194338836) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408241))) (node (node (node (lf 79791760605869319544422404) (lf 1008885487810838544) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 909804096918732812) (lf 11745452171) (lf 11745452171)) (node (lf 16577650899) (lf 828737101985251336) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 7231889380094826070054) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 1008926169741606936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 107758515421220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 6789068428839538032652) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 891816085010481200) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 136351119769646) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 860290894866645042) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 9003056020057410568204) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 7305793462074738245692) (lf 3178821) (lf 3178821))) (node (node (lf 15100813469) (lf 9298167937122211463254) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 1004423676470984774) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 828753594659684388) (lf 16443662515) (lf 16443662515)) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 352291) (lf 105012756471820) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 111063492853834) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 1044926379994693668) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174032212100) (lf 8264843985735028801552) (lf 79174032212100) (lf 79174032212100)) (node (lf 12684976269) (lf 945832893937762316) (lf 12684976269) (lf 12684976269)) (node (lf 1843415) (lf 74772159692808) (lf 1843415) (lf 1843415)) (node (lf 2072701) (lf 91264834207782) (lf 2072701) (lf 2072701))) (node (node (lf 87970662154376) (lf 8043537106642709839900) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107859607) (lf 111063492804644) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 7748299120674179547148) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 891820483057057840) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 117659958689846) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 891817741525762098) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 846758097832935444) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 9002893916859104002108) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 11274616867) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 74773166325768) (lf 100617059360903) (lf 100617059360903)) (node (lf 7584096337) (lf 127558314950736) (lf 7584096337) (lf 7584096337)) (node (lf 16712130803) (lf 828760191729549348) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 9664266256) (lf 11476885643) (lf 11476885643)) (node (lf 26941189333009) (lf 1004393986301149204) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407855819) (lf 828737101985349640) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 9002857875967457067046) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1220629) (lf 8265105201110486532124) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 1004396186532397094) (lf 3825541145) (lf 3825541145)) (node (lf 1892515) (lf 7231871351402665394188) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 7231952437086679138354) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682645) (lf 14630469704) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575865442498) (lf 105015709139000) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925291) (lf 882786895388868628) (lf 1925291) (lf 1925291)) (node (lf 3195219) (lf 909834882237677636) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221601413) (lf 13826023502) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 74773166686216) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309182611) (lf 630578717038575624) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710125199416) (lf 882808885621522468) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537279629) (lf 8265105194513416765456) (lf 10537279629) (lf 10537279629)) (node (lf 837769598262853778) (lf 909832138022010900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8389369885) (lf 828737103596027912) (lf 8389369885) (lf 8389369885)) (node (lf 2105567) (lf 6936777505910978658346) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 123156577386536) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 1098969576328912934) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241477) (lf 6789203536828359393292) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 990889780731052082) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 131956025983066) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 1098981670956818492) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 8560117993903508357140) (lf 7449960527) (lf 7449960527)) (node (lf 3514795) (lf 1044946171204337738) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 131952334995528) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513416) (lf 122604942131212) (lf 101166412513416) (lf 101166412513416)) (node (lf 1613973) (lf 6936642379230459625480) (lf 1613973) (lf 1613973)) (node (lf 16712016057) (lf 990902974870536228) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187857) (lf 13825064984) (lf 1187857) (lf 1187857)) (node (lf 4094107669) (lf 122606955348004) (lf 4094107669) (lf 4094107669)) (node (lf 778319) (lf 909801896888844296) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 97861903990832) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 9150566937645734903848) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 122608834625584) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 8560172032700990390284) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 9002893914660080746552) (lf 3244337) (lf 3244337))) (node (node (lf 1564815) (lf 1080987063388209224) (lf 1564815) (lf 1564815)) (node (lf 5436383245) (lf 1044942872669577284) (lf 5436383245) (lf 5436383245)) (node (lf 13577380161132323012656) (lf 9002902902068126203924) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 122606687084582) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223439) (lf 1004423676739420234) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681444) (lf 93463857414180) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 92368641532036) (lf 92368640737296) (lf 92368641532036) (lf 92368641532036)) (node (lf 12617859212) (lf 1004423672578670604) (lf 12617859212) (lf 12617859212)) (node (lf 16644833494) (lf 747672308155727880) (lf 16644833494) (lf 16644833494)) (node (lf 114852675792889672658288700) (lf 6789203551122010554406) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570207763) (lf 102265050841116) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 6375997476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843843) (lf 76969035464716) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 1044942872669356080) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 138550679928886) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 945860937054306354) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803241) (lf 81369229459476) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490121) (lf 909830484191166524) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 765686709819359240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750363153) (lf 1044950569250971730) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 909824986230177828) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (node (lf 1369121227842846736) (lf 122605479002132) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029609626) (lf 909801896485978120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 8560172046994641551398) (lf 1056887) (lf 1056887))) (node (node (lf 1677893637) (lf 783718698971414568) (lf 1677893637) (lf 1677893637)) (node (lf 136901614297257) (lf 860288695038050342) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 8560036924712169029644) (lf 1990851) (lf 1990851)) (node (lf 3244315) (lf 7231970451485188653106) (lf 3244315) (lf 3244315))) (node (node (lf 121506572181645) (lf 16912449608) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 1098983324787834936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 6936777493816350752788) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 1044942872669454404) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006706695) (lf 14631329882) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 1098983321566609416) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206034056095482002) (lf 7231754255613330292744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 1044938474622779428) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301739535) (lf 9150593946049359642640) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 122605479264276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353243) (lf 7305757404690416893960) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 846770193803214890) (lf 2056415) (lf 2056415))) (node (node (lf 13745439023113) (lf 927833887450136616) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 1004411579963850794) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 7453313345080875483148) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9003056040948131495986) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614215221262) (lf 136354475212896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 1004411581708681284) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 7453331363877431509012) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 1044956066809086032) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13745036271623) (lf 1008923977362178134) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 860290892316508172) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443482261) (lf 666607517010395144) (lf 16443482261) (lf 16443482261)) (node (lf 8389615675) (lf 120952453726244) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361882121) (lf 16107044888) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852204053) (lf 105015306240036) (lf 7852204053) (lf 7852204053)) (node (lf 1827023) (lf 1044909887320621064) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 891813885987192880) (lf 17249050865) (lf 17249050865))) (node (node (lf 85232590957988797898440714) (lf 100067235512366) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516151) (lf 120952655151152) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 8117477196528920117260) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 909828285167910968) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 8855401038958056620110) (lf 2214830105) (lf 2214830105)) (node (lf 1495245659191197708) (lf 1099000917779185732) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1990771) (lf 990873288056635412) (lf 1990771) (lf 1990771)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 115461539487826) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62127843434569) (lf 1098989367538212938) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104933028069) (lf 103358119936036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033385995) (lf 8855193839290336739344) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943849737030778894) (lf 1098983321835044876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626206978123) (lf 8560036922513145774088) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599029) (lf 7231952430489609371686) (lf 16980599029) (lf 16980599029))) (node (node (lf 12013707411) (lf 119857237147676) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 120959097602084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 882782497342259212) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 111056043720752) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 123157785346106) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687883271) (lf 1098976173398679602) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117020816129425576) (lf 6936723450620822208532) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359055) (lf 1044938474622943292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 860285394489851912) (lf 26940786663461) (lf 26940786663461)) (node (lf 12470512453668972421186) (lf 1044956072647655516) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 1098976173398310948) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946296333) (lf 927820693310603280) (lf 1946296333) (lf 1946296333)) (node (lf 1369155862660448272) (lf 1004403881905946644) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 68725987057755) (lf 1098953083654111240) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 8560181054193896308774) (lf 1007727) (lf 1007727))) (node (node (lf 85771907383428) (lf 8264961092519480180776) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 1004411579695415334) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 801717702841729036) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 9002857882564526833714) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615939732) (lf 136353267253326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874311) (lf 1004410481660166204) (lf 57729796874311) (lf 57729796874311)) (node (lf 2072811) (lf 8560090972305744085012) (lf 2072811) (lf 2072811)) (node (lf 3391835) (lf 909835981749305414) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 666609717040283660) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728661) (lf 8559919828922833928200) (lf 1728661) (lf 1728661)) (node (lf 17249018101) (lf 107757508788260) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745239183) (lf 10469212184) (lf 11745239183) (lf 11745239183)) (node (lf 7852204083) (lf 1044940126843371540) (lf 7852204083) (lf 7852204083)) (node (lf 15101304989) (lf 9002857859474782650376) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 8560172049193664806954) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 1116985074618269736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 1099000916034355242) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927751) (lf 7231970430594467725324) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 846777890384609336) (lf 3326247) (lf 3326247))) (node (node (lf 1564833) (lf 138555109113976) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 107764957970500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 9002857866071852417044) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 40134926082057) (lf 702640708586242064) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 1004410478438940684) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 747672307484622856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 1044950569250865188) (lf 16980599003) (lf 16980599003))) (node (node (lf 82209907429036952849072140) (lf 123151745351704) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7852040213) (lf 105015977410596) (lf 7852040213) (lf 7852040213)) (node (lf 12987084341976450695200) (lf 9003056017858387312648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 1044936275599491120) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698127515) (lf 119858445107246) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 134148203995184) (lf 1564847) (lf 1564847)) (node (lf 62129453998121) (lf 1098955282677628940) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 1044936275599687736) (lf 3506491) (lf 3506491))) (node (node (lf 6509830169) (lf 8265123247394833252438) (lf 6509830169) (lf 6509830169)) (node (lf 100948774286038799349235726) (lf 122608834707526) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 9003001981259928535060) (lf 16577896691) (lf 16577896691)) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 1597464) (lf 1335435) (lf 1335435)) (node (lf 96218610196615) (lf 630578720997998600) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 120952655151184) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 5369102372) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476770955) (lf 819734301850910736) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 81370236092436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 765686708812726280) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 7305757421183091310630) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013756563) (lf 138548935098396) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 127550328922148) (lf 8120639543) (lf 8120639543)) (node (lf 1876131) (lf 990868890009763852) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 127550328799280) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 963872580610621498) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 1004410481391730744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 9002776801278559600660) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 7453376426261984362564) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9463472261) (lf 1335368) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061863) (lf 891817738707189768) (lf 31339370061863) (lf 31339370061863)) (node (lf 14698602707) (lf 1099000919389798492) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 101160438923300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731940491) (lf 1134986279256653840) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 882786897200971796) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 8560090965708674318344) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 1044926379995037734) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838675991) (lf 11274879016) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 1004418176765280294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 76971183046668) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 891810588123512882) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 131955757547606) (lf 270363) (lf 270363)) (node (lf 44535120437257) (lf 103360469008444) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554573144292) (lf 7305739396888977145876) (lf 138554573144292) (lf 138554573144292)) (node (lf 3408225) (lf 1098987168514834502) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 16644595832) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 122604942032908) (lf 101716168335497) (lf 101716168335497)) (node (lf 1810629) (lf 6272559592575707807752) (lf 1810629) (lf 1810629)) (node (lf 16712114361) (lf 108857020432420) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222791) (lf 1116988373152940056) (lf 11745222791) (lf 11745222791)) (node (lf 3422855189) (lf 1099000914557960212) (lf 3422855189) (lf 3422855189)) (node (lf 1826911) (lf 9002893888271801679880) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 9003056036550084984874) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345582600) (lf 9150512894450206359592) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 122607894986800) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 7305793435686459179020) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 7453367412465659838520) (lf 3326251) (lf 3326251))) (node (node (lf 1564827) (lf 981902372551442504) (lf 1564827) (lf 1564827)) (node (lf 6241738821) (lf 945863680263340100) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 8560172037099036901396) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 79791760605869320014209028) (lf 1116971880478343184) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772016811) (lf 1004413776973873164) (lf 15772016811) (lf 15772016811)) (node (lf 14430134423) (lf 846751500763168776) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 828753594659766310) (lf 16846250203) (lf 16846250203))) (node (node (lf 720655664502898824) (lf 1117015860944044056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 122608700391460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 6936642381429482881036) (lf 15101304993) (lf 15101304993)) (node (lf 3195139) (lf 909830483788398640) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 138550143057966) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1004406082942500914) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 765693303332306964) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 7453367414664683094076) (lf 3195205) (lf 3195205))) (node (node (lf 15100813457) (lf 8855446081551400173658) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 1044943972181205062) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 846767993437601828) (lf 16577880275) (lf 16577880275)) (lf 3391869))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 105013293342740) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 111057050402890) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 801734195516096548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 756683911430455428) (lf 9150287701274697891856) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1548459) (lf 1004418175020449804) (lf 1548459) (lf 1548459)) (node (lf 2040023) (lf 990866690986508296) (lf 2040023) (lf 2040023)) (node (lf 68727329235005) (lf 990883183661023270) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 8264898035527627112476) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 111057050353700) (lf 135802102669479) (lf 135802102669479)) (node (lf 827459) (lf 8559955859918876213260) (lf 827459) (lf 827459)) (node (lf 3326211) (lf 909834881834975280) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569877) (lf 123157516910646) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 1004411580500721714) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 882786895388770324) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211591) (lf 891816085681651772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 122604673597448) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223377) (lf 134153237332048) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 846774590507466788) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624369291) (lf 113259361976336) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688745) (lf 860280997248581652) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675210) (lf 846751500763267080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980353213) (lf 7453367402570055188518) (lf 16980353213) (lf 16980353213))) (node (node (lf 15944596496403) (lf 9298140883638609985564) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120639529) (lf 122606686961702) (lf 8120639529) (lf 8120639529)) (node (lf 1990891) (lf 7305658327697637818380) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 7305739413381651562546) (lf 3473689) (lf 3473689))) (node (node (lf 121506840682637) (lf 15033172040) (lf 121506840682637) (lf 121506840682637)) (node (lf 963883583311200390) (lf 101161445752888) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 81369229557780) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 8117477227315245695044) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221666949) (lf 14362632278) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 945830694914506760) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 6567671468958578475016) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 909830483788398628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246853) (lf 8265123208911926280208) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376620322978) (lf 1004413777510744084) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101305051) (lf 8560117987306438590472) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 9002812842170206535722) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 131952670539816) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 1099000915765919782) (lf 138001394393243) (lf 138001394393243)) (node (lf 2007269) (lf 801717704855011340) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 1044932977064804402) (lf 3195173) (lf 3195173))) (node (node (lf 778267) (lf 136354072559706) (lf 778267) (lf 778267)) (node (lf 6107553867) (lf 1099000917242314812) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 9002839851673342902292) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 1098989367538090058) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 1008919577168183374) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237606) (lf 860285394758287372) (lf 127555698237606) (lf 127555698237606)) (node (lf 2007189) (lf 7231790284410349322248) (lf 2007189) (lf 2007189)) (node (lf 9445854497302812360888) (lf 1044946171204288548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26939175854093) (lf 14362001432) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852236857) (lf 12818186276) (lf 7852236857) (lf 7852236857)) (node (lf 1843423) (lf 8560199052099731406856) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 1098976173398310960) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 8855446054063609479208) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 12818448432) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 891789697402585100) (lf 16577781927) (lf 16577781927)) (node (lf 3309873) (lf 891813886658396216) (lf 3309873) (lf 3309873))) (node (node (lf 1826959) (lf 1135039055815114824) (lf 1826959) (lf 1826959)) (node (lf 6241787917) (lf 1044957722250641476) (lf 6241787917) (lf 6241787917)) (node (lf 16175194345) (lf 909808493958610964) (lf 16175194345) (lf 16175194345)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 105015977697340) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 1044946171204460618) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028083) (lf 1098971775351734308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885787659) (lf 756683907067609104) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 1044940126306500620) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 6789149491433807593480) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 6936777503711955402790) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570453523) (lf 10469572636) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 14965932068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843811) (lf 801717702841630732) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 1098986069003108400) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 8265069186607118663734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 990896933328093234) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 990873288056274964) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375437) (lf 8117477222917199183932) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 13087653934) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 105012487651336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 1098993770618060882) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 97861903990820) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140957195) (lf 131951059927056) (lf 1140957195) (lf 1140957195)) (node (lf 1369155862660497448) (lf 860285395295158292) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9224371956382669815962) (lf 74772159791112) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 7453376409769309945894) (lf 1056879) (lf 1056879))) (node (node (lf 10182728842672787832836) (lf 8264925063722461151272) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416630952) (lf 1004403883113906214) (lf 12416630952) (lf 12416630952)) (node (lf 1990819) (lf 9002758782482003574796) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 846774591849726002) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730837) (lf 119860592590926) (lf 121508719730837) (lf 121508719730837)) (node (lf 44535120453701) (lf 1099000916973879352) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 7231925398996240449556) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 1098986069003206724) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (node (lf 31338833158153) (lf 1098953083654496264) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810643) (lf 7305541231908302716936) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 1098981670956531748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301985295) (lf 9298167898639304491024) (lf 5301985295) (lf 5301985295)) (node (lf 4094107699) (lf 1004418175557320724) (lf 4094107699) (lf 4094107699)) (node (lf 14832853149) (lf 846751502105542664) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 9002857878166480322602) (lf 2056383) (lf 2056383))) (node (node (lf 18143619751945) (lf 981877083783888936) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029098) (lf 105014769614890) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986815079) (lf 828739302619283468) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 7231970454783723536440) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 138553498501216) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 909834889686761540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 846758099175309332) (lf 16175194287) (lf 16175194287)) (node (lf 3342691) (lf 1098999263142838352) (lf 3342691) (lf 3342691)))) (node (node (node (lf 22541666230281) (lf 1080981571400237142) (lf 22541666230281) (lf 22541666230281)) (node (lf 127555698237576) (lf 1004406080392364044) (lf 127555698237576) (lf 127555698237576)) (node (lf 1098999269451923604) (lf 8117233999950018412552) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8255135803) (lf 127550328799268) (lf 8255135803) (lf 8255135803))) (node (node (lf 44533509398541) (lf 16643981336) (lf 44533509398541) (lf 44533509398541)) (node (lf 4093943829) (lf 122607492284452) (lf 4093943829) (lf 4093943829)) (node (lf 1843297) (lf 1098953083654373384) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 909828284765110320) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361555) (lf 102266258800686) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 127556167467056) (lf 516143) (lf 516143)) (node (lf 66527500754985) (lf 8560199054298754662412) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506487) (lf 8117477220718175928376) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 8265123242996786741326) (lf 2214830097) (lf 2214830097)) (node (lf 1495245659191148556) (lf 1004413780866187334) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7852679251) (lf 1044916484390387732) (lf 7852679251) (lf 7852679251)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 127556167467103) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523123217) (lf 1099000918181838922) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980582645) (lf 107756703318052) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033517067) (lf 9297915697060171284496) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 1098955282677751820) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398212635) (lf 9002758780282980319240) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599005) (lf 828753596270444582) (lf 16980599005) (lf 16980599005))) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 120952655151140) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 909804095509135372) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 990902974870536240) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 131953878499386) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 1099000916571226162) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465768) (lf 9002758786880050085908) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408207) (lf 1098981670956695612) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 12483584058) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 860288693024784392) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470404365078690807826) (lf 1044956066809110620) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 846777889042399268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946263557) (lf 1008885487811231760) (lf 1946263557) (lf 1946263557)) (node (lf 1466419) (lf 860290892853379092) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 6789203534629336137736) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 909818389563260966) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 1004413778718703654) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258181) (lf 828739301008605196) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 882803388868755506) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939724) (lf 138552290541646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453641) (lf 1004411581171810364) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974501) (lf 9002812830075578630164) (lf 1974501) (lf 1974501)) (node (lf 3473755) (lf 8117477228414757322822) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 1004384090159480844) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832787605) (lf 9002641686692668473352) (lf 14832787605) (lf 14832787605)) (node (lf 141303956283577) (lf 990899676335603748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892722831) (lf 11274616856) (lf 13892722831) (lf 13892722831)) (node (lf 4094058533) (lf 1044916484390510612) (lf 4094058533) (lf 4094058533)) (node (lf 139103322218653) (lf 7305793433487435923464) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 891806190077001770) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598996) (lf 1134999473396187176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 105015306240048) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 846753701128798220) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 8560136028093227171896) (lf 3162411) (lf 3162411))) (node (node (lf 1826977) (lf 963883575726948424) (lf 1826977) (lf 1826977)) (node (lf 5436432453) (lf 107758515519556) (lf 5436432453) (lf 5436432453)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 79790579942186610048679940) (lf 9663873040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 891789698409218060) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 74770012209160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 1098999263142838308) (lf 16980598971) (lf 16980598971))) (node (node (lf 79724190736521) (lf 131948912115736) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 122608163455012) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095471648) (lf 666609713080860684) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1157563659344281824) (lf 1098979471933243440) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12550627475) (lf 123156980039726) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 134155384815664) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 9002956940865608237068) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 1098979471933440056) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 8855419057754612645974) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 945864779774967878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 9003056024455457079316) (lf 16846332147) (lf 16846332147)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 1004379691844468744) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223433) (lf 122610311200848) (lf 6510223433) (lf 6510223433)) (node (lf 8121147479) (lf 120952453464100) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 9150404794865009737744) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 122605478903828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 8560054936911655288840) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050813) (lf 846767994779959334) (lf 17249050813) (lf 17249050813))) (node (node (lf 14161240211) (lf 963856087936204828) (lf 14161240211) (lf 14161240211)) (node (lf 31339772715033) (lf 134153237332004) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 1044912086343516172) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 134148203872304) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730843) (lf 9150566947541339553850) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 891817741928415288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958123) (lf 801722100888240148) (lf 1958123) (lf 1958123)) (node (lf 3211601) (lf 891820483728162884) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 589891) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 891787499385962504) (lf 26940786663433) (lf 26940786663433)) (node (lf 16309215443) (lf 1099005865245966440) (lf 16309215443) (lf 16309215443)) (node (lf 13872528070710259515448) (lf 945857082320945188) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537246859) (lf 7896134284241535614992) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 1004410478975811604) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389402717) (lf 9002812823478508863496) (lf 8389402717) (lf 8389402717)) (node (lf 2105595) (lf 9003056034351061729318) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 113260972589096) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 990883183862710310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 945832893065068556) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 9002902918560800620594) (lf 3440927) (lf 3440927))) (node (node (lf 270359) (lf 136353804124246) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 945859282216828988) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 7453313349478921994260) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 8560280150977884684358) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 1004393985764278284) (lf 128105521160359) (lf 128105521160359)) (node (lf 2007261) (lf 666607514862911496) (lf 2007261) (lf 2007261)) (node (lf 17249018089) (lf 1044943972181000228) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892706439) (lf 12214255640) (lf 13892706439) (lf 13892706439)) (node (lf 7852154917) (lf 105014500835364) (lf 7852154917) (lf 7852154917)) (node (lf 794719) (lf 891787498379329544) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 828760191729549360) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 8265105207707556298792) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 105015977410608) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 7453367388276404027404) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 882806687403638840) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 1008923970718318664) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 990899676537126980) (lf 5033730061) (lf 5033730061)) (node (lf 62129856913489) (lf 9002893894868871446548) (lf 62129856913489) (lf 62129856913489)) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 85771570872336) (lf 92918464454791) (lf 92918464454791)) (node (lf 12550758539) (lf 105012756348940) (lf 12550758539) (lf 12550758539)) (node (lf 16577650887) (lf 882780298319003656) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 846767993437683750) (lf 16846250171) (lf 16846250171))) (node (node (lf 79724123619464) (lf 1117024657037197336) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 108864469516324) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564941984) (lf 7231790286609372577804) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 103359462211632) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 8265069182209072152622) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 882810542271004722) (lf 680003) (lf 680003)) (node (lf 108807751456828358694338600) (lf 81367081975828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 882808886426894396) (lf 3260741) (lf 3260741))) (node (node (lf 123156108116112) (lf 9150593986731289870426) (lf 123156108116112) (lf 123156108116112)) (node (lf 131405532717199) (lf 1098987173548294214) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 882796790993436708) (lf 16577880243) (lf 16577880243)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p32800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c3fe866d0d1a1eec404877305c20cf61b5833c867f0dac19f447589c611d223bc4e308ed0fd627283f487f313941fc443b86fe10ea27ac4df09e913c626f84f089e7137c27950bb89d242ea856c37121590236274808ca143081c85050a38412428a84cc371213141c60fb9070812f167404b505f870a417a833c60520cd41161c29044a04f082c813504d870a41321c6c3810719410e2749042a0370dd480d50cd808a404a805c4d120150a7e1ba829e881313b420444a789d2129a1eac38507a90f3e1c283ce879b0e141e6500584164012201c4ed080510062768400880f13b4203430f86e60c3a189c37306250c561b9831486ab0dc41aa434f86e20d3a1a6c371069908be103822e8457081c1154231840e08c2162c20b05890b2610582c8889b0e1c2264229840e08a21d5c3830755120e2758482861b0dcc186431186e60c42166c20b05990b1e10582c68597082c165428384120a0a1d6c38307590ea61c183a8874b0e0c1d243a787060e9a1e8c38507a10f4e1c283d2895f13a425744ab89d212aa254c4e9095112b627484ac89ff139c27f50b9870642e20ddc20b037540ae1b9902aa19701143ac5017840e405a864c5cf0bd5431e081805f045943160ab90c38f7e1c963f88724854308a4117856305411cf639e81cca18300e41c550bf808e04d23b6c7f10ed942f602f81e88acf159c2af8666a17705f404650b980ce15a41d64671841619dc33882cca16f037406c802487170de41c54ff382f63fca18fc8e313060c7c49e50b586ea035480d50b381a207a2858c5410b2942be0f887c7031e1ce63bc8738a15b19dc1a744f989be13e2855c55f0b2942a62e585c90a61429e3df87ef8fe21fba852c171017e06c2851c3850b5e14c21a8c37106a11d763bb875ca143016c117509f8ace158c36d509d84f20d3a84dc2a912f5426633b83508e271ee43895097807e022284ac313028a0222849c3830aba0ea2848c2070abe08aa1a9c37106a5423e1b8867706a542360b981b6a1171b7c305868ca11307e4062810085470dd415150878a6e15fa842c29f2107175c2e98530a10308140478276a0ff0efc29b838a9f4f0f9c1f283db1f4d41f683e8ca501da34da83ec0ef01e2312283dc3710bee17ec1aa507986e217dc2fd834e812f081404b82768f031ee43c050778cba0ce283ac5470d46187238fc7770e3d1a0e28f85210d05401e2b49006880b139c06b84048fb71ff43ff87daa0e70354080507189be1ba421784f68f27031405f879300be0092837c6730dd61b6a836c38309da13ac1d6505383fa414a327c64f0cc21b6a082c09704e903fe08281d301fd41ae1538898a0d314c430785bca0cf048422642fb86da0bea832c70f0ef9418e1c1806101c20eb2830c025201a0b04188505f813e0f3a82ec4eb028e00940b781e88ebf20243af505b83aa079407e505989be13dc0c690578f7a41563ff87308ce719cc3388530a0a7035408150519c3a3a1411c8caea09f169c2ed422d840e08b2826c09f07a1401e1039006a09716ac1e883cd003a19e429850498a86185c2c8504782ce126a3e9c4ed01c21f4a822c09f07a5410e33c84430955410606a80fe8f871f143e1503f86e219fc2e486daa07b13a41b886810db50e36023838ca077185c35441bb8c0a048416441b98372073c0dd5039847240de106903580f21d1c387c7f90e1d40ce3d688090e4140c6129820ca05f1bec3bd502d849a0832815c63502920c42814c5e90bce1b6a813c6030d020b2a812c6470ca61b6a811c13d0c3e40860ad8643203f1ca43e287f4a03b074c0e882a30da20c4a80dc5cf0545023633a84aa81170234004808aa033193432f86da9fff0e147ff50178abe097c1828063045d40567eb81349fff16bc05483d09faf044c08881e88fa7176420247a786ea0a823c9c197034202fc0f48111040e0324012819703423f5a3c2c20b1ffd1d5627684048e131c243aa46fb8df61e123abc7e10f251c0e3fb8756800b1c0c3d34001800a00041cdc55107351bfe37f87d28f0f1bfc3c34759870215141c6429d86ea0a723a8c7510ff21d623a7c7f70e9d404e1c0838ca023154c2bf500f8f821c763f0871c828f050c0a38024a01b05140a08024a01719d40ba84aaa01315042f5500780ce08ba385c7c10e161f7c2f25005822a0b22801c07f010200924c5d00313160c644a45003863a0c9c4985001a0020ca418e88dea003262c18d88ee9fff04542fd82c89ffb07440ec81b69ff73fec7b083df1edd3fee1f083e91eb93fe67fc8ffb1e520b6c7bb4ffb85ce0b3c7a44ff99e5e3d5416a8f969fef074c0ed81b69feb0bfc199420d840208327f7c2070a420afc1184f239fce3fbc7914fdb9fb63fd416782e31c5d3fd679782d11c913fbe7f78e4f05a23cd27f9c6c70d7e09fc1a94fe79fce0b9c16782e31c693f967f282e705c6388a7f8c6c70d7e05cc1a84fef85aa0bac7134fed90b2205c154882e9fd7385416f8ee09e473f9c7914fe9822a009429682ca9fcf3f9c16d82f11c493f9e72182d71e553f9670982f11ded3c8e71b8f2305be3d627f1cfdd1fbe3f864f2842711713f7e20f8423081623027eec421084a103c4ec4fdb9e5238f416b8f549fb3017c7ebc06303d13f567ea8fd7005200b467b4fd79faa31640198c429fab00ac01880371889) (ReplayFast.packedGroup 6 0x190c35c85e285fb13e417e87710f8d46e619191b885fb0c8c09d862105f947060a48482a37f187c31f51b9827646e208fc16f0361046e08f811b03d146f621e848c924f12fc26084b3124d46ee0058013011146e6373911783ea445a8dbc37102e607a28dac4cb09fd46ce0b98352a3631afc33d867f201214c28d7c8b1083626d28a2cfef228946b62ec80e1080d45f609f917ca357068c7eb5143a3163c8a846c365228522d62068427083e22d282ec4d703f642322cbc5970a2a166207ad00f01e9054e0b9905c81d3037411282a281cf05941b581ef01d2062c07380eb0e5a1c940a940e98e661cbc392870701d2054a8cbd19702f20b128d4c5470c39469e03889aaa30317648c051a5853a468e0f08314a34301c40ad51978376465c163519f838a054a8cec12b03da063a3b7c7290edd466e3ba818ea3330b7c65a51978c0612aa8cac03f0109464e1fb91918f361f028c7c361211946360b7813103651af609f86bca3170454162518989ea41a434646bd89c60dac31182b905f61dc435e4981819a032c4c0506b8dc641aa8c3c2a3043a089419a5185a16e0a8a8c1c387070a12a28c0c0e1054545fe2fd9074a2fb188c17d5161885a45828bdc08522f3005409a511da23a1e628bbc80b0a6145d60bc81e8a2e71afc3619171895a45be0ed8754933f19b4335899ea2cf1b043619166a2db1ce40c847758e6e1dd2402c1650cda20140c8473189861cc28b5c27b0f4d45a60ed84aca2cb086c14f829d0da245928b3c21b054645960f08312a2c7084418c8e7ca21709e4867c0e1219d04a6094910aa2c30c6c88c515f80d6083c2b6826ca2bb173c14487a6a23f07ec88f513786e244da8adc03f208e00928acd06909e9455e0ed8102a2ab05d426581b6a29709fc8a551538f5e1efa8a8cced190a08ec64947b58f6a1ef2874c6ef21d1453e36590f8a29b1eb43dd84f8a2970af4012514982de05c4801505d84f2423a060c0c120b90cfe0b2833ea28f05bc0b880248e171ba438584f6867f0d7419f514586120b223cbc7b50f2d450e0b9908ea28305bc09881b4a18713e4861815ca27f350469c83dd1a7544f631686daa2770f1c89cc5c707ed44de33d8351226b17fc36d51338afe44c637f8746a24305cc890512f80ba0212896d12d07d20f84783512d9e160f7c78b512b8cfe0d4a894c27921f2449e0ed908e8f131e241e1510186ba4402892c4c30dc613da891c2790d7e1b0c1a981db21f1426604681bb2131448613c90f90d960d4a19fc66d067d447e37a84fe8f171e2c3e0511d8f5e11da88dc68f10061f0c278511983ee01c488bc4f92186056a88ac66f078e126a889c081018603fa888d00d0625443e06783f8a21b1a04257510b82c2063a884c28b01fd441e2db8530a20b030c05e8024a20710f425750f7a1ee120a880c165098607c43de9055016a064287fc043019143ee33d90faa1fb034c08150fb82ee0b0c1aa50f984f21e9a87bc1bb06a943d60bf84ac8e7b415439e48058d1e1ce639c8804a1e719b434750f181aa4222877c05b045943b637184bf20d741ac27b50eb8abe08b2874c1fb09ae13fa84ec5cd01ae17ac804909d080d439e0ba84aca1cb15a41d540fd83b603f286ac66b0935179686a85e4a1c705fc34084aca1c30cfc13887a6a1bf03543d350d181aa434286ec5430b29436e78583e51a8143660c8905709ed435686a84f8a1af0e441e150d58f861f8a869c0d504f243462e787a6a19f17643d3509d8aba165284ac0050efd42161ef8e548f9b1f643e6507f89ea41ae34790698fb21ef2830c2471c414166335868ea0971d743a0504780ae01640f447cb839a1f2a81dc5cd080d40e600980828fc319ac3f0502d8b9a17aa80ec6e3098613d27f4c5cf053d203e09086050595203605680fe8f27010c3c9480b86e64182404c54720d10a8610382a0900f0dcc84a47ff86ea42123fec1f120b11fe601690388fef082c7f447f1805e41fa3f4c37521391f9e155906a820b167408247e189c2411a3e2c1d520390e6e1bd839a8f730e14825479d8dd640ea3bcc539205909de102827684eb081413a44f789be13da1cbc37b072d0e761bd839c85fb0db417e42198406086210ac2030429085e1018216852b0dbc14a443986fe10e21ccc37b07310e7e1bd839e886b0dfc21a443786fe10da24dc4e109350fde27283f68933138424c473b8ef21cea3b8c7790ee11cae3bc872a839b1f140e647378f8a1cda3c6c7c50f391dde3e2878c8e531f1439440078eee001a3b4c7770ed11d363bb874c8e2b1ddc38a47058f721c1238cc7b90e311ea63dc87a88fbf1f843ef479b8fc21e6a3c5c7e10f151ebe3f887ae8f131fc43c447d98ffe1ff23dac7ff0f691e463ff87908f9320243e4470790121c1a3d9c8090f651eb640487ac8f2b20243ca477390121dca3b5c8090ed51f3e3ec87e682db1fa40b647a18fd21e823b2c7e90ec91c5e3f487168f3f1fe43cf47638ff21d8a3a1c7f70e851be63fb86f88f471fdc3d146bd901e1af23e6c80b0d791f2e40686bc8f93201c35e45138f96144a3a1c7c90a251d063e785128e7f1f3428941cd8e82073239dc74303991cb639f81cc8e0f1cec0e6416d8e5a05b2003c707000d1c1638280068e031c0400346fd8dfa001a37cc6f9000d1cc60f884df09ee1ef43ff873102ca)) (q (ReplayFast.packedGroup 6 0x2a9e3a78216820f0adc083853f0a7a2c12083c10716a62aec553906515762d4c0838aa705ea294a553caa705ea0bbc56f828b17852b0601e92169567003400d80c8954f0dc41b98ad5058e489455986651556149c5608aa70a32148401d810b046a08343a487650b1e1774564522585160b8c55b521f83ca0754080506595be2a52617c665066d304e1de922295bf0dc41b98ade96a70dc41b9918a95930a441574ac186e20dd4560410786e20dcc8c58abb020e00ec564838b0f061d343bc8aaa95930eec5644107957600ec085855302420dc41b9837505ea0b141638107003617b429385fb05062a545a98c2f18261de45b94c1386f2042c10187450f461d0c21d859d091e48646094abb856e0dc41b9918b160a0bd455d4bff8aa20ed4550c5e10af9286e50d802f005229c250dca39006a286a524c5510af9288e15488da84530dc41ba920282172a84085822917fe288c524906508ce2c7a832c2d1243e119c5c94aff93060c8c4d54a4994462ffc1b98aff05d2292456c4aff86e62c7c524c6592001288e5ff837306ea42441198261243a4894917853b05d62bfc5118a9b076600bc0a88a4920ca0e2a912cbff244a48be1758af8979f023c0488b4b089a2f3a912c37306ea157c118801300960024848823304be098490e853b244a48a491180e5245e0bac57380eb14b148be304837106e603240d59142a4530ecc1de8bf0a44b0bac5115223805e0e2c8328078a4070a342d28282a0971a9c5964bff86e60dd4848825f17360dcc1ba909104be2d6c1308a3715e200ec119921d173e0ecc2af8231009614fc106874b0e2601e40788ba4812f167482580968453042c1148bff0a7214dc57c4bff97c614fc58d4229821608a45504be98a3e16f25edc5270b792eb609e91bf1757407c0ab4b998b4641325bcc373065d2b161b983329493014c03d4a358a4e1872114d21d06e2487c1148bc915f22dfc911837b04020b5c16e82d117d22ec45628abb17361a8c5d683691472116c0d58287005a014c5ed8a71244a2d2a114d21f243a0dcc1148b1b15fe2bb41d88a4915e22eb4511802f16f22c7c2f882e105b62a6c57a8a350d0a0e2c3bf87cf2406183251ac37114692de6114921f15da29249068af094930dc416a82d3059e2c7c54d8af50d4628d61b481af03562c541f48a58845348741b9837500762de451a82d705ba0b44562822917fe2e64143828b041a1d2c3a387190f021bfc9148a4900b62eb41188bab173e1484900863920e9292690e8a49147a48b61d8838aa4530dc41b48181245206bc9068ba997520fa4535522994a62a9c55580eb23eb023c05c4bff8d462e669068b98975b09748fa4229958a00ec90e8bff187e2eb42a883b123ee0974526805304520e2a562c23323ea08cc1b98ac5065e2eaa562c24d04a628ba51ad21f243a2b145c892290466094c8fa8a34a45300ec5c2c20d076248a25bcc03b243e487430482df05d62de45c28b91076247dc119922b841a48a63a592278f020e2a8fbc37323ed488e57c82df16fd487e1b8837306ea2e3616382c50a4200541184ac586e20dcc5624b0586e20dcc5f48adf16fd2b165c28adf17fd2b0604e8282889b0dc41ba839d8b5e02a4141422986e61e0c3be87150dfe01ec2bf83290c720ccc5d6410b8a922a849119013243a0dc41b983750012002c0068027008e01040228229046208cc28f85210a9a157c166922702162b0457f82dd1709042e564837106e60b340858a2305ba28d2085c37106e60b3490f83d3158a0f84048922902160ee422e8c3482170804029837b06e20dcc1668b050df61be41ce810d021611c42268b8ca453117458a439b8e8a1bec1cd5225811e043c912820c97131ea43a54b058e8a083416e853917212b165628b0505ba2e22913ca5314ce0b7452c52258e0a1d2a911c1e50dae487420386c703aa404c020804520b622d4910c45d09fd22d645a8fdf13b2104445b44598d9e077422c84690955487e36781dd08a21174255521d86e60dd490dc56900ce08c290cc5a32089485e0429215802603221cbc551072d484e24e9044a42311e45a1c05d075504861b88373024218141664b2d8b4616f2594c54523f12b7e2fd82c695432b7c5508b2905a22cb416f920d1685483e3328332a41b0dcc32e8332a4171a9c1b4520984d2481e02092058a92404a901c639066548061d88551210d47fe23c91fd8aba0eaa550c37106e60b1c8c585fb15420bd45a151f7a3ee0cc28fdc521216147e60209012a3ef1b1c1b986d3065e199a8fac37306ea47ce02d8228a3e30dac33687c8a3df0d6c4c851ed8a420ea422451eb8412081c14f44498892120a89ac603226947a66e08f7705ea38f28b5c025216e45aa8f3c0b503de06428f2c54b2199478e37a91e183fa13fa8efc6130c36420a8eec7a7054609f410f8530a3b716942de5139819e44e28ecc1f7019a464c27c51d782fe1a0425551898dc646228eac1f500e210b486151d381a2034c01241638162058c0c851d182ca19b419e508f86c6423a8e7c6330629473637184b509ed472e25983c7081a3f0a8e4c1f7085a13e28e3c4c3032111d609e861f08e947162628804a387093c7105069a0d21a4a402c35d10091f1e3e391c31c82092c77a51c384b2094c70947c7994a331c1268c7a8ee31efc3e087ef0fbe) (ReplayFast.packedGroup 6 0xc21d41d78086045436681df05fe0a248c5870906a5012e1be811515a61b540f3804b05fe40148c5852103ae0d043d38231001204d40d58aac83af0df417f918b022a2b4c36681d703be0d4c144846b143e29d40db90be80972a4c10a853906fa045428986cd0d8a077c5638043026a06b40d586a9051202fc3bc83530fee462c165804b05ee149c28c85bd0bba15f43e8874f04322b361788b30958f0df45698aad943e119453a421586fa320c2898ad3152629745918b130a6a17bc10a474189d613b489f4709835604d210ac4e924322c246418b1306fe1b340ef828b05122bac1a98ae5231608142ce82f705fe2b842a9824105221d04384821494af0f7458c4a33849a094c5194779849a08ec593451388ce0df65698a9314ae2a7c289877906f92aa617f82c68ef314e428991e5157e00ec1c587830e9a1de4556451398ba335455f437d95ba48f42748ad314ae4864563837d15262a7c29c8201154a2b3455485130dfe2ab4550c539049a2a82554c4e915a6295c90c8ac70b3a0a24554523f89d213b404f83d4a47b13ac27485ef0be22b3c5328ab088d7287c2358a74969b0b241aa4b25969a42e459247f980a21fe262ecc5d07622b0a569cc6b15a548ee08a8134966700cc3bc4ad395a611845995239932e0aa44b752378aa601441238216a06314e481852338a72083289fc5530aa244b657090b916052cce5698b33158d317627584ed077e0e9c02e8a20966711741ef8abe95a72ccc5694aa589d613b42a98551154a42e45614a6f89d613b45374b3388ca31741f48b32979b13ac27685530aa22cdc85c8bee96670f845e947cb89d613b42a98551092f2ccc85c8bcc892b125c24a87caa1cb00fc12e906d80b60222833c4eb09da2d1c85c8c0298bb303423283df17c130e627584ed0aa615445a090b917f52b4e56983e1158d30962fd8c11822a0b2a5f3c2ff0f092a4e5498be718d630441eb8c249527309461c8a9307b6317261cc4e909da417c60883d908ba30e2813d0a70c851cb63d7872c99e701748364ce989d613b46304cd58a924332650c4e909da02a42d783d4992f17ec16546a58d4a136a357c6af09ed320e27584e914c9317e27384eb091931766358c1094df0e9c1d280090a2a404a534c291042d287e5498a1f14de29a452b82ef14b929a65498a1f14de119c54c82f114b929961c39066943f287c52e824d14c9287e50f8537190631ac3bd877d18ba1e8c37f8a8d18be118431c8a5714d22a6417a8a5c955f15f4557807894d313a4276907508be149c2fc85fb151a2a1c534810f09220f3453e4c8789ce13ac31c848c94f329e485c8a5e990731ac62e8a8d08c20e2c01c8a5698d713a42768c698b460f3250fc4eb09da0efc1d88a1f14f2318602e83a698bf14dc27584ed240229e485c8a5f0aa615fc1df83a700ba287a62ec3dd07d229f262dc6e30d252dee340817f06a529361ae88e08ebb44b489f475b897e18fc85384f48b37081c133459980ce43921cad0a70c7d03f60e780fc800f0104003845d190e0f9c642409785fe3fbc1644007800e0bd404b421380aa085a04bc0070082011c28280070082011c04b82eb18c5025e00580470082025c2cc80070a7a17bc013800d0012084c10687450f4610ec24783d318d612441ca42138466166c82e82128b37148416482ff0427084c62d4599808e0104086845d18de0f9c6364511a3ae12ac0ba8368812f010402385a3012e043463583e1072b11746374213846a317a04bc0070b46149c2cd85ef0082011c013800d00120dfc2888c5918d6080429e8091072a1d1428282f105d60b2c1648c6518c60cec1a082ff18ba316c840820d012e1d6c1098704872b147c2cd837f0f461d0c37c843908e20e546344511800e0bd402085a319060f8422e8c868a0b141416f82e118b1141663082f518f1001e0208c9719d2322c0238c73021a003400585a307a6123c00387030f4610ec08785110bda32fc1778cd5050e3284840833b0595001e0058041192e33a42d183d3091e322c100804718e604345268a510a92009c007800d00120e041bf874505ba0bbc1748cbf19aa3324813828724662dec6508cf50a061414047843b0f561d740039081246e0cec29882c50bfe40a42cc832d0b1d325e02083e119e52dee1748cc905de335416e8cbf149a2944919820d19ea08cc2cc85e70bd244d465a8b7b046a325a679c45d19e548de2af855d192e015467145998b261664290855905960d143274c69875631a291ac675094d48ce29c820d05ba0ba4119823b197e332464b82ff16f648c6290822ea45f168c1e852258a3e08b290bc5af07a54836898820ca2331bc436d506582ea12ba82ec2ff045d2f0e2a883b90afd2dee17482c905fe332258fc2ff05912c1631a91c086cb0d9482e4aed84fe05ec1a64753842e0ac43b287529537299c1688a9a956f08d41064a9ba41a29aa529c41f223117ce54d82cf020e0a2c53382dd14a5043e08785f308752a6e167810715362dec16e8ab695c70b5c5334a9b859e041c54d4ac9820e2aee16b8b7e955f0aa410b4a9b85de0b5c55742cf820e0b3c55d8af515e22bb416d8a9a95770a2c52c4a9ba41a2c7a167caed14b2042c17c837306ea0b3c57a828515c62b9c148896c820f041c52c837106e6462c16385fb05162c7c54d82f315e9))) (q (q (ReplayFast.packedGroup 6 0xd8c0a94b1983f646d2584c1fb22a91fc60f8912486f30de43f84105840a0412575c0d720752b86274900a95a7073c0ed8100959b15442a98eb0958f210c205883c955b20dc42f835d103d2a961da83bb1ca12a663e3824904ae3222543c49d07a529e62a18659215529d62ac855b0db5295e2678a5685f7188417d4a5f8996447a52ec4f723220fe252bc43d148305d42554a3380820212515c2e905da322a50fc6d10d96181c8544a138a46146c2c74a0d80ca0e9a4b1c1d903a206ca47ec015028647b2465c59f0a8214c23fbc26301151f2e2b083a88f5301840f44785883e108c21088ca8d9b0884189425b84aa096c8e144179362105c4d343f5819a106c1fa46c583f2034c0f446a58f0a1a9436683b90d891a963c286a519b20ed466d47858f521b343c286c48f531a9466b47858d9a0f047cf46c58d8a3eb2366c3bd0d991de61d883bb1cb91d063a083b1075e3f423a0cfc107763ef239dc553042d1cb639682dd05ea3d22396cdf105be36ca38fc71f05be0b746f2471f9b620bd479f46d98db23d3417a8db48db30b7c16e8df68d9b0efc1d98fba8d8b0f041db8fa08d4b1a9467683b119bd1a961dd83af19c115be89a82ca8a9f13b406b81e88a27081c1c185690ce5143e22991c08a1b12dc27a450b8bd609a42e58230892f37b473682f51f9d124e2e8853088eb13fc0e781d3095a1b2c3aa446b8552032c21780f520e1116e066841d0b820fe21a0c0a709420f4a198c4e922e90a860fe8100842b057c0ed90e083cf059c0f3420183e2063a0f3c1f10321075e37381f5229a11d20a6c2f505c22bba097c3b1218101ee2b6851308c601ec2a38afd05de2ed435182e905ba2e745c1865d012717ec30e407b80f6053404982e905ca2bda049c56d0a2501ee2b6851303ce0534049807b00060ec429b804d007204341c587830efa1c7c37f82e90afe075c194812e83cf0534128809300f6000c1d8853714ba2b4c018810d07161e0c38f81d7064a04ba0ebc4e709d206043528a5d030a2c620a6c1d70cba0534119833883af2bcc0a6824d16b905360a6803b0a6e2e14001414d80f6297400183b1009a14dc569803107161df437f8c870afd024e03d8003076214dc2298a8715a600c41c587830e9a2c4c5998b6a80f715b4289807b0126117c58c409389d248641ee8b0880f705345198251049a2d74049865d00f6075a0a6c03900060ec429b838b0efa1bfc3c1874d009a13a42bf86392432151c145814d0bf61874350820d14ae2c220ebc24d05ba2d620a6c14d15de0bbc5be414d85ba0b6457b40938ada01f603e837d15a6297c570804308ce2d1c16f82f116562cc408a870880fb01f45a0845f168e0bd4570407d96760f646358b3680f7097403d404f84f2423a001c003009713ac276912c8007024c833804b042a15b400183bf00f9000e04990670ada0b7c17a82eb009e000c100407d80fa119417a837c812715b428982e9141a080203ec4eb09da125a03dc2ff0661012e6748bf519d2012c5db856d166a01f4581807b05de0df203dc2d705c6013c5f38200809733a45b285e10d8a15b436a85eb166a01f403d851f09d22c0c126809315a60df4025845b08da48fc2358bfb17de12444b1822304ba1e1410082d1009d024e6748b351606016c03d85210db2079c16e82e9009e080417f825d058e0d04150407d99d22c0c83382f5166a01ec290856d06fa0b7c175804f04020bfc802407b99e62c0c03e804f012608046798b350ada01ec175814d06f901f6679807d04020b44581407d99e62c0c16e807c829f259c209895a80fb2cd42b690e506f901362b6854d0aa61544026821519e601f41be8741029e013c16f814c829f15b42a685530aa2013410a8cf300fa0df40498201145605362339066812733cc3d4407d8aa6154402682150a9a2cd43a0807b85ba0ba40278779040101362b68a130f960efc52081d70aa2154c0268a1f20cd013e27584ed0d9901362a8855314261f2c1df802f0fee153c280850b0a1a143c27584dd09da119c552845f08a60e2c61c846b0ef604343d18439087612442498bcd1942013c0a7814d08ee1ec439d804d0df2024c592404f8aa61544229846b08be30e42858a4108ce2a940868a130f960efc017850107161dec3d1843b092610e43c187150e3e19743fb854f09ce137409784b7009e15bc47e404f80fa01ec0f7804f009a1cb423b4a418aa2154c2b682011456419c28985510aa60804515906714261f2c1df802f0a02142c0a8845f08a60e2c61c846b0ef61e0c08687a30e3e10ec25d812e94570bac3a04a138ada284c2a88553143e118c8334a1f85ea1d02509c46506f9283632e8c5e8fef13ac2768a13217228323d4cb350ef3097402d905c8d9b2e1c85c8b2a88d713ac2768b3d21722fe210ac4eb09da290485c8a2a840313ac2768ba121722cba0ebc0030a262a4c2a985510e82419c0eb82df1655075e54984eb09da42e42a882df170d012e27584ed14f1000e5698a9309d613b400185530aa229e454980030aa6144c2a89067042a0df408a804305121c2436681df06a6462c17f8acc80072a4c10a853906fa0454641851315a613a40258a991866010c90c8c1703ae2d1c11d8135035606b461e84910512320c619837f04021b340ef8b5506a6167416585ed0e861cfc3a287a9041a) (ReplayFast.packedGroup 6 0x4ac5d550a783c2040217ec1f524ae429c37382fca5231b7c94847df8dca182c3ef863ca52307c4943528f8a52176a3b7c12b0572055c3b782faa51b130c860528b808604d2944c20704160c3a943c35f250d43060f684f50f7e1ef439290552182055a943c4c30c1649b28cdc3a916092c96592835d02ca466a942c5590b1d124e2ea8492a4bb07cc92e515f8292457c58251b9888629028afc60506292f9e09d81f506362f9a5dac20b070e181429842fd85fa46e48af8bb4a50700f404446ad9cbe0ecc72c46458412081c5ce46418c8a1ab43204a99953209543e35281801208c293fc6e3097e13c231fc6e70c1613c43df87bd0fde1f6431f927d8d66422a3cbcb2b0f2e2cc2862c1f50276431292dc0cf223b04fc88e50598dbe496c32247cd8f9a416293dc13b126149e6206841f134149de2068a5ca2b34564879450b8206034c28552678c16499a88ec3910c464472935d26b091932561268235192949d63719116a4e73dd47b383b11ebd1d6e25f875b0f7a1acc938c7d90d1149a622884828e831d047d983b51f4549969329268a4df1b7c25f81f524db4624359875aa4d710f458252699cde08d475e52678dbe499a863d0ef218d499e25f81f518b5499612682411c05381612c823f0496381260bc6a5182e09a2931c05b0109439e20688a689a3134487352618dce182c25f925f8c7e1acc344525d80e2056a92dc7ed0d2549665d5863ea0af04ac82b52578dce13e292ac01b002a038a862d0c509e51fc607587f0a47b04ac19486e7247a2f32929c14906291fc6095835f0fe2130c3df87bd0e4a41540aa81c50401494622784aea0af0d7c82b4c5ba2b2316a834c6e70c1641a2927c4c1016a35c2834c4c30fe20d7c834524d827a039a924c60b1fa142be0fa84f90f7a41540958bcd16820714075818a9b1342bc27b47f58436099a396c6d91b12492473c41bd8e5a39c46c682e11c5d05b60de816c8e53182c36f87230e521f643fa868b0d6618fa925cc511ae60efc6b047dd8bc61f74322524985c20bd47195247875e3962922c42b22e9490e2159242a3b31c74079511da23a0fe286bc7791cdd40ce4c4841f2371056e09e91d92066056a3bbc4150dca15c42f1877721ad490e0fa916aa4830f1c6b6523f8e823eba3bcc7791ca9476609e91d8a47b07143fe51dda3ba09641268c84a3db076418a470f82760bea37ec0790e1e1bf28eece6f049633b28ecc3910c3e11da3f6c7d90fd90bf60fa82fca3a31a9445251c78dd213e26c4c6d91b211c7e38f8d88a38707b448751c1899212b28dac26904360ccc13751b1877e0ee47285187990a39541df8e6ea2eb15c48b5516d882a26c24dfc9bf0ae2268a8b5c6e9170e13e28aac0f7010201fc28e851b0a2e145436b86d50da2176c118913f20064034188914d823a07a289fc0d7227d407e80f815aa28b1ba42159116a27f026c04f854f19be100a870d0e104d10e7e2ab839e8fe71fcc1065035805a2c9c1dc8053206944ee373912d82b6407c31f512582920c4a890c72502b12a9e5538744a22b005404247778eee1f8a3f9c7f30e8943960fb84f9201f403c07942138aae084a870c21b0665430e7af8cc507663d9a3b1c7630e8e0832282c16722da41620dec50518e60b7465f4193832606f40ca41bf8c161b8439b88030d25057601b820c82b305740df8158a18307140c7505789861fc482b81948e631b8c39850bf8752037414e50718f92019c2ec87ca976f145c28a9073176d419e246844f090541760bb9002a063095c805c23d1c093e867d08fbb865221da7d0c89f063621f2758c32911b5398649f8419128938ae7158cc70482323a715c259047e3a6263ac255047a31d25dbcbb7020136c61708d7c9b1339846c482e11c5533ce02c848299c323640958902982705fc1aa47c980ce08b2380cc75048232221cac9a9039b26cc20989ca829f053c4a9409d81b202720b6c505191504b66428c131ca90426305839509f102566718cf507623372036c60b0dbe033427281f30c7e1fd43f587290f1a07348f887c902ae056c1fb8109012a19ac095812d00da05b43804cdf80ca12041d54cdb86860b2a3b6c1f50c4204ec37384f90f7e1c943b687ef05f6055c170863e99af1b7c305863e9943016c02c831498bb34640758c84987b1b9c0fa84f8987339c416a8e2e97f738e45fd8c7a8ea304ec88b42178ea2085a60bc06707512d960ff81e88f33002c5b247898f121e62609c3b31cb92fee1d98e3a97f312345fac45116091e2e3c584f897df03c4609409d813a0a725f3c12b179b431427c47f38e0604123efc7df0fe52ede06b85da976b18843214ba180ba424a3eec7ef0fb92e7606a829c970f1f043efc7df0bc52e1633285969707274419488ec96fb0a642ed4b6b83f2040a5b2c01301092d760fc81b096b30af418a4aaf80ba0ea238ac0510ef61e0c3be874f0e2a1bfc557457d855215f23c9c2070f252d568f5916a968f420c8ee4b4183ea430a59ec6cb2361202e06e91868a5b14b44054a9b820e2a6a59dc41b23b12cde0319144966b07c48e3473186b61cc2465c559119514360f8850c88d707dc23541e7896e079a097c537025d2cc6067913a965f0d848904b2b82d6445253cc26114f11b360a286cc8a1f18d42874b27805a40c2224c62d08912c961ae91d082a7)) (q (ReplayFast.packedGroup 6 0x40ce04080bd01ee4034990486f83fa167c36185d501ae4cac96384ff017a4b6c990475380aa1d4a100c359132105c628592d90b3e0804062880d10de166c85381f9010201fc36b86d50da20c443c580d70a9e46dc97e81710a5a0b2a437c80d0a16080406290a704ba03142cf808100fe1b5c36890b3062a0a34105836710de4b542de486f83f2153c2de851b2291203628592d900fe148e19992c904cd0806890850b04024b642cf808100fe01ac36b86cb0daa1b0c3688b8325be16ec4d489cb0a46166c819914525ae04dc09e831106261e2c84f9159101a0e0c957886ea2b34b1c9745145a5b2166c040807f0da20d8c8ac90a706224b84146503380d640ca291c33304ba16ec2cf808100fe01ac368931d228a4b5c853813d062a20341c18523176a21ba406c80f00d6429c36892d7027a20343e584831379203603592d7038a203c10585bb23f2124c2fd82c1026a2034353846e901b4c440fa930f0d961b0c35484b109ea1efc3de89190e4a4154095880ca28b020403580bd01f203dc9639321026e451480653218dae1b543688315263e07a298ec08100fe1b441b19159051a429c104831525c34b1c8a552df84022e0c96f9120a2b31b2c05e8289258e423c98f834ea24308044e84bb789864562100cbb70402167c3c587e581ae4222100c7e50652142c5db87e5200201ac2df86d11236273498e89ab12f607b4374842b09f21efc3dd87bd0e4a1d7c82a8155039204dc0e284c106264b84100820f015a0d5c14ac29504e20a325dbc50b010201fc18b825d0fca03141998bb706ce0a3485984d91ff942ce10481f90dae1b4418a90b302e6452c2a7928e976f03140fc859f176e16f23f2c50b00d616fc99086e52242269c48b8571084204ac2f181590e561f92890d301248a4cbc890890ea643273498e9320a65f109492b532d8a8e16f297ec6d70daa04648a650b38dae1b5497e9323216541760bd905ca65707f4994c0d702014c9e26388e8a24304ac89087bea64b0c4412e8314a647029497e53218dd22d0421589aaa5af4c3c4e5841f222d1e2e96b85db0ac6099a1e1c78b0785451641e914510ad4c7e105811d20054c56292852b0bb545168a28850a5b7337c20184c720894b1e1c19314a563245c4ca835d139d49267cb91759e920b5c7384f2f9c923cbc16f8f969403114c255450b8a1603fa494c6e50fb9142e36b86cb0daa1b0c3689293125217342e585b7205243341378269182e081c97792e523c607f428582ff10824afa494c28b0d960a248ab8353252603142cf86d725b64b642a7826f04d207ac0fe8207091a4ac42de91750a3615242a389cd134e1a947fa83fb074611e42579105024604949248929140227f49888738a493273c2b8842124914ac610385d50b3e16ec95783830746124c96492e9256244128bad1570dae4a4c2cf92db0a9e07f496c826f062e07ac06280ad0b7e45d496389d0a2eb45d496989aaa2eb10ac8ba931e875b15841d6531f939a23bc98e86e926022f340e292e0a63b23bc095891aa63713048605319a2964bdc97e53178bf60b2298ac385251e4c4e06b8402a623265c1ac8918a61f1b9c4e5530d81a601a2958c6cb0da21114958530b86c23042984c053260f00b481b530580c64b22981c32925214c060f881f511a94bfe4e9835f12314bf62d48282a5f7243c1af89aca5f3151494252f780360b2a860c6e921814bd62b083a4a5ab145496a52f393a624641ae8996a5e323541af88f0a5df019c3e552af8da2120c957838709254af64e7891711d64af44e152ed8d9a14b28bbd00125da1b348bb52ed90ba0ca440e52eb9082102c42252e9841614c41609104a5cf21743058860a58b4b1447152e5a5ca1232949c1d125254b963688483255e0e1c85452e391d607b448b52db8bb64b5c96d52e193a2246c37487fca5bf4b1c4e552dd8ab24b6e2b18268872b3f741ca52d98a824a124dfc641237e26fc4de52d78dae1b2c36a86c314ea4a1496ac5170bb54b4e48789ad2522269a968c4af25a14a3e291928ea5931b5c36586d50d864b227dfc5a707a133c62b88cf11f7e0ecc7d852d189b611ba967c09b013207a2448c427081a2242071c0090016038a966c06107514b2e2bb8946a593427c11852c793a64a4448c4975896a25d2962c40b11c9455e0e791568047008c01090fb21514b0e93c89b10816269a5dac33304ba2c140a48bb506294b0693c8854a57f117c2278a1ea57b04ac39c52bb8412082c4258c13106d4ae636f84bf09e920360f68159031601ac40652b789aa478a95ac4d323c5429e0e890a6a56704ac0f686df0c164a6a958c6130c0d1ce633584bd02ce1ce2936c60b0dce49b286cc4c121b144ee09d862103ea182c3b680f122752eae0f68baa91e7106447952af887e120a4edc40d13b52f9e3748be68ffb13043fe51b9899e46e217ec32305f9409e92b861f204d4696104820704164692956c20704160c52955c6d10d9a40ac0a487cb176a120a649cc930496380a954c5590b254a9e86686a4a23b033c209911ca47f06f40b683b70e3d1d063a0923ea54b081c13252a3888e181a950c1f7083613e294fc5210a4e176a94ec6b30fb2422a39cc18f0e72422a94dc13b0c42496294cc4cd20854a5e2068b30a52b0c44187814504594a36371812b25194a4e0f081029757) (q (ReplayFast.packedGroup 6 0x5c43f1818b0b9a234456087cb11c616dc9534417976a062c2e687dd234e105c48b832902b724440f9890f00e2056c2428912882f105c0b8831711a22b041374417976a062c2e687dd02e2105c8d34c6f898a273a393c9cf0dbe182c1af812b257a06545d687371376200c881908b02fe19b44ca441783e62acc94580ad1582105c637927d00e24cbc393871d0846131407980cd136d49f626289ac98df07cc63780cb24fa01c499787270e3a108c079532f8256056293ec9ad02561b7c3058bad23a312144d14c6f92fa25c4305812b00e231ba20bc417134e04ac0388c6ca34f02b448d898111de27540f7812b098a0d7c0ca87350e3a26d420891a701e50c16137830504d11f760b8818b0b9a23442db87dc937f131443f47dd8fc61f2c56090cd23a1062e0c587dd1253108c47a47dd82e222bc0b8818b0842229238dd27d19ad062e5da8171031623fc874817114461f745da88ff12522374056909b12f2032c30586df065207cc47a807101e61c6c24287ef137d24a60b88a2311ba1f7419485bf2136182c494857111e91f760b88fbb115e2374459889f0b7e4b6c3ee52df85de37c23eec60b0fb9148e19992de831705c451188dd265e4ce419481f3015a148c890812b26760d5c1b1818b132d4cee0b88bb5265e23fc7f6880d0d961b0c26986a91582184c96e92e68a4705c45da88dd265e1f8c4068a2326720ca40f988ff1fda02b415491210256148c99d835706c625bc0c5c16503161ccc392815900e223d299dc12b0dca0ca499ac1f30d961b0c26986a90c12184c5d692e7266a25ca99cc28b02e22ed446e932f11fe3eec3f18a2310fe04ac291880d26664cde44f8fed0d961b0c26986a90c12184c5d692e711524cd62b0850e8a472344291533383da21fa998c7eb19ad4cbe0b888dd265e2acc9458a2311ea2b04038909b0c16448409584c518df31cc22f8c6ea65f05c45da88dd11fe3eec459860b1446227c43f81ed264304ac5d6848511514c762cf85bca5df0ca447852e5936e2cc44e44bb5a5ca05c44688bb525694b964688bb504dd4abe44c88a7166222aa5dad2af0b9a172c2e484ef11a21b442db92e5155e2ed424652e5866617342778269040e0c1497792e4a63340cc557801700b24b9297ec2b7057222840b9836106a14b6e2b888a4a55f4abc0b88a2325fa4b6a982c35b132d4bf619480ad110d4b9e2cf92e18b7614c296fc26f04ce016c96452db82e2288c0fa92af0b7e22bc95cd24511491d6e0fa86e71166182c3ad92b8a5b34bf401252af91de05c436592ad255e237421385c90b9a41344e385b913a942f636b86d5260a42f411849c783ea1b8c25f897b136a13dc3dd87951662271c96bc17525ab133c25652c784de4ad6133803d24c54abe0b888dd015a17342dc891b03ea27548d79056a55b05c4458500fa01e13da955c1152515409e3739026a51f2acc945521593560ca4471517799920ecc7b24fbb9f7622c28acc12d05d645567d78fbd076633ba5f3cbe7131145169668482a2432464872c2a91211426e4e982a912f90e7e02a839ea06700f40424887910e23d25f3c2a912d9294e26a911e91a3179c96c48bb839e13fa44fc6e5115d221e3738071085a294c0e490e490fb21f44688887119a22ec44f842b17cd336e42b82a9105923d647a89a8975722a430f813d115e2d66372887f1756190a4dec973115123fe47f88ac92e725cc15489bc91ff2d644e548dd9162426c4e8487d91fe2374154887c944723b4511887696b30aa44bb48f5855225c2406c00f003a03223f1c0092429142e0db8461036105c60b8880d0b6e142c2e485cb01021b443f188f5062e4a245ac82a101a245da5acc6d10fc6142c0b8880d11ea0c5c94485c90b9616dc04080bd22ed23d62e585c900fe16dc8f18b59108220f495f88f525d203441504b598b9a478c2db92b508ba1b4466d82a1214e034481992eb16b140ce2e6807f0f96117c36b86cb0daa1b4481492730e82097418a92e7041623d266dc5cd0b6e117405e8cdb25d62b1c47a4cdb8b9a172c2e4807f0f9616dc230845f0dae1b2c36a86d120521d0497392e903792d6695688f5a57e42a41609002901b142c0b887e300fe17343e585c90b962032479c3b1149120362db848d0da22ed495547e38a1605c403f86cb0dae1b5436890290a451e2e1d8871e8eef1b7c4e741718a1601fc03585bf0b3e05c43c581f9018a203447a87cb251e4b5498a9149228a23b447788eb0dce238c47985710bc623943f187770f86239c2788b05096211540d948f58fca1e2a437c3dd07d235ba3c5c50b0b3e020403f88f503fa2034437929f251e4c542ed856320661e2c5ac81fd0d860c0498c828d19b6474c27f82bd24152d662b1912090df21bc12e915491eb05c42df88eb11de4c04476924511c523ce5ac88f311e92d66215841511f105c62cf850b02e207f45ac80c526564a3c96a9315229245162de84d706ce06da5acc17103fa142c04086c30da220343c5825d10de4a3c98a9033228a13fc85381010d4e2d628a2c50b00fe02040b8880d0f160974437929f251e4c540fe90330b3e45142ed478b8b3e1e2c8aad2d90b3607f4040807f0da24cac43792c7017a4554296849299b71b5c36a86d1062a07a497e8cdaa28b0a3498c9121a14e473a5acd1d316b20da2859c3591331) (ReplayFast.packedGroup 6 0x75c4e6885510a2273c3bb8977109e214c4d8853106de10440c5860b00da26544dd835b0cda1a2c401878d166244e44e183c5088e41920ebc17103e6055c2dc815b0b9a109c1b292570f761e5428283290c8105c60b8887702ae16dc0ad85cd0b9617240b886cb115a22644538817116220540fa90e724ae14c43dd8795255e44e41e290650866111c0eb88a88317055c2db85e702b6172c2e4818b0d9605cc1b0835107f214c415f85228c8307cc92b87bf0fde1ef43ec92608a0b1b9c36585bf176a26dc0ba8b3b078a4b521b2c1f302b6055c2e686cb0b7e273421389d5136a26041b286e3097e0f148c984f686cb273421389c713a9063e05a90d882b7056c2dc815682b70d940ad88d503de23bc47886df031e055c2e6818b25e24b1405a84c51ae21414993436582e2056c43b4195810a09a20adc19502e2063c43f891b0652055c2e6815a832b065419481950c820d940c786df03da182c095835f0e522eb40ac807123a11c3e6a780eb198919060ab818f032a0d942e692ef136e26b492e8485138114361e38d6a86cb06540f6818f02e23eec1b286df0c164c821fcc20905190d960b888b2852b0d7c4594195a55a055c2e689d5136a1044095835f130207b405a84c5032a26ac39a807123b101b6194861f027a01b20dfc80f1609063e0df88eb02e2055c2e686cb031e06fc4e68777139e182c0f98329122e04ac5d689bb03fe1b5c36a92b3130e052463780b50e4e3efc05380a303d106fe0b881570b9a063c0df829511e2239446a841b20d1086602a8218852b16fc0b881570b9a063c0df86e7052a0d9448489110196106c95083290c1644ec3df87bb12161fbc3ca91bf0c820fe4489856d071e4b4c5fc850f0e810d960ab85cd02e2063c0df832902e2055c2e6818f037e4c0414a86e7250d0a5637392ef123a04ac8ea92d2837f4c04477891b13aa46bc3f89056831f22b47dd887f11664a4445841578316055c0c783670d961b0c26c86a908ce06e20c7c18f02e2288c46e81bf2136182c36f832903e6121447a89bd00e2072609e901f237d06fe0b881571446063c46e88ff037e426c5c1860b03924c1493741c982e2055c511818f11fe23740c581bf17061b9c1b081c9037204948ea88f4839305c40ab8a23031e23fc46e81bf21362e0c30586e703e612c427a87bf0f7a1fbc3ec925e837f1b9c0f986cb055210bc84d92570f7e1ef43f787d90652182c66b91bf0d6625cc3448a5712e9063e0ab818b02e2063c1b381bf11fe07ec1b284d7036e4c8c14641bf82e222bc0b886c302ae062c46e8fbb031e1434511889f037e1f740fa83670d9616fc368842524ae1eec44c875f09b206e43548ffd024a309418a8bcd041e072414a450d9446227c0df87dd06ce3fb4365817323660d4410482bf084a13640dc812525ce2d0403592dc837f10943b6418f82e2055c7dd818f06ae0d8445788dd1166182c44f88a10cda1a2c30588010fde1c8a0c7c171115e062c0ab817111ba3eec0df88ff161222cc0c788a106b622cc455860b09724b6c82c418f8316055c0b888dd1f7606fc47f81fb1446063c3ee8fed0dae1b2c36a8173236609fc1a881b104120af415f915b119609a417f826e837f1d6c511418f91661b2c3108cd70fd61dac97e870e82af055c0c5876f02e23fb40df8a23224204ac66d887d11ba0ca428688870d6224a40c78997090a039c09e89bc831f134c1b1818f138a02d425d8d589253134c36586c306ae24a4354859f138a186c30984bb092602d44d983cd2481221e0b88a230256336c46e83291fda4cd4242835706c626f444389968a1b44840958cdb06523fb447f930f0a1a27144948427215d24a61ab818f262114360f984b702ce14343df87bd0e4a41540ac80eb031921f60b88a2311ba055c3b781bf0dca0aa4890887d02e2288c0958cdb11ba0ca47f6933506ae0d8c242896f137a221e271924c90fb04ac46e86e5065223fc2178b4101d6221a0dfc1711446055c0f988dd065221f484d92ff0dbe182c0df912090fb288c46e832903e61b9484d91210c160d7c0dfc12b175a21f44b9848511fd055e0b888af02e21dbc51181571f7621fc09581bf1252237424292db175524a698d88fe837f21fc511812b1f764ccc46e8357102a4cdc0df4723a5b619020dfc8dd11fe4ccc2df92b8831f1b2c2668b7b02fe16ec87a904309263ffa0abc171144623744598fbb115e182c999889f10fe04ac1af89bf037e063c0e2815724b24a74391487d86524a323b7c87d02e2237451187dd0ede24a41b181f302760c8c890812b02ae1c843b5870f057248e2494c76f02e2288c46e8be70fb91dbe0b88a230fba237443e892906c64ccc09d832310fe1dbc45049298fba22cc19192b310fd21f60c5817110fa237451187dd06662d645118323224202d44948d4e97cf426c19192b322412d660b888dd0fba4ccc191889f0d961b0c43f812b25664a6c45986091137134c354487da00205c447f81711446226c43e81710fba109c3b6489b82e2237243ec17111fe05c47d0887d14461f74310813b0eda22bc2f08b5890fb05c443e47dd97ce226a20bc35906b624720c5c4170316294c3ee4bb5936e25f420892e48fbb05c40c587dd0b6e17342e593188fbb2ed40c585cd0b9623442db90cd182e269a39cc35f0e71105e0c585b9082e))))) (q (q (q (ReplayFast.packedGroup 6 0x10de21b8bc517d510de0028a1909ba0ef41dd83af07ca0f8c1eb8a4f1882300454b8c3b182a15745d083fb1686168c90c847f093e1b6c814869d0b7900165a28adb09c2138c5e28beb00720f941f183d7152e30ec60a85a3242630c40868437000a1dfc1c5853f16412f162a490cd08ba2a5c1f38c3a8133026404f8754872f13942718396972b1384271810d086d2dd608b8024968b4a1c590853f253a293c9488b451802014c1f283e307ae2a5c61d8c1516ea010c0d6809f049640da5a2cb21253a293c94d8b4500ce0e0c10383e507ae2a5c60a8043013e00941458115178a0b5c5ca529da53a0f9454b529d807e286426e83e307ae30ec60a81ad0b46027c82680c901ae03e47eb928a8f4310c43d08748a5372dd429f929101e21fe2948c3bd250f11945f5527d802a08841624ab78a7e2ada81bc02d0192039481b5153a38e454c23b52738dd213da5edc54717b641d2937c39d0ea949a63078615092549861b9862b0db5441e2d99106a4bf173c80f52178152485a851c5cf0bd615748ec90cf0fa6169405483d309d6173c1ba9009214644d48e086010c5a19e4303525d80ce497a92cc5870b0214c28d8c6f50b9a13fc0e984069fb33f641184dafa4b20bd416f8dae9dab335423281b299333b4476a83b919311ab692e91b10d59497e2b483a8a4bb322463f83b1190149666c382e11c51495e28f85170b291dd689a82c6867f059419f877523cd180630085fd0db5493631686db0c02120a920d22f1ffe48e606c87a6855f2ccc12687490eca0aba8ecd0930aba4b34033901a8ec71d8c15751d58abe08ba8e0c5f70bea1b6a8dfc25f215546e60988133216d46be8688e05851238128d3c5410b1d468631386250a61464e2da92e0a2ef0784203516d8b9a457e37a85ea9c0f07cc8d04d0f99ee0b846874db19b62381a8a8c01d07a5439e5d28a6b07ca2e6a710c1b3015a17ca702c0d5054109468738946848b38147108251048a37e289dc3a525ea44962b286daa24329d42c7510f8abe0992881d1ef135923d647a88a4a1eb45dc7b550e792560aa444650d98b320a8c2ec92f4a17747ac01290b700b60a8a74cc23504923a62043c00f002e021a3f6c7ed0d15264e4c98deea15f1b44189508b84ca157c2c746438ae2190a838c52125994196043805700ba101a702cef51c0a384a030c3ab00c21d52830c5ab079941662c385810ce5413e2c185890ce501ee03d8a92a03f16347eec6f10bd53e3e2ae85929bc315242de49939bb60ec46f049119222264c1ae89b696fb24044a5835d126d25be4b789448d0f1a1c711475ba4e61d6c7b183af1ed12cde08c8b368b5316a45be48878dde221a789c1f326653c3633a91c09d7b18d48af4ea38b8e443a47ec62d11f93a2633c91b889a319d42684e7f8c6a44923e4c5690f9111260a18448892b138424a4cf380ba33ca73cc8071315388674482371c410c8649e89ab0642260a730c56320e1201e4038313007a429a4c0c5e71301381611d8e7c9bbb3dd474b823b1c7935a61f483e31a9d356600680150111354e1f183d91e0d336e2d383cc9967254c2128950979b49945e64cab801e005c0444ca980ba1f2a64ac3d71df1323649e89a9054e25c263ec3af07763e2a637c56107f62aba62ac05b137d313e1ee8d6a982f34641eb8d1697f341cc4df49e593ca344a5dacbb51e012f9e1f383e91e11053e730814e979b387478e823b1d092ed670a823b1cfd26d606a80fa8457158c1154985827a2612380c70113692e1e3748b8709ed2df62b18b7c975b329477a82471cf92eae77a8eeb077e32925accc4f0762315259dc3bf07663f024f2ce4507be391a4e3d0bb245d1c067028c950e01271629d8e78849f093c64649bf8ac608b24dac9bf196626d463b49bf937e41846fc49bf84a608e474449bb9966094463b49b584a608ec6464997932e334c63e823b1921265e4cb8e4d048e37f24cbc23904a63a8a3b7c76f1e12265c654476f8ede265c1d78caa8edf1dbc6574997876e0ef478249818ab225d62a0859292e70a9c46d496f93960a9c4bb4929960a1232489c913195e3c741df8f089227244c1dd83c11951244e65983bd1e19242e94991570206153c96648ab92a6103c4a64871883e108443848a18ba24114989485390a6454244fcf5f198a0efc7ba488789a613fa43ecddd077a31c2429c853048e094c70148539cde08e475e484f909e334c66583bb199d213e42783c1077e3dfa427cf83077a3e523f8c3fb209d1dde10592d88edf0ecc78847238ede1c8c78683af1e251dbe7848f1107623c72320c641084a10844d3476d881e2cc23afd26909191d6e93983bb076a3d6a3a9d30125c51ca67ee89e4839b0734215916c8e4f120c2464723876a0eec78246d5876635a22f2c6e90bc919064d4841f1395148e29183e307b23df2291cf8f07ae3e02220c4410919141613c817306c20d4a219c0ad05190d962ab8752867b151c04942fb87be3db20ebccc901d6354a084c621063a1b9c084418fa1360d7c890418b8dae1b542d48283264602840f4417185f6071419e415b83ee063a0abc15b02ae294c0ad81570b9a172c2e486cb0b7216dc0b8818b11e223bc472881d0dbe206c46d88eb0a6207dc21384bf09ee1eec3ca8b31237223a20c5c17102ae16dc2dc815b0b9a172c2e486cb0b7e) (ReplayFast.packedGroup 6 0x108c4fb87a1118511d624284e109c611d44ee8421084627dc8f188c288eb115c512917308e9289624288be9177132445d8f0c943b10043aa84790742076c25789ed8cf219f429849d78b9a4c7223ec5cd0ea9115e23e80c108ae30dc4f68457018202ec4eb847d0182115c1f38c3688af001422b83e307ce28748658a24943b29cc2328a5505ea296a22bc47d000a28742328456943b11f40028bdf07ca2a2c1458a1c94972d4459f829116d927b61f18be493af433454848bf89ca138c4eb84e309be13944f58421084627b48f188be942b2ff41d78be4940701d45014a0781ae101a501c32b149511f623e84e509c2138c5018a07098e27a44ee8421084627dc57588c2940f139427184df13d6277c210842313f22bac4624a0388fa0e1427284e309be281c24e849f150a131c4f589df07f6280c50a8abd884227e250ac4e309be21ac05d84dd091a468488c4a03818200143638a1708ba2d0c5088a15005e280a50bc4dd0aba159450b86da950b147c1e483a4940f11f427084e313ba108c46185a309c6138427289e907fa137c4fa9045054111f61c280c10176138426e84df0b46281c23e8a85079a0f4c005801d0146404c5f28a11153a2af42038a4709fa278c210842313fa231c0fc90290d2e136a55ec4e109ba137c36186cb0b9a448424489e3084227f2542ca0714f7168c53b4a63a50a163c2ae840688fb281c2d18a6308fa29de05383d294c7137c50384fd09c2278c1de80c1090e23ec4ff8a4f8652292e35d81c303961ac48104a058da20fec241447d940e168c1e68a0508f211f40f286d7080d11f6502847d0b4613740f480a3150d28162308a04948f12041fe81e8940b001450385a3208a0f4c0518a8507ca14ec26e8a55140a00e40f48b1d09020ebc53b4a07890a281a51fc3bd1495285629d8a1514060ef458e4a0794f602ec2d18a63093e0e1423084cf099a293c55e8a3f140e13741f28a55205211fc54e8aeb101928fe55e85a314c6001453d8461099a291c52784cf0a760e2424f8039163a0f941d783bd15a22bac53b8ac1147d2b462f9847f09ba40a255ec005148e133c2308a7b0182168c531853b09ba285c56b8039163a0f941d783bd15222ff452584811431293e05d85bc948f133c2438a7b14c6128424f849d0b460e1406080bb185a2b44523858f250a15745274a47870a2b4450a84dd148e039455e4ad189be11fc54e8bf7075e218a55ec5cd157a293a523ca15148d2a161f28a8494f702ec06085a314c6127c1c284dd07a2413400e83e51522281454e9029099a16f2438c87110c5298e24f85a3070a030405d84e509ba137c242845d17ca2844531886713b22a7481481cc94c713342d180bb0b7a02ec1c285a301821284242845d17ca137c53d8863153a2844267848709ba17345318a4f01ca2af624083fd16c92a762ad862d0a6129ee26685a30176108c2de8a63893e121422e8a1101822f942d183850176291e2f48a46949f45dc8334a478b9a137426f8a750db618b423f853115d62062505c05d206510c6020912e818310c4060479f8b42168c25345338b4614c2218c0bb000a10c4809804708ba115e56882f5162d10c605d9013008e0114002843107ce2952218c2f507ce296a060c457018200141eb8a0b07ca0f8c218809f0a660a2c3cf8a1d962e0bc45e0479f8b46484c56d82f1162114ce29a84e509be2c7454b8027007600e43d28b1715d22a743cf81ad0bc214cc06444318a6a139426f8a8b089e2a1458e8a97004e00bc3d28a1d0f0e1e7c53183970bc229dc218805d01ca0212505ca0b07ca29ea505c28b160e0bc45dc47a18b9a1012384c0430e1114ce072843088af0eec05d83c108ae0306002853317ba115455e80c1000914ce57d8a970f561d34505853314e5115e80990cd23f2287400384568177152405d445788a2291a05dc00508ae02ec2a08be515f628945398b6309ca137c2f08b3301de1e82512ca2505162eca512c2f115f5282e5998b628a670bc417a82df17662af45c081ab2555115e0028457017614cc1f18b1700762c74615845505ea2b4222bc3e508ae293c00280bb0a66296c5908b1d152e009c01780390f4a1e1c1cb83d70a3a146c28b84dd1416289454e8b01160e01740d6809f209a00940888a189643115c52d85171622484c1eb8b0688af001405d85170a6600ec58e83e507ae0bc417a845715b70a2c5dc9213177d115e542845714a9293e00280bb0a660f941f183d7149e2b6c58ec38b212a2a5a56dc5170a822a4461b8c0f242630b254bc4e109c617bc21a4a4f8a8200ec58e40bb8a2e14542a080bb077a0eec1d78a4b17fa2abc66f805d152e285c1f283e307ae2a4461b8c0f149e12848224a97a0660f9454840bb8a822f941da8bcb078228ec05d8a730a2a2d0c23c8bdd0bde2d8c54b87ab0e9a2ccc57d4a9789c2138c21a40c185ea2bea05dc51516862abc02e8a110a3a146c54b903301ae02ec0fc80c0952f00f428a8aaf00ba337c508851d0a36145c26e8a9717be2b0407c8a4f259e00940bc83d9208a2f4254bc03d0a2a2d0c557805d19be284428e851b0a2e138426e84df14322b0406b80f9149e1d545b192cf0b9a17840128179090a27f2527c0f90a9d286601e904507fa027c25081e901f2032221bc09f004900160028437178a2fac1dd85411881)) (q (ReplayFast.packedGroup 6 0xbea435cdaf1e760b746ef48698a7e14e47b148678a6e2712294c52b0a3a16f228dc5290a3616f2418c51f0a2e163a411c373028245343d0c62b06211aee00d800b0269085e57c821706e20dd435d8b4b0b4a0a0c00d8abb06e20dcc16246bb95f20d5c138828d015a2b2210bcb6102162ec41438b4b0d76085c51c8051047e0a2c5388a1b04ea2be210bcb611762208c143810b0dae07941458a7115f21e845e78033042e01545e487551741208e5b08bb1050e1aec0858be304820a2c5388af916661d243b282ad01de2f523d0c44d015a2be40198bcf021607940ea837516c21aec11a821700aa2f243d08b9b17aa040413180ef1115085e5a5810b0d7608d410b47a1889a1aec5ea87a102160dcc1ba896d11320be4077810716fd20662a08f8e8f432e8436b81e50eaa042c0f281d506e60dd422681010d7602b44b6810705f22dfa35dc10b05222d2a35bc65921b91ac62e3925a840b081404786f88d1b13ac276817c8c3318643468cd517c11a36276861909d21a3482f8c0c8d1b0f5c60f4619951a31ac60683db183d17e621292728a131b8c62d45018a922cb213ac08f042f14242818501042e09d2284c20d063a1d14284870304e917d629c8253164e44c45e1431d954e08320b8c31d0572188433693310ed61dcc0b845338f92038492e44378c32184429841cb86ea175c36d41b783f203140db41c7988e315c16f8c44818342a42f5400589c213940608005135d05f62ae83a4800b00140be8485018222fa0bec4c7000905e60be8178838700f421b40058bea071c27184df09ca03044f580050c121aec0e181cb0d62276492e853308f2117c24388f913e217e4501806b225a0c5c1918e7f131d17e627284e109be27bc8eb925d13b221a44338ba10aba27b42c784ab094e455c8ec88c112fe0e740388a2d14520a4451845f589be030427289d909c627ac00286090d76070c0e586b111f217d44f884630a1e28544ff898e8beb137c06084e509c6121c4f5453388c6001222cc47923ad071e00285430a96145406084e509be27644f48aaf1405030600280c10caa071c2a3869b0c39071e22c81c7090a293a234c3292565116626f81c709c2030436086c3000a17e427189f507fe278c29386c709ba108c21088c713fa035c3768755242e0f4c053907b148e07e426d8458838f030435f86c3000a17e422b81c723ae290428c80050c26116437a8b2c88b3001430984df08c60da49588bb307c62f0222bc40111f61d521ffc7a1080d030606081c788be0012060c8830182138426f89c28183071c1ff80c108f2115a1ffc1c7110611640ed83ff13ba1b2423d84aa88b3071c441800509be27cc22c85f70cea11a4104820710e2206443990d11062422441184c5149511a6299800488b3071c26e843d095607640ee8a050db611fc20341c79106001427084dd09c6137c4fa886d10d6071c23489fb0c2619d430d849322e20f2429885f5080e159450b89df0db60eec22c8a108beb137c2718883000a11a44fd84e113ea071c33a81db140111a644184df09c611a44fc84df09c62892234c1c71106137c27184e113ea0014234892510da21ac2e685471d1205d42fa86850c3a16042f545f593da14c41e484ac88d31a140e3818106be11a41b484c5178111a626f84e3000a220c27089f50d0a17340c085f50a8e071c435886d21c640f41e491a10c39071e44184df09c613844fa84cd099e27ec492835f000a220c26f84e309c227d426684cf115217342fa892513f611a4258886b0c121adc0e381c30d621a34401873723ce064446283e507b62bac8168bd10aba14ca2fac4e309be24944fd84e113ea13742fa91c1207a0d7c1b48a0e9153220c27184df147d220e002845f090a138427189b923c2220c27188a8910713fc0e791e103f6220c05a8423000a070c35884e308a602348eb89e1238a2672441c4e31106108c48f4a4f89c2138c4dc4a3f944a27e251dc17f0d020d42512c42113bd28762ae8b42942b0ef41db8bca9407280c51f8be493bb035c0f281e109ba1b6c50a83830742137c40c89dd13d9285624184a50801280e1dd83c1147527fe191912c93ef229421489a893e717541d0840693d328541dd83b5179514ce1c285470a6527762a3800493af27b436d87550c5a0f24298417982f2009247dc1db07fa12ba461d1510a61218e8fc80fe8f430784241447583b612ba22bc40108061b2c8b440c1894e12a4365916e817705fc886400588ea115c27284e309be001443180bb13d627cc21e84cd246902ee46184870176115c23a8863000a137c8de80c10eaa10040ed83830952287426688728183218c23a91bd08ae030405d84dd0d861b2c36b85cd094e448422e87a090c711d422b80c10176139427084dd09c6137c4fa89ef0fa6121c4f188fb13fe280c4eb89610eaa1b0c36586d70b9a055c8908b70800b11d400284e109be230c43184870c1627fa4ebc4df09c213944f780d7118e01c4527486388ea230c00284e509be218c243860b13e1218e05d845708ea230c26f89d70eaa100406b8383143a206643184231031275e05d868513ad230e27184df08ea115c27289eb13be230c3aa80d708462312461c4e309be13944f585cd157922ee37788ba8f43303c1eb8be488eb121422b8475098e138427189dd09c6138427289e90842) (q (ReplayFast.packedGroup 6 0x13dc3de905501660e4e05a819086ef0e0c1c386210c3e20d4582884882d316e40a940b3899e2082057c5ed0962205c0fb8769108a10440a980cd10220ddc1e386af07da0fac05780b30b72218437191cd0cd61eec3de896d0f2a1ecc3ec816907ea0fdc24c86890aaa17142f7853b0e7e1e04382839307151abe3c787570f2a1f0435783f68bdb1da442288170822007c0088385239621342f688210192493a0f3c84d06be079a0a9c859102e1da442285c1083a22ec42a86e914ba146c3b48845070e2b840a9884d107212cc0b54a5d8dd2205c0fb85c1083a033400f83810022208406484c1016a403c52e8d6114e70ecc42048bb902e211442c841d0a36143640b801f00220e1487488bb1042032442680b50a19132e26585ec93e70d7487947698bb21da2403c8390cd602ec426476987060e1407084088ec30e0c1c285cd0811188e2e684008bdb05d48c1453387020e143ae444780ba4a0a159c76115b611c45398abd23d61774147805d07062b5c403925d0ad246ec29990b1220e17b404580e513fe27cc24784470672188c21a87ab0ed20aca311c6231cea095c71f4623849a09247bc45338ec229cc55e8ad70dce1d8453988070a662b6c55e91eb237643e42b4925d15ae01741c186bf0dea1bb40459283265227fc569908903d6441c4f98447095612c44a58937129225145be866d0c452be67bb8e7105c63e5a56dc5992302318256bc08b0de2035485190d895a32b4417889dc95a32b446c982db1b012b4616c82f31c692b268c087cb0545209634e882494e7201c80387610a662b2483b85690b32081c1c1902b0bf6151c5394ac9900e4974045805d25064cac414859908f20224020803f2376401c5748e610a661d841ba8ce908de1d544f989f1099a1bdc36d4829890e1662412c6970db5201e3b0805d23021f2c15180d501151d86093808a8dcf2b242f546238c16462219bc33703610f0e5748312866f05cc901412780ba022402091bb2506188c3e4812718c20ce473f898b027348bc17d412795ae2b6c093841f1279049e3e4862307862af456885eb0d821b9c36e805d25064ca40f587e50bba2b5c56d8089004e039403584f90f7a415419b882911ae209415a8901222e2d043b084c1024e058c09c43378f921b9c02e8089007e201c19b8dc105de38f2373c3171cf10f0e56b862315b6252446b8c8d00d60e3c20f86e703ea27f41e14ae98aca18d45a14ad780ba32ac9418ad10c4601ac1c7838315d22b6c57c83a90a2a14844a28afb1292323449f8ad7128d2bee37a80c095f34cac4a24ad78ae22b5a574c92b15b72b4431187c90672285220cc41912992b5e20a87898f123a8a568c6231593157485848078672201a50bd1bb245d18a62b286291685285650a9031142d275e8dd83d092f328c451683df13ae08d44bc49d79a5a0934685481987d20f7c605462399d201741c186230de22af42f590090aba2e845a180d713fe168c94191bb195604040ea89d707a5188e40c8ac901ae017484b8ce901124a0c8dd804102020754311865d0cc6194424383ab0a3e15843aa86db07a627c4252c4a508dd188e56487e500ba4a0c995875312de02240208c8d0f922b4424388d7191a1f2402e838f075625042b2813d100e24c431189470856454a568d2651462285450b83bb20152b263e4838f17423184244896f15762f3446b81f5128e24ac49f91c723223a8a55ec5cd195121ae6d7886a957707346464a9183ea2a42553c31b12612a6e2cf85a10db52a4606785c724ed2a3628a8be8949f14fc5274a8b91ae0aac43b4a8586d20a32539d0830a6216943d34a718d7e181a52dc59f0b4a437a36cc24d0db129568c08fbf14a928d628b8a3494ab3ffc14f498993120c6c47643cb81b60f2a30ac60f0c2a14c2527c03b245522c64a489d1055622c2525d1811ffd266e1af899a948f1b2c14f4a3f8de2030251ccd9105b238ca518ca311bfe090472c4a31849a08d47564a2d945a093411a8eba945b399c1208e0093eb149c4fa49798482347a3f3c7e712f20a944574a2988222562512c0d701a20f4250dcf7507ae3dc250bca151bf609047204a15849a3a62508c5cf02ad04e609c86f8941f1b0436885ea87970f2c3aa4a038d424cb21d6c5cd0759280606a82a293ff035c23e470b884a130438549fd8ae24b2a4fdc63524a527e677382dd1b5121ae4358e5a93eb09f43ff49f387a627ac91249f18b56127c1e949ef8b0e46824f5d217219e0f3a4f4c5210a32163a4f0c49f20c1277e16f82f105ea36b24eec9dd05ba0bbc79a49dd9baa0b5c6db46438c3e190a0c8c16506ba06424ecc5cd0746101a0dfc1bf2055271612990349373252c15588b2935f060c486c417121919be0d7920a80f701ec8e0449b89d644f20e0c5190b7905ae1e3866f02d62cac24d87b703821e6c1fb499d829218d4815831504360ce24c7c00b240925fe01f8b7492db12cc1e3849a8f6b18bc462449b89ee1ed424d415b884e056a492c2e11c45247e11590910bd505c61ad817091f308dc11c8ca4849f093c73e48c586720c4a460c8c1210a398a460c3db07ca394a45fc5a307a522a67c18f7f076a3dea44cc5850b1614c2445c6c906a1220e54d8a5890e70f941ef8c0490e30ccc436d00105f70bec6a58d4f07ae353217dc2fb1ebe0f6c7ae42fb87ca) (ReplayFast.packedGroup 6 0x209c39f883304220d3c36584d1109612f414684d110961cd410392190ec23ae474382a5054e205442b89ff078e210a3b0d219040e149426d880d080a122c56390b117991d5e008852f0a3a14ac29288c28e7f082c1038209069e0d3436491ec8e7b1b8c27c4735905a1cd432288148e6b20b48f586d1234a20cc41687350412081c7f488570dd2206c09d916110791cd639a885082b705940ad40759c5e38f41698d8c80e701cc03a88128e6b0824103882d053a47ac0e986c31fd213fc26985288e633e6c72582df1e611c7633a86a88e0f02b41fc4705841608241b081688d5703141fc44d182fe134204dc01101ae0dcc0a48635264a153c98f809b02011a4e0fd84d503651a4634986ab0d211abe007801701091a265258b9c8c430af41aa45ed8bb23efa2f2c55f04c242822e3c4790b31171606b81028b3b192432a86da8aff06b404f90fe8aab154c29c823b0afd14ee313856a8a671bc433285ea8a37146c6a98f1707ae3c2a28dcf151e360f74784450d9fd63c0a279c0110cf619fc92c44f18b9a3f7226bcd571f2606146e744d18416082434083548997130c3474499901a0fe2128c7e704a112560a4863520cd124654588ec88d715042de441b87723d6a1fbc86b0f161cb21fac1f90a150fbe2e3911c87d7330c1d88cc687270ecc1df8f68870f1bc42c68666849f23e412743858d961aa21c1c3bf1db10e06315831286ef1b8c27a436f9ff6354219fc6c90d510c3e7d88d6507c23ea200cc40d003109de6be8d9905be367213ad2710f7909161ef8f90843302ec26d4215816a11aa048c0910b3a09da0f3c1ed1649077e0ef86da82d718ac18740cf8e9e033a0b4c1730699054e0198274826f14fc10640f38a76488a067c5570431033650a8244803312cc3cb4011819e215400c80cd10c20e0c1c29313108a004441084d1109a13648e54011819e2154420838300320e1498988450826004441780cd10c207c426084f30f761e54598816a819f03344308019016707f444340198166033c42a8153026e03cc42c801907020e0c245903310ba284c67888408167033443080cf10aa054c059884d026e004441780f310b2170c40b80cb06de00641c2848b090a21745098841103a40cc42483770dca15c403881f3027a12546734153826e02b40798859102e004441784b102a611ac42a4137902e033443080cf10aa05a40f384d7026d079e00880f31fda14ca0b4c0cd10c2033c42a8169109a00440798fed070a0e1c0f38d3b092234fa0f3c0cf10aa054c00880f31fda35020a9c0cd09a6218209bc0b51041033e40b80cf03ee004441780f310b2170c7f685e481e703342dc8860819f10bc20d815310b103360f38859026e033c06692c0819f085419f80cf026e49fc42a40cf826e215425f81e710b21b8c067882101e6004441787bb0f7a1e543ec8b310d1e21141ab876103b6074c285433f819e2084056833f018a205a19fc13710aa12fc3718011105e032c0fb900f108201c440e4215909a04dc42a84bf0dc603cc27887bd0fb21a3c1c3838501760d6c41c41e78bba079a09bc0cf1042135409b41e78d0a146a09bc0cf10421a1428d813702a7033442240f3870a0e1c3368806819f1a1428d81e7019a21140a980cf102e131c8f140cf870e0e14342851b019a21140a980bb1072004441780cf098a07bc05a841107261cbc39a87950e3a1d5c75180f314e60fba0f3c6850a3613141c18385070e215410a86e303e22bac40b80b5084e201427b88390f7a02ec82a81e6842b21540f886e3098a00444178385070e211496084f70f761ef43ca87d91662213405d89f31071054e42684c5002220bc1f883c70fc21edc3cd92eb166103361c183850c4500463b48845002221540668413108103360a980cd10420e1c1c28215017621340b3886100222154371835f03e212f46c4812b1039085610a8011819a00448d7851a842b054c066883910c220843b4885525821cc2066c0cd02d7213426680b2819b16e442c8769108a0f1c06692c1042a1a9c0a9882110aa12dc0f885c10dd217e40b587bd10721e4413c843307d908560a98821019a21543b488451082104c1e384b7070a3f0a066c15310421da44228383070a05a442683c70976134c7db80cd108105a626480b282a743c4008413f93be2772064c13b06da1cf48ce40b3870a0e1c91a40af850e1e9a008c0110b9e054a008c769108a205c1c28387082202cc41c80bb109a0f1c0088169016a20841b0801f84f20a32008c769108a02bc42a80b3107204fc00f801109aa03220b4c3851ad504fe1c38385017621341e38817082205a46b5801f0022032409f813710c105a605680b5104207ec8c740b3815e215440b8769108a1044059850d10c104fe40b84110a1902ce05980af10aa205c3b48845003e00441c2866d026e208406481ef016a13141ae83931ada1cbc1e38773042a460c426413787060e14265884d10820f1c25c8fb7019b0e442428848816702bc42a881709a6218405981ef09aa2082059c4b106d61da44228411019a13941c18385070e19b426a8821016a05941ae833f072609c439787350ee61ecc383871d165604dc079884d042a0a7c25786c90906212409f8835043620ac0398840815f205c3b4884508220e141c381f70bda12c4057884d017620e40b488610dc6)))) (q (q (ReplayFast.packedGroup 6 0x4672043c267011501ce0868438802f005c04380cb00e62c1c5804073802e209c039883c802f032410380170b1a1aba07ac7350416081c4158b11052237ec74d82df1d19005e07a8333002e003c59040f5840e082c4fd8b25002e003c04282690ada20f406480cb102a03d4038881a81eb020c1058021001e05b45808135035e06ac88f885b108e071c07a885101de409a592c017001e0c5c59043f986520c6c1fc4b1d87561a9258bc2f51b552c4610582091d86382416f8eca8193032440a452b93f60cca28ecd0d1a6a0b7c6a140c98192032c00b800f010a2c04588881b0106082c010851d001e2c5c7118e1105c235fc09a81ab035e343470f852b07d2385a295c0830a560d9c6f04b1780e22c5c4fc8a4f08ca3c3a58bc07105be293c8098ee2962301bc40d4b0184162c42415c20b0a5f3bdc70982df1dbd032e40a852f162e032c580452f810614bc41580cb20e920ae1058207104e20ac40f865b02d62c744194b21810a4a92065c017040e003c32e865901952c7639a820722c52c5e041852f20e92c4663b9199194508562608214961b36a46cf82df1afd2c1e40a8b018e6a0a9441346af8d5e09a23d4c1dd03aa3882032c0650f512bee25f85f895c305fc84c4adb94ba06ca56bce4f05c2389a568c0df00492b2e06380bf028d2b1e3e487d324b914062d185490aba404c004800b07520eac1e983fb150227b481486db0b1e1bac280443b821a10ea034c5250abe15740348024868f0d1c1b441bf837e497473f4ab78da21b0c3334aad8b1a13c2552c367037116b62af82070a86194c81291c10b5a14c251fc561224900460088a3e8c2b004430a4a9d802246124f7c01113dd27d600889f492ff00444bf48998022226221bc011086d070e00881c2951700448c949ed802227b2540c011153905e60088178818300440604a73802242ea52fc011237129760089146948b00448274a1f80224162509c011234127ce008911093bf004493449dd802249624ecc011220d1dde008877692db00448a549258022417247cc0112291232e00892e88927004424948c380224afa45dc011143d228600888ca90cf00448ef486180222d5242ec01123a521660088b4690ab0044841484d80222cf2425c01122b521260089104908b004485447ff80221ffa3c9c0110f25210e008906e901300444044673802219ca420c0112019051e008814690730044801402580220092298c0110a6120de7ff89eb19b648e241acad3015520be6878d20905b2494708482b840e1c041198caa90431b2c2f541df83ba077a40fc51d0a4a1652394c1f10e5120761b19128902f0d5c568407b821601ea409c23511f1190e3728642902300ec55b46ab8a5e1aaa265c43f09950f1e29783c68c4305dc3104137807604da406c0df13b1201e29f8866879717441e54005800a2b2a402c00516d11f9e0028bd68fc3001452247c1800a308a3dbc00518391e6e0028b388f1f00145d3478b800a2c323c0c00515011de60028c068ee7001460c4769800a30a23b0c00517e51d5e008828f0e6a42da39fc1f11b111ca63718bb68e1707d491e4707839a1ca2382c8a1140d1aae31792ec8a5b0d7c94644cb8a42466a25ec1ed20ad12665528778878f18bc29642938ac642f2135c24f1bf2384c1218c76842312fc42f41958dc6446a064c735102a0aa442b408381061aac064412781ae1d52041c293024e147429285930105049e105851d0a4a049c2c786590cca3c8a093c017040e003c0ca4083904e005c103800f01061c02065c08504d5032640f8499078e084406486ef23c21a840658126878f03241058209215a0f1a219c51d0a4a164a1fcc85b086620ca108c2110416082406490ad103e0f1e1ac883684230f1c419820b041203248568837057208421e3c85101921cd41e384330b72207c42b885b03e2170c922883c878f209c1498735103e215c0f885c3054e1c2a149c5b90191057e334866b0cda4aea093c735040e08241e340cb84221cd4105820704123fac16f8e0b052237f2064c0cb0416082442f812707f220dc268834d0e7e1c14425815f1066138425c881f0e6a0084103800f103604d40f6812b0192368c1498d9487f308441fc82b910650fe61fc84338416081c196816a87f3217c39a852f0a3a081c104885b0c3a182c1e3cf031d4a0a4476742118e6a082c10382091d8a3b841488e8e832300145de412790be049c42f870506be207a093c35b106d032e10880cb10be20dc1ad8827078a1cd4147820703220a9c1528857102a27fc42183c71bfa092c64881271d3a0fcc74f43c78e6a082414882351c1506461fc8827040e2ed477f90cb192903d642881f51035032e0c880cb103e209c39a86ab102a0a9410383f90a52021c52f8757078e386c11c8cac8197064439a882710be207c42884bf01960a941fc80c51029032e42f86e304120a3439a80ad018a205406581f7084e03d427b4191842206440b28836832308440c08aad10be06442198803106e214433686e3099510ce39b821103022ab442f8191041221442198b348323217c108852903022ab441b87610e0e1314413819109791d860f6881a897b081c7508e4b23c608e40438cd0832305940c8872f0f664354263884a8423217c1058209069a05cc108881e878f486474142118e6a082c104834d02e6) (ReplayFast.packedGroup 6 0x499c46b4bdf8b9e0a3c39a83750de2284c1be4bdd898224025ecc1f521d92f5e87180bb889e02ea5eac9ad083e273a5e9c5df045d2f466ae8d6507723132567cacf11d52f3e2d08bcb8cf614c259ac00916692f2624d86310a61267e4cf906a978f1cb443583bb03792f1645a8bc38e82264c17a90d688f711bc23d848c8647261c19189cc978307d443b416d897e05b25dfc60108dd2ef630a8ab6977343ec1aa867f0a612ede1ba884320c52ed64f692a2976706a427e81fe976318040914baf90860ea25d3ccc51eea0ee47b346338c6618bc2984b9b8b560df25cbc44102452c4e2d08b7e80f701ec83a464f8c9e068c0cc8b1297031a6434f837c96ff1944331837c95fb2bf45bf8ccd075e332a5bfc3b7077a3dea5bbd16720010c6e4c1831b11c52dd6815848c86470c8c4754b7183aa07940814b6d820607944854b69907221740554b6587763d3a454c8a918fa3e541d88f8696c7020c4928352870732645b1838319352d8e1d883b3193d1c9e220872696ab2d546698b63199d2d565aa8f8b076e3e525aacb6316a92bfe57f88e296c70ed41e08ccc96c3284c3334b5587723e1a5a8cf4f1ea60f5c7aa4b4b8ad619ca5a0cb411aad2d1e053922e968b18ac3334b4181de03ac6674b3f841e042c346830b105614c2581c4db13da4942291c52316063dfa59ec20f021607a44208714967308bc52e884103d12cd600a8a7296631b2435f8666834f461c0d38c7f078239620d3c3bb077a32220cec1a7033a07a2595ca6f1b192c9602e925d15912c8e07888a49627052c0f44b119eb20bd46dc4b038a462c0a587c24d12792c1e1618530944f289c7cb4b039f260f747c64afd9f0e333c1d98f7e95ef163c572ca1309d52b7634d874295af392c1ee8e4695870bfc90d4abfa53e228255cc2ed1c9d2ad69318266953f177c1184a9b81a227e608a8024905b27e4416485b85d20bb4711483390b6206c1918832952727b42534a7594a201640424a6f85d20bb47384a5187020c4c2ad858e93f30bd44fc43f987f2206a524ce3d1de208d474b4a3f847a09247014a2785ea373a510c68d059126be7aa89af1b8113ce1b884f306f9259e17782f11b51225644a82e905a236ca44acdc105ba3ca2431c17b0cfb05dc01244759a723c241ed8f0688571c8c6548912883333542a48862882b0504091413f827e2b5c6c24413940e4192204c4090826223c4a88a070831104e21584151126281c4ac440992a6259c44a8413140e256a1e4c3c90cfa11d4204484b9096092c1268cf49433018c02f81e8941314d491640738bde01ca4ddc5352021253e3e4921b065a40aa496c0a503d1212e7118f2104a632d2423c0f901ee09cc0f440658da2159409383a88007000c03245ad800616b2421c003147d140600185008b3b000c2ce477580061dd2415c0031535209600188249047000c80c41cb8006072a3e7c00310451f360018a188f27000c926456f800615ba3bfc0032241180600186008e87000c8e0473b800644ea38ac0031fb11be600192608d8b000c36246db800629d2346c0032269193e00191aa8c33000c8db411b8006046a306c003109517f600191368be3000c82345df8006427a2bcc0030f2513b6001864e89d7000c42144e78006409226ec003205111ce001903e8877000c80a443980063f5a1bec0030db507a600181e884b70c5c12d8a9913750de64a6892d12a224e400c894e84e7000c0cb9014848f000c03283a8840714842fe8315264a43ba0a6c05b04c243aa03ec5210a32164a026c7470dfe2922025c665237d00ae196848c8007211c30c846116262ae41ab8ab5029a000c0158b23153e317c31c8665152620ac587804d021a28242f883b500fa2bf4097877b0efe1df43d187cf0dfe10ec21c860d0af211cc025407d908e117430c404b8dc219ac42384dd0bbe1f32015cab500560bd4273837c8057211c30c845d156a139c5898a93005609345bb402b96262afc549800315ba04bc3be86ff07620134643908680072c4c27584ed0006294485c868d19d201f4549837d144208e4026882b05ea00dc5378abf06f20efc38a8b7680072c4c0a6837f1572211c30c8b230be22c0c0258a9f0d1a33a40868a93144e20ac12380030056080c3bd837908ba2bf2101c04d04061d3c3a186f90e7609cc1438ae494a32c4c56182f5180528865898a5105ea288255fcb1317da0bd455f4ab996262ae45918bc705de2c1c56e4ab996222bdc17a8b0715712c46423861905e20bcc2308a9e95e700d41c54ab596222c4c5d788470c322bcc17a846115692c8600491789627211c22f861896232c1c423861908be2c4459182ed153d2c4617482eb15b92c1e42384610c312c0611f8bee95df033c3a24acf8636261a558c93d064a238a53ec03f026913a62af8592829b13a4275814d14ca29f456744e789ce13ac332848c8be317bc2f88b1319062bba541c6650671293652681b294fb30cc17a8b12829b053456e8a9f05be2ac20a6c14d172e0b745914a4d99aa11ba423cc6b108e29346048cd507ce29f2001c05100a6000a526cbd307c63022423c3dd07c20f645ec8cd5150520ae29a853916452056313862513b1129624f84a48f6716dc060858313b11abe26491e0838f293446a416d965610343d987bb24fd032e0059038819307d409584c3233e)) (q (ReplayFast.packedGroup 6 0x25a6061828b0bce020c3d9885d0d1a1804230812292771bd40fe91e3018602f48af8ce90516020c134807f01ee1ddc583493589322f34126823514620ebc75a4905979a28b41eb8a3091cf24d44b5896902e224ea0afd20f02bd0cd60bb884882bf0cd41618289051620840af8b630a17455c1a9415f85860a2c0af80c52562106419a80830b66030c05e89a71152213c02e80f901ee2af441c901f0bd61234363814703d20cc44db84db0a450cd6617882105860a2414580830b6e03140af83350de200442f585cd11ce4ac4243841925ea142a473c905069d142e45489a68587142c8d782a101fe2b4c0688c4722be20842e588e701062764197828d0586480a623c263185d239e28580ff05422b4c2d985b7050e0cbc889826322be20842e58c2311ce0da2583c5b71185239e95b850b91ce020c19785b70a16266c36580ff108a2d8c56982c28a1703fc473815f0a164ac419783330b1a481c4d3901f157a22a2285c8e7065e03fc0fc808311f2142a473c0ff160e0a1c197825d04c60da41998651155a239c80f86cb157a429c56990f691cf057c4d383330ca2197490385b718c2311c4738a7d07ee06ec23748e78de2008401188e6988f057c4d383330cba1184614c4990e820bd49618992960f0cbc90385b304c6057c0fc836126520ccc32e848718c2422451289a709321d0417a92c305be264c0d7918b1e8a3d041ee8f3693370cbc80f8332924b0b1447e82c691cf14ec5e546b18d622542251cb030946077a45dc925014918f636f860b0c79217e4f6860682bf16e40af44ef85022c1c1a8415f8666217c14485b7018a057c041832f0b1a197445d8269188e2bac5cc84ee8947128c26d44ef8b1a09a4623863921a213bc80f915710424b241a98985164249f42568927102e239a45dc0c3017a01fc07c80f7203e1b5c45d485f90be0cca20bc4171335239e4738cd090bf0cbc2c685b702be020c2778aad203e2b4c20c88210b960a347ff83f5160612b4493885e8587020c13f8351058620e242fd27907df35c47e183df1f55071e0e388f082bf0a2c1978c2902bd08460408839028e046c241415f8666057c14390d082bf057c07f4195897e06520afc32f062e0d5c55683ef24f2217c108815f03290fbe143901f157a429c5698821141e2ab4040806b0de213bc3d98c9906d20d540dd848307dd3266277908910ba23f41f740a5814a0a0a5d8d21f15a62ec24c2d25109b5239e7cc8e4b0bea3e2227bc6e304ea13da1f7d2c309de0fbc47386e324ea1d444c24c0799323e9c6034d0f883e342e6758fab077e3f32678d1bb195627b41e94ce9a19217ac39492c899cf086c85a4bc9a1262e8487e4a19876e3d6a1b2c29106c9247e3a487650569177e107810b040e1bc448f8821141e25642ef86670bf64a52416cbc906f91ca6107810b00b6455c50c4125824a20b21aec35d0e51336e01a91f499a744c409b4c8f849e384c63d823f1bf5308e611820b06a9204e2e7822a849f093c409824b0492323a666cb5b046a2bc2641c345058d292605383ce947f292451f8c82944f289c7244ccb86fa0d142b74cb59fca3ba442d8da2995b3bac1d78eec888f4ca457584470b89328e1da8ce2993f0edc72843c38f920f0a64dc10b0bbd0cae19588e299333eac7d38d62982f0f5c70d4905857e0cba1f9c3f31df90d2e25984c112090b361a5811d059929de1b98841004a07a408e83149383344c72483e71c9526de0bc8a769183230460b8d14931b0f5c6b7497d920623644ab852d12a10fbe4d689b7131a27041f7897c92c31b8c83f48e791c6239c475495f87422baa4acc6f1141e00442a38666925f1c0449e490787ce0f641f18d5e8d6324d4497895f12b2102c35847c792c212ec483425b84b61f1a64ac3e907ca306a4b2c03919ed0c9e192832711dd18c6318856a92bb25748e58964982f230460b4c919ad23dcc1f28d5098ab173c62a48bb8eee009408d88ba991334dc77883e51dd5321e50984f29907387474282371de131f670b8f0f05be3b8a63bc37103d1227e44f8c7707820ef47b14c7799820eec6634495892a1232195c32b135531ae2f8928298bf21044624c5b86e614c4319868d252931362a59012988f497c90d4c459c2a3c0c17a8da2988317ec0084c3b9dfe3be41eb8efc82db26844d689a7132205b44d24c3388ea0f941eb8d3a98330c4461986c10da24022595c0f9183129be5958a6f05d637c261bc68d13b930ce3198310986319943d04bb18d1a2ec2616c1e1202e0a8a615c633062930a62c68332977f1d0c5df4c238a6243ec42e4c1f8886136a60ec5a11045306607b8439107125fe5e783548c3b150c3a1861c8cff25fc2f9811a8cf719ec33f889897970dc41be847388e62f2a60ac67b06a9304e2468e7f2001303e7af863b1f5d303659091949817249c4e78c09898a245a603c3d71ad9239e46f88e711b60fbc4724c058ace199c315823098071a0460944998932435c9238e5e98031d0c8d44bfda50209a239cc12b0e712fde815859897e7182c4e64a9192fa23c454889b697df26b45f6c60b1355208635f882097d707e40d94be98d920d1418a4be58c660df25e9c375053e1e9c02f8bd297a3017c1174b3580262cd25acce431c4a0b846c146d597a22d641df86d497c7122400183a6817702ec26d4be19292) (q (ReplayFast.packedGroup 6 0x6600e830d0032132c04184a313fe13d42db80c3017a21042d992190c660c5499282230442455c4ec89ed1092112c255841508da181a27ac08309e91ac6859890c89eb16dc2d98633017a030c19683731fea13d413485830bce17a434689d8894716dc00e84cb010616cc319801919aa2e642dc80bd01860314186832d06e621347fa923b09ea09a42c185e70bd227642518bbe89eb03e407b807f14ed132e14580188273429c5079324803303fc040807f061a097400e832d19ce12344fd820b00320a344b69203073a006c4ff84cb0595006618680ff04ba0074196848d13f6082c2dc8ce7003227fc3f2895f0272032615f89d880330c3407f8263003a0cb424685b904ba27ec105882106ae0cf431a9207010201fc03585b7062e339c26589d9108a030446d856b0dba12c41c780c906c2295c00c92c312ee26c44ca87971385006693c8019152218fc0fa899e81931184258875301924b0c47589170d6204ac6f840c989ea2a443df87bd0a12182c39290551236032447748db841616dc4ec88450ad611e4237930b2475213624689fb040e088c11084cb13b11ac65f989ce8997132c2464441891a1104582430d803a16cc2db830d018602f414586ab01062764319822313e50c3600e80ff0102339c186859b0b12088c4ec86ab01a216dc2d9863300fe16e48538c1921123fbc2fd8139070e27fc0dfc1bf091916262db85b319ce03fc186859b0c66429c189430d8b6e16cc0a690a7061a0c4c105863284874a244f941eb823a212200cc8e911c223ac46d801911c900762dc801c80470054849401d804607ac00e8243091a432c06180bd015a16242c1896b0b660a2414590d1010627640a38a81087e120c90d826500fe03e407b8839174227fc90c89b720860cc4277c4610be5007607f802303d6098485a807f0b06090c4b585b30bce17a4853921f003a27fc57587e5075611fc1be8139109a1a048a84139873a2a1200ed2070bd2179c2c18aaf091a1e4c3d9801d106604e2108cc9114620f9c6a541eb84224344144802301aa090c4b5859b04f616dc42c828704de020480091f90b9e29cc869907310422b4c87881eb091a110447e89ff13d612ac23084ef135e353a108c02312d6166c12186b1017a099c137820f243603e407b810b141e084424646b181fe090c50790a7091a249c90d86b10905249e4b5826700451ac6121848d12d640042db91f908f246f45758c6905f513be258846116ba400427789a725622d947ab44ef97aa107c4d591ef24d90c8667482668487008c4b5858d0b3620541c386f10c221eca011c5b90642090c011440d810613bc1a94023881a262c01144d1823a07a2011c6b100460c84144828b21221034062896b124e2e6486584d116f602ec4068f6f1ec20f5c7b949278bd24272358c0230bd24244206896b147e4274961440d86421034121c28921a108f60858243047a28ba223c10b16b608fc51b440d8046161c2c086f1064225ac2d985e70516020c298840d16e21d0c358440d92d6008c19090cb0b660a2c04180f90b0e1bc42f38c8713de42442c080c5088e2e64251840d0a4513465a8840d96fa4ac42068a3e864303fc268898b00460c8404185b30bce17a490f896b13ba1964358c68d1e4513460118b290bd216cc4b584d1213a275c17d44d180462ca44b584d105f508de0858237047a2b9a2f2cccd02150c86190898b12d6008c2d985b70bce17a419085e5165213444ff8365124e2b4c90f90a70d620da2493c827190d0fbe60383ee8d632e842c085e90bce16dc2d985e5216a0d84362882713b227bc3a1879309ba27b484b83790d62107c537436586ca28fa268c581243e16dc2d98a1715d633c431484dc86cb23041248c328643008c59485e912d60c8484e8a1705f50c860118b290bd2179c2db85b312d60c84643801d09a20f4c17d4321804616cc594836912d6422451282fa80470d941908023069e0a24285480d924e1f1a285c8210a150d961458022869f434c4b591f305160a244108083069e03341a9811d1092017466a836513161d6c49e43658106283c378866720f22562011c0ff064220344c5896b21a647cc06685b70b661bc44138b6100460d920bdc01b02f62d32473c6f10ccd203690391bb16c50d96041882115a603042fd835080470a1c2db86f112d6283c4108ad30bd6199c1aa907b00460b22190c96b145a239c40680c5145a25ac2ee80e50b6e0a2c14490d123e603345be8365064225148fc88a9083e0acc77f43659d923a4c774836505663d42406c80d145a25ac473c25b17c12036516898b12d6239c1b4828d240e203485a900715d63ffc17d480d91ce0da4406800b2405239e47390f123e5239e516896b216a03345d688e697c32524498893702e2252a5d6d1bb24060d5c5f0894a922338ac5d6480da40e47cc516896b141e0224246805d101a33cc3ad8911237a0de2488cddd19324ac4206c40d122132667498ee904823d5a623ceeb07ca34da5b1c5b312d60bec1e88aeb05663222518cc911ec128b6378896b0b6616dc516828b01062d8404186f10c2203024c3c319130d28b6378896b2192283c07f8667145a0da48dd9202945b2b4c90f90a701fe1b1484b845f17d525ae2dc815e8587245c1ac899482bf057c8f186f503fa0b0c197893b188e455c5b892930206) (ReplayFast.packedGroup 6 0x2a0a01cc039141117962f38abe8407181410145dfa3d62a722e4c51713e9162623a8858888f11d43ff423d847a111a11bc2370bc9142e3018c82899707c480e43c98ba20f22256c6ef0d5d11d6322801688d3083c64d444b8dca1dc2206c0330ec50de6105896c86cb368470982f51ded0d3e7548ea707b63492190c5b70022005c4ec88450ad50b3661982c188ea3c541ef8d3c856f0bbc1788dc683cf00940afc177081905366d28e1705ba3b8a0a2cf0f1c2e0bd46d2413994de47a2069ccad1de1007645282a512e100462dc801123c612c40fe814d22be208436b85cb0b9216dc20c801d01fe040c8ab910912160314061828901a6308c04186a511860adc465896b1276096c0a2401d802205342db915f0b92172c8f181390516020c00e893b00fe232c583401d8022053409c828b018a457c2e68ca90832172c8d781fd218e00744b5834f019a2df4454893c803b00448d781fd029a457c2e590c70b6e1bd409c828b010603042e485cd209a03dc05e80c3018a32a420c8a0f23c612c400e82bf08c20adc2fd815f0e4624d41bc415f828a24148818c44827300440a681fd0dea057c09c896b064104e600882a101a216dc37a813904160304160883882bf00440a6915f0b920a8451280570b9a32a403584190b6e283c8d781fd0dea17745fc909702be122465580890182009c166896b11ce0bec2fd831f03ce126444a82e9076a0eec6eb42cda14e039418a85fb1182112c49e87230e8214f448f820c82bf00440fe814d22be0a8402b8bf9214e16dc37a8cab01820b343da815e859b00440fe915f17f217241508a25214e1064507831308d10536008848b0299079e18f8365128224fc495839108161e220a6c01123c607f437a814d02062dc407f9157252625a4008814d01fe0a2406281fd0b8a2f242d98103144a034c884929322ae2dc420c85b7235e1bd42ca90eb0db6079c1a691cf12d6262c6478b7d16a1079e00880ff018607f4081808310ba03148f184c708be1a0c15e896b1316323c5a881e721ea0bc45fd414d802210642f391af23c60534166858304c6132c05684ef059a179c00891af029a160c13184cb0516020c4ec8419095a1bd43a18f228997004488984190b660a842c48a25099620cc17d44cb80220a8485391e30dea276442e8461176112b600886f5041627643468107015a487a166c011235e05342f385b70b6607f437a909d103e16542ad82cd095a02b406180bd209a0a2c07b801d12d6004437a841923c611844c585f316a230047f344ad8b6e165400891af029a429c8e7801112d616cc37a909d13ae1064234c98b05f50b362db85950ab647ec00891af029a10640fe8469015a030c05e810709ba12b41668c6a895b16542ad881f18bd11a62db85950ab600448d7814d214e23148fd8d5905910d961b282fa83cf24cc4aa8957120611a446c416d83da1ce20a2c9571272240c46c8ce103cd00766508a76802316e4008401985e20b6c71840118a1616cc0a2801d099618ac00886f10032106441085eb221203fc8ab92930b9a0d44062904d062a2b1c3528985095a05b2285c145003a132c315801100323284941801d099618ac3788011003217ac8538c550629051600e80190a1605149499283214d142e265801d002230c21f9cefb07e63bfa27ac31125122102265c0110032007419c8b7489473bfc724824d1f290f0e4838c0683d7238c095890e837f004c1164011803a0dcc2d980110b9a06fc378830d0bd506fe2db801d041616cc31981bf017a030c4208019051243440088aeb0f922312008c1eb002200741b985b3061a06fc14490d1017a082c06188410b6e18cc00c85df0625004600e83730b6607ac008830d8de2082c2f38c36802306fc06281eb003a0bfc18b8b99051600642db820b0b6616e400888210a420afc46583c30e02455c5be898506190f0e02e90cd07864b0c5e643c392fa0de65be88a8861b433429141eb837e0a24868801d017a082c06188410b6e16cc319801906720c4c0f583018bce17a42af8c5a83d700741b981bf017a082c06188410b6e16cc319801905160ce418981eb22ae0a2406285b917322084285825b101e12bc18641eb841603e407b805b03d607a20dfc5b3041600741b981bf0b9a0c04378868d13ba17aa180c019037e2bac07f82b300ba429c2db801d041616cc31985b906720cf418987c90ad2433c13d89d9050e0f1c01f8cb4837f007418083790b66082c0df85b70c66310447343798b6e082c2d9863306e6179c2f4868d214e27642af8312861b136c5be894b128a235c933895c837f06fc00c85b7051a3ffc00e820b0b6618cc18090a706260de42dc841924ba0c321bcc20b003a0dcc56990a701fe42245ae86c5007e2a6a0dfc1bf01fd0d2671e8a4f1ebd0c3624a926b05f61d744608249101a0fba0dfc019237648bc180801d240e0a1c86885b9067a06fc85383c3092a49ac17d8327101a230460382eb1f9d06fe1b081be860316dc00e820b0b6618cc1b9830d0602277430184dc86030c0400e830d05fe42d42db80ff0de2082c00c801d23760a349018349057e211437c430181fe00648dd922f240e007418686f105fe42d418085b70b72082c1b98ad3002220842f58605057e17ec65484af06d21b1484b837908972f344828c3286f330a41bc430d8672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf4421863693634a5484840f380a603ca4cac2f11ea926367bb82df1c7926162e1924292bf2c4471b490782320b2a108c21119223d7a42dc6d1234509de13b890705ba0bd476348599e7a3cdc1d88f468ae726ac2b989a8908f26b44d384b513490fbe4ca835b139d0f0e17892de846f0f0c1f7823710b5205e415846a82f305e452446f985e20b5c79d413f902e04fa209c3e5131910263b18e4c87233df47bf83db1aa90d9634d869511dd0c7e99682a78dee20aa11bc3e9189d04860ec86f8819b06a40cf81e8807300e4941805d011600f406686d70826042c1b986d306ea016400882a7191a034c11b891717e22e9449f83911262250417c848302422e2a153c03925060174045803d019a1b5c209837300222d9c069823716b6245c18f40d396f2033601c928300b2022c01e884700723354204848b081200e4045928300b2017407b803d20da32ac06280cd01a619941c0801100fa150415340d3819a022c01c928300ba0044069849906ca1d6c42c842113090d9601c928300ba022c20480cd01a6126432e8741002225b40e6841f235a25ba069c08b0072004401e906d13610336204808b00724a0c02c805d002200f48368d59019a01f4332865907020b241b280d312be10844c44365863e0d92066c72313ea033449e49f580221974268c64112a910262048cd500711026204808b007200442cb928300ba00f4836833909a2262c3ad89b1991a1dee1448b9c89a300e4941808b0022165c02e803d237632ac3bd8c8d064e1d6a204c03909a2479419c840889a3022c01c80110b2e03e494185f100ba1c8c19583391dd63bc41f183d71de63bbc2d18340854f20343ff82a709a226c40958abb1b8125ce21292b091db05dc5dc4089811235fa268c8d712e623b208cc11909a127ce2e5856a93871a542348808924f26c446b49079b62383a1a1c343033e0da21b7cffb06de249c1ee8d4c8aef15dc48349b1864a2a9a46fc53922660832413cd8b1cd20b847164771905626c236cd3170bf6047408c8c77058d102620483648897112c61e45a78b4e0f4a362ca030d4228d218cc3250632237a020ce15149e3be201cd20700720104045921f15a6429c19389f30cb21b1453740418082168c01c8327062e1dc44ff82b313e61b644e18827142d275e3758666807300e43b880410116275c50b49c38196270c917403993fe0acc4f98a1506720cbc31c865d145a39547378d191ce239741f48e6d08c2363401c877d0dfe0b8490089f51c5d28b64f989ff0566285419c865d0116429c569832f06e628b43a086c512d928b63b889ff0566010464691ad142d28567ba8f5f1c7a1d6c504c24d149d27fe4f98e1d13fe34f4020877117ce168c78d8a0305d63c7a4ffc9f31a7a2f9c78d8e1d1de20ce432e84610cad27d617f8bcc93e7022c02087710b4628941508640904f281c2ea8ab7104e20224ebc54113023e3c50349d19c26368416e8ede93870acc8d682509363185c99645a78b4e2e6a3dccfbf0f7126be4d389ad11c614b4487499f8cba25f651a932c92bb3f1c1ef8d7490b735841f08fa48aab0b140de440990b635fc1758da881130bcc71140418ee225741598041011619145948597243e2b4c85393130cb21b1417d81391562165c24581cc8083257415987710aaa0c5c193897d0082118c044906d01162adc02b8a1501ca1194150840914dd25f6045921f15a6429c362855515622574159849912fa2616174899292fb25742aa82b315621264124808b26261dc448b46d984ae09247374555a40e0bec19c865d0ee22574159808b243e2b4c85386c50db22f0c2aa496d85ea264a36cc6d905f51b166ac86c501151b6619c865d065e4c4c4b682a101aa1b646464979875e378a36cc6d9122d25b619781cd0db232ca4b5c2db05e238ba2aac3390c720cbc0de82ff24ca230446d88e5106a15544b4c539241925966b383df1f6923967d688e51f891b664bc88c105fe1b624afcda71c3a0b74772495da40e0b32362d0970d8a29f24adcc61168617540934957a53e2dfa4aac6571c390c9e19388d70652252249dd1db051924e61488152926b13ac5c0808292670de497b92029257045c53e418b880610048d681d303c2062a32bcda705ea3c7a325c6570c9504960928b0c924f3fec6a5491f8b762d8241ac03b1069245e210840b12b5242e2c9846a92133a9c75583e11a4915de2bb857513a101ce5c48072920f15d44a349058dd62d82481c6eb0d5123be1b98be483073e4c6b881831bd923a652a883291cb0f7c6b945af8b5e0a0c51d92168f731ee41be42a7854e246246dc34f1a560f7c75b48d99f7e23164f8837c8f2f09f43cb48c383d20a5c1c0485980b603344a345938a3e145c2c9484d806a259241ac033006e33fa052c173014920ce90b8a3b0739207e36586070925110e2218a92901b124c20347ff90aa0a8a3dac67724051dee6ac884120da42bc539432b865624f2074c0e910c115d62ba857112910a9e48082a71211033e6fc80cf0ef51e5e11385308f1318cc12141c18a4e07023b8c01101151d8e3b182ef05ae36d23b1cf3305ba374a16cce291b0e0b6472247538ea61d8c72b83e11a291d8e1ee83df1a391d4e68b8e5307d23992325c64b0e7320ac21b46f983a206c2279c6f109e51abe0288b008d07034441a464584c6) (ReplayFast.packedGroup 6 0x2a745e6c461072a0f0a5dcc28b215a080204bc7e31566025c1004b419c3e2a9e1788a4f1e1d158e05d828b0ac61fcc553808316c618e424385990c822d025b1c5b50b760ccc2468ff50c66088c545861b087e2362553c339065e323432e82ff0a191fce134892e8ac702ec3f985b50b760a2c04190cf173a437c36885630c360e144f0929320ce18e49618b408fe702ec14584a317990e6e70a8f01194e3bec59380530735128e14790cf1fc62e642518e491d9a333c7ca8f8d005a14e43f949218966130449040bb81fe02ea155c2ab1351297e07588a493c3433c92e844720e20a7246cca8b0ce6181a327ca2d0d2e181c54584930a7505fe1c29241046d05ee6868a4f1a7102ee553899f154e070414680bb02fe0d840bd88f510a62aa4092417f954e070414680bb06d207fc32788f510a605fc41bc2ff0249193e1468aa7038202ec0bdc461176102ee00b90cf16c63f8c134821d04360ccc24386630ca202ec1b08aa9037a0dd452f864e8177433c5b1826904360dd41b48837177202ec4f0817b11b120de867846108aa475c41b82369167426c4594bcd91ea2f0a5dcc46f03762ee2553c0170b7616d455386130d421a5434d861b08d2111c5d84bc989b22a925e1c6411dfd0806100890e954f2a9c14686a706c611bc4078bb99772433c47a812497733f8c0de4bb191ea2eb65cd90db1e352e6e5f38d3907c634f2553c455002e0a3434c869f06c60d9c5908aa70ca22e6c4298469175708c4196822c90a71c0413488529737005c86781cb16c62a2c196918b0c0d2a9e14686990b6a16ec19c833304d218cc11182ff154d28d651a8c2b06652df60ed8b7583a606c25b2c269065a1c525b1c93d1fc62d768ee8e1d1e3a094c6574b5b8eae1e9a5a8ca4f1c392d365278e1e82ff23d41b88a8d04621c54009817f117e0b325a5c64b23511df654886f9125a39346fe8e4f0efa1bfc4dd490d99ba0f047d94417882e24325a0cf95199e39242fa8f86967715042744997927a4bec4cb48e991d211ba588cddb149e36324b9c97325e52b4606d8ad090a732cc429405f80be101a52ec083036e04cc52e4b0d89260e82583cfd11f5e0efc6774b018786304444947c7880e036c45f46f9949e1be454843858d860e121a5c34b0f8d1be652786f893cb344c5278d54867f1b0419f49c7938e31a21d0c3a10c6125ee2348a8a848b09144bd82f513c909161228d5a9127224c79741a589120ce20cdc1a5033607a22edc697104a210c2ed485390a624f255fc8c1157e293c17782f11bbd2bd62ad882495e713b43bf4637905a18da048cdd919fe02446cd4aeb842e293c57a4abf9182293c1c840ab8156051a1f5ca8d165a0faa55dcfa907b63592553c60715150c762a9831c953b020c2dd8a9b8ce61aa2548ce451e5a0b7c7c24603a316401430191b2945b020c2dd8a2c946f210418a4a2d8d521b2c5a54a27900e14f429c8fb2942b22f421489e6941b0b5c1788cbf04a63d324face4b149e3e02398cfb11af20f7c7e4401980321cc24bdccfd07be37324b5c2c7253e1dd2496c80715e52446309869510862a2a474c1bb027d00d601a8d18912725ac8ba4019803239dc16b8f4a91231b2436886d310590f0e51383c31ce20bcc6c646e3a45e08da257ceb112f5025604a8b3b1f460ee47d943eb93da12ba123c5fd145a0faa001c00303d2091c06d80248adf2d0407780f11895106e0ed84068143028449643eb8bfa27d21c9c393193e31fa1c9c3af077a32021bbc1150add09d6387888e82fb106c1c983ea828309940a0848b064e09d206fc17d0756004c06f88bf0ea909d66478011127a235c446842300e233120a0c011002e2a44378814104da16dc2d98b6104ea0c640b585fb12b109d65488141122216cc00880170de216dc5b0826d0bd625642e68a150bf622441458fda847b1b8c13a837682832a4411e837302d60e0431581410bce13ce3788011002e13cc2b7423d952216340088893063208f2449ca910b1a224c18c88e905162832474ca910b1a0c64449828b1911224e54886590b1a1bc400880170632179c4498c8f146e3fa42d289dd051223a251bc58d002200742d9830d085a3fe2449c5e70b0e160400880171dd2224c326893509e6440a11ec23d06ea2d6c51b801d14922232506c70f002228344464a93875e338a548cc131522227c548826d122224f2449ceeb11263292548c5e90bce004464782650dce24f421690c2942b244413680110e1e2232506ca0d15220f9450a4a91989208fc69148e9a1ce0bec34680a911d12a165d5893c852b0a5443f4893877a3bc227bc4bf09ed106e7b1841b198110b6211841f11250c8e7d08323085a2bfa051c0a303d127364758329139921d60988197000600920f8c1f703e221d20cac66d0329186e309861b0a6129ce0b58318803b007449e4a4980e2235a51fccc905ea318a074c5cf01d128c651882eb05aa31e2518ccbf05a2322a517cf251c720b7c7b24a2d850214c2514c13110c1285e2e785de942b331411f8e96941b3bac660823f1d290c6618c892680c301840be4891912228a444943a5a4ba0e924c6c98d1e5109ae20380df21d5093e1358c8f049e31d2387d07d0e1e3bc2501c6db0a610c4e3198312874b39fc1d28a0d0aca0c4a4a8c88f084e25424ffc0ed111d27d689585308c6f)) (q (ReplayFast.packedGroup 6 0x12144de861f0c851cae583890d07760ef467a451381f6122c0d280fb012e244c12881570dde16d42dd86a5002e0ccc477851304d1190e46e8a23137a04f423b87b10f5a1cac3f58e070c86335c46942db866616d42dd83730c660d9416d44eda19e20da0d2c0fb012e1a940d283a7091243820d2c1a5074f436406e80e1074d0b5e22390fb0e2903ee04b80fb0cba13b442740fb9162025c42786a5122603ec00b825105ae02fc06381a704d21e14177921d10ea23da16bc0171162025c4898251051a025c4898157109e1a9414481a704d20bc416b8ff516c6487437b8c01249223166a483e51e7522c604b88c50512244c3c291dd24964384458888d01d627f467644ed8f0a248a07dc097122603ec46284ed04a2025c42986a492472c1c17881a691ef376c6f783bf18d913b604b80fb118a244c276884e918b433c352883793c2497428a90be8eaf03ac6b040fb812e1e1442781a701f619741788b0681f7025c489884f01f613b600b818f1242094207dc097109e09e413d80970f0a0a2400b80fb16c6105a07dc91323ba09a452a88b1128e15c44724097812e199407d8188889b376c17a8fae81f7025c5c280970cca03ec27686ef012e23442a0858f0ab611348f0451b921e12ec4d2444d96e2209207dc0970cca03ec144809704be08cc27686ef0a82163c468855b053e23d441b877f104a19d490c851a81f7025c27686ef0a8211340fe905b118a4cac07d80d111ee1a643ab48f78a82020c90185e50cee2bca226c09709da1bbc2da8541002e113434c866511a222de4778332889b025c146801704be13b42a086650b1e2344290855b0ffe23d41668bad089a02a427d47ff8dde0dd43ff882510f3074c27f44ed812e13b42358665106121d60d08874906f02b410b8a4f059d196e11f823519090626418846a830f061c0c48d0283cf020c1ce80a903cd13b62768b85012d13b604b825f09da20dc43c828b0106196c8d3855d0ab64a4c9868727109122062a086618d2a1a6c3bf465b8cb619842c28a9c90f303fc2764837812e13b42a086970d3a2dc43abc6650efd13b604b875706e219dc41b8597130213b241bc75706c6025c12f88790cb6109441b8279224e0a7243cc0970eae19dc1b183710a8210943bf869b224620de47a8eff0fe73c7c1788e1c8eaf025c5c280170b6a025c2a084250eae0dcc196863311a2469c5c083650a422c023abd20f012d1ca6525839c8a5b1ca421789e711ee14b44914729910222f429688788e2b1d5c14e46f988ae2df426d44259fc210a421288b68ce327843e445af8b6a020c2dd848d1122419c516456f9a060f7c6f3451d9ffe0a32170c2e11e61143678d8d7101d633aa16dc82514590a5600d88be812f025c2b7829505b607042459074894723d441b42db852a0a2c07f87f3012e16bc14a828b012e08cc50688f509163fd4092851d18fa11841f48b4c852b0a5416d892e852b0b6c134418f831e0a5216dc2db0ade14a4107810b09450b6e338856f012e143416d81fd151a431a16dc50d0ce20cbc17f825105b624f2286c6710ade025c119850d03fa03fc0628a8d25f6040c39480d704622e6417f813f1522118437c8ad68a1b19c4107810b0ade025c4ed81fb14520a2454688f502d2047417f81730e2905a60b491030a1928a604b89db0ce20a34584921711ea0b324edc2330ce215bc4dac8f5132f4bec02048c583fa26d2338ca0d0b5e025a27dc4fb118915be04b856f0b5f122c19c42ab927a0aac452456f812e15bc14586a7132e16bc134456f812e1bbc2da80830ade09a451489db21d209a43778a9f23c22a743548ab3251e088c338813e953f43a4134820f02161bbc27e869708c211a4554832d16ca2a7c8ab87e295533fd409f4a2984d2283604b85af843616ba4cbc0ff176115be2b78083012e1bbc2da8269132e276e34a84690c35265e37780ff11ea16bc11182ff153a118409245af89160cca2b7c3750b6a16ec134828d04361344199417f851203fa04bc097051203fc0bf44d18412087c14c8ae482ff025c144828702fe15bc49e84d10e010b6e2868a0d1c220b6c711456f82fe025c144828704d213462b788f50b4a070499682cd015216bc17f900509a115be47a8289175a0b34266921682ff025c144828704f215bc5148997012e0dd42d28289050e08242dd8a130cba24bc14c89db104a15a48d6817e9453265c04b827906ea0a241438269043e0a644ed856fa2062f0c2b788a493b7169410485bb15c9265e870833892432d8c134485384d20cb490d4707826628a231bc707084a276a05dc3650c6d025e05d828b0106025c0628853041e248408584a3058615e486788f509a1248684680c50516020c1618b630cba15e486788f5023a04922bccfe307850b0e107810b026215e208ec2ff1719025e05d828b012e04741348996823b025c0e08a8d01760a2c041820f0216128c49082c3027e0bfc58f8aa9002a047411883530d96437a490d2fb0086118491d889300320f8c548456380864a2c91d81130699128e0e08a8d16950b0e97d8a8d0fc6128c11688f50466010204bc7f30ac602ec5dc82c305fe025c5c69157211d0b0e145808316c6197485682c3124204fa5b1cb6306712486145928b08c211542338113003202344904bb98516433c5dc8ff505fe1974331832f043e) (ReplayFast.packedGroup 6 0x1164114844b0ae21a5405d444b90f22b220e3c07b01a6097403280170b6a16ec3c281c714260cb432e844b09de085c61083b117e1112e375879900ba40cc042800d007e112c22c857106c60b145e345718f6a1aa222cc5b50b7621d2225c5bb0b6a005c1ba844a838f034c12e8799002e16d424681c70c622a2c316843f0892120c679802503c600fc412861b08dd071e3cc801700ba15c481986c70c5208a205dcadd0175019622c848b0af201ec069807f0102116412e86eb00ca071c365865d0bb60a2c05e80f901ee1aa42308777027d176e2ed845900f601942bc80d3065a09740e3865d0d124a7c31b87ad0d4e0d8c1638237037a11544e347ad912640141e146898af201ec22c80d30b7616d441e8a1300ca09740e3865d0bb62b4c03f80810fca1754249815f03861a9c243846f2532299432081bc8bb7116403d80650af2034c41e825d038e19742dd85b5142602041198b9d01aa1a242eb8287051242240e18abe838f16ec2da883d142614ec5728615243e03140e345798af2122c22c45af850e1a9c43c829c8af301ec069823308b218e403284250af223d47848f1d1e22387466992008af3116403d80d304ba1e642dd85b5002e284c375806506ea46b452a865d09de15e414488368af315e435382368af31b2c35484610af113be29d893488b301ec27786d101a609742d7803d0516020c22c80bd01f203dc03f87ac88b30a2403d8ac1106e23d4874842508b116be03d80d304ba13bc36186d100ca176c04083330a1e07f4995818b262a429c08084ff264a034442e86a7057a480a287c48d02922c144fd850f0b5e0d8c40745db80f613bc0328799116e221c47a85da910f019427788b700f61e642f6888709fa08da443c06509de221c45bc07b002e034c12e85bb084a123422c815710aa3af41994837807a034c819825d002a1c520c5c0d508ea0974040807f173a0ccc13d8a7682bf1b2c2ea828d03ce100c0c5815f15a113be03d84ef0dde019441b883d0c5120de069825d0dde020c16d46298b6a16ec34c88b689df019403d848d01a6097431884ef00fe20f42b1ca8b0c5a112421f8849214e120a277c07b091a16d400b84251516186c22c862d087e158c4128cf3232a11ba22cc0d308b23c220e1c5bb08aa48ec46c408d802e2acc0e14065811a122c032408d80f6019404684ef18de121c4ad44ef80f600e441b808d00f6019431486eb0c7208cc040832d0cba13bc458c10b042e2dbc5738b7319a626ea41bc08d00f6019431486eb05660204196865d09de190e367921f015a0a2c2f98461120513be2da85bb0f622e041be86770cea1dd427780c501f203dc21d813e89df08dc90b828c811b01ec02e808d195231bc2ec88f50c85023603d842500ba16d42dd808d16ce1ec478d90331735023603d80650c520174159856311ea09745c09181010a197401f857880cb01ec0468065007220dc0fe807b158a13bc6548c6f12b6220604d833290eb1a9c11487b0906f01ec02e87990fd740cc2edc2cd175a132445f406580f600e42ed808d00f601742da85bb00ca1b44637856112b60ccc0a49325012f232c16640658bb601ec040825d011a01742da85bb0fd602b414580bd01f203dc04188390cfe0194350809716e62d7c1788ae68fd716d42dd921f175a1ec63538083012d176e046807b00ba176c6378643a0660b322edc42516ce176a22cc23316a1023603d85b50b760acc12e808d0d62116456284ef8dde0174277828b0d324cac5d744ef8b6a16ec041809701f5116637780170ac623d404b88790545023603d82b304ba1ac4321808d05161a6434f921f06662ba41be408d8102097402e85b50b76020c22c80ad017a212407c80f70cfe0194277809680cb03dc07c805d011a01943d6ca770665023690c89b70119116604185b50b76487c1468097046e123439480a908b222fa321c07b0566097432186b1856632a48c081568c87158c2edc07b0ae3005c02e848d010a11fc23c803f104a11bc2b2c69b1221158e1ba88f488970a8c52a82370d2e1a744168bb6863f120424640978d2e1a744168843168501ee04b866500f603fc04b85410a260a2c0418b71252620c42c788d108d615742ad8825261a212439380fb8dde478204bc07b01fe0a2c04b884f034e03ec32e82f10e5503ee04b807b01fe0a24352828b109e03145b8831708962a345b681fd091a11fc23c831f01f611bc2b1841681f7136c5bd897301f5112e04b807b01fe0a2435284ed0b6a112c5b8929322ae07f43778b6d0a9e47842b285da889703fc19c828b010624820e3c0ad0be6041c945811711b101de0168076834b13b490d40fb8d624bcc0e392b10ae2112a03dc07b0cca025c03d854101f620c42c788d10aba156c0d28b8108d5144e12f84e880f703ec143809712261a94276807b10a6094203dc09701f60a1c35284ed1226094404b80fb050e1a942768913062e09a40ab820f243648741838b810c86062437b807b0e55062646e860b116503ee07d86650a26062407d451381f6025c289866521d21bbc2a0858f0a42157457e81a511021dfc33b931108422c020d2c217034a0ebc1de8a3c8a2703ec33280fb012e1e142a0858f0aba2bf409681a511020bc48aa41a5842e48a452140fb812e0c5c07d81a512261a94128851310a6190e352838f11ba))) (q (q (ReplayFast.packedGroup 6 0x26ba092c83d06d2429c18b833317d2188442e82a1135d044e04b807b00ca044c84480d1026214a441c4113812e02ec1458ad3050e01ec040807300ca0da409a923b06aa006c60186cb140e0f3c067c461046d02ee039834f010601ec04b808101760314844885d02622df205dc08300f6025c03f8081012201940678113027e0b040e080ba82270cb41b98083010204d491d818b0036044c0e3888b2405033e12e831706664bec067848b11d212c44d388e31352243c0f590c0819f18e40418081046648ec575818b0efa279204bc09100f60c5412e823300e6019409282f7065a056447a809705160a540bd80cf1c2e3a040198aef0419033e52780cf1259056639181890e81025e03d806500e602440ac81250f320d1400b823311ea063c04b803d051240cc4208057038207340b481fb0c320b2a0c7c799065a005c119803f232a210402b8041220618640fd845512510566119818e824b024403d807300ca01ac18b827703360d840ac88f5036623d41a282c5024906ce11981b3066618e4458419b80e6066c1a7c44b1151066e13b809100f601940cd834503820b2409f4097812e07320cdc8f504660ccc31c88b100821fcc0cd8a1484ef024403d807300ca01ac18b827702b31c8c24c87410fba288c17a818905be056439084870ed645f44de4277981a23d44aa8317066614b4122c48b134d063e4da88a9031e1c8a0dec2770e5a1c7c43592010faa1f5c38c874d026e336c417419b846646540d9805900ae01040cd8aa70d0e2d020d9d19501a7068c0cc85f0812301ec12e80d3050e2e7414e8057232a074c0ed828b00e602441b081b301b20cb41a282c5230211640de40d987220cca048c06501a60da419d807b04ba0a1c5ce829d00ae465406c828b062a08cc039824509321d0441a820d0e8a1c0c52a82f513260d3c048424580f609740698287053a2e7402b80d905160a3c18a823300e602140138a55118208343a2874b244e0912069c07b04ba034c01e82890e2a2e741a240d380f609748c0807300ca0a3413d827901a643c41fb832d068a0b14449845989163f8a225c49905e21d021fbc25d068a0ccc1c88ffd1fee0a8c368932503820b2a1c8c4d50929034e12e918108ea034c50090a701aa0a8441c86d1082e22a4393832d179a23a48c586371125034e606825d2302105c7ff80d2869f0eec4bc4345801a445218aca27100e396c29a8e58848b1d3c1a7824504263e72160c0ad01f203dc42485f30231071e0888131038d0a5670c8a4f1e090916381874f020a3b441098e7a84530a7c151828916f906c6181834506f9057e568840681a709141c8407380ca01cc2cf932d00e6057c032807b0452121c65487e501a6158466f9211045231bc36586d103620a5407c8880852b4cac56992d083631f940698081038d062e05e8b2a82bf01cc2cf8065265a01ec02e8085007e0034819807319521764637806501a607041668157065a0b240af407380ca01cc0c5807a80e701ec039805d00ca2a3424383aa80e701ec039806503620a541608a8d155d0b060fe888101a50a5603d806500e606c4240847908fe01ec069808100ba2a341d487e5024e0ccc37b81c706e60df423784a509b5057e5e388f480e701ec02e8085007e00340698065151a07041d580730cba0cb424482c9178e057a039c07b00ba019454683ab08fe034c12e83a92302337c90881c1010a00fc00691a908e212141198295039a1e1478f8da71e12387478c8073026d0a5647a87850dee0ccc1b9831519960f0a0e6c42512a9070e1b882c4837709ec38a41b1951a2d0a0c5c05d151a07041d584872351057e21281bc81770a34499813e812f480c4da817303f606c2032c0650176025c0c5865d09321d040af80fb0d4e070a0afc07b01a6062c032809701760b0424c865d0e820b7c196815f039a0a5442c86a706c606ec8c5846e852b1d040e1c2f11151057e069832d0cba01fc040825d0b761b0c36887e501ae175420181c302be0a2c05e80f90e0a020c1c28777093a193a0afc5bb02be1a9c1b183f7058a465c14a415f8bb2020c0af418b812e02ec03d80d304ba0b0436180650666143c0fe818b0e45025e05d807b058216d42dd8229090e034c03f8561045231bc12e86b10666025c4fd418b8da2062c0ab42c1858201ec06980bb0102097432e86510b76112c2b584ef03ca487c84480ad0be6070e0e1802114f9112e160865d0176190c03d80d304ba19445bf8b810cee19d4243895b0e520b6e90c828c858302ec05980bb00f6034c03f825d091a0b043188563041614aa160c0bb158a01ec246848108f211fc069807f010216d42dd87b11702020c2b2846f14ba071e199923b264902ee0e3848b017508a62b08b428177071c05d807b01a6005c032822905821c8c4338156858301ec03280bb038e08a436180d304ba1c8c0ab85af0d961b0c44d422981a609743cc805d0d621faa0e3c0bb00f6034c12e80650f0a071c196865d045212643a082f505e20b7c4c988a910b200fc1b3923a84531b4400b85bb00ba15840429211001a00fc46c82c506c60f0a0e3c6d10f32005c2dd848d038e1c8c24c815710aa219c21f84490e8233cc012803f12d9071e02e8c6f0d6240cc16040bb838e122c0e386ef00f6034c12e80170c520b6c3778799002e16d42dd805d2066) (ReplayFast.packedGroup 6 0x11162ec87d3242e1e9a1fcd0cb0d250fce32d905087d701fc01c43cb807203fa081c03902050e56539832681eb20d44264021807202043b5858b20260082059c53d0a7e3d92010c76b0072098c1e580b307d603d401c826304c202cc3b5802107960fac90f858b0b0a00441ca83f3173a17942778c1d08d50fce14382f687d7487c2c286470ca61ce42b683f887971dac32c8021007202cc131828b00220e5417b40218ed619643b580210dae1112010c03904c602043b583cb0042161407c913f00fe03d401240218072035c03f83cb01f2006c05683f30ed602042c5802107d61116503848714390fae3688777103d0f2e06b80390ed6162c03f801115a6487c1e5801b004216ac2498487088a061c36186d10b4e4a641f545ab80721dac90f83cb0042006c09385ab0a4e208c33c83d28b57487c09388990b56208a1e5c76b0072098c2c280b30ada0fe441c83cb01ae04040fc80110c82202435d813887f320f439a88511036261420140f587f203d23b5cb29002220c4059803904c2098c2a091a711a216f42ad855d140e0e546098ba51ebe2e04412851d1ee60f747b640b381660044235848b10611d8e008888c8e63150457b405fa436017c118472d8b7201ca2b8c30f0aa2154c2b88eb28e4301748ca436d86da260a38fc6c114e1186630c8cbb1e8e0efc79b471d8aba1d7a37ec01100e517160fe85c48d630b2c407800d240a11ba344c011083201ca343c54900e515862b087f08cff19fc1e08ca28cff3f041db8cf48cfb33bc7e883b91f79164e00492048aef00441ca437b86f6014c37e44338b2e164c21985411302242c50988248ae715cc2bb893c8cb7196c649467383b64c8c937464f8a2e2032321c84307550c3e398886f061d0e4e35083928c6f1f243524613825a18dc30982eb14620b441de8f3a8c2743d430982df075e3c9a31bd159131918c61038067004918be05383d08c53020c33989028c430c0c24146198c3232f41dd8cb88c330f041de8f388c2728646604075912a01d22fac17d0d5a0bac04a44098ec628e42044573846615dc2b945db8bb607cc456437797960dda2edc59f11d5172610d91808b5f325454483e314fd12ce25f84b28b3f07dc5e045799fea181a0e1c1c3144115c648483dd07d234a21d6c3ad0bd5104e20988e48ad73d9416f8f248acb317470e45638b721a8c03d4555910a12fc444453588d208c2296ce1d1dfe0bbc6d344b38966272228ed04d0a3914ae30383208a1f0d34576867c8a1b143c46384b9119d0b866e882e11f3503be26d8c1f10bd02ee28680ef0175143e25f84b31191142e50988e689df16d457244d7844e05aa209c4131575062e15e818a89ab40041b744c98c261a5434d897a89773ee46758e6d0bea3f32252c2b718223c8a1c9c5b50d3a247a139c1dd04e504b61c9812c8947450c15b408d8fc6023222cc6ef1135112e01088ec874317541d0444188ea1722212c20b13f1100e00b801110ad0fde00b801110c90fce010867e879f081c59c439b81022da21c8c20716790d3e1058b3e84e7073c139434b856e48ec7914337979e46ca055c1d903c202aa0c1c13302620092089c113030503be07880ef18a507c60fa81f0860f1bbc264871c814729ec05188be85cf1484317929485cb429419b42b7856e0b0616082e515723612172c2e705ca364a15bc95f056e390c1798d8286071b0444842ff939a109c7dd42f785ee2be417382eb1c910bde57c89951c790b0617482e305d63752153cc0f1f590a5646e83291445066e08c82c4831f066c0c7891c84ef152410cc38d179107360f286d70ea906f61dc8fb88313374472582f51f35061e3aa84030baa0eaa03dc07b0916062203dc07300f606240c381bd00e6152498e85bd024a16840e641bd84a20cb42a48a8d23f2404c3328bfc830f0dd4039807b031215246f0931d162501ee0c4848b00e61524809800d037a01ec1b18189024a061c4aa8251065a15520c3c12500e61524809800d0016062400b85b5142647e40de86990d4e0d8c1b386eb050e01ec86781cb245e14c424b81870886199422891dd11b20b14196834a839b2d9c5bf41c784320da20dec189091601ec0e341b3865a09a414c92c8831306242cb8073031201ec00b854904be335480988310b1e2344005846b0a4215742ad845d036606f42b886ef038f04941e141bd8d3e18a20d9c8d10a9230b43ff875e8313062419c419b897613144e4418b9fe600920c4c189241201ca0c4c18900f6097419982ff0316128c2428599247d062e1998307041e042c00b80730a922d8c0c5418f897224520c5c2a70b7906260398333043648220c3cfe312a905a678f82f51c3905663778673113504963c284248227061c26b40d99372274a05dccb101da350204bc21d10c102461f9839a80f71194039c07b0c8a019603d803900ca267c03d80970102024403980bb05160a1c90f8ad30226049484483610fca2fac0ac80d9065a198c4b58bc682b3060490f80e5046620f442e81590c720cb40de850b12ae0b1a0accad317d60ccc26a8440824b044c04b80bb05160a1c03d808101220974039806506d2049439184990e82056424582f50c82264a0acd0a715a6487c199815717d218841aa820b060621741be82a10ded049603280bb050e0a2c03d80970102097418b81250916)) (q (ReplayFast.packedGroup 6 0x5b446741f1883e07c44b088bc88b32efc2f98c95042d0ebe2f38011002e150429885e908ca123454081df07a608da170c7a9177d0b6e90b82da82b316e42f385e909fe075488f81cf02b21e240c7c5e90022005c3d941598bd2004400b87b3031e06c424285e909fe07540e7911f0b0615042f38011002e1d0c34685fd02b2105c1d7846505c10ebe2c18233177e3e044fa8b21075e0eac7c4418f8022005c2c685e909fe07543bf86c90f5a11640e7911f0f66410c0c744598b5611623d6c5e909fe07540e7911f0bce004400b85b90f661e26143868d182a0da23bfc5e909fe07542f3837d0a82004400b858313da291488f818e83bf27b40ef90428ecf40ac1a78e7e836316e40d8461d8bce0c6480f90008363306c2f385e90362196430e41b19f9e125c3b38c1b1cda0b7c17582f11e8a3dcc7c98115182206c4164476798361d0c3468fcf1e8a0b7c73644438a42410c5a384428a57151c0338569075611fc1d4921d040e195441585310bee17ec24d85d9129d0c460f0831117a1051e0a3862087732464872887e80330ee41b98333091600621dcc28b08ce0dc41b984a2803311840568465020e119c167801916e60b7c5ab40198516119c1dc8465015a041c00c43b98d8e119c36786a907720dd42958767139e0314604476786ea0ee436384670d9e1aa429584bf0982031448e452b91fe12fc45943b98022119c085820f0d9e1b4c1dc876716a609a48ca805d08aa14aa3b3c3b908ce042c10791f708ca191c0a043b98772042c10783730ed6119461781408773160c008801708ce1b3c36980ad19aa276408384550c0d0aa61dc825905520dea39cd0330cc3016c32345ab8a8e16ac330410381aa040a396c6f52191180e0b9860306991c4e1d391ac81e7293c63d8e3b01e6390a376ccc905be32da357c4d90b7915fe1e089fe8afb453c3f445578b3246b402f40df81be10c63e38c6884530a1c114423b8bd21504008801709ba1b6c4f7859480cb17942af824e8097092c98340378b2e42ac0a0402d9c6a012c7488f49006e3d3411d855300ca32fc01683c10861019601b804b00ca191a218cee7046b25a45504037806e08d407284310eb23cea218ce3500963a447a48431197e0ef429f87f8806f00dc7a48043008e231211ac0370aae08d479d455788ca00da218c431006e008411acf4907c60f5c1f28f4b1e8615fc6a440379dce00dc7a4804b1d2238d411a8f3b0a7e1abc1f28cbf1a9200845054235806e2ca411a8f430a8a3d2486683db1a9108d62a28b93219a03fc00b8500806f38d46db80371e92012c7488f3f0aae015477382350afa3cec5948cbf01e20edc03c813f0e1a1d3c53482871d8d15f61d78a4e8a2703c43bf40778aa620443a386ff0e8a1d3c29f8235077e48dc2be87f8809738d4773804b1e9a01dc79d8f4907762822129c7c902a30a24276407780ee3b9c9038cbf01d61bb203bc1511a9201dc65f806505163c8a0a8c077197e481c39c407780963d34129806b00ee012c1378689114901de71a804b1e9a3b9c4e28f3f00ce15a41d58b270e921d9412687c9200e0a3c2768635056217742d280770ad2012c7a68207077e3cec2a48de10b8e236203bce351dce012c5878f4c80971eb465f87891a923b9c71a824b00961d9c3968f3b0a8a03ac3ac838d001236dc1748f2b04be144c87585dd051e0ac2025c72d1e76151477387891a921eb465f80eb1c6a092c38987b11e7e014c03b84651b6e054402547b18e5a3cec3c48d49040e2e4c7a483db0a023d0a396c7890e5a35223c4c28b027e1e2465f87ad84c200e23c4c4651e763d2471a8ee704960ef4527425387823d22026c53904a62c9c1dc804c8eff0edc983404b80963caa3bec66521611dde2cc902b03491dae010808a8e733cec396c3e51e9110c65948f3a80cb019404587f71c6a09747a684311dce3a443eb874d10222ccc79d86ed99aa3522032d20700420044032443188623a442f8c25d007110c6773824d0a72154c7a48aa117fe0eec79f84311e7509ce5908057001209cc0d085f086bf0d7c4804365905a190a13bc80f160a2492044cc4512ce0222090c083159604820dac6ed06ca06d42dc827700d2019495a86ed0b720d940da827700d21cb401f8bc88e5b019455a46ed86ca06d41b38083018a23e41fa4365807206d62dc827700d201942da85bb06ce020c87481b5024a0d9406380bf051209bc376878906323bc444f82aa8ddb19c426c86a506560aac77846298e1e229226cc6eb138624121b2d0e90b7206d413b806900ca0d9c26c8aa5024a086623382f6836b031407f406980d216e41b3808321d216ec2da82190d421a6c34a8629024a09dc39686ed234e23443bf855b03960d940ef81d506e2042c5d281b5184a2d9c5c582f90fb91bb630788988c5303140108ff716d5086610c80c50b23008407f42198b720d9c874812504ee1cb417b40698b720d9c874821900d203142dd872d05124aa409284e9053e094477f8ef105c63872034c5410b720d9c26c8bc91fee3ff409981310dda008452e801300d2164482486288ddb0d9c10c85b921d21bb430b872d024a0bda376c5b90b2d08668658545043109de66a82768cf30044855865b81160502329c5452155191e13380388bcb08cc2d8c03904b516ae37685430d2a16c42f38add1405) (q (ReplayFast.packedGroup 6 0x16ec34e869711de1a9c144802108ba00e4040807f00e60b041c9846902ae079c16643038512487c2dd82890b4a0824269845d00e602ac412833b05124a1407f82c1007201fc96440ab860602aa19dc5910725047e143833b01aa0dd40fc820905122dac13d8039107210e408f433b8b4a0294144828707e905fe2d2854702fe16f2183d1c302a905fe2d282090c361a6c34a817f004211a490382c180e6191a15dc493024d094e35d8424847f3354039423998e20eec63341cd934e10bc4d441599b920eec6e940e38dde209427f4079810e09b2025cdf1039a012c0398dc71bbe0f94684828b0581012e071804b047e056486581cd1be203fc3c2404b847e05646398d9300f215148098009039a012c0298de50aba0eac076c4870b1d01e611f815918e615140e68233047213a46cb404b847e056463990cb1a1203b42a29013001a364c7ea81cd00f21c3438887030e2e012c281850704a636740478205210202e415d833b06b200b41658dd503821a9c4d384c11be9094e0e68287056e1a2403d404b847e0564639804b1b5103b60768df081c708fc2a290130016432c68481cd15b211742458df50b1e4a142ad8a8d17020c1c45f80e2847f08fc9038c72847f36a411f8cd51a1108fe6fb80eb015a01ac0e68df101fe0f042f088b8839b36a41298233039a31cc11f825904aa365c6fb8dc70abe1df2129c3431a1233546ef82531be10d0e0e68343068e0d960018268868f07346398da901d61d8a1a1c3430b6e004400b8ad91b260d1c6fb855f0bd2179c85589d90d1a199401682d11b8d0d1e0e68c73002215fc6f84343839a31cc6d48011000637dc52f83c11be107369038ddf00220e241a18de500ba07348198d088687364c6ef81591bee17746d48341807614e41269233226223ca129c25307ca3422129c5b30b6e0d042ee83f700220a246c98da904a62c8c6394253807636a41a08159007a37dc12682350a9a15442a983d70a6237946cb8de904a6069404f825d0d550d061de83bb18e605646fb41df846600e20accd9300722ca46ef8da904c2365c40887450e9e1c0c1198021002e2b6400181df1a120a246ce8291042604146f28de918de15742d1815883bf2ca46ef81cd87ca37c20cfc3fd033a1f320acc5410e6216f2071c3e11bd1036e168802c81931504468858f15ea2a32044c159240e000c008846108be02242458fdd0b9a2af45e2408982b200440018a0f089e022450885eb0dea12346798085066609744fd84950902036c091845f08c2481c2dc80c91fd20a345d9834303d2038c1fe88c1031e11342b782f512b9063e211841f115903260ac828705121bd437886c3240e09740018a0f104216e40088461089e117c246833302924c94064818f116a1be423e418f833e063c7bf8f8d07be355a0cfc56f1bb5032614385b30022005c28e8729074203220c7c2ef05e639c2044c159240e097400180db141e16e400880610e46198c37a872100ba117c199808520660c7c992818f050e02220c7c011051a3fa45d9834303d2038c1fe82cc82b3000c507882108ba1a94227845f04d2004400b85690b3227642438578824740cc560805700b2067206dc6c701b5037e00185ea81b71b5c2f540ab94261232030c5eb0b9a10aa001c00300c200442f480170f66117c230828b0bce02b422e85f30bd202aa001c06108c2179c2f481590006063c3a180ab8d1a04fa001c011002e17a43d9858d00c21504008801708ba149c0018341015618cc43840ab82b2000c03086a7033e0d1c26e400380c21a9c2f381590bd21a34300858d0a820a1c00880170b06117406d80df0c5a02ac66f8123039a012400181a909fa2c0a0e6ccdf0fee4c9443640ab8c02005c3c98b05015601243fb886c82db314466c83df19c9037e2c18011002e25fc2c683690d26123206dc541050e1a34353897f01b6037c267836881df131c24640db8d1a1d0c300862d09362ed483089f107fe002c00d80db19be000c06684fd01dd0566030845d0be6085c2c68233002205643fb809982160dc41ba83e510e62c2c5b38a43073a014404c415986e64004873409992722d3a030c0610036004c00581590b1a160c2a085e70bd2004400b90130b721ecc430816d03be22d404c80db02be1d541d591ff015218b41468bcb039a0dcc0ea86cf06d20b1456d82e188ce181a0e6c0130756004434681cc83bf004400b85e90bce160c2c6815900c2004c00d800b10c205b43d98541202606c40ef82170b5e0fa40f8c0190be5077e346800b2026004424681cd8f3227ec199814082db15048df82310ece12320a3c66b096a2582030c1590b1a160c2a085e70bd2004400b85b30f6605b474483d300c20734004901305c211542468a81028e33cc92e814106660dcc34689fa839b0ea40c182e119aa11444b18621091901862f385e90022005c31181cd0eaa018423c83a30e86076c0e98183149905b62f48011002e1ecc2f3816d19aa43fc22c416d8bd2004400b87b30b66179c0ac858d0b0605b41d7845882db16cc2a085e70bd2004400b8451202600240b686c90da60d940ef8443083612aa0efc5b30bce16e40088c0b07a606c420088b482db15048fc85b30bce16e42f48011002e2f2c0ef8c0b07a606c405d88b50c4607343e98061105a480c334835703e2221446388cd10f6) (ReplayFast.packedGroup 6 0x26400c821714da0f945dd4099815a07c200cc2a900320af42f980ad0602085c1ef810b06e60dd42a08099060e032c3ee82f91752412c5d140cb815a0c0410b810b041e1b5c0f2814100060acc0658873080e48ba04cc21707ca042c1078073000600e41f98098860f17cc10b83e517162b7c09c42a9803217cc10b81b187ca2d9a00cc2bd0032085c0d884b10b5d06c60d88b530032085c18383e5068e0aa416f8c2685530aa458a434796a60aa45c7430794ce296416f8a948603008482d42a986e219ba0d8c21708da0aa4180854307ca206435181b116590c0610b83e905510af610b8301057a0fa42308c3486032c6c56a8301187e2b7c16e8b9086032c6c17a8ad4857b07c454742a983e2220a140c0110cb509fe2af89b084e7081c42285cf05ce204a123c021010908160288204817303ac05c4239911e10444a6420991ee21f447b83c1047107d60d9919483db006459541c58206431a0d9c01904e5064e29b88f2831b081c26440f5871203d20c3c59f0bb5059e2db868681430044050409196aa02420b2c0931469058e103830082c306cc1374155804229d2094c37509a10426429826e81f7020c12340d786ea230a05bc0df0dcd02c61048796803b02dc4d280b101f600744718011135225c464680b5015a031448781ed02ce146c0f5818d0e5e1e543b689a10e0a04242e2807f01ae055c6378489030d042605a80bd117e101205bc01d016203ec25680b5018a238c48781ed015a00444d489ad0dc247144c880a116f502c607d801d11c600444d489a7016226b40da890f016e19d4084820103d613343ce92152635042600e8011016e03ec5bd828104fe28ec646883d016226b40da890f11c6269c32084c102120afc15e8839016a02b4424870b044226ac44c82688213133457040b7803a004405889ad036a243c4d28167134e12dc4d486e9016e08040f586410e7d02de00e8011016226b40da81eb121e26940b389a7096e238c0fa89a90dd225c432085f90ffa1eec0568795252e268406b8101039e028484740b1803a03ec05880c5016902c600e88e30022269c48793031356130c0f5868525f607d44d486e912e2170c3208afb097a1cfc5c3906b0f7e02dc05881c502c21acc09440fb803a004407d8367135a0d844c8866d13521b84062835712e2170c084932b1342139424589ab17de1a2c3fd848523e2187c4d14109803a004407d8367135a0d844c8866d06ae238c4d3864117b103ee1ab801d11c600444d4890f03da04244d68363132205940aa919d20aa1ef42fc89a709a603ea0aac90f021226b40aa84c1134d055625880fb81f60072084c90f098a007400889a90dc21a14471890f03da0d5c4b885c303d60424348868f17de1acc24589a70c822bec25e873f170e1efc05b80b1038a0584094c7250f5e20ec243830713460aa423b4109803a238c0f68011135225c441d8c8d0466039440088030e4a1f0c39b878d0bf2058c8ce81290326269c0e280ad016e4cac4d0840f1d460dec0aa40b580220284146401d803a23d445280b5142226ac2dc8003135a0424487915f134e08f62139068821302d44d588f50b7226b4452823d134a0de44d3834703ee109c084423d91ea16e44d6801d000602d450888a50cd612e48af89a703ee08f405a88f50b722fba084c1091305051e2659101132102d612288f506be26b400e858d002e205437888a503ee109c25f80b5134a19ac0a384f70c12199c18b832d11c6260c17990c4816b229421381f706be26b439e87bd0f2212fc1d08393121e02d41ae83ed13220f145eb43a1897e19a4340910320d50e4e45288f5084e07dc1af89ad0e7a1eec3ca801d12e24b5c1e29139155a26821bcc48b11ea1bd458c88a5121e02d4262868525f626ac90a81eb03261ccc39b87ef10061c6a1afc5b911e90d1e342801d11ea005c45289a717da0d7c1ab834722061b047f882bf000646a44ec8223084e0c84134872107850d7e4d388a503ee12fc28443478d0a23d400e8a11002e48541a38357220605cc2fe87b2868f22944d381f70d0a26ac1a3884724d90d1e00e88f5002e3a243d943438b9a004445a41ef83da07bc43b42c18cfe19f20f3c1e71ed20edc66341e7876a0f04661417f8b5209b2050c0a11c0a05fc0508289208105fe0f38021014216940bf82991bc20b020bfc17f014200e406a82a30be2086c14382790945079e050817f03cd0cee23f83a683cf03542d282090b760a2413d904115a60f2c01088390b1202ac34489d7091a4a6422288fc814316940bf81e7050e02846f080730317118415b411f86be252a050c0a105120f2a050c28901fe00841a186472226429c5698287023e05fc2d280a114fa1aec91d828306a21b2435f8b3109ea478419d40a1a2260a2407f807f068e079c01083430c8e429c90f828702fe16941048a8d03821064118837903fa478405086c10506062c27a437988f64c941bc86b0868f05fc1a181e7050e0a2407f80210c8e429c1048c05151a106411887a103160e7411b434383ce169434385bc83cf0a240f380fe867f422c13741e7850e079c08f817f0b4a08240108039240e22ec040807f00e60b0419f89d706860a0c35d82b686870cfc104867704fe0d4459b86a9004a0de4377833ba4361c9a181cfef0a62088c16441e7851203fc18182090b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac0a040618b9a168c31785e700221b2c1e684ab1f7e004c82685cf0f961e6422886a5003a2eb2017c061005e151c3788011002e335432c8fdd018217ec96382730501018632e802e808b0cb40e1402f8de2004400b8cd50b6616dc509802f0cce0e1c2c0830d05020c448ae827e805f00442db828b0b720a2466a86f10cca14cc017882109e243242e58061008a2abc92e810900a7079449e40459732199400b80450122440c19b92fa808b2b0461d91b3220500be0088cd50de23f7427890c90b9600bc00e81230d4a337c1d492cd033a1f8a017c6f109e22e647ee90c905163354291802f068601140298fcf05e239b2029c3dd1f8e0bc473140459f5e0bc472a402f9fba0044244911f25ea007456086a4800b001402280b70a86157432c858f00061ada002c0b9000a1f041df802f0f15001605c812f0fc202dc0028052808b01143b04005808a1d8411d80b700ba1e2c941846704ba0014402879b172a2e24408412f8f1e1e2c09782e9000900be29b802f07161e0c3a68b26860f0ec43518307010622821d8c529151a0ec2183c4010d2a0c1a1d8c8a10a86469c2268530808b02dc022805388a61dca022c23b00a6011462680b680a7014c3f3439f8d6e150c32c83978006163a029c053172a0014097c467016d014e3d28787025e0ecc1cf80b700a61f0453c84671545014e02987e0825f1e943c380530fc204bc3d28787073e02dc3cd8a790f8108ee05b845f01720e2411d40b9816e118c3f34029805202e2097c3b1072e04ba226c5a1060d0e7e27284e3073d02de3b480b70a920e3400282f50f1502de3b480b70f1e0bac3c544438b7a0a96326865f06b906462d0826d106102de0c880b704771e043db83e90fcd02de03985b3100a06443b487810fce0f7c3bc80b7093e12743b98a970f561d3415287c1000608ea152cb330f1502de008801709c2137c90b83cd07a6433c2e6800b0036057c29980b70dea231c4f1808905490e5e817839687670ec41cb41918ed20a2c3c582f103210e6602e81f0854b2514152897680a71394271805307660e6221dc3190f420c9a1a5c0530a25030e010801119aa0a2c06280c300e609942af834b234d10e68d38cd500e60a2c06180c5069719641a544339422037a213c41b0aed027606a821b1402027436884268857028486f442780fe020453b441b8142433a200c6a301061002071cb5901c6012c202c2dd0059038e16f8b16810b2cd404240198032038a200c0190b55048e00c81228193006406440d38032034a1fec01917c508ee00c823a87ef006439843f58032190a1f9c0190865066e00c819a86ef00641bb43ed803213ba051c01901450f3e00c84fa878b0064279419d803206721dac019102d0ebe00c8906874300642d3411980320462066c01901990e4e00c87b886fb00643b8430d80320c321bdc01917010de600c864a86eb00645d7437380320f3a1b8c0190a010d9e00c859c86bf00643ba435d803220aa1a9c0190e750d3600c854e86630064198434780321b6a1a0c0190d19046e00c811a866b0064306431d803213aa183c01909cd0c0600c843a85f300641be41e9803207a20f3c1e7174d0a6600c82990b590b5e175804a859f07848a242bd90aa437a159c1fb25850aa6906857a84db0064411426b8d9211ca120c1ed0071025e005801b012d06ee00581ba846b14e418e42178b6616dc2e7847504f243e47f481db043e14c45e585ff12fd083e00c8475102a163437885cf0cce1d0c4ec821f04cd081e00c8b7e803f035423a801e83e340cc14641bb803606ea04bc0970bbd07be2a382070bf60cf429886950d3611a20f2c23300721c020eac5cd235a09aa0d8c4630095067e1d9930882b3075463292071b9205646e883e31b9d05666c281d518ca481c6e48159036200640ea8c650042048a0accda31ba605642f08dce82b3374c0ea8c65240e37246d183411b9606c400c8da303aa31949038dd3049a372401d8dcf02b20f5c11a8dcd0a9a168c5cc8cdf033d07560ea8cd519fa11746e883e71b9d07566e481d50512368c6e783bd07ae37340f1cb9903bb433c00e41d59b9206c667e83e51b9d007e13c87a7053a0874365801f066a0d4a0a9c27905ad042e4508ab6820f09e41a681db0af9040648b88aa81971a9400e40999de23c7c1768da680ab07bc78988d4803300640f281d50132015466a81008133006436381d52441015636b80550d8e037c00c810b041e118c04c807b04cd026636b80550d8e037c00c810b041e078c369854501320994332871d0b1d0266594801880ab0dd402a809904a2032c00c837103aa07742dc92050016480c22e8ed506d1032e66a8018813300e45b8405580aa2aac573809916e62b7c16e8b5681332b9c02a82f51555015623280198032085c04c80ca803302640d880550142006402a837106ea0a1c3cc920280330064085856d041e09a45bc4055842e015416783e51615015602a83730666042c00c8553042e20443a386ff00aa090429b86390af61774039405582a6006408582410ada083c1338107169229ac57882b3052201520a9c317036101560a98055173d06c600c856d0216083c3238107803215b4085820f06ea09b40a0905b04a1032e0d88a608033032c04c8019042e0dc41ba828d073a21ca065c0990196041c5718a588197) (ReplayFast.packedGroup 6 0x4be07187091e4502be80b80af0abe018c117830921d6078409780e2815f157c031822f061243ac80b81e108ce3c8c05782358abe173c4ba412f8a8642ac2a182990c2204bc3d341998332068c0f4417782ee105a102c51f0a2e04c205bc0b722a907761368347026106f68878596832319940018338821f4c740c840fd81fa00440de810f13421044452410f8846043a0dec0fd08ba114400385cd2362101c0ed81bd0792410c0c281db09561b240f08011002e001c4ee875e837b03f400381898c46173421840fd81fa062409240fd99aa114422e800703124b0c9898a070d96174490380fd0956263c1e9418988ba001c0c491e10d86281c0dcc10d1352103c4d0418993ee108c21088ae830b208425384ab03b640ec5a3410f8816229a086c421081626ca028cceb037a3f32003ccd508ba11942318549240e404c0048189000e0144087810d0dea02ec14b410f8a92404c004846308ca481c0c4800700a2043c0dc902d03721f2c2f540518d3e1a641fa837508fe12141bd85cd01fe049424b40078a92404c0048189240e119423180070d3e1a641fa837508fe12141bd85cd01fe04942b18138800f152480980090372014408783ad0a92404c0048051021e003c003800b03721194231847f030a14840604185875227642e683410742209c1f0882e821f2a342de83ab08fe0d72028c549202600240c4828709da001c903845100a2043654683ab090a121c37b40518d7e004437a82d70aca01441f38d0c80a3108c00e400788c61194087804b03120be42a49013240e3f540dc81dd050e212c086837f046a001c0c2805124661d143a5871905223b041028e8a852300a41f3808f1db5014675f8f211dba014449c42359096315c6bd8d431a6634bc02882910469077692e81dd04de0a1c8678ac30809043e17a810e83bb0a1c338410f88ca043c0dc92070312077468083d91a0507766838c430a92404c00585a307a2340c1e0828703ba33e2087c2f90a92404c006800b0012119422882a905de168c1e9848f23ae043c1f38da6821f17bc59983e70e8a1e8c21a810f08e236cc1d5852105950bbe23283e707c2379a154c1b908ca0f9c6f7418988ca118c0c482a905de118c23281890552056417a8d5b07ce0f0a154c2f305522702179cd2107ce39c2154c2f319ee0f9c15441898312392c6c782f31ced06260c482ef85de0bc402542f988a20be42328df308c63f4c17a8e7285f31194228846305f235dc68282f51a350be6232845108c60f9c7358fcb05ea37aa154cd8d05e63922126d1d7073a19cc25441e3885a25420dcc5450aba1d640988009090e47f206dc2eb01b506c62a0826e82630e5c2ca41238b320992078c24d0a720aa2056cdc1026236ec2a480ad19f604c48668dba815b02b40918c62815b360c0988dbb015a14f40d840ad9b42092c0788dc5015a164400b81311b760d2c1ed8dbd06e236fa078c1311b7615b40788da0826336840918c63077a360c0988a4e832b1a6c17c41239b82481c6dd81231b8a0eec1f283d71b4233ec6df828903c504ce0dd8a548247481c6e08dbb00420f8c1f28dc3024633ea078cdc51b820f04078825900d61064137888e8263092c12a8d828243048411d8a3e824331ec5158c58816f0e1c1de8a92813304cc529848d062e04c400880b7258e20845078133002e02640b9850506c20d44133826f00b63fbc8ca89d9024206e42b49066813300440988133016e0bfc50781b5032a0c5c80092150d9a40ac19e8099232a11944894195826204cc4e68011016e0bfc0da84330dba0c4c18889cd133227541ad81948623061c18b92c709f21ef43ec8310862704c42d98317002202dc099826f0f322ddc14143118652238447884bf21e60d5c14642e792c61d7a099c011002e04cc2938521062e02dc3788519086e2d8213fc01d059904ce05b8011002e0c5c4ac4131864e0c5c05b85b70b660c64074c62b11ce004400b882112b22f7c2fd82e6816f000c193813301d2000c01c8317062605042af861d0bce04c4112827f04f60dcc05b427f8de218ac2c3855f00061e9c1a78310826318ac001813104fd04ce0018039062e0c4c0a081d10c3a1e842f381318b0e1bc42af834e81d303a4001832681d30c5c00180390626050418c862b000604c409985870de2157c008801701d209fc2f383768627119418983b100060c5c865845d12c60fe61c083188763000c1fc83b123a90fe62328313062e432c2c086f10a8a000c4c0845d069e258c21d431380060c5c4c585450006004400b846524ae42ac1898e7f03b20fe424643dd930e25121e6ca1f04d90efe77882e91b4d05fe2ec84ed195205fa1dbc01108710ece25983ee876300243ac43a185f227b41d0438b8d46024a1c3cfaf1f460edc66e4373818e012219bc4cf08ae23ec0ff84a103d10b5e2868a410aaa130426288ce852f004445688a5083e125a11dc2e905ad08b637a80de8457000c23186450a86196433c41c388d208b20cec209034e0bbc427412f851e1cd442a40e784ce09bc02d8534800b00140734109884a13d205cc059232902de14b837280c300bc19c404d8b9a3efc00987cb0b460f34030800b0bce173c2db9013016e1a9400e804c816f00443cc404d8bce17343e580110bba013426388b4809b387478e8f11009a32ba048c5cf05ce)) (q (ReplayFast.packedGroup 6 0x33c19881430e25026e3bb809b0bda1e9a04dc09b0a3e149c1c8864f02f1026e01283d1136e281c20a829280bf00e404d808d0d12017a06dc0f9041603ca067c2851065017e07c802101ca027c119859b04ce03cc0f689d119aa2254056886902ba1d243b280cf0eb610842cc856924ba0fec158902b051e017a067c0ad10d205743a48765056a17845278f6281372b0466a809b004203a450d8f62819709745ce801c813715b466a80cb158200e407c80e900fe1d6c133895b24ba049c3e9809b2591032e5608cd50072032c06780db01d20f5c77540e9802208fa06dc03919aa033c2f080111351033e1198169069209743bd801c819700e466a80cb04ba3bbc5048f5c819700e4008856d047e099a023cb2d046d010e2308027008e010c5d640c1a58605a205bd22f059902565fb816a807f011c01f8027122600fc12d826f004e00fc021816901fe08e44478951085245b44a9408f8de62d12014c00304dd009e014804700e606442d98167004e00fc007800908ce023c196829106ca10cc7fa86a50446171c38f89d8811f208419c86f11fba2f7c27880c1137e172c00e83751d7a2c72031c6f5104245b43968375019500a60148027007e011c006800900c6023c0a0830b012a43ac11a83c500890256023803f011e050401480950c6e007204ac04700c600fc04781410b6616dc014802701d207bc2dc8a99008603fc007800b0012089c39689d903c60afc17b818306d1023e031803f008603fc01480470556094404786a5113e069c27682eb04f23094395408f805201f4608854104f213a42234063807e010c07f8029004e011c815808f055609441d380630d4a184c26b839e811f009c8158029007e011c021800b0282166404787a103c216dc1398407245e033a047c0272056011c01f81410b32010c07f8029011e2a64352888f06561c3a047c047007e00a402240638b2e0aac54c817d0d5a1b541688573111a03ac65e40458a8200da014c029007e0994137855f00060a948d3402980860024005800d001e009c01f826504de06c42af8003234e011414682f1008e22640148063192e09bc132855f0006469c10d801d06d2036c3538211046e158405b4063804e00fc132826f0abe000c8d3800f0436011c81587a10b3200740318437016d00a610d800f001a002418180291829011610d82870b4a480c33d830306a200a60ec87a0804f00fc13a8027005209940ca826e80530ccc013c48b004e0ccc0824027820a19940828275008e04a4039925f007e09a40d28043008e01cc37885b9001e20542ee828d0c7208cc013800d001600245d592c9003a153402286ad0daa0e0c233846101e2023c18a8095061e083445f874b207a1c641b4818105be00a465e412984ea002401f8161020a011c80f8072820b00fc13a826f020a0654132410584ea00fc1378003001209942af82310466011c021800f020a442c33d925d01fe3f8c0c3812921860d22094c56d13122b3c8b585bf04d9041601f827504de000c00482650abe08c4021810501fe3f8c867829905ea128a082c00d058a09d401f826f00060024132855f04620a3c11980470086009c005812904e2433c27680ff05f21c3c62e810501d60b446a3410599b204dc3a28703020a48bc67242f985fe0be465d82d119890be617c8d611ace14fc0cf42f985f214f429f80b31f5d0be610682f90e8a48bc38181051f490bfe0968e2f11460ae444e42f9833e0f7c9178fb4825300fc13a826f001209942af82310466011c021812909da38347698d31193a3b5c29f80eb033d04a613a803f04de162c00482650abe08c4094800323b50bd601f826f0b16099409482f106d10bce078875284fb17343e54275865e0024023803f04fa050480391d5063200fc54c8011008e010c0be827484fb011c039803f00120bcc15582f508ce09f217ac2f3055609440238073007e093c17a84ed053e2604493817c85eb0bcc128804700e609e4143846709450bce01f804301fd0bc6007800b0012060a13ed1d5200e17d2094c27d0251036e315858b063900ee0108003011500d606d898c806700d401d80331ac10bbe313858113e500d601a8e54814f2b4401280a70ea90b5e503857683d33f5407a9207006320d468a80311b0d06fe2e785cb0b9a06fc7df401f86ae007c10040a7814e07a2164c62b04850aa62e785cd24a90a5e0088073025d0a468da801c845f1b8430582910fbe178c359822e8523182c35c86b50fda18f2117c7db0d1506f62a888de83171574098416982d23c7c2338e1d03160efa0b4c6091c3a06f40b48da708c22eb4178828b1dfd06f630484650cad06562af81308317197470e8da70a5a0b748bf8ee482971a540ca40b7825a0bac05b41318a8204c2097c6a70d42062a088c6bb03d903ce41c80f7023103b64048ab681670c1c4f4860f038102be0de91a680c702bc001806303c207442af80b306120464164814b0a3203b2059c55f073e02bc13081110466405c2af852f03ae02cc071846519be28bc5fd80f28167405c0578261022214bc0eb812f01c608cc2af822f08ca337c51780b3033e3daa117d017015e098409781110a5e075c119855f0a7a0b7c1178cdf1e4d08be071819f08ca15aa0ebc12f03ae03ac6a282df1a2104be3768c7a8223405c11780e3022204ba117c55f073d) (q (ReplayFast.packedGroup 6 0x404c004827d00933f7419c403f8b6e16cc2dc8821002201243e490070ce24974730859900ce2b1c3968bdf04f602c44ce814913d60ce404983c7007e0692024c82100921bc4278848706a5012601c80e8801700e40058cd500c20502005c0390b6e16cc410800b028201dc5ef83388017283c4f980390b6e16cc2dc88210022005c809800b0176223c44b80f1129213c45ef843711ce48bc02440f18c16118c16040bb80e202ea03bc0390282012419c804d0a65012631180ed007216dc0088077009203c4082c07108ba03f402840f180e2004444780bb88ba02ea024c043009101de80980310472223c166841311b623040b680770ead03b62db81e501c70ce43e48821005e1bc429981c3037e0024809803104fd030637a80c0810b0d941b9863080d3000c0064047943a048a00cc003016500362a0800d003211ac98e80ed0409006601c82470026011c059826304c201a409786ef00321aa41c28677010a480a00cc03904c6091c00a854104c2055401080b901660d8c071400d804200e405c80470166098c1308541001a00643618559263a04bc0cb836309fe15040e88a5101c70b1401640198072098c13080690a822ca407682050192038c0c5801908d607440e9837b14a2101c28e84d481db00e40238021002e1bcc2c2864d02220ed200cc047040a038c00c846a80d301a42a0804721d2043c2354069851200843f1828b03e1011e01c8263008e00840fa80b305160ada023c76b008e162c034844304c604ba034c76b016603b413180211652084405c8a6e808f03b43b5816904c22ca401085410192011c11b85a3026601a41dc80e311a2062c1bd8431051a1474089892b049903b6010812481a31894303409d8012004c112824280631c8c012c09d01021a9424c80250eb600c405c80d1047616e4229845f046e041445f40d181021e64352403181021a9405c8499004a1d6c01c8267047602742a3845f031a011a012c499013a020435285f1004a1944331879901a2465401840d18d4a00940408799068a198c32885f1093202740688a7d006300c403986390bba16dc17784f10726104c07885530aa22b3469383db1d5d0346352805700b20024012863901021e641a286630ca217c424c809d00e617742db82ef142e02e40f484f1072608dc20980cd01e20b941598acc813b034404e8025005e01ca068c08120661a9204ec6610d49026e07b80f91092046c04d40818d4a00e403f8723010200942cd815701ee03e406288490236027424c40818d4a00e40088081140e17542e880730b3603b2040c6a500721bf404080d121121aec05e859b01421a0c2d181b30c2e05e20d9c5a300221bf43ad810d265a29ba040c0110d4a00e437e875b021a166c03f8081036606dc0ec81d50c5604240e48a6e83b316ec2da81110d5e14ea0eac0110d4a1bf401c807f151a08c432341c98caa0df20dbc6fd00221b44361837d156d06ce2cd81ad802210ac52d85d701d9055e0ab84990eb60a8499580d1245e08dc22f82eb0e81055e3ad86a50e46028424690a715a600e42cd80e70e4e120c1cd843d20021fd40ab843081cf1b0436486d10c6a10ac073402580e606b48d684750d4a00e42f880111422283c39689f320363fa41a28799004a12340f082cf0b4a00f4833843d07aa08da0d6c6a5007217c40ab8073141e08b424683331d7a0c820d5c4291f7506962e3833708dd068629382bf05050216500808483330a7442d829e832f020c54d417583322c82071c55b0261012e09786a8806b263401a8c38805b038c01682eb009501c602a81b5129612fc4a2894b02ea122c0cb84851292235c4a0888d03e61b7c30581c900e224f20cbc48b064d05d64a58175097e25120bac94b00aa122c2588011097215cc4a1848b02ea065c008893d128e10844a48327045d065e1ab81b680ab240402a84c5129501565ee894500aa1bbc25891e080ab235c2dc848b127a12144a0888d00e2251c02a89490ae61b941939022832b0fe419341878356020c0d681970342119c8a080c5017e0b0c19a807b06ca01820c0c25102d105e62dd890482ef04940b44025804a08742ef4163800607520b0c6bf04d503d623a82bc81a7149406940db81b600e2018c0f50061057600882a88287058c8484129862e0e52093c0830a1d04462dd83ec81a7145458640b98232005c2328455181a465405c879900ba11840d980d308ce049c2d985b702220264310848d161222fc1b74127807204648ca805b04ce30340da919501a606cc2a0893a823311942f891950026015c23081f508aa2c840698073051a16cc80d828323ae22fc11b404b85aa0bb46c0402d809600b416980e2822316cc2db803b0a1504160c2879f265902ae2e68011002e02ac1ff848c81e72c84021825281d30ce40a040cf81fa05a204fc6a317b50276560809b8072017c18b80210b360274088809a813b0c5c010859b01f201fc07b81191091026e05e82890072017c18b80210b3600f403f802504ce03e407b87770136088c1e387cf082a33541458a8b02ee22a490a409b8072017c18b802104ce026c2cd807f0462147c28a8011062e2a3426c9000813700e402f83170042166c13380f901ee004404e821f05121e9c2e980ed2001023601e809f011a008407b807f01f2036c2cd8267004a07b404d92171ffe) (ReplayFast.packedGroup 6 0x39547af80331ac23e7c03d80310fea2bfa03dc16904920a3c02a807b041a1d143a782131d52098410d8cd901d63e8202fce5502d23d7c12480331ac20a3c7cf863900be022403d820d0e8a1d243a7876504263aa41308cd901d60ab2044cf9f02d239540198f5f049218e402f808902d239540198f5f049218e402f80390147004c8ac40899ebe395401981690492358402a8089111e0aac075803b19b102260b48249051e015403d820d0e8a1d3c1098ea904c2297c66c407b8a7a01ea02fcf9f1f5a00c40de405582d2395402a823300be028c01080f91f5a00cc0048f5f04ce02240408f9f003a154410d88df0c722bfa044c0890012028c02a8021002205fc21540898146008402a800904ce16647af805f1caa07e4889921b205648ec04440a38012028c02a405f80aa017c34480a39ebe028c137405f80aa395405280c5013e0c5c02f40a5804205a456990a720e60d3400e803124ba018a051c055010a395204fc0c5004201fc2cd809a80ab05a41e580c51caa00e466c824b00aa3eac1458297023e3dfa044c2e91bb50216175807b80323eba03bc2eb1f5d01ce0d58b8280cf27345c18041095e08547dd40638012191a030c5470b7a4c742d0836680b3052c9964057801209ba028c0fd08ca002409c404191aa0ca448d403f93521074452402b801a0992009c0b303220e7c2af822b08c60502007c35f005900260078167007e01dc0018a0f001200ac0098cd5071a11740038a5305cd00ae004800f007e01dc2e783331016086c38382291fd1004e03b800f002600ac020925d06c901060078013007e002403b80030062007406080408057003c009803f001201dc01586c30083294c055402b801e004408c8009002601dc06f822d0182014400e400980ee003c0018821002600fc017832d24be081c00492c90f96027c018801d02d2294c1a14013801e01dc001916d0b9a00fc008801319aa0a2c144802f018e02fc0c3802b219e0074410803100ae46cc18f8365010a04740b78b9680570a2401f800f051633540158077000606d411988212366440c0204057802e0d1424681f10746057a015c077001e000c008801319aa0a2c144891307321c8a009c00f0b9a002401f8011002e01dc00180130056010c8ca8057035e068c182918d014d015e004800f002201dc009802b02ce0e342e480030b9a17ac299882122da00fc8ca81b5002e1234230818314ae3fcc5d6801d109e0ecc68783ee805701dc009800f00061734299916d007e004400b805713b201840158b7d08fa3a2416d402b802600ac0a4800f0022005c02b89d900ee17240b385cd0a66000c507803f036a08cc744843f00b211bc049932500c600740d3820905ba1862031c91302d205ec1f2814c80b300fc007807703520224051827e8057003c03b8013000645b4015405780ee004c007800322da01cc0154013801e17344cd40098012003c0b3901300b20ccc02b85330026003c2e680b680af015c00481672026003c03b800300c6173c0244063801e01644cd4057801e01dc02b806706c90166007805700ee08841b24057802600fc0da800f0022005c03b800304ba015c02c805d2036164c031832d02ce16cc0b2863318560c840d08605051a05d4066846e80c7164c02b800f00ee097480d805d00b2004c008803f000604640b385b306661bc4177806300f60a3490180a501f60d0c069c04902d101ee03b825d00ba003c0098011002e0ccc17788150de2059c02c8057019a08dc02683a080c7003c80d803f00ee000c8b681fb245e0b94066830f0ae201ec3ae403f801e004401f804300c6034c0ff81350602057429940d3807e010c00780110b66059c00b8077000648ec35d81350666045c3198a370446276441082e081574b0c219816880c7003c03b800322da00fc0218011251e059c1c6917b0d762c849178063059900fe00785b9002201dc05580d308661bd405d8051031e00fa028c00f00ee02242dc81670022005c001920704ba1234018831f08f20594237403f801e01dc2dc80ab01a610cc05d80890dea000c41080511a16302c8de91d70a2200fa028c451000e0614605805081a7003c03b80030b72004431c925f203e13c4243848b003a4bd47ef80890062481c22884bb030a302a055c00f00ee05a4055901f09160d0a055c00f0022034c3cc8ac1001e05a407e8077000620842d9816700220b345d688bf245e2a1c26380ef0b9a02ac240833681a7003c0b480fd00ee000c489823301a6003c2dc807704660a2c4cb40d382d205ec5d683e508be051205dc0030022007492f872d114a243c4d589a7047a26b204fc00f00ee481c1b24091843e460203dc00f005e18e42ee81e905e501ce290822301a5003e0b3800f00ee08fc05a807b003201dc007823f00e602d4903828d04d201ec0c691da801f01cc809800f00e6106403d8563013e2a341bc407780ee024483b807a816303ac44740919506002a03bc0392212004411f80b480c312340038bf4809300c400e403f882e213a005ca0f0022005c01c800b007e25647ee88e70bf6118c048403f807e00e4030804906560414018404980c200fc00580390022079c447870f19aa01dc396916d009101de0f1834880c3002c2d8403f800e00fa024c239003a05a2005c0610b6e01242e780ed01c6002a030c5b7007e)))) (q (q (ReplayFast.packedGroup 6 0x2f400f800508420044007894708060904062807f0136036c010828b027e10248f283bb05b10076008801f021a0012007c011000a08cc01c801f083e102c210896f0b8a26ca002c005014200140118083003a035400890df219e1b0c00791e103fa414c15081030196008405e8241035a1b1415b4023800a007406a802305160a82011c005003a106c007d2c3003d0016004800500be003c029801d000a017c0078fe9002600e40a0824f08ca2ac4447870f050a0ada007c005001e16e44d6400f800a017c007832b0116008c00988a5127a26ac471806f0c163322011c00500be002a007c00500be002c00e8005001e173c00b85810b0e09b41e68161135a008c04c88a5134e051c4874023800a017c045802f0c51003e245800500be022c00586530089001600480051306008c4d589a906da2294155801d11c600ac01989ad001e05c420e899122162682019c0050046238c57f801d036a012c035890e801f20fc41d88a5135a05c44c8910b13421704007402b934e073417e4023804626440028983114a238c09d802b121e0c6c01e402b848a008c4c881b5135a19b445288e303e626a421791ef21d9008e155801d0046087c002801704f200ac12f858b0cf6141418d81eb015a009c09a8115089500ae00e82790556008c10e821f000a0024963831b005607ac0568027232a04d408a81b1089500ae13c836102e62cbc3018b74804700241558267003a0aac2c59181000a260c011802702a626448c582b900120c6c4d0803f1e51008e004800500460c6c0f580ac804700748c089a9036a01dc4d689910dc219b44d489a10b8200144c1831b0d7a121c4d140058556007400b821b0b9206ec22089a1007e0014196816b0592010c03c88990bf604e2002c01d0556086c002807713220dac01988e3036a26b44d589a90b9226842e0803f107e20ec452800f80da4742002c01d0556086c22088a5121e01244c888e3004608040f59215000a04f44d189fb01e602c400791b4804727a448780490556007410d88e300562644155801d0b92086c4528317007a04f44d189fb04ee008c1654049803a0aac13c800922c900ce4d582ab003a17244d0803f134e02cc487804f006609e40249165135a4bec18b84c30c7d02ce45289a703ee0aac00e85c9134200fc10d81b5135a01dc4c891030cda43b203bc279148e1412019c2ab003a17244d0803f043606ec119804f04f20a7414f819901ba4be401981eb1621013e48789a7135226ac37288a5132208040ad404b8012013c1b18677039e076c08391230db2012a035c8a5132200f409d8982801f017c00e801700d60024007881d06c6175c40482b6801f005c00687f504ce087c5de800e80d701ac131804880d7017c035800d04cd01ae0da890f003a086c57f80ad0256238a007c6eb0c2a003a024c009242a09bc133805b00d628cc024406b84de06d4560405f803a002410780030b721fd402f801d042e448c1b080ba80bf26b44c8898302e226aa024c12f042100f609583590009007e01e806b01fe00f4035910902d200f4035801f0092007486580090186017a024c01f2196012401e806b025a15741db401f809239240b480c5007a01ac5ae801f19aa069a00fc01d003e24f2024c03d00ee00f40359109007a01ac00880e5009202cc05a8f95138a3e1c0b480a119aa13b4427801c816b01c41f98f92816700f403580b2809300f40358049016700240424049807a0044062806b127a01c40048cd5005214fc08f85bb025e342c7c780b2807b00f405b9207005100f61c480b7009202f406d80c507d600e401e8021001202841458647013e049c3bb8e4900620802024c0090072077c01083890c8e012405a8021006200e42cd90a702d202842d18a25054200743fa81ad21be2bfc3689067042102d6010864703be00e40248c6f24ba1f942cc80b5002202842d180e706f61ddc99680f30271012605a81690712004417d82371182104c050812f026e07043a386ff0092151c4ae863b2402259492e85c726561f940e340498b360e2407a82bb24ba012205bcc850012442466282e3199d02be00480ae81670394736819f1f7102c61b4841702b102ae0958900814f00444e540a588c60142042c0c304dd01ee32683b480ef092c0b4405580aa095412b8cec80ab331412c8f748067010c21240298066395401482eb00f500ce0048f5e8053021402a800b00123d7c2dc80331caa00a41338abd2436166480f902b067a01da042c0550bba3eb40198169051e05446b082af1ca90156019805500123d7c27682871efe0b8c72a4055801200cc0558267243616648158e5500aa05a405280a7010a2372053c0090c7245fc15340a5801239540528f5e810b00247af803305d614ac7d74033814e00cc00480850a8202c42d98143050102c60538033015701540c040a7810a002400c8f5f1f5e0bac72a40858066034a03dc0131f5d00ce03d80331caa01540048f5f010a1ce401e834504c21c5414280a585c63dfa042cf5f1caa0214137407b9caa00e40b480091ebe092403d803281132234524893c80f7017c018893c80bf26041448541008a0a7c01784e8806700246b08e55051e05a47af824900be00cc03d80310b2e17740098faf0a7a103203dc0331caa05a47af82491ac2015403d80b119b101ee01c803380be) (ReplayFast.packedGroup 6 0x3e005800f0de6004c00c8009011e01443238269049e005418c8a84801f1224379801300060004004856703820064007808f0aad004e0008060801b002c245800d000210845c18485151a0294004813100622d0c44f400d800226a421480168007000c00081b88007004c2a485410a3200340018025001204e480283a5003a05a2009c00d00060094000800902d20014009813908ca01ac00f833f064d00962a3838b0027122c0054003800200240018cd502d2001417b8013006249740a8826700e5000e013800900060094903802905ee117c1f4802a804b0094013800905ee004c052819c804f002410c401f8012007c0c5806b2185007e0048031113e01740194019800201ea006c009006a119c03a400b8002002c002801f003200040048641014a009c006806900a60844230845f027100360028027014a00043208019001215040c58205001a16f486181b500cd009e052801f00320004013813111a203242af8091053e025c14486e2804f02940008641003e0024018833b02fe13b42d2826f00b201ac09c401f8032000400485970072007c320805500f1006600080270002002c017864d0cbe006400083b4805f00241338005014a20a40184019800200242dd85b50016005400c805f04cd0066000800b000a19040528015001216d42c28019001a015c243812f070a0a2c0239159042100b62ec92c8804f0054005401f8002002a00dc00100750056000803b0012006c00a86490caa0d9c0e585d30089006e01c8015007a1b2c2fb801b08820a8c0f080270a76007c0ca854b02fa0012013c01508c6000400d9181007a079436582a303b6074c1fe838f053e078406b89470072001444f893f005e0f7422d86e92322472200dc03d002a118c414801c802b00f455b8015053e0a8c13c81e107020c64251828500ca462c0134015802a00f455b862b013a006c013c0390bca01b200ac02d00920c6401e8b31156e009c02180150586019601c85e503ae00ba024c03d16622adc01680270086005422a80d10092018e14384a480932f4c37583690945010e282827916422d6c032811506a900b601e8b31005a141400080490632179405580ac805b00b400ac2c5058e0054918403d80fe110401e8559008a01da01ec0010092018c03f829f054609e40f08381032a010c49b8901005e49ec01e40778072018c03f91810002001403b802724762c8412784650252040484990c280ef00e403f824f00db01b40904063800201fc03b804900c60c94493819502521f1403e4063800201240da806300fe460404081fb0f8a010c4a3814f0dc224c44a2806d0ea10206000807f00ee02040b5838100fb078403e83ae810300040da806300fe01dc8c08081053e0a742df855901ba0ea40218947126e020c370866d12620b1416386bd08922502041c0390105020601c865f00fe01dc0408043010724dc49882b900da32da040c19b05360d7a03fc001167501e61938339007215cc2cb806d198d010e01c824e805700ac7b9401b8086218400d8108802310a4008400b801605da039c00b030101be005807280db002c04440678016019a035c00b0171003e007810a80d3002c9634065801e218a031c00b01b1017e00786ae80af003c1fb405380160a52027c00b11650136007880c8097002c606404980161242022c00f086d00fe00789de8077002c128403780162372019c00b232900be005888c803f003c298401780162292008c00b111d003e00b800b8012002c00f80110c81002e007802f00160212017c02f03fa002c0e28065006d00be0178033006f002c2e280110202007a019c00b04c900be005824e805739b41748dec8047002c56040218002251a007c0ff0017002420c80230042191c007800b0e464974995801f0842107c053400b8042003c00f8023188e191c00582cd0b4628941509215156e20a416b4023807202f4005800f0042002404f859b1c26388c12082ed1afd002e004800b007247941f580f701f2031400f800f0042027c2cd8e171092046c0468c168017118c007845f1759000e0048d191a9e000c6a78d1908ce0ba4681400780d21daa001c2eb1ae900060118007001216dc0528001000600e40a0803702c6122c9614001814a008c00380110bba0024018802f25860fc42e6802b001600047ee926b064500be004801100164b1c00586f501be001c0528031000a0134166402b800e0622000c233000a3bac77a8eed03261f443eb86fb0e9a00049198e128047009405280230012001c86180a30d49009600281688047481c0038169000a00ec018400780220024011925d000e05045d080868047009400885b7004600e400185cd1fba16642dc8009005e40ac04992c7005500be01280230072000c41085cd1fba45b49038009243603840a884450ad2337c2e380110b9a400419b8210805700242dc8023002201748ca8039004a171c2b48cdf240e000c8b685cd10421e640d2846f117e136c04c82fa804b008c01c80030022002403c40238046000c02b40238b9a002c00485410bd207740c585a1061a025480380a5028100760188004801f003c00f801d01aa0a84213401d801e106c007801f01aa0014961905300422c9466a8024801f007c00780ff0b2200440028063240e020492e932b0c81003e008801f003a003c2e28640801f)) (q (ReplayFast.packedGroup 3 0x1624586ef001e13fc0e98003000a15040104005801209bc12d801900220294004826f04b60064005801b002a001400e857500e2108427683a702a20cec2098fcd01523ffc23c8481140a0f3a008c017002205a200bc169002e0024067801f0edd0006000806e80430004531401f800215040058f8f008e1224057401984de096c010401781fa244a009c649000600fc0a5400f801204ba006c00b001e00044be8013001e00340018001002e05a402985c92001005e007800d000200247bb801702d2013c3058036802f000c2428712802700040e0800f12fa000c00985d901c200243d390f900c5004e000800d00e5) (q (ReplayFast.packedGroup 1 0x8c02580030d46004c10880410002044a001c00521d2012c00386ef0012003c27f81d303a2029400185bb08de191c02d85c7080e013401691ad0405) (ReplayFast.packedGroup 0 0x5800d21d20024052800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32800 : (runProg 6 (evenMask 217) (s32800,get4 s32800 0) p32800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5870,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z6599,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7180 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z179,(R Z4758 u100 100),Z179,Z179⟩,⟨(R u86 Z1058 86),(R Z6075 u104 104),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2224 108),(R Z6755 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),(R Z7310 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5062 u32 32) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1370,(R Z6199 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z6893,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z7519 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z671,Z5486,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6411,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R Z7040 u82 82),Z2678,Z2678⟩,⟨Z3639,Z7693,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4148 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z5960,Z951,Z951⟩,⟨(R u38 Z2042 38),(R Z6642 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3025 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4838 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z6106,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2330,Z6792,Z2330,Z2330⟩,⟨(R u118 Z3220 118),Z7349,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5152 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R Z6231 u82 82),Z1403,Z1403⟩,⟨(R u113 Z2531 113),(R Z6916 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R Z7565 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z708,(R (R (R Z5709 u32 32) u96 96) u100 100),Z708,Z708⟩,⟨Z1808,Z6460,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7083 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3691,Z7738,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,Z5996,Z977,Z977⟩,⟨(R u106 Z2113 106),Z6707,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3095 u44 44),(R Z7235 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z284,Z4879,Z284,Z284⟩,⟨Z1277,Z6134,Z1277,Z1277⟩,⟨(R u38 Z2363 38),Z6819,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3249 127),(R Z7410 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5262 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z6280,Z1478,Z1478⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6955 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3465,(R Z7605 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5742 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1837,Z6519,Z1837,Z1837⟩,⟨(R u63 Z2814 63),(R Z7111 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,Z7795,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4552 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R Z6046 u88 88),Z1006,Z1006⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6735,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3115,(R Z7264 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),(R Z6172 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6853,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7490 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z619 15),Z5303,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1534 86),(R Z6362 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2632 113),(R Z6994 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3545,Z7648,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z751 79),(R Z5778 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1933 38),Z6556,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2878,(R Z7138 u104 104),Z2878,Z2878⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5886 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R Z6604 u104 104),Z2029,Z2029⟩,⟨Z2965,(R Z7190 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4767,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z6086,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2274 108),(R Z6761 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3198 u54 54),(R Z7317 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5091 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,(R Z6204 u82 82),Z1381,Z1381⟩,⟨(R u49 Z2514 49),Z6900,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R (R Z7524 u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z691,(R (R Z5605 u32 32) u96 96),Z691,Z691⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,⟨Z2686,(R Z7044 u82 82),Z2686,Z2686⟩,⟨Z3654,Z7701,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4211 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,Z5967,Z964,Z964⟩,⟨(R u38 Z2046 38),(R Z6651 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3050 127),(R Z7217 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4853 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,Z6112,Z1192,Z1192⟩,⟨Z2343,(R Z6796 u88 88),Z2343,Z2343⟩,⟨Z3226,(R Z7355 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u26 Z465 26),Z5187,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1410 26),Z6242,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2535 113),Z6924,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z7571 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z713,(R (R (R Z5714 u32 32) u96 96) u100 100),Z713,Z713⟩,⟨(R Z1814 u100 100),Z6478,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),(R Z7094 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3704,Z7745,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4532 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z981,Z6018,Z981,Z981⟩,⟨Z2125,Z6719,Z2125,Z2125⟩,⟨(R u108 Z3100 108),(R (R Z7241 u82 82) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z295 u102 102),Z4897,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1285 u90 90),(R Z6142 u104 104),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2377,Z6828,Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z7423,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5266 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6302,Z1491,Z1491⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6970,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3491,(R Z7617 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5746 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z6534,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z7118,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,Z7812,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,Z4636,Z139,Z139⟩,⟨(R (R Z1019 u82 82) u88 88),Z6052,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2179 106),Z6739,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3124,(R Z7271 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z359,(R (R (R Z5007 u32 32) u76 76) u96 96),Z359,Z359⟩,⟨(R u26 Z1302 26),(R (R Z6179 u82 82) u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6862,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7501 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z631 15),Z5308,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6375 u88 88) u104 104),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z7006,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3551,Z7657,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z757 79),Z5823,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1942 38),Z6566,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 Z2896 118),Z7151,(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3930 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z5915,Z922,Z922⟩,⟨(R u38 Z2034 38),Z6620,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u106 Z2994 106),(R (R Z7202 u82 82) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z201 1),Z4776,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,Z6091,Z1130,Z1130⟩,⟨Z2300,Z6768,Z2300,Z2300⟩,⟨(R Z3202 u54 54),Z7331,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5140 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z6211 u82 82),Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z6905 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,(R (R Z7532 u88 88) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z695,(R (R (R Z5653 u32 32) u96 96) u100 100),Z695,Z695⟩,⟨Z1770,Z6438,Z1770,Z1770⟩,⟨Z2695,(R Z7050 u82 82),Z2695,Z2695⟩,⟨Z3672,Z7711,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4354,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5975 u88 88),Z969,Z969⟩,⟨Z2055,Z6671,Z2055,Z2055⟩,⟨(R u127 Z3061 127),(R Z7223 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4857 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1205 u22 22),Z6120,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2348,(R Z6802 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R Z7363 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5236 u32 32) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6252,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6939 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,Z7584,Z3452,Z3452⟩⟩,⟨⟨Z718,(R (R Z5728 u32 32) u96 96),Z718,Z718⟩,⟨Z1821,Z6494,Z1821,Z1821⟩,⟨(R u118 Z2781 118),Z7098,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3724,Z7763,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4538 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,Z6028,Z985,Z985⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6724 u104 104),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3107 108),(R Z7248 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4901,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1290 26),Z6155,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2384,Z6835,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7444,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R Z5273 u100 100),Z579,Z579⟩,⟨Z1496,Z6335,Z1496,Z1496⟩,⟨(R u49 Z2597 49),Z6978,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7634,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5750 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z6539,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z7124,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3793,(R Z7831 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z159,Z4710,Z159,Z159⟩,⟨Z1023,Z6062,Z1023,Z1023⟩,⟨Z2189,Z6745,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z372,(R (R (R Z5011 u32 32) u76 76) u96 96),Z372,Z372⟩,⟨(R u26 Z1306 26),(R Z6186 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2475 u44 44),Z6878,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3295 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6391 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,(R Z7018 u104 104),Z2664,Z2664⟩,⟨Z3579,Z7664,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z762 15),Z5833,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z6574 u104 104),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z7157 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z5951,Z941,Z941⟩,⟨Z2038,(R Z6631 u104 104),Z2038,Z2038⟩,⟨(R u106 Z3005 106),(R (R Z7206 u82 82) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4802 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,Z6100,Z1168,Z1168⟩,⟨Z2316,Z6783,Z2316,Z2316⟩,⟨(R u118 Z3212 118),Z7340,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5145 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1396 26),(R Z6220 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2527 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R (R Z7546 u88 88) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z703,(R (R Z5661 u32 32) u96 96),Z703,Z703⟩,⟨Z1787,Z6450,Z1787,Z1787⟩,⟨(R Z2699 u100 100),Z7069,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3683,Z7727,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4472 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,Z5990,Z973,Z973⟩,⟨(R Z2107 u42 42),Z6692,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R Z7228 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z268 u22 22),(R Z4865 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1236 26),Z6128,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u38 Z2356 38),Z6808,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3241 63),Z7373,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5248 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6267 u104 104),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R Z6949 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z7594,Z3458,Z3458⟩⟩,⟨⟨Z722,(R (R Z5738 u32 32) u96 96),Z722,Z722⟩,⟨Z1828,Z6503,Z1828,Z1828⟩,⟨(R u118 (R u86 Z2794 86) 118),Z7107,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3756,(R Z7778 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4544 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R Z6034 u82 82),Z989,Z989⟩,⟨(R u106 Z2170 106),(R Z6731 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3111 108),(R Z7254 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4927 u76 76) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),Z6166,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2393 106),(R Z6841 u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3262 127),Z7458,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5288,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1506 26),(R Z6352 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2621 113),Z6988,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3519,Z7642,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z747 79),(R Z5764 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1926 38),(R Z6544 u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2852 127),Z7129,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨Z164,(R (R Z4741 u76 76) u100 100),Z164,Z164⟩,⟨(R u86 Z1051 86),Z6068,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2217 108),(R Z6751 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),(R Z7291 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z390,(R Z5032 u76 76),Z390,Z390⟩,⟨Z1343,(R Z6194 u82 82),Z1343,Z1343⟩,⟨(R Z2479 u44 44),(R Z6887 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R Z7512 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5461 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6402,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,Z7031,Z2668,Z2668⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z786 79),Z5857,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2002,Z6580,Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5875,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z6600,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4762,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1075,(R Z6076 u104 104),Z1075,Z1075⟩,⟨Z2241,(R Z6756 u82 82),Z2241,Z2241⟩,⟨Z3175,(R Z7312 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5063 u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1371,(R Z6200 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2510 49),(R Z6894 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7521 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z688,(R (R (R Z5598 u32 32) u96 96) u100 100),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,(R Z7041 u82 82),Z2680,Z2680⟩,⟨Z3641,Z7694,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4174,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R Z5962 u82 82),Z952,Z952⟩,⟨(R u38 Z2043 38),(R Z6643 u104 104),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3037 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4839 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z6107,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2331,(R Z6793 u88 88),Z2331,Z2331⟩,⟨(R u118 Z3221 118),Z7350,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z455,(R Z5154 u100 100),Z455,Z455⟩,⟨Z1404,(R Z6232 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6920,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3433,Z7567,Z3433,Z3433⟩⟩,⟨⟨Z709,(R (R (R Z5711 u32 32) u96 96) u100 100),Z709,Z709⟩,⟨Z1809,Z6462,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7084 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3697,Z7740,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4522 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,(R Z6002 u104 104),Z978,Z978⟩,⟨(R u106 Z2115 106),Z6713,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3096 u44 44),(R Z7237 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z285 86),Z4889,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1280,Z6136,Z1280,Z1280⟩,⟨Z2364,Z6820,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z7411,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5263 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,Z6290,Z1479,Z1479⟩,⟨(R u113 Z2569 113),(R Z6958 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5743 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1843 u44 44),Z6530,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u63 Z2815 63),Z7114,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,(R Z7799 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4574 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R Z6047 u88 88),Z1016,Z1016⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6736,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3116 108),(R (R Z7265 u82 82) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z349,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z349,Z349⟩,⟨(R u26 Z1299 26),(R Z6174 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7491 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z620 15),Z5304,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1535 86),(R Z6363 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2633 113),Z6997,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,Z7649,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z752 79),(R Z5779 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1935 38),Z6558,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2880 u54 54),Z7142,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5887 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2031 38),Z6614,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u26 Z2978 26),(R Z7191 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4769,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z6087,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6763 u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3199 u54 54),(R Z7319 u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5116 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z6206 u82 82) u104 104),Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R Z6901 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,(R Z7527 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z692,(R (R Z5606 u32 32) u96 96),Z692,Z692⟩,⟨(R Z1736 u42 42),(R Z6422 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2688,(R Z7045 u82 82),Z2688,Z2688⟩,⟨Z3656,Z7702,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4212 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,Z5968,Z965,Z965⟩,⟨Z2047,Z6659,Z2047,Z2047⟩,⟨(R u127 Z3051 127),(R Z7218 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z244,(R (R Z4854 u32 32) u96 96),Z244,Z244⟩,⟨Z1201,(R Z6114 u88 88),Z1201,Z1201⟩,⟨Z2344,(R Z6797 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z7358,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5211 u32 32) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1414,Z6244,Z1414,Z1414⟩,⟨(R u113 Z2536 113),(R Z6925 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3439,Z7577,Z3439,Z3439⟩⟩,⟨⟨Z714,(R (R (R Z5715 u32 32) u96 96) u100 100),Z714,Z714⟩,⟨(R Z1815 u100 100),Z6482,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z7095,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R Z7750 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4534 u32 32) u96 96),Z88,Z88⟩,⟨Z982,Z6019,Z982,Z982⟩,⟨Z2128,Z6720,Z2128,Z2128⟩,⟨Z3101,(R Z7244 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z308 15),Z4898,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R Z6143 u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2378,Z6829,Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z7433,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5267 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,Z6310,Z1492,Z1492⟩,⟨(R u113 Z2575 113),Z6972,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,Z7629,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5747 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1913,Z6535,Z1913,Z1913⟩,⟨(R u127 Z2837 127),Z7119,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3767,(R Z7822 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,Z4678,Z141,Z141⟩,⟨(R Z1020 u82 82),Z6054,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u106 Z2180 106),Z6740,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3127 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z365,(R (R (R Z5008 u32 32) u76 76) u96 96),Z365,Z365⟩,⟨(R u26 Z1303 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6865 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7502 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5309,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6380 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R Z7009 u104 104),Z2645,Z2645⟩,⟨Z3572,Z7659,Z3572,Z3572⟩⟩,⟨⟨Z758,Z5824,Z758,Z758⟩,⟨(R (R u38 Z1945 38) u54 54),Z6567,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7152 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3974 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,Z5918,Z927,Z927⟩,⟨Z2035,Z6626,Z2035,Z2035⟩,⟨(R u106 Z2997 106),(R (R Z7203 u82 82) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z206 1),Z4780,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1135,Z6092,Z1135,Z1135⟩,⟨Z2302,(R Z6772 u104 104),Z2302,Z2302⟩,⟨(R Z3203 u54 54),Z7332,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5142 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z6212 u82 82),Z1392,Z1392⟩,⟨(R u49 Z2524 49),(R Z6906 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7536 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z696,(R (R Z5655 u32 32) u96 96),Z696,Z696⟩,⟨Z1772,Z6446,Z1772,Z1772⟩,⟨(R Z2696 u100 100),(R Z7052 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3675,(R Z7714 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4426 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R Z5976 u88 88),Z970,Z970⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z7224 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4858 u32 32) u96 96),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1206 u22 22) u32 32),Z6122,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u38 Z2350 38),(R Z6803 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),Z7366,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z5237 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6256,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2541,Z6945,Z2541,Z2541⟩,⟨Z3454,Z7585,Z3454,Z3454⟩⟩,⟨⟨Z719,(R (R Z5729 u32 32) u96 96),Z719,Z719⟩,⟨Z1822,Z6495,Z1822,Z1822⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z7100 u104 104),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3733,Z7767,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4539 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,Z6030,Z986,Z986⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6727,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3108,(R Z7249 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z331 79),Z4902,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1291 26),Z6156,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2386 106),Z6836,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3259 127),(R Z7446 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z586,(R Z5274 u100 100),Z586,Z586⟩,⟨Z1497,Z6346,Z1497,Z1497⟩,⟨(R u49 Z2598 49),Z6981,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,Z7635,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5751 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z6540,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z7125,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3794,Z7839,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z160,Z4718,Z160,Z160⟩,⟨Z1039,Z6063,Z1039,Z1039⟩,⟨Z2203,Z6747,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z7279 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z375,(R (R Z5013 u76 76) u100 100),Z375,Z375⟩,⟨(R u26 Z1307 26),(R Z6188 u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2476 u44 44),Z6880,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3296 127),(R Z7508 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5458 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R Z7019 u104 104),Z2665,Z2665⟩,⟨Z3589,(R Z7669 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),Z5834,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,(R Z6575 u104 104),Z1978,Z1978⟩,⟨(R u49 Z2932 49),Z7159,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,Z5954,Z948,Z948⟩,⟨Z2039,(R Z6638 u104 104),Z2039,Z2039⟩,⟨(R u106 Z3008 106),(R (R Z7207 u82 82) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4827 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R Z6102 u82 82),Z1171,Z1171⟩,⟨Z2319,Z6784,Z2319,Z2319⟩,⟨(R u118 Z3214 118),Z7342,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5146 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1397 26),(R Z6222 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2528 113),(R Z6911 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,(R (R Z7548 u88 88) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z704,(R (R Z5662 u32 32) u96 96),Z704,Z704⟩,⟨Z1788,Z6454,Z1788,Z1788⟩,⟨Z2700,Z7072,Z2700,Z2700⟩,⟨Z3684,Z7729,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z5991,Z974,Z974⟩,⟨(R Z2108 u42 42),Z6699,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R Z7229 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z275,(R Z4866 u100 100),Z275,Z275⟩,⟨(R u26 Z1241 26),Z6130,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u38 Z2357 38),(R Z6811 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3242 63),Z7374,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z518 15),Z5254,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R Z6268 u104 104),Z1447,Z1447⟩,⟨(R u49 Z2549 49),(R Z6951 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z7596,Z3460,Z3460⟩⟩,⟨⟨Z723,(R (R Z5739 u32 32) u96 96),Z723,Z723⟩,⟨Z1830,(R Z6506 u104 104),Z1830,Z1830⟩,⟨(R u118 (R u86 Z2797 86) 118),Z7108,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3758,(R Z7779 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4546 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z6035 u82 82),Z990,Z990⟩,⟨(R u106 Z2172 106),Z6732,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3112,(R Z7256 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1295 26),Z6167,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2398 u102 102),Z6845,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),(R Z7473 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z590 u44 44),Z5289,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1507 26),(R Z6354 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2622 113),Z6991,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z7643,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),(R Z5765 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1928 38),Z6546,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2855,(R Z7130 u104 104),Z2855,Z2855⟩,Z3827⟩⟩,⟨⟨⟨Z165,(R Z4747 u76 76),Z165,Z165⟩,⟨(R u86 Z1052 86),Z6071,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2218 108),(R Z6752 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),Z7297,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z5047 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,(R Z6195 u82 82),Z1364,Z1364⟩,⟨(R u108 Z2492 108),Z6889,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3318,(R Z7513 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5462 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6406,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z7035,Z2669,Z2669⟩,⟨Z3632,Z7688,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z788 79),Z5859,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z6588,Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z7176 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5879,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6602 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7185 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4764,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),Z6079,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6757 u82 82) u104 104),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3177,(R (R Z7313 u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5068,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1375,(R Z6202 u82 82),Z1375,Z1375⟩,⟨(R u49 Z2511 49),Z6895,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7522 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z5602 u32 32) u96 96),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,(R Z7042 u82 82),Z2682,Z2682⟩,⟨Z3642,Z7696,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4209 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R Z5963 u82 82),Z960,Z960⟩,⟨(R u38 Z2044 38),(R Z6644 u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3045 127),(R Z7215 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1188,Z6108,Z1188,Z1188⟩,⟨Z2338,(R Z6794 u88 88),Z2338,Z2338⟩,⟨Z3222,Z7352,Z3222,Z3222⟩⟩,⟨⟨Z459,Z5179,Z459,Z459⟩,⟨(R u26 Z1408 26),Z6236,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2533 113),Z6922,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,Z7568,Z3434,Z3434⟩⟩,⟨⟨Z710,(R (R (R Z5712 u32 32) u96 96) u100 100),Z710,Z710⟩,⟨(R Z1812 u100 100),(R Z6466 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7085 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3699,(R Z7741 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4524 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,(R Z6003 u104 104),Z979,Z979⟩,⟨(R u106 Z2119 106),(R Z6714 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3097 u44 44),(R Z7238 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u86 Z287 86),Z4890,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1282 u90 90),Z6138,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2368 38),(R Z6822 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3251 127),Z7412,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5264 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,Z6291,Z1480,Z1480⟩,⟨(R u113 Z2570 113),Z6959,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z7614 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5744 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z6531,Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z7115,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3763,(R Z7800 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4578 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6048 u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6737,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3117 108),(R Z7268 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z353,(R (R (R Z5004 u32 32) u76 76) u96 96),Z353,Z353⟩,⟨(R u26 Z1300 26),(R Z6176 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6856 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5305,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R Z6368 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6998,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,Z7651,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z754 79),(R Z5783 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1937 38),Z6559,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2883 u54 54),Z7144,(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u22 22),Z5890,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z2032 38),Z6616,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2986 u42 42),(R (R Z7195 u82 82) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4773 u32 32) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6088,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6765 u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3200,Z7320,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5127 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R (R Z6207 u82 82) u104 104),Z1388,Z1388⟩,⟨(R u49 Z2516 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3351,(R Z7528 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z693,(R (R Z5607 u32 32) u96 96),Z693,Z693⟩,⟨(R (R Z1761 u100 100) u102 102),Z6426,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2691,(R (R Z7046 u82 82) u104 104),Z2691,Z2691⟩,⟨Z3658,(R Z7705 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4326 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,Z5971,Z966,Z966⟩,⟨Z2048,Z6663,Z2048,Z2048⟩,⟨(R u127 Z3056 127),(R Z7219 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z247,(R (R Z4855 u32 32) u96 96),Z247,Z247⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z6116 u88 88),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2345,(R Z6798 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z7359,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z5212 u100 100),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1429,Z6246,Z1429,Z1429⟩,⟨(R u113 Z2537 113),Z6929,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3445,Z7578,Z3445,Z3445⟩⟩,⟨⟨Z715,(R (R (R Z5716 u32 32) u96 96) u100 100),Z715,Z715⟩,⟨Z1817,Z6490,Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z7096,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z7751 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4536 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z983,Z6026,Z983,Z983⟩,⟨Z2135,Z6721,Z2135,Z2135⟩,⟨(R u108 Z3105 108),(R Z7245 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4899,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R Z6144 u104 104),Z1287,Z1287⟩,⟨(R u106 Z2380 106),Z6830,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),(R Z7437 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z567,(R Z5269 u100 100),Z567,Z567⟩,⟨Z1494,Z6316,Z1494,Z1494⟩,⟨Z2594,Z6974,Z2594,Z2594⟩,⟨Z3496,Z7631,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5748 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z6536,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z7120,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,(R Z7827 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z146,Z4680,Z146,Z146⟩,⟨(R Z1021 u88 88),Z6058,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2181 106),(R Z6741 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3128 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z366,(R (R (R Z5009 u32 32) u76 76) u96 96),Z366,Z366⟩,⟨(R u26 Z1304 26),(R Z6182 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6866 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7503 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z643,(R (R Z5432 u32 32) u96 96),Z643,Z643⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6387 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z7012,Z2647,Z2647⟩,⟨Z3575,(R Z7660 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),Z5825,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6568,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2912,(R Z7154 u104 104),Z2912,Z2912⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4006 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z5931,Z939,Z939⟩,⟨Z2036,Z6627,Z2036,Z2036⟩,⟨Z3002,(R (R Z7204 u82 82) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z212 1),Z4781,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1155,Z6098,Z1155,Z1155⟩,⟨Z2303,Z6776,Z2303,Z2303⟩,⟨(R u118 Z3208 118),Z7333,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5143 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z6218 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6907 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R (R Z7539 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z697,(R (R Z5659 u32 32) u96 96),Z697,Z697⟩,⟨Z1785,Z6447,Z1785,Z1785⟩,⟨(R Z2697 u100 100),Z7057,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3680,(R Z7715 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4428 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z5978,Z971,Z971⟩,⟨(R Z2104 u42 42),Z6690,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),(R Z7226 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4860 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6124,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2351,(R Z6805 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3238 63),Z7367,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5243,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6260,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),(R Z6946 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,Z7587,Z3455,Z3455⟩⟩,⟨⟨Z720,(R (R Z5730 u32 32) u96 96),Z720,Z720⟩,⟨Z1824,Z6496,Z1824,Z1824⟩,⟨(R u118 (R u86 Z2788 86) 118),Z7104,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3735,(R Z7769 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4540 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z987,Z6031,Z987,Z987⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6728,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3109 108),(R (R Z7250 u82 82) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1292 26),Z6158,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2387 106),Z6838,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),Z7450,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z5275 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1499,Z6348,Z1499,Z1499⟩,⟨(R u49 Z2606 49),Z6982,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3506,(R Z7636 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5752 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z6542 u104 104),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z7127,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨Z161,(R Z4733 u76 76),Z161,Z161⟩,⟨(R Z1046 u22 22),Z6064,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6748 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7280 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z377,(R (R Z5017 u76 76) u100 100),Z377,Z377⟩,⟨(R u26 Z1308 26),(R Z6190 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2477 u44 44),Z6882,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3298 127),(R Z7509 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5459 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2666,(R Z7021 u104 104),Z2666,Z2666⟩,⟨Z3595,(R Z7670 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z765 15),Z5853,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1999,(R Z6576 u104 104),Z1999,Z1999⟩,⟨(R u113 Z2940 113),Z7169,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z949,Z5955,Z949,Z949⟩,⟨Z2040,(R Z6639 u104 104),Z2040,Z2040⟩,⟨(R Z3013 u90 90),(R (R (R Z7208 u82 82) u88 88) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4828 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R Z6103 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,(R Z6786 u104 104),Z2326,Z2326⟩,⟨(R u118 Z3217 118),Z7344,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5147 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1398 26),(R Z6223 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2529 113),(R Z6913 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R (R Z7549 u88 88) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z706,(R Z5666 u100 100),Z706,Z706⟩,⟨Z1789,Z6456,Z1789,Z1789⟩,⟨(R u49 Z2719 49),Z7081,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,Z7733,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z975,Z5994,Z975,Z975⟩,⟨(R u106 Z2110 106),Z6700,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,(R (R Z7231 u82 82) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z276 86),(R Z4867 u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,Z6131,Z1273,Z1273⟩,⟨Z2358,Z6815,Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z7380 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,Z6272,Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R (R Z6952 u88 88) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R Z7598 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5740 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1831,(R Z6507 u104 104),Z1831,Z1831⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7109,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3759,(R Z7781 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4548 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R Z6036 u82 82),Z1004,Z1004⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6733,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u108 Z3113 108),(R (R Z7258 u82 82) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4964 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),Z6168,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2401,Z6847,Z2401,Z2401⟩,⟨Z3264,Z7487,Z3264,Z3264⟩⟩,⟨⟨(R Z591 u44 44),Z5290,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,(R Z6356 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6992,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z7644,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z749 79),(R Z5774 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1929 38),Z6547,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,Z7134,Z2859,Z2859⟩,Z3828⟩⟩,⟨⟨⟨Z167,(R Z4749 u76 76),Z167,Z167⟩,⟨(R u86 Z1053 86),Z6072,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2219 108),(R Z6753 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),(R Z7308 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z5052 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R Z6196 u82 82),Z1366,Z1366⟩,⟨(R u108 Z2493 108),Z6890,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3319,(R Z7514 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5463 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6408,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2670,(R Z7038 u82 82),Z2670,Z2670⟩,⟨Z3633,Z7689,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z793 79),Z5863,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,Z6591,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z7177 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5883,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6603 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R Z7189 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z190 u100 100),Z4766,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z6080,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6760 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3196,(R Z7316 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z406,Z5069,Z406,Z406⟩,⟨Z1376,(R Z6203 u82 82),Z1376,Z1376⟩,⟨(R u49 Z2512 49),Z6898,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3327,(R Z7523 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z690,(R (R Z5604 u32 32) u96 96),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R Z7043 u82 82),Z2684,Z2684⟩,⟨Z3644,(R Z7698 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4210 u32 32) u96 96),Z35,Z35⟩,⟨Z961,(R Z5964 u82 82),Z961,Z961⟩,⟨(R u38 Z2045 38),(R Z6650 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3049 127),(R Z7216 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4851 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1189,Z6110,Z1189,Z1189⟩,⟨Z2342,(R Z6795 u88 88),Z2342,Z2342⟩,⟨(R u118 Z3223 118),Z7354,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z460,Z5186,Z460,Z460⟩,⟨(R u26 Z1409 26),(R Z6240 u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2534 113),Z6923,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3436,Z7569,Z3436,Z3436⟩⟩,⟨⟨Z712,(R (R (R Z5713 u32 32) u96 96) u100 100),Z712,Z712⟩,⟨(R Z1813 u100 100),(R Z6467 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,Z7744,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4530 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z6007,Z980,Z980⟩,⟨Z2121,Z6718,Z2121,Z2121⟩,⟨Z3099,(R Z7240 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u86 Z290 86),Z4894,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1283 u90 90),Z6140,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2375 106),Z6826,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3252 127),Z7422,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5265 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1483,Z6292,Z1483,Z1483⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6964 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3489,(R Z7615 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5745 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1873 38),Z6532,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),Z7117,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,(R Z7802 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4634,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6050,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6738,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3119,(R Z7269 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z356,(R (R (R Z5006 u32 32) u76 76) u96 96),Z356,Z356⟩,⟨(R u26 Z1301 26),(R (R Z6178 u82 82) u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6860,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7500 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5307,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1546 86),(R (R Z6374 u88 88) u104 104),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2635 113),(R Z7002 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3550,(R Z7653 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z755 79),(R Z5787 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1939 38),Z6560,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u118 Z2886 118),(R Z7145 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5911,Z917,Z917⟩,⟨(R u38 Z2033 38),Z6619,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2992,(R Z7201 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z200 1),(R Z4774 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z6090,Z1129,Z1129⟩,⟨Z2295,Z6767,Z2295,Z2295⟩,⟨(R Z3201 u54 54),Z7321,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R (R Z6208 u82 82) u104 104),Z1389,Z1389⟩,⟨(R u49 Z2517 49),(R Z6904 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3352,(R Z7530 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z694,Z5628,Z694,Z694⟩,⟨Z1765,Z6434,Z1765,Z1765⟩,⟨(R Z2694 u100 100),(R Z7049 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3671,Z7708,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4328 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,(R Z5974 u88 88),Z967,Z967⟩,⟨Z2050,Z6670,Z2050,Z2050⟩,⟨(R u127 Z3057 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4856 u32 32) u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6118,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2347,(R (R Z6799 u88 88) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z7362,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u42 42),Z5218,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6248,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6931,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R Z7581 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z716,(R (R Z5727 u32 32) u96 96),Z716,Z716⟩,⟨Z1819,Z6492,Z1819,Z1819⟩,⟨(R u113 Z2745 113),Z7097,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,(R Z7753 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4537 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z984,Z6027,Z984,Z984⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6722,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3106,(R Z7247 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z320 15),Z4900,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z6148,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u106 Z2381 106),(R Z6832 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3256 127),Z7443,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z576,(R Z5272 u100 100),Z576,Z576⟩,⟨Z1495,(R Z6322 u104 104),Z1495,Z1495⟩,⟨(R u49 Z2596 49),(R Z6975 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,Z7633,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5749 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z6538,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z7121 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3774,(R Z7829 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z158,Z4684,Z158,Z158⟩,⟨(R (R Z1022 u82 82) u88 88),Z6060,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u106 Z2187 106),Z6744,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3140 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z369,(R (R (R Z5010 u32 32) u76 76) u96 96),Z369,Z369⟩,⟨(R u26 Z1305 26),(R Z6184 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2454,(R Z6868 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7504 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5443 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6390 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2656,Z7013,Z2656,Z2656⟩,⟨Z3578,Z7663,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),Z5828,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1950 38) u54 54),Z6572,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u49 Z2920 49),(R Z7155 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z5943,Z940,Z940⟩,⟨Z2037,Z6628,Z2037,Z2037⟩,⟨(R u106 Z3003 106),(R (R Z7205 u82 82) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z213 1),Z4783,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,Z6099,Z1167,Z1167⟩,⟨Z2304,Z6778,Z2304,Z2304⟩,⟨(R u118 Z3211 118),(R Z7336 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5144 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z6219 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6909 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7542 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z702,(R (R Z5660 u32 32) u96 96),Z702,Z702⟩,⟨Z1786,Z6448,Z1786,Z1786⟩,⟨(R Z2698 u100 100),Z7067,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3682,(R Z7717 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4470 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,Z5982,Z972,Z972⟩,⟨(R Z2105 u42 42),Z6691,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,(R Z7227 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u38 Z265 38),(R Z4864 u100 100),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1235,Z6126,Z1235,Z1235⟩,⟨Z2352,Z6806,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R Z7370 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,(R (R Z5247 u32 32) u96 96),Z512,Z512⟩,⟨(R (R Z1445 u76 76) u96 96),Z6264,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2544 49),(R Z6947 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z7590 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z721,(R (R Z5731 u32 32) u96 96),Z721,Z721⟩,⟨Z1825,Z6500,Z1825,Z1825⟩,⟨(R u118 (R u86 Z2792 86) 118),Z7106,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3738,Z7772,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4542 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z6032,Z988,Z988⟩,⟨(R u106 Z2169 106),Z6730,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3110,(R Z7253 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1293 26),Z6159,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2390,Z6839,Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R Z7454 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5276 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,(R Z6350 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R Z6985 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,Z7640,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z746 79),(R Z5762 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1925 38),(R Z6543 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2850 127),Z7128,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩,⟨⟨⟨Z162,(R (R (R Z4740 u32 32) u76 76) u96 96),Z162,Z162⟩,⟨(R Z1048 u22 22),Z6067,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z6750 u82 82) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7289 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z380,(R (R Z5018 u76 76) u100 100),Z380,Z380⟩,⟨Z1341,(R Z6192 u82 82),Z1341,Z1341⟩,⟨Z2478,(R Z6884 u82 82),Z2478,Z2478⟩,⟨(R Z3316 u96 96),(R Z7511 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5460 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,(R Z6400 u88 88),Z1659,Z1659⟩,⟨Z2667,Z7026,Z2667,Z2667⟩,⟨Z3613,(R Z7672 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z767 15),Z5854,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z6579,Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z7171,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4146 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,Z5956,Z950,Z950⟩,⟨(R u38 Z2041 38),(R Z6640 u104 104),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3024 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4836,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z6104 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2329,Z6790,Z2329,Z2329⟩,⟨(R u118 Z3218 118),(R Z7346 u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5151 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1402,(R Z6230 u82 82),Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R Z6914 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R (R Z7551 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z707,Z5700,Z707,Z707⟩,⟨Z1791,Z6458,Z1791,Z1791⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7082 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3690,(R Z7734 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,Z5995,Z976,Z976⟩,⟨(R u106 Z2112 106),Z6706,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3094 u44 44),(R Z7232 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),Z4877,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,Z6132,Z1274,Z1274⟩,⟨(R u38 Z2362 38),Z6817,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3248 127),Z7396,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5260 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z6279,Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R Z6953 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,Z7604,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5741 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,Z6511,Z1834,Z1834⟩,⟨Z2806,Z7110,Z2806,Z2806⟩,⟨Z3760,Z7791,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4550 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z6040,Z1005,Z1005⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6734 u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u108 Z3114 108),(R Z7262 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),(R Z6170 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6849 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7489 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,Z5299,Z618,Z618⟩,⟨(R u26 Z1519 26),(R Z6358 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2624 113),Z6993,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7645 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),(R Z5775 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),Z6555,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2865,Z7136,Z2865,Z2865⟩,Z3829⟩⟩,⟨⟨⟨Z173,(R (R Z4757 u32 32) u96 96),Z173,Z173⟩,⟨(R u86 Z1057 86),(R Z6074 u104 104),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2223 108),(R Z6754 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),(R Z7309 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5054 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,(R Z6198 u82 82),Z1369,Z1369⟩,⟨(R Z2504 u104 104),Z6891,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R (R Z7515 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),Z5484,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6410,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2671,(R (R Z7039 u82 82) u88 88),Z2671,Z2671⟩,⟨Z3637,(R Z7690 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5864,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2019,Z6598,Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z7178 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32800 ok32800)
