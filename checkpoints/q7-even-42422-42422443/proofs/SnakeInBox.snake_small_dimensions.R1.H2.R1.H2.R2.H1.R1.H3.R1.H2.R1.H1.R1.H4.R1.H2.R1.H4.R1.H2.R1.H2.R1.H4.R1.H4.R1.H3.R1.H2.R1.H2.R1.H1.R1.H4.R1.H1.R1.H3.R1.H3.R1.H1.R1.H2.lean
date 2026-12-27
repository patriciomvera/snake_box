import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35124 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 7674737350748855124028) (lf 90117)) (node (lf 100617059377319) (lf 9150593959243499175976) (lf 100617059377319) (lf 100617059377319)) (node (lf 100948774286038799349235726) (lf 860285395295158292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 9002920909869565952008) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 13087408144) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 1008908577555300404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 909824987639660594) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130805) (lf 1098999263142838284) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836931262867980292) (lf 95667175669776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 136354072559706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 108864469794886) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 6936804525309719674918) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 100066027552796) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 860280996443275272) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 6936642379230459625480) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 828760194950823986) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3473761) (lf 7748524331441874059332) (lf 1204363)) (node (lf 57728185999399) (lf 11543412780) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125265038) (lf 1004418175557320724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415221) (lf 936830091722391564) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301739535) (lf 1597492) (lf 5301739535) (lf 5301739535)) (node (lf 1369155862459154472) (lf 1135039055815114804) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 9076798001593970114710) (lf 1004417078461595704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 801722104512135188) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 8264979093723850162192) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695248) (lf 1098989367538212938) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 882796793409601574) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 981870486714220572) (lf 221199) (lf 221199)) (node (lf 6912860231) (lf 990866691188293640) (lf 6912860231) (lf 6912860231)) (node (lf 7181262891) (lf 7748380183268449107976) (lf 7181262891) (lf 7181262891)) (node (lf 3391797) (lf 9002902918560800620594) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3342701) (lf 990899677409542212) (lf 1105927)) (node (lf 102816082665643) (lf 9298239971626505338924) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448465) (lf 882810541465698342) (lf 14027448465) (lf 14027448465)) (node (lf 138555110105330) (lf 936846584397053964) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5435957261) (lf 14631329882) (lf 5435957261) (lf 5435957261)) (node (lf 133053390676114) (lf 117660227125306) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003542139083) (lf 105015977803836) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 7748479269057321205780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1515669) (lf 1080943082922999824) (lf 1515669) (lf 1515669)) (node (lf 7010609527555859234970) (lf 1117024657037197396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 122609640243282) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 6936804527508742930474) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 95668786282536) (lf 1564823) (lf 1564823)) (node (lf 7047094343) (lf 122606686879756) (lf 7047094343) (lf 7047094343)) (node (lf 1957999) (lf 9002812823478508863496) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 3187075) (lf 1098989367538286666) (lf 1140924423)) (node (lf 59926403964941) (lf 136351119769646) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 860288695306485802) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 891820483057057804) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 85771570872336) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950764785684) (lf 131955220676686) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 51133398294557) (lf 107764958167108) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 9002920916466635718676) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627475) (lf 6862945485923151052828) (lf 12550627475) (lf 12550627475)) (node (lf 11658617006051033448476) (lf 122605479125012) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7852630117) (lf 134155384815724) (lf 7852630117) (lf 7852630117)) (node (lf 3227925) (lf 882798992432857130) (lf 3227925) (lf 3227925))) (node (node (lf 417827) (lf 117659019165736) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 114355585286156) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 9002857859474782650376) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 945857083797553208) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 90119) (lf 3359067) (lf 936852083566051388) (lf 90119)) (node (lf 127005875314855) (lf 8264925065921484406828) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967755) (lf 1004403881905946644) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 8117513223126915891208) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 13087604776) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 688180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 105015306682418) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 6936723450620822208532) (lf 17249018041) (lf 17249018041))) (node (node (lf 83418980840616371454885892) (lf 927820693310439440) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 122608834936902) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 7748461264554416341030) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730837) (lf 9297996768450533867548) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 1004403881100640264) (lf 614467) (lf 614467)) (node (lf 8121032805) (lf 7748299118475156291592) (lf 8121032805) (lf 8121032805)) (node (lf 3326251) (lf 7674692309255023198258) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3162467) (lf 9002902928456405270596) (lf 872488965)) (node (lf 7046766601) (lf 131952938975276) (lf 7046766601) (lf 7046766601)) (node (lf 7583965263) (lf 81370840555540) (lf 7583965263) (lf 7583965263)) (node (lf 66528306045013) (lf 1098959680723648524) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745239183) (lf 12214362166) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 2040033) (lf 105015709368376) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 7305739396888977145876) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 117657408552976) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 9150593980134220103758) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450596896) (lf 1004423677142073424) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 909818391173873702) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 8265105201110486532124) (lf 778263) (lf 778263)) (node (lf 98531217821735768159698950) (lf 74773770788872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 9002758780282980319240) (lf 16846250155) (lf 16846250155)) (node (lf 3408183) (lf 9002947954557074407474) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 1098986069003436100) (lf 4765048839)) (node (lf 129205167038635) (lf 1080959575597154350) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206673) (lf 909832139229970470) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 891813885987192844) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817673) (lf 16107724912) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 136351925076026) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 891820484734795844) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852565098911132447113276) (lf 9002857866071852417044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1515657) (lf 8265105194513416765456) (lf 1515657) (lf 1515657)) (node (lf 9224227823600260169882) (lf 9150566962934502342742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 122610311299164) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 828755796904312874) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 819747494782468136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436383241) (lf 122607492284428) (lf 5436383241) (lf 5436383241)) (node (lf 7449927727) (lf 7674674271766769500168) (lf 7449927727) (lf 7449927727)) (node (lf 3227973) (lf 882806689014251576) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 114356457898064) (lf 9740061023700435124228)) (node (lf 59927477723149) (lf 1008901980485746734) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953375891) (lf 1004410480452206634) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 107759387836428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 6420223621556246741008) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 14630469716) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 107759388057668) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 8117513229723985657876) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 8043537106642709839900) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 105015709261880) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 846751500762972168) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 9002902914162754109482) (lf 3375389) (lf 3375389))) (node (node (lf 11544100996) (lf 136350717116456) (lf 11544100996) (lf 11544100996)) (node (lf 14698504331) (lf 122610311200780) (lf 14698504331) (lf 14698504331)) (node (lf 8657969261) (lf 7748515291257270468616) (lf 8657969261) (lf 8657969261)) (node (lf 3457359) (lf 9003002001051137835064) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 9002956967253887303740) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1080958476085526572) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405666967695) (lf 1004410478975811604) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 990866692060708872) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 11543085091) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154452497) (lf 16107044916) (lf 3154452497) (lf 3154452497)) (node (lf 1761367) (lf 122607492759602) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 9002758786880050085908) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771907383428) (lf 100065222246416) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119913) (lf 963883575726997582) (lf 66524279119913) (lf 66524279119913)) (node (lf 778331) (lf 945866978798223434) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 7674692302657953431590) (lf 2023647) (lf 2023647))) (node (node (lf 990895282853224602) (lf 119857237147676) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663171) (lf 1004410478170505224) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 9002677715489687502856) (lf 7584161833) (lf 7584161833)) (node (lf 3522863) (lf 9002857882564526833714) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 936856481612562500) (lf 4630618117)) (node (lf 11342766217) (lf 1008900880974118956) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434513) (lf 1098983322371915796) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389332) (lf 91266444738572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 13087752250) (lf 11745222791) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 136351656640566) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626206978123) (lf 882808887433527356) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 8117396136133673811988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416376969) (lf 136349106503696) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648939) (lf 1008923970718318676) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248821457) (lf 114356457824336) (lf 17248821457) (lf 17248821457)) (node (lf 17249018097) (lf 945847188192903206) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 9298167905236374257692) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 122604674187272) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68726792478765) (lf 9002776794681489833992) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277113) (lf 97863783481394) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 936857581392625734) (lf 13355786375)) (node (lf 1053944579064430763) (lf 102266258800686) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1728595) (lf 105014501376038) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1098979471933243404) (lf 8121147447) (lf 8121147447))) (node (node (lf 114359947894926) (lf 16912449571) (lf 114359947894926) (lf 114359947894926)) (node (lf 33538930286613) (lf 8265069188806141919290) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 1004413780731969604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 8117450179329202356244) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378251) (lf 8855419019271705673744) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860085) (lf 8855446081551400173658) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 1099000919389798492) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 7674692304856976687146) (lf 3227913) (lf 3227913))) (node (node (lf 1319069) (lf 1008898681950601256) (lf 1319069) (lf 1319069)) (node (lf 1477237857751449608) (lf 103360468844556) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16175194319) (lf 7231970428395444469768) (lf 16175194319) (lf 16175194319)) (node (lf 3162439) (lf 891813888269008952) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 9003002015344788996178) (lf 92918464454789)) (node (lf 3154468903) (lf 8855446057362144362542) (lf 3154468903) (lf 3154468903)) (node (lf 981902380672499858) (lf 122606955855914) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621122665) (lf 1098987168514752524) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161240211) (lf 6420241635954756255760) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 16912449620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 1099000917779185732) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007711) (lf 9003001981259928535060) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 9297933718055750565916) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198940) (lf 14966128703) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 990866690986311688) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 945849387216158762) (lf 3359007) (lf 3359007))) (node (node (lf 15302230148) (lf 963862685006069800) (lf 15302230148) (lf 15302230148)) (node (lf 14832722117) (lf 7248535564) (lf 14832722117) (lf 14832722117)) (node (lf 140753663541456) (lf 9002893888271801679880) (lf 140753663541456) (lf 140753663541456)) (node (lf 3162451) (lf 7305793462074738245692) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1098981670956892220) (lf 1597573)) (node (lf 3825541159) (lf 102266124582956) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 1004413777510744084) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 1098953083654602760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997285959254020) (lf 11677491246) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583670313) (lf 1008923970718318644) (lf 7583670313) (lf 7583670313)) (node (lf 14430134471) (lf 882810542673657912) (lf 14430134471) (lf 14430134471)) (node (lf 8255332411) (lf 6789203541226405904404) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237139) (lf 9297978747454954586128) (lf 1237139) (lf 1237139)) (node (lf 136901614297257) (lf 1135020364117213262) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 111063493050442) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 9002857875967457067046) (lf 1827007) (lf 1827007))) (node (node (lf 270359) (lf 138548935098396) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 936823495659749384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 6936723444023752441864) (lf 7315742795) (lf 7315742795)) (node (lf 3326257) (lf 882803390479368242) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 945863680867319876) (lf 13221568645)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1004400584578973734) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 93465468026892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 1597524) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 8265123229802647207990) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 945859282216828988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 7231970434992514236436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416458901) (lf 8855364976076177129488) (lf 12416458901) (lf 12416458901)) (node (lf 138001394393259) (lf 1135026961187029076) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 1004423677276291154) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 1098969576328986662) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 774711500521963560) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 81370235961356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 7674647250169005228040) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440955) (lf 7305757431078695960632) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 108858899759174) (lf 13355901063)) (node (lf 1417261) (lf 117659421818926) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 1098969576328912934) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 936852081955274764) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 123158389325908) (lf 1543675923) (lf 1543675923)) (node (lf 11363464596172608782356) (lf 9298167921729048674362) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 53332555817045) (lf 945863680263340100) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 7674737328758622568468) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361555) (lf 9298167898639304491024) (lf 10537361555) (lf 10537361555)) (node (lf 33538661785629) (lf 9298239996915272777818) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 134153237332072) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 7305793452179133595690) (lf 3260685) (lf 3260685))) (node (node (lf 1843361) (lf 102265856147496) (lf 1843361) (lf 1843361)) (node (lf 50033081278475) (lf 122608700391436) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 7748479262460251439112) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 936849884542795832) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1098999263142936668) (lf 1138699)) (node (lf 96218744414351) (lf 981884780365135924) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 1004406082942500914) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 1098992666072973324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29139004465171) (lf 8264916043329066860560) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 136353804124246) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 945864779774967878) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 765703203097755686) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280084) (lf 10469408796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 666607518017028104) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 6124985639985762959368) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 1098971775352274986) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120685952419553314) (lf 8265105207707556298792) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14765605060) (lf 134155384815628) (lf 14765605060) (lf 14765605060)) (node (lf 140753663541456) (lf 891787499989942280) (lf 140753663541456) (lf 140753663541456)) (node (lf 3342675) (lf 8117450201319434911804) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 891816087292264508) (lf 155653)) (node (lf 96218610196615) (lf 9150666016837537234984) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 801722103908155412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 936823496263729160) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1080966172666970164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 936846585403932722) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 7248609292) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981046450943836164) (lf 7895990169053459496976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 138553095848026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 108858631249990) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 7231952430489609371686) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730843) (lf 9297978754052024352796) (lf 121508719730843) (lf 121508719730843)) (node (lf 1597507) (lf 860285394489851912) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 7231790284410349322248) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195179) (lf 828760195219259442) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3490145) (lf 8117459212916736180292) (lf 1597587)) (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 990873288258060308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 945837291111350284) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 131948911951907) (lf 5301985295) (lf 5301985295)) (node (lf 11216124825265393434640) (lf 102266795671606) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 16711950551) (lf 1004418177973239864) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 9002812830075578630164) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 9297996761853464100880) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 9298122896727891165262) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600452128) (lf 945870277333106768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 882796793678037030) (lf 8658067553) (lf 8658067553))) (node (node (lf 516123) (lf 1008892084881096732) (lf 516123) (lf 516123)) (node (lf 5302181895) (lf 1004423672310235144) (lf 5302181895) (lf 5302181895)) (node (lf 16040943819) (lf 8117315064743311228936) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 9002920932959310135346) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 9003002007648207601732) (lf 2617319431)) (node (lf 96218878664843) (lf 9298276000423524368428) (lf 96218878664843) (lf 96218878664843)) (node (lf 132506252353743) (lf 882796792805621798) (lf 132506252353743) (lf 132506252353743)) (node (lf 136355885498596) (lf 1098976173398310924) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 2214731785) (lf 15033172003) (lf 2214731785) (lf 2214731785)) (node (lf 1089973376620322962) (lf 119859250413626) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733373595) (lf 103361341546556) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 8117414150532183326740) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458889) (lf 1116971880478834704) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 1135039055815114836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 1098993765584724050) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 7231952432688632627242) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 783718699776720936) (lf 1826967) (lf 1826967)) (node (lf 5436399625) (lf 105014769303564) (lf 5436399625) (lf 5436399625)) (node (lf 7584211047) (lf 6936804508817045258248) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924421) (lf 3219847) (lf 1098989367538319434) (lf 1140924421)) (node (lf 4094009357) (lf 138550143057966) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020455122562727954) (lf 1004403883382341674) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 936856480001851404) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 702640712344371216) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136852) (lf 136353267253326) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 68725718605853) (lf 107759119622212) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 936830093333495828) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698111123) (lf 92369446043676) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734476825231388) (lf 105013293342740) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7315693637) (lf 666607512983797768) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 882798992701292586) (lf 3277077) (lf 3277077))) (node (node (lf 11611218053) (lf 119858042454056) (lf 11611218053) (lf 11611218053)) (node (lf 14698537163) (lf 115455096930316) (lf 14698537163) (lf 14698537163)) (node (lf 7584211053) (lf 7305793433487435923464) (lf 7584211053) (lf 7584211053)) (node (lf 3359055) (lf 945857084065988664) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 936852083834486844) (lf 155655)) (node (lf 100617059360903) (lf 8855220876281263800364) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 846758100181942292) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 945830695518486536) (lf 16443662547) (lf 16443662547))) (node (node (lf 909820593553129611) (lf 92364614426664) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3154485289) (lf 14362001460) (lf 3154485289) (lf 3154485289)) (node (lf 64327135043605) (lf 97863514972210) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 7231871355800711905300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981059645553156100) (lf 79170474770448) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339772813353) (lf 136355548954736) (lf 31339772813353) (lf 31339772813353)) (node (lf 1135030266232520860) (lf 1098987168514957382) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 828753597881057318) (lf 2056415) (lf 2056415))) (node (node (lf 846764701413228692) (lf 113260167282716) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 680003) (lf 860290892048072712) (lf 680003) (lf 680003)) (node (lf 7047258153) (lf 8117233999950018412552) (lf 7047258153) (lf 7047258153)) (node (lf 3359023) (lf 7748479285549995622450) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 909834883848290372) (lf 1409359877)) (node (lf 57728185999369) (lf 136350985551916) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465169) (lf 122605479460884) (lf 5436465169) (lf 5436465169)) (node (lf 66528306044981) (lf 828753594659684364) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892722831) (lf 13087719478) (lf 13892722831) (lf 13892722831)) (node (lf 32439284441139) (lf 119858981978166) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644833494) (lf 122607895412792) (lf 16644833494) (lf 16644833494)) (node (lf 16846250203) (lf 7453313349478921994260) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659209) (lf 119856431841296) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 9298167932724164952142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305041) (lf 114356189265983) (lf 15101305041) (lf 15101305041)) (node (lf 17249050873) (lf 936839988938145830) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 8265123215508996046876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 122604674154504) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 7231889363602151653384) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 945853785262669874) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 909835983359918150) (lf 9597689991)) (node (lf 102816082649227) (lf 1135002771930906670) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948497) (lf 990896932522786854) (lf 16174948497) (lf 16174948497)) (node (lf 8121147507) (lf 936849882931986444) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662170760) (lf 16643981347) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538661834773) (lf 138550948364346) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407790235) (lf 1004411581708681284) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 7305793440084505690132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 828750302433935496) (lf 8855401004873196158992) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1548349) (lf 9298140915524447191126) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 120953527591004) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 828755797172748330) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 11274715176) (lf 2214830097) (lf 2214830097)) (node (lf 7046995977) (lf 105015708942348) (lf 7046995977) (lf 7046995977)) (node (lf 7449731119) (lf 828737105206640648) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 882806689282687032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9731907719) (lf 3441021) (lf 1098992666073170000) (lf 9731907719)) (node (lf 12684992683) (lf 1116988373153251374) (lf 12684992683) (lf 12684992683)) (node (lf 133605092909203) (lf 1004411579963850794) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 1098986069003108364) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 756683905725431824) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 15033172052) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718556701) (lf 122608700719172) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 945837292588253204) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 8264898035527627112476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 107764958093380) (lf 139100905906333) (lf 139100905906333)) (node (lf 2007269) (lf 882780298318807048) (lf 2007269) (lf 2007269)) (node (lf 3391773) (lf 909820590197129258) (lf 3391773) (lf 3391773))) (node (node (lf 15302230184) (lf 138549740404776) (lf 15302230184) (lf 15302230184)) (node (lf 8634058124478159274122) (lf 12818645004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194641) (lf 8117450172732132589576) (lf 7584194641) (lf 7584194641)) (node (lf 3490127) (lf 101162318364728) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 990895279094595644) (lf 1106053)) (node (lf 1035927981128999046) (lf 1135001672419278892) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532717255) (lf 891794096455729172) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 9003001974662858768392) (lf 16846315731) (lf 16846315731))) (node (node (lf 80999653353768227677749252) (lf 11543273516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583686697) (lf 16643981364) (lf 7583686697) (lf 7583686697)) (node (lf 12618104422856248672326) (lf 1098983324385181746) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 6936741465019331723284) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 819734302656217104) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364200) (lf 981897974504915022) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778327) (lf 1004418179181199434) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 8117414160427787976742) (lf 2023615) (lf 2023615))) (node (node (lf 990895282651873428) (lf 123155772080156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 891817738707189768) (lf 1728707) (lf 1728707)) (node (lf 8121032745) (lf 6272640657369000624136) (lf 8121032745) (lf 8121032745)) (node (lf 3211569) (lf 7305793456577180106802) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 936856481880997956) (lf 4630683653)) (node (lf 101716168335497) (lf 1116987273641623596) (lf 101716168335497) (lf 101716168335497)) (node (lf 7584096337) (lf 1099000914557960212) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582389300) (lf 91266713174028) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706439) (lf 13826023502) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 138550679928886) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 1004411581171810364) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 828743702276407316) (lf 2072701) (lf 2072701))) (node (node (lf 1237129) (lf 138548129792016) (lf 1237129) (lf 1237129)) (node (lf 103916399648923) (lf 1080981565829988436) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101206689) (lf 122609506025552) (lf 15101206689) (lf 15101206689)) (node (lf 17249018081) (lf 9002956955159259398182) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 6420241649148895789096) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 1098953083654496264) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930661) (lf 6936777487219280986120) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326265) (lf 1098976173398753330) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 9002947965552190685254) (lf 11208351879)) (node (lf 1053937981860438154) (lf 8855274920576303972398) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 50033618231379) (lf 122606687420454) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 882808885621522444) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155233928) (lf 16912449603) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524332597) (lf 1008908577555513402) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029609626) (lf 936856481008582724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 882786897804951572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 9298140877041540218896) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 9150593986731289870426) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 12818677864) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 846770195413827626) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 100066832859176) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857751433224) (lf 122608163454988) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16175194287) (lf 7305757404690416893960) (lf 16175194287) (lf 16175194287)) (node (lf 3375433) (lf 891813888537444408) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11342520453) (lf 3383707) (lf 1098993765584797778) (lf 11342520453)) (node (lf 3154436111) (lf 12214255668) (lf 3154436111) (lf 3154436111)) (node (lf 1089988771729391762) (lf 1098971775352168490) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 111057654333452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 774698304234946576) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 119861129461846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788973043740) (lf 909835982755938374) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007679) (lf 81371109064724) (lf 1007679) (lf 1007679))) (node (node (lf 51129237020685) (lf 783712100559470620) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429847708) (lf 105012487356424) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274535) (lf 74773770108936) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 990885383489945642) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 1008898681950863400) (lf 1368103) (lf 1368103)) (node (lf 14832771269) (lf 14966161420) (lf 14832771269) (lf 14832771269)) (node (lf 17181843694) (lf 7453376393276635529224) (lf 17181843694) (lf 17181843694)) (node (lf 3227987) (lf 7453367414664683094076) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1098981670956924988) (lf 1138823)) (node (lf 2751782921) (lf 8264979109117012951084) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125297862) (lf 936830092729516052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 828743699054886924) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997286160605188) (lf 13087653934) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583670289) (lf 1008926169741606964) (lf 7583670289) (lf 7583670289)) (node (lf 16577650899) (lf 882806688410271800) (lf 16577650899) (lf 16577650899)) (node (lf 8255266875) (lf 6936777493816350752788) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237127) (lf 102264245534736) (lf 1237127) (lf 1237127)) (node (lf 16711622839) (lf 8043744299713359953998) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 111057654505546) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 7305793449980110340134) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 7896134290838605381660) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 1004417075240370184) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 7231871349203642138632) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 882803390747803698) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1220741) (lf 3244397) (lf 945863681135755332) (lf 1220741)) (node (lf 32438747504683) (lf 9150593961442522431532) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 860288695038050342) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028069) (lf 93465736462348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973577) (lf 14362001443) (lf 1140973577) (lf 1140973577)) (node (lf 102266796662930) (lf 8855446061760190873654) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733439179) (lf 990895278490615868) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 7305757411287486660628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319061) (lf 9150512881256066826256) (lf 1319061) (lf 1319061)) (node (lf 102816351084699) (lf 1080987063388209236) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 115455701016658) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1098969576329019430) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 8855211866882985787432) (lf 1564827) (lf 1564827)) (node (lf 5436399685) (lf 122605478772748) (lf 5436399685) (lf 5436399685)) (node (lf 13429788193594314407980) (lf 7748434226463977652232) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506491) (lf 846777891995222072) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1098987168515031110) (lf 13356032135)) (node (lf 4094009387) (lf 119858445107246) (lf 4094009387) (lf 4094009387)) (node (lf 50033618214931) (lf 1099000915765919782) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 103361072824332) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 131948912214051) (lf 1812111379) (lf 1812111379)) (node (lf 11363716799950966136882) (lf 13825114190) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057755) (lf 1004418178778546244) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 891794097059708948) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 9150666003643397701648) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810925) (lf 9150666047623862812768) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 134148204068959) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 7453367404769078444074) (lf 3293453) (lf 3293453))) (node (node (lf 15100813457) (lf 8264979106917989695528) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519692063694914) (lf 108858027065356) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 8117414143935113560072) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 936849884811231288) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885787659) (lf 3539327) (lf 1098999263142969436) (lf 2885787659)) (node (lf 131403384971431) (lf 1080963973643681844) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 882810542271004722) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872496543863466164280) (lf 115455700910092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801122323) (lf 8855211853688846254096) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418983) (lf 138552827412566) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 1004418178912763974) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 7748434242956652068902) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 85767544537116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1004384089891045384) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 6272559592575707807752) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 6936804531906789441586) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 8265123222106065813544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14765654212) (lf 860278798225293332) (lf 14765654212) (lf 14765654212)) (node (lf 17181843664) (lf 891787500258377736) (lf 17181843664) (lf 17181843664)) (node (lf 3424597) (lf 882808888037507132) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 891816087560699964) (lf 286725)) (node (lf 127005338443943) (lf 9298239969427482083368) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 1004400583371014164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111830139851395719213236274) (lf 936823496532164616) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476885643) (lf 1008892084880695324) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 1135009369000722484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 945853783786119218) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018101) (lf 134148204068876) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981059645553156114) (lf 8855220860888101011472) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 122608834904134) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 7305739406784581795878) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 102265050841116) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 1004400582565707784) (lf 565315) (lf 565315)) (node (lf 7584161895) (lf 7305577260705321746440) (lf 7584161895) (lf 7584161895)) (node (lf 3244331) (lf 9002839868166017318962) (lf 3244331) (lf 3244331)))) (node (node (node (lf 873778601320824964) (lf 3514795) (lf 891820485338775620) (lf 873778601320824964)) (node (lf 3825541129) (lf 119858310889516) (lf 3825541129) (lf 3825541129)) (node (lf 1712209) (lf 1004423673115541524) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 81370839941132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 131948912074804) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862459121680) (lf 113261912113206) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 1843415) (lf 105015709335608) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 6936804515414115024916) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 113259361976336) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 8265123242996786741326) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 1004418179583852624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 9002893904764476096550) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 1134992876326518812) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 74773770526728) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 747672311913824264) (lf 16040943787) (lf 16040943787)) (node (lf 3506485) (lf 936846586007912498) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 107759388131396) (lf 4764803079)) (node (lf 129204361732267) (lf 11677368366) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573265) (lf 1004410480183771174) (lf 123709085573265) (lf 123709085573265)) (node (lf 138554908754148) (lf 846777889042399244) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 82209907356971112272592904) (lf 15033172035) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538930286643) (lf 123157785346106) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139035) (lf 1099000917242314812) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 846758100785922068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319049) (lf 1134986279256752144) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029082) (lf 8265123247394833252438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1099000918718709842) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 7305739408983605051434) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 8264925063722461151272) (lf 1564815) (lf 1564815)) (node (lf 7047012361) (lf 122606955347980) (lf 7047012361) (lf 7047012361)) (node (lf 7584211023) (lf 7231952413996934955016) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 7748515317645549535288) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2751537157) (lf 3375485) (lf 945870277937086544) (lf 2751537157)) (node (lf 7315365933) (lf 8265069182209072152622) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020456222074355730) (lf 882810541734133802) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 945863679390810124) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 8855139796094808195088) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 138552290541646) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 122608700686404) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609204125884) (lf 936830093601931284) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550627467) (lf 756690504942682140) (lf 12550627467) (lf 12550627467)) (node (lf 103916399599773) (lf 105014769737770) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564549) (lf 747672307484426248) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 9002893906963499352106) (lf 3293461) (lf 3293461))) (node (node (lf 15369347241) (lf 123156577386536) (lf 15369347241) (lf 15369347241)) (node (lf 15772278987) (lf 122609640030220) (lf 15772278987) (lf 15772278987)) (node (lf 62129722695761) (lf 7453367386077380771848) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408207) (lf 9002956965054864048184) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 9002947960054632546364) (lf 155659)) (node (lf 819750800968704134) (lf 11543150636) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405666967751) (lf 882810540257738772) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 9002956938666584981512) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 1080956277062172707) (lf 15944059559947) (lf 15944059559947)) (node (lf 3154485265) (lf 14630469684) (lf 3154485265) (lf 3154485265)) (node (lf 12544308438262509879364) (lf 122607492726834) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056315) (lf 7748380189865518874644) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 1008885487811067920) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 1099000917913403462) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 9002839861568947552294) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084564) (lf 10469670940) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1614019) (lf 882810539452432392) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 666607518621007880) (lf 8121098345) (lf 8121098345)) (node (lf 3408175) (lf 846774593460338738) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 909834884116725828) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 138550008840236) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192783) (lf 81371108990996) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528305913909) (lf 846767993437601804) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 12482723875) (lf 11745222795) (lf 11745222795)) (node (lf 30240126951443) (lf 123157516910646) (lf 30240126951443) (lf 30240126951443)) (node (lf 1794139) (lf 1099000916973879352) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 7674674278363839266836) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416376981) (lf 123154966773776) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 9150666037728258162766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248821469) (lf 114356189388880) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 936839989206581286) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 9298140883638609985564) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 105012488142856) (lf 118211393151111) (lf 118211393151111)) (node (lf 1126030764498567338) (lf 7305676339897124077576) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506487) (lf 945853785531105330) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3424627) (lf 8117504250012521594950) (lf 10134560903)) (node (lf 129205167055019) (lf 100067235512366) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353681) (lf 990883183862710310) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 101162049536012) (lf 8121147495) (lf 8121147495))) (node (node (lf 936836693155233928) (lf 16643981379) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299827) (lf 7896134307331279798330) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675210) (lf 909834889686761540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 7674728321559367811092) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 9298122862643030704144) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 8855446079352376918102) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 122610311331932) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 9002839863767970807850) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 927833887449972776) (lf 6509830173) (lf 6509830173)) (node (lf 7047094281) (lf 122607894986764) (lf 7047094281) (lf 7047094281)) (node (lf 16175194347) (lf 828737105475076104) (lf 16175194347) (lf 16175194347)) (node (lf 3293509) (lf 9002893914660080746552) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11342520455) (lf 3506557) (lf 1098992666073202768) (lf 11342520455)) (node (lf 12617883818) (lf 8265123225404600696878) (lf 12617883818) (lf 12617883818)) (node (lf 133605361344659) (lf 936842187357421610) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393833) (lf 108858631045132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 92368640737296) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 16107044948) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861204) (lf 1098986074036666436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 9002956945263654748180) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 103916332482716) (lf 115461539487826) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876165) (lf 891787497707765768) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 936842187961401386) (lf 3490077) (lf 3490077))) (node (node (lf 125355869667460) (lf 927833887852838952) (lf 125355869667460) (lf 125355869667460)) (node (lf 14027415749) (lf 6980100108) (lf 14027415749) (lf 14027415749)) (node (lf 7584161873) (lf 882780300735184904) (lf 7584161873) (lf 7584161873)) (node (lf 3539279) (lf 1098979471933636664) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 9003002003250161090620) (lf 1138821)) (node (lf 1035927981531652230) (lf 100067101294636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813078204559) (lf 1004411578487455764) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 74774039298056) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652990688889487364) (lf 13087637548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686673) (lf 16912449588) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672278) (lf 1099000916571226162) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 7231889370199221420052) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 8264961079325340647440) (lf 3691175955) (lf 3691175955)) (node (lf 1405189058262892584) (lf 1008919572671791182) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 778319) (lf 990902975072010314) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 846767996390572070) (lf 1958111) (lf 1958111))) (node (node (lf 990895282853224596) (lf 131951865233436) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1613893) (lf 891787499385962504) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 6567788562548890320904) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244337) (lf 7674728338052042227762) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 9002947964452679057476) (lf 10000343173)) (node (lf 12416524425) (lf 1135001672419541036) (lf 12416524425) (lf 12416524425)) (node (lf 6510223377) (lf 860280998456541222) (lf 6510223377) (lf 6510223377)) (node (lf 112434528969722038816768052) (lf 828755793682972684) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 688163) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 8265069186607118663734) (lf 133603213631667) (lf 133603213631667)) (node (lf 104575551798932480008470554) (lf 909830485197799484) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 828743702544842772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1515671) (lf 927820693713305616) (lf 1515671) (lf 1515671)) (node (lf 138001394393267) (lf 1008926169741606996) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397716005126304) (lf 1098992666073096272) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248952545) (lf 990883184466690086) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 774711498374479912) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 1099000913752653832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 7231925392399170682888) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 1098976173398786098) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 990900776652734534) (lf 13355835527)) (node (lf 1053944578930204810) (lf 113261375242286) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 63228026200147) (lf 105014501408806) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986667575) (lf 891816085010481164) (lf 7986667575) (lf 7986667575))) (node (node (lf 114359947894920) (lf 16913031292) (lf 114359947894920) (lf 114359947894920)) (node (lf 64325255864341) (lf 8265123232001670463546) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 1004417079266902084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 882786898073387028) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107144219) (lf 8855446040869469945872) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 9298167939321234718810) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 7248609375) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 846770195682263082) (lf 3195149) (lf 3195149))) (node (node (lf 15100813469) (lf 819747496795750440) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 107764957872140) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 7453331357280361742344) (lf 16040943823) (lf 16040943823)) (node (lf 3424585) (lf 9002902921859335503928) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11342585993) (lf 3408255) (lf 1098993765584830546) (lf 11342585993)) (node (lf 7449468967) (lf 100061195714612) (lf 7449468967) (lf 7449468967)) (node (lf 1089990970752647314) (lf 1099000916034355242) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515496) (lf 114356189265932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7748434236364146507923) (lf 94567664025616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 123159664394326) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441811996) (lf 936857580520210502) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974959) (lf 1098959680724336660) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 95667980976156) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150084252) (lf 74773166129160) (lf 138551150084252) (lf 138551150084252)) (node (lf 6912794663) (lf 74774038544392) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 93465736970282) (lf 3162407) (lf 3162407))) (node (node (lf 30239724199943) (lf 1080956277062533160) (lf 30239724199943) (lf 30239724199943)) (node (lf 13960298692) (lf 134153237331980) (lf 13960298692) (lf 13960298692)) (node (lf 16175186128) (lf 7674737322161552801800) (lf 16175186128) (lf 16175186128)) (node (lf 3277139) (lf 7674728343549600366652) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 7453376426261984362564) (lf 1204359)) (node (lf 7046766631) (lf 8855274919476792344620) (lf 7046766631) (lf 7046766631)) (node (lf 8191291231262545068174) (lf 1004417076045676564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867123) (lf 846758097832804364) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 426019) (lf 1171471) (lf 1171471)) (node (lf 7583637521) (lf 1080987063388209204) (lf 7583637521) (lf 7583637521)) (node (lf 16577650887) (lf 1004410481391730744) (lf 16577650887) (lf 16577650887)) (node (lf 8255135803) (lf 7231925398996240449556) (lf 8255135803) (lf 8255135803))) (node (node (lf 1499287) (lf 837748701165731856) (lf 1499287) (lf 1499287)) (node (lf 16711622825) (lf 8265105228598277226574) (lf 16711622825) (lf 16711622825)) (node (lf 1827023) (lf 122609103339594) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 7674728331454972461094) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 8265069172313467502620) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 945830694914506760) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 7453232278088559411208) (lf 7449960523) (lf 7449960523)) (node (lf 3309875) (lf 9002893911361545863218) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221666949) (lf 3260781) (lf 9002956971651933814852) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 9298167914032467279916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 1004403883113906214) (lf 15101206735) (lf 15101206735)) (node (lf 1135043461982863588) (lf 1098971775351734284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957193) (lf 14362001475) (lf 1140957193) (lf 1140957193)) (node (lf 133053390700723) (lf 113262180548666) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003542139091) (lf 105015977771068) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 7453331363877431509012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416360585) (lf 963849490866536464) (lf 12416360585) (lf 12416360585)) (node (lf 138001260109995) (lf 1117015860944044116) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 122609640210514) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 7748434245155675324458) (lf 3195139) (lf 3195139))) (node (node (lf 1826971) (lf 9297933724652820332584) (lf 1826971) (lf 1826971)) (node (lf 7047012421) (lf 105014500835340) (lf 7047012421) (lf 7047012421)) (node (lf 13429788191944845590572) (lf 801715507442368520) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522875) (lf 846777892263657528) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 1098987168515063878) (lf 7305658333200028598407)) (node (lf 3020251149) (lf 123156980039726) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020456222141603906) (lf 860285396771553322) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 103361341259788) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 1080981565829988387) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 117661569302606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555816989) (lf 990899676537126980) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 9002902902068126203924) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550643867) (lf 756690502795198492) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 9298240000213807661152) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 134155384815720) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 7674728333653995716650) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 122608834625548) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 846751503716155400) (lf 16040714415) (lf 16040714415)) (node (lf 3260747) (lf 9002947957855609290808) (lf 3260747) (lf 3260747)))) (node (node (node (lf 5033271307) (lf 1597475) (lf 134148204101736) (lf 5033271307)) (node (lf 131403384971407) (lf 1135007169977434164) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 1004410480989077554) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 1098993765584617484) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004465157) (lf 9150359758868735950864) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418967) (lf 123159932829786) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353243) (lf 990900776048754758) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 801732000116785190) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 1080949679992504348) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 860278797419986952) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 6567707497755597504520) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 7231952437086679138354) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120682653817520134) (lf 8855419032465845207080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1004393986301149204) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 9002902895471056437256) (lf 1990771) (lf 1990771)) (node (lf 3490133) (lf 882808888305942588) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 909830485801779260) (lf 548869)) (node (lf 100616656707719) (lf 95669054717996) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300615) (lf 860288693830090772) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 9002947931467330224136) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 11274838056) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 13825065012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 1004423675128807474) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114361) (lf 134148204101644) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981059645083369476) (lf 9664102416) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 108858899685446) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 7674674288259443916838) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 8264979100320919928860) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 860288693024784392) (lf 581699) (lf 581699)) (node (lf 8121032807) (lf 7674512142180183867400) (lf 8121032807) (lf 8121032807)) (node (lf 3309867) (lf 7231970451485188653106) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3539297) (lf 891820485607211076) (lf 1089541)) (node (lf 7046897705) (lf 123156845821996) (lf 7046897705) (lf 7046897705)) (node (lf 6510223439) (lf 105013293416468) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867061) (lf 81371108376588) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 12214255651) (lf 9731956871) (lf 9731956871)) (node (lf 1369155862324903952) (lf 12214501430) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 2040023) (lf 101162049855544) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 7231952420594004721684) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 9664364560) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949019) (lf 8855446074954330406990) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095471648) (lf 990906273606893648) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 891803992664358950) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 8043744272225569259548) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 105012488110088) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 747672312182259720) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 936846586276347954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 1098986069003403332) (lf 4764917767)) (node (lf 102815948431499) (lf 95663149187118) (lf 102815948431499) (lf 102815948431499)) (node (lf 16175079633) (lf 1004411579695415334) (lf 16175079633) (lf 16175079633)) (node (lf 138555110105316) (lf 882806686598234124) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 114908697059465) (lf 15033983072) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 131953878499386) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 891820491177246788) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 846758101054357524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1515681) (lf 8043744265628499492880) (lf 1515681) (lf 1515681)) (node (lf 9224227824150619963546) (lf 8855419057754612645974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 120953259155548) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 7748461266753439596586) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 8855220874082240544808) (lf 1826959) (lf 1826959)) (node (lf 7047094341) (lf 105015306240012) (lf 7047094341) (lf 7047094341)) (node (lf 7584210991) (lf 7305739390291907379208) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 8117450199120411656248) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2751602697) (lf 3391869) (lf 990906274210873424) (lf 2751602697)) (node (lf 7315234829) (lf 9150512897748741242926) (lf 7315234829) (lf 7315234829)) (node (lf 133605361377491) (lf 882798991828877354) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 107759119400972) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 6346436645261274316816) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 14362001492) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 107764958199876) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 9002947938064399990804) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 7895963154052764991516) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021037) (lf 105015306608690) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418583777348) (lf 828737101985054728) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3326229) (lf 891806191687614506) (lf 3326229) (lf 3326229))) (node (node (lf 15369314437) (lf 131952670539816) (lf 15369314437) (lf 15369314437)) (node (lf 13893197963) (lf 120952655151116) (lf 13893197963) (lf 13893197963)) (node (lf 7584194665) (lf 7674728314962298044424) (lf 7584194665) (lf 7584194665)) (node (lf 3440975) (lf 990893080071340088) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 945859282820808764) (lf 286739)) (node (lf 1035927981531660455) (lf 94563637559340) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912858267791) (lf 882786897200971796) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 990866691792273416) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 1080956277062393896) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583686701) (lf 15033172020) (lf 7583686701) (lf 7583686701)) (node (lf 12544308438262509879316) (lf 105015306715186) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615731) (lf 747678908983590932) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 1080943082922737680) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 138555109113976) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 936859779543466058) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 7231970444888118886438) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 117658213859356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 882780300131205128) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 666607518889443336) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 846774593728774194) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 8117504248913009967172) (lf 1409392645)) (node (lf 12416524455) (lf 8265069181109560524844) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412305) (lf 122605479493652) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329169461) (lf 936839987327189004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 12482797626) (lf 13892706443) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 131953610063926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 882810542942093372) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 7748461254658811691028) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237141) (lf 131951059927056) (lf 1237141) (lf 1237141)) (node (lf 94905178124557991190806554) (lf 981902372551442516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101304993) (lf 122609505992784) (lf 15101304993) (lf 15101304993)) (node (lf 17249050849) (lf 9002947947960004640806) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 8855446047466539712540) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 74774039224328) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 765686710423339016) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 9003001997752602951730) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 936857581124190278) (lf 11208302727)) (node (lf 837765199746654346) (lf 8855256906177794457646) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1080987069898670224) (lf 1004423674323501094) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147479) (lf 101162317971468) (lf 8121147479) (lf 8121147479))) (node (node (lf 114358941237384) (lf 16644595832) (lf 114358941237384) (lf 114358941237384)) (node (lf 64324987412501) (lf 8043708259921224646714) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 909834883244310596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 7748515297854340235284) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946378259) (lf 8265123208911926280208) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504349) (lf 9298167937122211463254) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 1098999263142862940) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 7231970447087142141994) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 963862685005807656) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857751449668) (lf 105015977410572) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16175194343) (lf 9002839845076273135624) (lf 16175194343) (lf 16175194343)) (node (lf 3342661) (lf 7674737348549831868472) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9731907717) (lf 3539325) (lf 990907373722501202) (lf 9731907717)) (node (lf 1433647) (lf 8855419035764380090414) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 105014769811498) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440295481) (lf 108858899480588) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013756563) (lf 8855193839290336739344) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 16643981396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839366271999406669852) (lf 1098986069003329604) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 990873288862040084) (lf 1007727) (lf 1007727))) (node (node (lf 15944730714125) (lf 8264916049926136627228) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198956) (lf 120959097626716) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 936823494652559368) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 936842188229836842) (lf 3522845) (lf 3522845))) (node (node (lf 15302197380) (lf 8265069178910537269288) (lf 15302197380) (lf 15302197380)) (node (lf 14832771275) (lf 14966128652) (lf 14832771275) (lf 14832771275)) (node (lf 111225898279995991999184976) (lf 882780301003620360) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3293521) (lf 1098979471933669432) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 103361341620284) (lf 1204357)) (node (lf 1384489) (lf 8264961094718503436332) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 909808494965243924) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 1098953083654569992) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997286160605194) (lf 11677319203) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3020234769) (lf 1008919572671742004) (lf 3020234769) (lf 3020234769)) (node (lf 12618104422856248573974) (lf 1004406083345154104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332443) (lf 9002776801278559600660) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 8855256889685120040976) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 1080977167783460942) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 1004423676739420234) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 846767996659007526) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 136349911810076) (lf 270363) (lf 270363)) (node (lf 6778691653) (lf 1004411577682149384) (lf 6778691653) (lf 6778691653)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 7748515314347014651954) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122437) (lf 3309929) (lf 8117513256112264724548) (lf 1122437)) (node (lf 101166412513416) (lf 8855401020266358947884) (lf 101166412513416) (lf 101166412513416)) (node (lf 7583965201) (lf 860285396503117862) (lf 7583965201) (lf 7583965201)) (node (lf 112434676543674628493180980) (lf 846770192460890124) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842263877932630150) (lf 688195) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 1116992771199762486) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 936852082962071612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 9002839851673342902292) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10805747849) (lf 8265069165716397735952) (lf 10805747849) (lf 10805747849)) (node (lf 103916399583387) (lf 1080983764853276756) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 990907373118521426) (lf 843877) (lf 843877)) (node (lf 1157563659344281824) (lf 91266713714726) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1269911) (lf 94569274638376) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 105013292728332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630630956) (lf 7305712368694143107080) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 7231970454783723536440) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 9003002008747719229510) (lf 11208417415)) (node (lf 1053944579064422538) (lf 11677630510) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033483997203) (lf 1098983323579875366) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130803) (lf 909830483788398604) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 8855419042361449857082) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 945863686705791044) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 9002893894868871446548) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107389979) (lf 9150593946049359642640) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 9150666044325327929434) (lf 68723570860061) (lf 68723570860061)) (node (lf 1089999768121016514) (lf 14966161512) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244301) (lf 9002857878166480322602) (lf 3244301) (lf 3244301))) (node (node (lf 1319057) (lf 8264961092519480180776) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 107758515421196) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 7674692286165279014920) (lf 16040943791) (lf 16040943791)) (node (lf 3457353) (lf 7748569360841078079544) (lf 3457353) (lf 3457353)))) (node (node (node (lf 756683911430455428) (lf 3441023) (lf 120953527664732) (lf 756683911430455428)) (node (lf 91277957943849737030778894) (lf 963870381587218484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 1004403883919212594) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 114356457701388) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 7895981161854204739600) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 131955757547606) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 1004417079401119814) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 1098959680724369428) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 8855220867485170778140) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 122604673400840) (lf 516155) (lf 516155)) (node (lf 108203214782563847118569510) (lf 1098953083653816328) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211559) (lf 1098971775352242218) (lf 3211559) (lf 3211559))) (node (node (lf 56628540203047) (lf 1116985074618368040) (lf 56628540203047) (lf 56628540203047)) (node (lf 14765654218) (lf 134148203995148) (lf 14765654218) (lf 14765654218)) (node (lf 140753663541456) (lf 8117459179931387346952) (lf 140753663541456) (lf 140753663541456)) (node (lf 3293523) (lf 7748515319844572790844) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 7674737355146901635140) (lf 1597575)) (node (lf 31338833174537) (lf 113261241024556) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 945837291984273428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159669) (lf 882786895388639244) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3154255887) (lf 548916) (lf 3154255887) (lf 3154255887)) (node (lf 1369119578441187344) (lf 1135030259721961524) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14430036119) (lf 1004411580903374904) (lf 14430036119) (lf 14430036119)) (node (lf 16980599027) (lf 7674647256766074994708) (lf 16980599027) (lf 16980599027))) (node (node (lf 1761431) (lf 7896044212248988041232) (lf 1761431) (lf 1761431)) (node (lf 136351858475176) (lf 8855401038958056620110) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 111057922941002) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 7748515307749944885286) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 8855364982673246896156) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 1004418174752014344) (lf 5839118407) (lf 5839118407)) (node (lf 8255266891) (lf 7674593206973476683784) (lf 8255266891) (lf 8255266891)) (node (lf 3375413) (lf 891810589734125618) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3309933) (lf 990899677141106756) (lf 1613957)) (node (lf 90068884532266470469812234) (lf 9150666019036560490540) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174948559) (lf 860290894061338662) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863588) (lf 828760191729549324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44531361882121) (lf 14362894422) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053122240658) (lf 12482936890) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733439131) (lf 122608163815484) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 7674692292762348781588) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220745) (lf 1008885487811330064) (lf 1220745) (lf 1220745)) (node (lf 138001260109979) (lf 1135030259721961556) (lf 138001260109979) (lf 138001260109979)) (node (lf 876611) (lf 115455969452114) (lf 876611) (lf 876611)) (node (lf 3219847) (lf 9002812842170206535722) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 783718697629237288) (lf 1237135) (lf 1237135)) (node (lf 4765294601) (lf 91265840758796) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314358828) (lf 801715507710803976) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326269) (lf 9002857885863061717048) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1122313) (lf 3506553) (lf 111057923014730) (lf 1122313)) (node (lf 7315234859) (lf 131953073193006) (lf 7315234859) (lf 7315234859)) (node (lf 102157552558725185994768402) (lf 1004400584847409194) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 1098981670956531724) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 6420169578360718196752) (lf 5570207763) (lf 5570207763)) (node (lf 11363716797751741530132) (lf 123159127523406) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605909) (lf 1004423676336767044) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 909808495569223700) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698127515) (lf 6715371533333206204444) (lf 14698127515) (lf 14698127515)) (node (lf 68723570745373) (lf 9298276037806919712880) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 134148204101727) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 7748515309948968140842) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 11274977320) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 111057050353676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 846751503984590856) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293515) (lf 8117513249515194957880) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033517067) (lf 774698305241579536) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 12482723892) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 1004411580500721714) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125199416) (lf 120953259130892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46732801187861) (lf 9297933711458680799248) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 131956025983066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 1004423676470984774) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 9002812839971183280166) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186389) (lf 1134992876326256668) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 1004393985495842824) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 6789068426640514777096) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 7748461271151486107698) (lf 3424553) (lf 3424553))) (node (node (lf 88859811120685952352403462) (lf 8855446054063609479208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523139655) (lf 1004396185324437524) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 909801898499457032) (lf 7852679251) (lf 7852679251)) (node (lf 3359063) (lf 9002893916859104002108) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p35124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133628c84cc87d70e441f5441d8a3a107220dc51d0835108628e842086030dfc180430586fe0c12183c37f060d11be1c9846e86930df41a4434386fa0d0a1a0c37d068111de1c9847688e30e4c23843b7871e0eda250c51b09410bfe1bf82fe86070dfc18143b9871e0ee21dac38f07690ec61c783b087670e3c1d94475872611d226ac51909a9134628c84d0899f146426744d38a32134a29ac5170a69469e1c791a69e3f0c6c78f5169872645a28dfc56b2225435e1bf90d6a37b034c0298210850b0834109857b050946ee0bf81c88ecb20643b28106a373153431f477f90b61dfa402c82510091eae42d87aaa36f174c2f951b584820d028d9c15d031546c6106820f235f004c2a181ee9e671f344284e8b9d163cca8d6c053234a08428d5c57f0d1546a638d827f0391469e02d85810771469605880ad0049007e2a7801f04213c7e1bf865d023a0c0a746c297053224ba239c39308e53a2e7458e8d09163c7a745c48308fe3a2a8d1c381015216ea81bc483206d468624584832071467e0b380a50391467639384e7230a466e0e69199904e05e43b7c7c30edd465e0ab869d08a612da8cac1d70295464e35283428a53143c294439b80720e6a8c8c51b0a2e12aa8c7c5cf0b9a155a8c6c37f023a0bfa8c5c50f0e4e14948c4c675230f207c42cc85b10b1461628781cd09ce14926b8cd7115d9362e6ee8d7302e236326b8caf708a62bfa6b1d1851ae205d40bb8d629ae3362c0b88d70a30b36046b481731bb544862b69120a0e33bc4821848120e1460e37f87070db511ce30b8472a2bf457c4cb518182b6062a8bfc72d0db93cce7488f3309023c928becec9202212047ff447381e611ca8bdc72d21ea459c2ab44b582aa114c25a5179872216ac2ab515fa2be28aa1a2c37d068945de0d681b7029545d62cd807b0a8208f441787898f821e228b9c1b50386052a8b8c0e908e945be8b3916aa2db1c04370516b809e084a8b4c5190a3611ba8b3c57f0af61c6a8b2c24106850abe0f082aea2c707440a55161852a29828afc353159145761c980e908e5456e3528344a1eb1cb487a5159872611ca8abc11d06090d1e1be8346a2ab0df43528346a2a705740c851518b56022412a514f8e3e189c362514d83a60342143c381050d452e2b581f0a29344ec8a04e379c7638dc12f8e5c9c77099412d8e3a9eab098c7aa51478b36168481651458506450e2ed85d70aad45060ef807b047d44ae130912aa27f08bc1818214a27b0fac20483faa27742e43a951398452086c71851379b4e087470a51358e421b12899c37d0c1218341a45131806244b2897c1df00fe08fa896c563073144ae2b1859b070a077c03d8031047e1e041cc47cd90321f32894c56d007e07ba893c56b0c7d449640c8764a2471b6432047678f821d9a890c03f03d938267048e1308fe37aa88fc54b0a9a1ac284dc5812135447607f8178a23702a406851198a1e1ca421c8526a1cb01ec87250b78ac242da88bd0ff0e561c6a88ac38f0a3a146c1dc50fd83b643f23cdc07f04790356430879a819f03540d880cea22700ec0f7511185262402887c1d7221b02ac066510b81e611da178c37905e1442601680291cc5441e1c78055016a0ee2882c2f521350ade01290a1056e0c0a3c5c8730f15440e40e910190d21daa87fc6a10d3e155a87ec0a901a543ee2d185dea1f31a8c28086e0883f147405a841e9047209441150f78d3a055c19550f58b9a1c6a879c61701e60afa0cac6070aae19643214193832606b40ca50df8a82437c2de50f1810a153c2a5825702c200923a7c8630e9d43be2e985f6a1db1a9438d50eb8e5a1b6a874c6a30db5439e35d85bca1cb00a405f8094a1c715242a183b4a1c3150486fc83910c220a286ec5990b71436e2cd82610b711d8e35e81388e871f2c3a18763020543663e4883b90a620ea869c6bd0c6d1e068698780a1af199c0948302a1ab151c19882c08fb31f64869c8610f8904de2f385b8825704dc09581c8a1a31594019848b0731433e24180df021143360e681ab0a4a1dc4439881aa197210c3b150c98132431e3ec88610ea543160b9809aa18710fc2fdc5d10bed16fe0d881af050e1c3c18245bb8ba60a1a29cc6a309a104e62df85390b7504b609c812d039117d62fa87010bf543062cc85bc81c7039407181c8a17f08bc0f4441f8bba107a85ec38105091b9628e85dd08451b8e37186fd0dc942ee28e841e8efb15ac823474b8e961df23efc7df0f011f4643087d88e771cec3e850b990c21e0285bc6bd0b793d6e08f81c88f671d2c3d948358b3616647ad47f58e861fd239fc73f106942d62b681f0a1671d1c3c350b18b7a42be3ec87df90c220e23bbc8630eed0a061c082808e8f1d1c3ef50ad8eee218c3c1477590c21dd2855c38d07351e164298784a15303a408850a790421d7e424875ea14b074c0c650a38246049c01250a1824a0484012509f82360464012509d8d46057c268509b80b6084a84cc7b510e62192323c0e7057d190632385470c81425e84b8ab1061627a284bc30d0622274a7aac26704ba3d5284ac34d157d424e2f685eb1fd54246073908f8c1a0afa846c7030e020e3c1c88422a11706c40dc8190a113153415a8214a10f232444082951135421607380250aaa0b02841c5eb0bda405a840c7050e0641fe02980570391) (ReplayFast.packedGroup 6 0x299a951d1650a4d4a868d28286a53f0e4c1c884cea53b02d4143529b8caa0bc294cc3e902ce134a949c3e325254a5e31780ff1de1488691087e6a52b058c0e452938dfa1c042699291837242ea947c6ff0e024a0a946c76d0f751dae274876aa517090c85e528986ee1ed43a4832b02260aa418152878372134a940c20105060a043879280a4771014201857124760f82942c3ef09a94a0e1008287250306fc182527f8b02016c1db527d848246d605a91b4a4f70254905c75d0f9d03e607c920aa4f30f843ed8740a4ef10942fa527584920d1a922c37d248949ce01a804d004949c68b291c0a4df06e406951e58d464792936c15f09f60642935c0a501a149a62a285510c85499e2b581eaa4cb1514129525b848e496a931ce5904ce402a930c80b1039497e38491f8a4bb206c294525b85660092915c153245549660ac815b004948ae1ab922aa4af01ac012525582ba4552929c6ff0e0e1b82928c5bd249f1d74420524d8e5a17ca925c72f0d4a1b82924c65f0e35491e2e58402a48b1aa41a292438c221c6a920c03b229548fe01d81f0a47b470c1fc522d82ba48b291dc7470ee148e60188098a46f1ab41a352358d4613e437045c986ae1722919c4e924631c8c293522f84821bf43808347037247e2916c24123f21c241a3522b8d2a0cb2914c56921553d6e28d8f5aa44f1cd48ab52258fae2082911c10f021a0092910c803092d487e0af91e4a43b1cbc28191d0a437112c2fa521985020a1c2eb8254a42f06e429c521580ea075c9029213837e052a877c44721dd47be39691eea4234284182520f81461012906c6af09a9482e0a78178a41301d406751f7a3ee128243dc39f0ca7195408b84968b931a540a9837709d21c8c0e6850f103620743da910110860cb4195817902f61b1c362887b00f6166c30080dd0b7220e485c80d5105208f415786530b9220aa903c0a9240b01d4901c1d70195480608e8302a3ff111c2fa51d58b8a47528fec017057d47ee354816105720d228fcc241217947de879834890df0fac1fa476f8ede21ba25cc157097147d615982fea29b02a48a651f383ae03428f8c04f042147be223850323db076429a51eb8a0614d28abc1d522ad47a60af84d2a3cf05542718693097147961f184d2a3c7476c20151e1815603428efc0a92179477601b81eea3b70f541fc51d9a20605ea8ebc0a9238947560508402a3a717141cf8404a3a3076c2248534a39f04cc0e451cd873e0f428e4c1d12391472e0268076a39311248ab51c782aa1a4c22984b6a38b174c85e51b58bba42f28d4c7e30809467e0548076a32f1fd43e551758d2612da8b2c8431039455e2828534a28b1f343b847898f121dca89fc82b103544f63a4881a809b012c02681c8a25b1d143b85111806e07a287ac72309d24702873c5d3050543963de8826a19b1ed419550c581e6185c1604e3b80260074088487b8d8a15843634879870246a243bc1df22e921d61c8913c90e744fc10842b786fe0ada438c50f219921a61bf915690cf0e048a244b58a2212d2431c2631c751496393852490c300bc862485b8ac2439a429c37d2369213e28c919e909b14448cb48498d4243d2412c38122c9206614e9110901b0e14896479b8b421e6a3e1c26121c916fe0d985be847f077c11f423d83be08f2293c50f0a4d0bce1bc82f283fb07740fe41f983ba07e20fdc1dd03f507fe0ee81fe87bf0e241ef42ef86f20bba13bc37b04ed0ac60f082b087330e141cc4461871611821d4c387075111761c5845c88cb0e2c232445f8716117a25cc5110971100e28a840283571f0c0d547bd8f861ef23d7c7c30f5d1e463e187908ffb20943fe476d904a1db23f5c8250fd51f06412880c80231f0400847bf8f821efa3ccc7c10f311d763e0875c8e8b20643a247ef90321fba3adc8190eb51fde40c87f68aef21242bb48479092211a3f4c8490fd11f5e42487d68c0b216c302456790b6159a3fdc85b0ff51e8e42d87a29007216c40147d590b61f52421c86910cd202e434880a8f6f21a43db47a190d21e82415c87310551d264398748901321cc40447ff90e61ffa3f1c8730fc51ed643987b48f4f21cc3d348339086213a40ac84310291ec642187b09027214c40947db90a61f6a3cac8530f291d5e42987568f27218c3c9482990c220a239cc8610e711fc643087f08df721ec37d483190ea1bea417c8790df520b643b86fa905721c437d4605909a18122bbc8330aed159e41885668a8320ac2a04829905215023b9c82f0a811dc6416854083571dcc0d547498ee206aa008c74900211d163a280108e831d04008473d8e7a004239cc73900211dae0e6850f0a4e2074434876b02a605e443386950d8a206c43987b5059e0caa8e1c3eb080e0fea197c377065d0ca61bb832886570ddc195432d86ee0cb225bc511096d124e2898492892b144c24a44978a26125a200c5150801101628a840487bb0e241ee43e187120f821edc38907b5118e1c58462a383143c29245218a1e1482291c50f0a45464e1be919287370e341cd45398a3214e28b6c70922d9456e1be915aa2e30e4c8b851058b02441288cc1cf223144be2d0912ea217185c88550d1870a4342871c05121c543de1bb90f68b770e042dd509d8a0242723bec56d0ef942fe01d90be85070e04141428987020a22211c51d0845)) (q (ReplayFast.packedGroup 6 0xdfc95642a184e20a8299fc48107314cf62cd885aa67701f425783e0a373150c8dc53338952113a988d311005a00a45ea5311971a00c45b94b93851a297a157cb93055e2a146704cc78bce1652157c2af150a331a680c5e71451314641f875b264d2e9e98887870eb64c6a5c9c2af26660abc6288d0117262e9a680c2af18a20f2c1df8d00a673182c8ac53378aa2095a3c4c07b00fa31949918ccc8b4316843c4912e998f31446639333078a2e3299ac32314312e4e1de83cb17254cce1189302a6630a5452b532f897611ba996c67315254cae2a8863ea653007410a532780f60252992c54b04294c8e1be8381264316ac0448256a63b166c41453158b420f7a62bc22f22253156301882898a30dfc1c08c498b02016c10a4c418bca16e261fc499187701441db4c3580fe16841f04bfb80fa02625dec60b0c792df6079861705852a1601f88e58ada42aa319c03f21550c5622580d0855f0abc18a80270c6607945de8031262918ce18a802703e215b4620803117790c5618a8bfb0c6630fc5428c488c670c5461a8c5517f60abc38b81c50e0a06cc5de8267189218cc61d823516fa032c62885f3017a179c47d836b11c9312662a87170e0a31442f985e7152107060e081b3029523965de8c5517f60abc38b81c50e0a06cc3198c3b046a2df40658c510be602f42f388e501fe250261acc5506fa0dc41b7816d04b209ac61a8bbd0b364c6c3ae884118a230de2ad81368c670df41bf82c705aa18ca542c37d06fe0b5c165863398ae30dc192c60d05790c5662a831518ae0dfc1be92ad186e1c343828c49062a315c2b08a8506fe0df49568c3701ee0abc386870506960dc41b686b30db6096498e8c35177a166c03d85bd107e1d6c04a931b017a2df41928235059230ea192c6b30ac2166c2de883d1066180499083250c6e18cc8ce8503151d4c861be8a7e989720e42db4a85862a0dfc1be92ad186e00ec38687050702312c0f8854504a2315461a8a8503121b6c1b74c4b98aa0dfc1be92ad186e0c5498e8c3504b205b462b859b150a06245de8c4b00f6216c98fd24f01312a1662b870d06fa1c1461f86dd059a1af41918a84a63b315c386870504d63154624c6dd187e0b344c1c6bd15290c561be803b070215ac0f88259062a260c0b6931d186a2ef404c807900fa312298ec16d04b22ef498dc07b0131260e157898313130c7409f8236930700ec0888021062a15ac0f8837d0702190c2a88257186a260c09f8b7c930709645de807b0f6302f404a431598aa4c6c3ae88410eb21ec43a990b9177a30fc01d856b03e209641bf837d255a30dc4c18c4b262230d44c4850906fe0df49568c37055e085c320866b063a30ec1628314931300ec2b581f106fa0e04088802104ae26242a886b30c894c46191859b2281262612c93110271260e386837d0e0a06cc0dd837f09ae05dc36081910dc2260c4c482ab12fd4c6e01d856b03e209ac61a825918aa166c3ae8841262216e42b19315a1563102988c5e718a1312662485ab04ad4c3e01e9228a61b1634549530b893245723b2c6b302da0dc2157d30d06fe4c2c9828c37225231049868c57261e2fec98a803309164c4430082af0eca1e72988d305059e30da987cc5706fa0dfc9569311186e0b2461d930f063d4c6601e90aaa6174c2c53953178ad20e6a31ac6010c694c561be837f01ae037415d8c36a2e3182c8b8530da61a07040d99315237e15ac0f780370d0e052a98ad12918824c54628814907962df298ad30d26271c14389868aa61b4c341bf8a93063e30ec18789caa623315c1bf8c51261e2a4c18f867318754c3e382871302821a2a986d305186e4c2c62b82cf05922fec0a08c3aa6174c1461b837f237e2fec1638c3b0d0e0c7a984c037260f15ac0f7530586fa0dfc15e82bb0a8e005c0f7530386fe0e04980c04f04194bfe1bb869510554bf60d881b903154bee2a683b508d711ac25052f98e6217ca921c61524850bbe32882ab061a0bba363c6950d8d4a2e01291a525154bde85e8287048a08142ab52f58c9e19d2923c0a3248d4bce37f870f0be54bc626d86930e460734919835d25514bbe04183f4a56b073c05092b50a514bb60e98190a5d705a435784d0a5571c8c95552e9814a029c01252e782b6056492bc06f24ad47ae0ec872f23d54b960a9869506554b8e1b39154a5c3199418352df8e46136c29350818e02420414352dd839e10d429447b98f561ee296dd1650d954b6627184e1167d267e2198427133d47660e6815509ba47648e042f38ca20bca567c6950d262b3a96bc12909414b563278678a5a705640c540ed81e203b40e44ad78d2a1a4c56b4b2d86fa05740e4495b82ba0d1a2fbc6fd0bed24ee49d8b5b12b610bc596493b927610e42188b289277255c216893aa5a3177405a8420a537045c94d525586d2495225cc69d09714b3e21a842712754b3628486e0a59705748ad52c98c1a190a963c15509c24472962c3eb07f14b0e058820b050d4af695e816305754b0602181fca53b177494e52bda1e64af415e52bf8b52095295ec61509a14aee09082fea5730a0412590a0a56f0acc8d252b588061fa63f48820a5670d948a952b185fe198416052af855643da953c117254d4ab607382baa5574704954d1650d894a9e28983770caa0aac17892a58f5e1bea533c0a1013e) (ReplayFast.packedGroup 6 0x424258bc5990fe61fd43ed87cb07c200044064a37934e30ac8df83ff19ca070c28d87110a3a4df48d382311a0a0efc5d549a787fe33941778d490f9a34f423c899f1a3a355c2cc8033101a1f143e893bc8f9b0bbc6a48d5707fe339428d85190726442c6469391185600cc24380dd101a1f3c3b389a7020510b6028911485df355c4cf8d1d07fe33942cc82ef0a2e14645f7807d006210b4285816d0f9a28dc6159391031234f465f845304d243241f047cd8a2e1464216850b02da0ffc6728bef0062267c68e807d1aae146c40687cf0ece1d7404c8269197e062461593a1020634f406b8470885b0ffc6728bef0062267c68e8d570ac61664359842d0db235743e6880d0f9220ec13385bc8f9b122c23f9399185510b635983ff19ca00c44cf8d1d00fa355c2b1859905de1c2c3818cbf0dba09a49c785bd1a7a20e441f87d10f9a0f84229880c87ff4efc1f987150e0617c469791691a7a0bbc59b8453133e34740e38517036a14742168b1516760ffc2188d05278224fa216c7150e0617c469791691a7a0bbc59b8453133e34740e381b5162e0ffc216842f1a0a25049e0d3b501992c5e28e8433162d2cde9df91691a7a4eec6ae87030e222cdc24193b318552cde1f9851d0a322c4c28b8b350e2a1c0c69785f1166d4efe8b48d3d277635746ab899f1a3a1c2c38185191a921b6c23d84af0d762ce29ded33b17dd45a628d851908e245a400b854721554eee2b4839b261e4ee68b993b78d0e46429dac51b0a3a4e1a59bc42d166d4ece0a093b18d1646429d7c0df05aa041a9d6c54d057d4cf6130933c98e3154423b499f8a3614644cf8d3d0a3a31c41f5802108e12fd65fa87ce98e3267c69e855122d1267e4cf8bee974f145c28c89a51672137459f499fa74e0bbc38c8715038e070c38885190a3a267c6158d57174e352463890bd275a1aec6ae856b237e1904322831d0a9a1544306813f07d608dc00d8872a75b2bc42298b02a757039c9d4c34906e131c64cf8c2b174e1c2c38186e10db649044c4c36b038e4e9c38a90bd237e15ac01d871903861c4428c851d0222008400e80e707d6152c2a888731312190a5d3c99f1856355c9d38c7104c2166c1c58ba703124ea435986d91aba15841f885bd19ca20fc23f87cd22614ea628b85190a152e9e6ab93a70e1606f465f834727524e9c638826100f6166c28b85190a160fc40b6810d19ca00c404c8ba70eba323442082c1216e18346ae53a9a74e1c2c38186dd04da49029d3c5190a3a4e9604485ab07d54e8e36c850aa73f1834160499f9aae00bc06f80f7273e4e8467293a31aba120c081876110260fc46ae87150e0606d40de851d1a92063435d84f507da34bc2f8899ea74703dc0e381b5037a4c5c5d583f107da35240c68d2f019a11f405f88e2a74300bc06f838b09021d0c898539f82e635241f883ef19ca34bc91483bb1a094e768488344a7334e4469e539586620dba952c51b0a324e2a914c51b0a3214741d883b30a962dc600d83ea963f0cc41b649a782e62fba177c2ef0e2a1c0c28b851b0a324a945b88d49134e2d1491493911a7a12bc23c8d1d19ca0fb458f5229985645cc24484871aba4c5c67249a78a36352426c851909ce269c0da81bd031a4e440878d3d08f211ec67292291ab92dc69ca8ce5254a28dc615939916e204fc9cdc1c70a2e06d428e80cb089d4e6638a8703163d4e5638a870307e62c7e69785f1163e4e52952c51b15cd0bbe1778b718e2a1c0c2f94a37891612046ae938f1a790bbe28d8a3705de2bda579c36b0dc10bbe28d8b7105de2bcc0e381b5125205240654af3853a2782177d3990e521c540e3851b0a1a146428e831d062e4814952829514b22b745798af915162aa414391f90b8a19440f982ef15814a9628d892885df0bbc34e92a4a733145c28d8af4946f146c9cc8a3717de099c6ab5399a7320a641478715038e146c4f08a59045e0a1a9ccc51b144506660cc8528a72f0a6c51153958a2e146c28e8b1d08522d3258fc4330a3614742138b1ea72709c40fd53918a3614649c6538f8c1645a29c6c0e908e14e2e1c9910aa7132f748d38bc0a70f01441d953858e461b2a9c1c9a51343136c4d053818b324d262b19348a44f111c91345258a1e1394312852526ff461c33c50ed8e5a43b29bec31706094dee29980c9089d474639991d0a6f30c8412a53778f6e0caa9bac70f0be14dce8708c40a6e31a8c266536f8a9a084a9b6c07d0129434e0a3813503910f7e03e859907bd214616b90d302e2214489290cea283166c1309140a6d70bd410953698ae64b029b3c7770e794d9617a82bea5af199c96b50b180fa166485883dea6c707ec15187958f2a1de29b0d19707314d7e1738bcaa6bb319413882aea6b71a1c891535981c2180c231535781ba04029aac00d05614d4e2cd85bca6a31a1c3214a7d8d0e1902525c2af03ba1c34382837f0702186c35e86dd1496437c0fb8a7ca68b0b3c9a2534f8212432c3e58398a68b159401993450f9e0e629a2c0dd17eb1d9c0834bc3a68a20fc2de4bb7a6862fd41be837f05760af42a883810042095c9a082af269e2edc5e1827105aa0e04522534fa60a2f545e5823516e60f2c5f5534d8eea07ea9a5c59b0b714d261cc90d90b714d1e2fe82bca68b1f34868534386fa0dfc19250d3890617fc869534186fa))) (q (q (ReplayFast.packedGroup 6 0x15c407b866d800a11622dbc51b0a3a2e5c8d38b7e8a83146c28e83b08963146c28e8c9f234e30f222cc51b0a3a4e2222ac7750e99010602080051776050417781c30e061c445e68455060a2f0422c868b17f219cc22c8bf927222f9401d84b1156e0b9c5e480e702222a4c0c482d317a512c623f88e517b111669c88be50a361464336909117a62f2416282e714f229dc2298a7488ab147428d91a717ba2f345f982ef0e2a1c0c38882270be6179c22c8231237e1a2c5fc8673140503360ef855b2639010600282ef0e161c0c28d81bd0a3a003c02086b30db61b848df924104d6085c12c92e3178a2fcc5f7859b0ab6179c5e485b710721dd40a08bcd019a2f048d3823108a911661e28b76819b15cc13882e703f101060078005008203341778715038e1c0c28b851917d22fcc35d86c117f22f4c2b5924104d6315c85e8bc50be62f0413885e714de136c53840cd85de1c540e381c30e061c44066830517d22fcc5e68bc10d761b045fc8bd3248242441358bc9217a2f142f982e704e2179c52740cd819a46fc118851d0a36469c177845596ee0f145ee40cd97f22fa435d8bf2817f0afc1a44041800a0bbc38a87030be6010405f8be8808314640208b58817f010428b8b5d09b22d0a020c5e717e5003e5dd8005800a0bbc0078041001e00149d38bff08b2309405f8c3311b64cf4608883f0ada0fb41cd875b183a1f0c5bd40bf85de116400780050e2a071c38181b5271e308422a8c1107da4c5c2f88c1d16f603342f280bf0ce101061f884551821003e1778459000a1d1c00793a7008223749c8870b037a336c2ff860319e231f4336834717dd01069c8855b274e23746348d5719b6077c130859b07164dcc1f78cd4801f1d1c9d3800f18d24e9c17783bd245231aa007c26103be1d1c177855b274e4e444c487190962336c1c580411072003a258c2ef0e8e4e444c487190b3609842ad838500622ccc2a085fd0962351423c8603225632541908baa896315ac25886448e334e9c17787190e2a071c0e187110a3214742b785730ae234f42b584b10c8a154430683eb0036445462390bd10e5150601883850b3609840ef85411052437c3ab87c5263613ac8984b3383be00ec17785190a3a33946a8856b096219142fe85510a820fac3ab8021263605b408849898b36077c2ad8989070a236c6728d3908fe17fc8a291309313166c13081df0ab6336c6ab8cdf07161aec2ff90de91bb0ef41e59229027e2e5a46dc385090a4cf486c91308e8f15b498c47418c5a2d0a258d2410e161c0c4c486e0895f09c49b1445985de001422c8c2e88b7085c8944459a45234241e2845a88ab12c41de8c14826f1f3c3ae93268083166c85c88292282180c2ff832118fa2fbc678400f99d631a42cd8136800b003c2578041005200c40028ceb000e2ec2002d391006200a417787150e0617cc22a80050052071c0da856d07e60e6c06887411735115666d8b9f000f15b41cd40058ab600c40038001000a146c6688d570b32179c133813710721f4441483e108b2115459947418bca0304338c51b0a3219c22decac7052a2942020c7150e0617cc02044578732482c04c4041801e12bc020939105de350422b85ed1a660fcc67583cb08b704fc5d844578a3614646b84041895e003c17787150e0617cc5b09391180a115c2f3804088af16642ad85170a3a099c09b883f0eb64db405c80c1089e3492020c59900fa0e242ad85170a36146413381370b7a20e441f883b0fa21d6c1ef83e126da026406080bd02da142c35984570732236c599845908b61d1c86f87410ade355c020911507e633da22bc55b0a36114c22b845511ba1d0486f80410ade15cc2b891151a7a2e5c6238231237d30169c8851b0a32344c2f38d7096c312bc30d8d048b7b166403e85170a321f3c3e4875d107602642de816d12a31acc285494b8ae6010c11181fa8ce325044a88453129519b60c485170a324e8a257c00f095e19b460883bd05dd19b61f982ef07823072257c4af001d16762f0844e8963146c28e83cb076601445bd44af85de30549da8b7b095e0f2c60844af87e64322007c2ef191a35746128c19001e30cc6128c11090a157401883990f8a1f4403e81b5037a0634257935907c112be5fe84850aba00c41cc87cb10661f141c48b610a36143428c84af096230841c9910b180a078430091690cda19c4414859d07ae20bc4029399077a124a9ccc5170a36147458e84dd13352ff628d851d0ae615c45fe91a7182945a630086310d7630ba007cc3305de15748b48c210bfe11ec9cc8c150ae2003a9ccc51b0a3a0ec42b7800f801e4d662cc8c2ea19330741e08c15276a0f345bd4d5d991a34123a3c45b074e1ce2007c4af07124cec3ee87470fea1dc400784629aaf146c28e85730ae2352662291a7199534f628d851d18b6469c6864d2f974634769da8cfe9a0b1c0c38893b299cb146c28e85730ae232fe62791a719fd32361fc85690c6530ae2b4839b27712fbe3068bab81ce0b0259bc23523b92c5e2b589a7806e07c24cfc261105b4c6c905880c8f9b19d442c882c87ff461c33e42ef933e34746ab859907fe33941778d490f9a34f42578479162e269c6ae85ff08c6003400183e1146f1f6440649a78f9a34f41778d49133e347425783ff19ca11e46ab8b1726b232344d38c2b146e) (ReplayFast.packedGroup 6 0x218e2b688628c3b18747fe48639ffa08d430ec3cb1bbd16c64dc856d0ad6469c2d8826504c6218c7348e871c4e26f48688e330f8a08743ba916f129630746ba8049217e39ba2d8d1a70ad615b42d8821d04523c641338e37137a38b22d8c7090e021b742ac916f1cba179c133888f140a22344e38e371cbe394c70e85b104f6434471687c50f8e15cc39f85950c3a20a272ece5d1ffa406c7638f5521a226f43e28f170eea45a28b7c5450a8609bc146828f0bbe11044775169929630746ef8049200a42fe20690e2937b15142a19168937326e485f87090e0215ac36e89bd043a08a48b785e714821af48888da8a2df44446d349bda34e1c24380856b0dba15b44dd89bd0bce45bc8888f50a34f00ec0f451739c321afc708516f9376179c2b5856d0a8a150c8b783ef22e602f401483cb11ce3c8c81684410ae6010c03e85df012a09bc9a68752a2e70f2c734516f8796412435f9040a17f26e42b690bf043a08a48888d98a17f26ec2f38ffd07963c624dcc9b90ada15ac85f9111136e08a46808f519aea38646f78d8f0062122c868817105ae1f3c3b3875d0212003404c4f2f81523cb60e980ca93731c24380856b0dba15b42b590bf1372179c4dd8a41045244446f08dd11ad228746c0803107de122c9c08dd4937342fc7fe901b1d8e122c4dc82291e3344446ef4f139e261aec78c4e0585ea1f0c9b54a1d9bc21aec6ed49b5936a287479682651c093cb66808e049e2340d41e58e069c0b15b411a90330796381250ec56d046a3fd41e58dd6936b26d4931826504c639da4daca1d0e121c044da821d1e5a3c442f3856b0dba3cba4dac9bb0bce402c2b5906d03d226d401d82d71dc928762a28543143a3d448b4c27b0422006c1294a1d8a8a150c8b48fa7143945a69b5801303d13e9e3848343068a09ec7b7c08504a528762a29145136e45bc50e827b04a128766808fa71ede0c8c8b48a1ca2df08a48888dd69e5f290435e8f2ea2d3179c99a8fa6a28b151c2a182f526d60074161513182b203d27a8cf5104ca096c7b74f51a016097c7a845a187121682895d14325ed17de38485f690ef098443b48758b4621d215bc555056d2dfe26c8b7ea22b00cc99f45258e3e1492428c56110a131062ad8c40a21710bc95a50ed89d64a5a3b5c3510ed54326981916e97fb07345fe4b9189ba2e42860c37d21d942760188398a103158c8604e0389ba4b626fcc0b1210137d61b2922c9abb10a48e94d5789c2471a25ac4e1096932ce1308cb2985f04946174d4984464da26a2c11d26f911ae32f846a9a830d5c9724d3d83aa49b2699c1cd2465349627e91e49a2713fc90f4d09870a44c23cdc1df0f352f4e21e8bd29a0b03dc0204c538a32427253aca7518a533de0d681b901a133ae1b78ce586ea05741a44cb380f6166c11e4c9f807606240884c9581c60442178c65105e132362938c7f8fd21012635c15f09a1315e02c83b2988f06dc0d7818c964f007409192fa927324e4623842b086e2c9a623c939126e10a44aa4c458b460faa49cc4350866109c49c4c3d89fe11d261cc579076930ce02a81c8985f081c1824c2b88562b7a200c0a1085e100260cc1d3014e072260ac48509163bba1e1cc2b182a30641e283c2982b30ac60a8de7078237b2615cc2f183230ac1e14c2f982a378a615cc19079a407a1e1c3c3206130661e48c18984b30941de83bb20d5309682d83c720a530762b981fa98330f2c1df904e87870f341e19024982b305470183bd1be930561e383bb1bf130461e583bf1e4d301692182c097ff147405581c897fb13748e04bf390261fca5f2c2ab05b92f762ea855697a713dc1f18bc5a52614d40d681b109a61c2485d4bc1814210c42e284048b3b0f7c2cc83fd0b3a16e25ddc7010e121b6a5d8c1d7109e495c5cbc51925292e460aa8b6096ff2134930852296f707340bc4b77839e10bc96f4b61839a05ea5acc72725a92d0e3f884609667216433c4a6f8696062a31fc60d0c7d1c6602080f718561c6453a8459131229ba55bd383134529e63ff885494ef08c403b4a7594ea00145e04a7588b229d407b8c2b08b21c0c28b851b0e2212ac3458149078a2dfa53ac3bd188929c6005810294df0f145c84719877a11622dbc54703dd15062b5935088b32a142a08459079616da338c3690dbd150628d851d1a9112c6073811088b34ed462384590a8608c48ee44598e061c442168c4708b2150438c84b10082262469e868b0cdb0b549964459885a311c02781c30e220aa40a483030462084a083c56f0ae615c422c85b7085a19b42b9857108b216dc083856f188e08c48ee89890a8e34f416a82d7059e12c43388540931308c498447c3803a0afa338c715038e311c65982f5057e0af400e8331217a08522a0c51b0a3a19c222cc4590796355a22cc05f08b215bc2a085710ae62622083c5730ae2041c3e18d570ade15044c4cc4711bb08bc89447c38ae215cc08383cb029216da38cd3b5188e08cc027936a8ce331fc8d38c38820f041c22cc4590cdb15cc2b8866c88b303dc8b941078ce24a942b893b519f604fc5fe871908b2037c29b810721961f2c3e187030e224c5c9d847198ae215cc24084831aae4c5c69e44598ae615c4020802f08b119c633887188f870e646ab471983861c4418185710ae615bc8b993b5188e08c48b546718ae6)) (q (ReplayFast.packedGroup 6 0x49b421489330db6140c227906b25b318b449352b581860c7491952979da6305477a52958bda17ac7794ee59dca179c771523385320a6c919526d8b6a189c83e5233a3a623b2916c71f0c4e19e2912c121058143662f48a2a91e31fac42f48e791ce0a4c14e88f0a15b436440649b3a15a07ea473c8e7052a26ca90ccbbb06e94796206805b076945be03a8f18a28b48942944fa783b615142a190fd228934063928fa68faf1f5c42e4781866e021490c4621866e0952061c0c3145107e674280bd1c2d030e06181f91a021e0431081d700ea1d5a310c1e9245200dc31047818ad61c3c380868b0ada28ac506878123ca45bc7f651e5947e35142f44781941a3c64137870f0e021a2c5158a3f040209ec2f48fed1f923d24726862d19661e0468445e9861a2852061cd01245a08d42b580c323ca385a061d22d046a474c0fc8d01245a48cc2f485eb1e32177447a8a1f0176030c18b8a150ca20c2433e885f10461fac2948a27094a35749cb5233a46648b2931c39f092d48ce18e8a2aa45b07a401b91d3147d48a64db8293140d487e1de8fd4a2e7194433c4fb18a061b6a680cd0103f307e47d8856b20fa1c3c380868b22e53ec67d8856b20fa479618e91729f6315ac83e8543234e07a47798013006e3a0c70a80bd1f62474e0eb87569f63239c479821b059e3cdc9b58fb09b9b3f2c1e58dcc83f307e451447578eae471e0df80caa28b034c05585de9caf0f141e5902683f307e42b5870f0e021a2c72b4a338a56113a507c69d227d26e65078a350c4e28ca0fcc1f9046a15ac2b69145137245ce5068a2b22df18b45105145863a07e278cca07052a23d20fcc56b0a86469c0f48013006e07e26dfc229226d26e682483cb1c311886054920283f326dc50682291c32363c89b82cf26d636fa0fbc1f9137245140fc89b903ee18821ffc3ff0a5135d61008d448c431c04384856b0dba28a451687010ad61c3c3458f190bd61af47f6877d20d628ac74280311aea085c3108a0d1c2e0c341188d45142935d62b58d749e3328b42b58f19203107de2b581f68eaf15142a187171c4e032c5ff80a90bbd026e3ab8778812f194433e40018136000404b516982d21352520c29713cd28fe47a829d136d07de8a281f68f330f2480441f78e121c0436e81f714521e6435e8a2c8f331e645164a11a30e14a23ccc77d22d208d470b802d0bd641ac0fb82171c2e18862a28543141a0d7474280bd013623d43aa84410f26177c137829e83ef40648b481f714822844313831d147d07de2b68ffb22d208d46ee822f1e2a40642ac802d03ba0e1410b8a2d141a16bc310862f0c4e203451587c50f9e0c6441487991cb628540fb80bd053d45a66ba914584ce099472d4d75a34e35d285fc15d0689397679c821b1c2d35d62b685470ab228a451689b70bd60a7447a8d750d821af483c906b0efa3bd41f780331d0a41849b681710eba25b43e781d309fe4b4c88a847520e535d680c8ffb1d8a402435d803321a2404c3e783ef0eba396c9b69006937307e480b856b137241f47f582d31aea28324dcc1f9202e39744dc4fa78ca217bc33e885910893e3e05482809e3328ac3138a0c9cbb1c2438086dd20fa35d42a38a2d141a0b5c16686271de63ec451583190c8d26e60fc9017137235d61318e82937307e44dc9016937b208442385ee937326dc4dc8f370436444470a49b9937a35d47ba914514320c8c7d841f98ad626e40fc8d010e121c0436e870f0e021a2c13282670bce397c5868b0b0c4e2a424dcc56b1cba07e438787010d161c2436e8f1913724c341ad858d161d3d46522835b14c53c6638787010d1615242a3870920363ef4339822713d2079c54982c905aa3e3c76380e717560afc617802502ca0d1c1258f1796163c4e1478a609cbb07e438787010ad61a2c5148e578b1a28aa719ca0d1c5b28641a88a2c948718bc3168a429c4f06b40dc80ca8c3b074c0c545b1877a39520fcc1f90b6218742b682351c5a09941e383cd1ba118762f6861c9c3b01441da461d8e121c042b6856b046a1b7470e861c8b6307e471385b09c5b17b45144e278bda389c1328a289c4f389c133856d22223842713c5ed137608a48888425019e35a406088fa8b6317b438487010ad61b742d88e1d937228a2158c60101ba0ac26bac5470a8a1c244de8fa7068e0bd44dac0ef057d16c62b683c71ff907e64da85b103f235d413382650ada08d4708ce53079635a26bac9b503f216c42b682350c3a098c7348a1d879635d24dccb0d06b62a42431c5dd187107e62d88d0103f2218a447c4410bbd07e62a285430e121c042b6856b045e08d436e81f907de223c7918e691bde40b405e802900fa02543a98775129609bc1e285df081a409a447c3cb02823d4235fc40d187107e610b85450a860fe420485df04de223c0fc8e691bde410482480bd02ee1afc47f8f2f12e107e62b983cb0a8e15647a88d7522e638647088a13090a0b3484e8dbf0f8a191c3ba82e503f1223e79183cb1b4d218e43185e7042e1c24380856d0ad608bc11a86dd1422290444783ef137215cc50e8d691bc237446ea862f00624e0250ec5450a86010c50e80bd11f64d8c220826f0bbd28767298e5f1cae00b4317938093733c3c1e58d98911f179c2a2854307f23c4c50e84090ae6010c2ef826f26c602f4446c3cb1ca5) (q (ReplayFast.packedGroup 6 0x7229ecc521103620743c5884304ee097c9c253d3a3d24f3e3138727279d3d460e688e08c0b030c2e993890efa49dc06187270cd617442a385430e12170438786050bea3d4418490d9143e23d46a29201039e4794885852907aa206c3f1920f073e288c96b90c501e611d40b484d389fa134a7a8c0c30ba2156439385c10e1e287c47a88911442028c0e7862d1ea11816393866b018617442ac85c10e1e4f4c18490d9143e23d451688911a8a480461780a3039e189c0f982a91872442c294881f10361e2c3f18277241e0e841cf8a2325ae114486283210b421a3c3258604a7a7030c2e885590e4e17043878a1f11ea28b444880a3039e189c7a8d10b0a52207c40d88590f161f8c33c8b59241e1944325864d14460e7450a92d7062e351490090c503e60c842d082768efb030c90d93d30e4e030c2e885d30a8e150c38485c10e1e4e2493b8f510bea4f64184830d14aa240452b8a4d0142442c96e862d1a8a48041ea881b23ca1f8c202839f0efa296451f92d7012203cc4ba850108e94f663938a551202295c05092dd0c5a207c40d88590fc619fc20283bd078a28fc13393c0a7af207c3168a6a9ea31c9c2e08f5114aa240453180a10c4e4b7440d881d0fc6210c202877d147e099c9c284e514ad4f4e06185d3140d4cb642c932c8cef0aac32882db0cee1e7c0cf93d28cef0b6c3cf87a10f6a215c19586e70ced433622685f4832f21940cb90cca7ab18bc07f848ea7a71e9c17853d1a436030a9e7c521279b207c40e8859108619e4376914e96c32d84291519981fe054c21381cd09ce46629e5c08104a54f2626a81b7094148860518b33822e4882535c65116651dbe362876f02f1291e5238a6b278f18bc5494a478c4e189452353c587aa491a910c39f0caa48829e1cc111e413f3e7ec8fcf077a3f0a90fcfcd243e3fb2612cc25208e0f0481451bda3e246f29e0c56d0ad641228f4c4e5124d140628091e8a77f4d4433c53bd84760aac79f53b9866209429d9c65125fd1df61df83c50ef94ec63938528a333466429153998042007405b5397a206148a9c8d38327120a2e47a828b12014e264769383a7060a5c1488a06a70726dc14689c0a6ff04a41835271a4e24e129bec7270c4e4b6a9bdc11709294b6e2748d3306ba4b6a9b9c4331a01466e8cd852694071c9c5014b61a2062d82680c58d1a0135be6b78e750796398a4dec43313794da639184e52381488691084049e332e4c78c4a09886628242ee8429145d4d666129034a6a3210c42b534d8e5214a299fc7290a414cd634e92a6937b16344de532d8c5a19e20d3c1a708094ade5c98f19145148a69369229145148963c081c8a3c710a456f51cf867607228d4c28f0b1a29824dec729137a14a28cec0ef0391443e2ba83a8a14f05a40b08474a1271104887505982520c123e9c7e30fa53f6e2b483f89f4f10cc47c493b9d0624ec7344e8d943e288c1cf8bc09cdf385482283bf20b128fe0e785291417429c062419b90461fac290852909ae066c8f149bb81de3e9a4a0c1db0892034249dc3bd1cdd23a60a988e781fe46720bec4e91a66440c0be488f8bce19da431c8e911ce26ec47d829114151dae5208a3f145116fe391876a8a5f0ed4058828083ef4b7c02d88628187030c0fb888f1d1a424c03a870f0e0215ac3458231006e1c5c38a8b930bba1e0499a827d0b7e4cb4297937b239d16fe2a485470e1e16fc18291a9244a0c02297c7170e2a37347ed91cf0e1e1c043458f0b15222e4c2ee852f256e250449d4fdb9c96099c7ed5335972638d4940932da65a3d2e7a58a90a65b0a6c8e9931d92220c3448352d98536249a8e9c29b1261424e8888e8d911e030c74682370e021c3c2b5868b23a62e4c100827b21262a4471a8f4b96160c345574e359c6a393c12e8f4aa1270a6c488890712620c3496c8f0b9ca2099c7f74e8da3a6290271ac26704be38d25c9cb9305360a3c4804dcda1263f6c2f38fd89b2f015c10948ef91de372c10e8d9691df08a410d8f0a8f2b37347f542a5983a1e5415248e991de0a6c147829911d129065208e8d053623b2447c149111d4bee11a9110a5ef13f436d526da4da0a3c14c89c0a5cb05a41a4526da4da279a96fc05b04214ae65708427160925063168940a56f2b842178b04a433189c90c52b58c5a48669bf85288e83189c3a04dfd8ca21492297c1d50a5e48623c0c1b90f020a024e3cdfd1c2e0ef46f848ef938e23bc1458904938f0a3414b89c6a52b016424f83b69f4f0ccc160488f911e07dc2b58fa706de0dd40ae81d50a0a48ce0a0818ca35346a40df92b8a3531c5c38a870f03924adc1834f1395da2bfc26f8b0c911f4a54061856d1e2648cc8d485450a86223c2b69233240e46a294ac0c30ada3c4c91980cf235346a422785dd17272e4c49751a9863a24bc2e0828d16162c1452f8727078610d42ee92dd073a2b8440d80a1235148ce2b6854303d2004c8e99232a4db0a2c52f5233a4da23bc1459233120949b61468297138e48ce2ee844f076a0f0a520ca411d1a23ba7d8c5e720653b9694a8ee49f4f1c243808fb09e274ad40619233051e0a6c2b583090a8a150c384870125be481c2ef8f13148a1c942c6926d14c61b6c26b8fa714ba10cc290881f10b20c5c33e865114993e9e2228fa6a5bf1c243808907120224c42ee858d124a) (ReplayFast.packedGroup 6 0x173c2e693d09d1b1f8c9074c258af24792511c427073e288c2944a47948e3a3250fca1f084e3092511c7e9241d17a605184271665113608e831727e9065e5158a23032e068422692090bd1288e4488197034217442e084a526b206842f481970e1e170444885d11442283431684a527ba48042e783b10186225450f8a2311ea463c1cf842b0c1a111c82953dd862e4d6650f88f5085630965038a1f1446488450a45e9832e068444890cd27210c066129358832f28ac0cb8a2685bb119c30c4197941a0b740d08a210b9e1734061870f06020c242f49201112a0aa42ab82b50c1a4fa450c862d145a38b42728695229e065c955430184b6068451082dd01860c029c4c8590cf50c0631687270ba2287c1808a150ca219e442f882327ba29ae0e7842f0a510c062e785cd112a155c387811d062e0c0c30682b527d20c0212dc1a11122096a16ec1a11442224406193f3141a173c2e687090e1e0b7418485e9240230bc44a896d1a8a155c9c4908911ce054c50c42dd85ba25b4316872714d6461216ec5cf0b9a1c24387811d062e0c0c154896d0c5a1c9c07f9185103e22543d1855727120b729f9ca0d0e4e18b49f9896d230a4fdc535c81f14d628529fbc62d0e4e173444880c30e1203fc8c2881f112a1e8c8c7938905c54fce18889b68343068451453f18a9a15442ef53ed88ce314a9f4c50917754e261a5834f27122862180c36f1c5a3efa092c303060204941085389856a3dbe1a18f6f06894e160df80d2a39306fc068516f8896033a3b7c4eb0edd3c6638f93f08343068425487011e3206848e4916ea67f48fc90a516f9456163490e8a2114562834316896d145a0dd4320835d2031289610a82368a034704955881f103a1bb442c88430cea179c9c241a1944e28840d08501112217849148f19094e288c18e916f01861c04387933f144a25b299fc7291e3222442f09229230a206c3f19205013a02ac6ae8a1e8a0306845138501141945ce08f84aa8a0322445108a2b0e523c642f0922922de1c2431693ed27d2140442f9173112228ac9c48f1903ae1784914916f01864fda280c8230fd6140499f53ed91222884515862d0e521784914916f1e32030c4b69185103e21649c493ed22e728542f49172a7db075c9fb53898bc248a418483170cf2194450a41a1912228845138f190bc248a48b78a2d09ca4e242538a2308664cfc40d881d0fc644049f6896d034228329f6ca2709ca4cfc40d87e327da287c796809d1ab9068627285e1245207341ae911d0342357490280ab143d4e2650688911e321784914916f144228b451593f309ca030c0eb93e9267e207c40e885910864e242f493f7823a4fd691f814aa7e713942f0922906120c5c50a865121fa217c41193e9267d4fc60e693e4a78b389c0c64d138aa6177a512c1d30d1648fc713818b0db24292280ca0709b228946898501278a287a9f7c153069e44729f6c1d30156110406853eb8b1a025a9f4c425019d4f9e8c3867aa7cb0d74274862727c74f348e053df8a26355c349880b106119f62c6867ca7b3163477a53898e52189427290fd0cf61bb42f386c29e3317844488f1897bb17645ee50fd8e3e189433c48f788562cca448c8910ba628a2448c891095223da695c35d12d923de9ef889111ee112403a90fc91ef22449ef85dd0e1e28ac6ba8a0d142a1944392858d143e17a404b885f100a1fac6958e8d094a23da746c11724c534ae2528e8c8cff216433f861b25a922464488a269413080c02e48938a160fe2448c891015248149ef48918bba287c39488f525ba206c3f18bc127b2177450f88f50e524b7440d87e317820e8440f88590b82442c0e788931122030c2ed85d7271217f42e9844f0a1e09bc50493df0e1e28ac2c689bd1a5616646ba8a151442194441586750d6a18a486f53e18726185c2ab53df818607aa9e8c0c3271322542ab467f8caa045c384870f10061eac33f53838d3a055c25b4a478ffe215433e46e988560284599467f892a4a6c22882a90c3119ee33f86e90cf50a2e5238a6284b7486c9c840c38186486c06185d304b60a2c8ff8297925a0a3452e428b8186096c8ff8a2684b7030c93b80c30ba64e0c12d82970515096e061921b04b51e960af847484b74e0c12d80c30ba2174c380870f27124f4414687a512614f4638085c10e1e298452a8901063a073c050868b0c76129c5318a5714b21c8c9e8428ba4360a2a9e8c4e5073e32329c1c25b0186174c51593d127064f7690d88f4a7b30e7c2538a22a7a31c0438787a5863a15ac345425b8186486c3d2825b0186174c522828d120d38d60af818c8f4b096c506478f8c4a1b1212dc25b0186174c10b938327a20a2a3bec11d2402052c0738c9e84b74f4412d460584a60204902425b8efa1c9c28f80c30ba2174c38485c10e1e4e24302828d124a028c21393d91266249c31693db0f1e1e9442f8e3506120c344888d45240207cc15482770472096c11d82e1123603fc92a88e09c6b19ac71a86790ca224429edc8230fd614848c2924709b223841ea8501125538d638480c30bea174c2a385450a861c3c08e83171a8a48048f284ab094203cc23a84fd2532094c71a53d9851a249405187270e2e1c2438a85c10e1e189c1ad93d306120c34488811d1a8a30bc0f993d909ae13a426d88e1125607440af9299016e))))) (q (q (q (ReplayFast.packedGroup 6 0x2652996c7271609498e1ae8b0ea44b169412b521580420b028f2c5790761471e0d791c69127150c44951998036004c10390a100b945be1658f849ef73efc75282cf1ef5415e02d8c38856f30bc15b4d13835e4e12599ca87241e2912512c26d068a095a3abc0e70ead05f60e6817c912715142ef47578eae4ba23ddc7270ba21c2438085c10e1e45fc370861b0c86182c26b84a10a420e7440f881b10b21f8c33c8651149a483c55247578aaa0afa2a9c11b026a28922a7c1d700e21c3c90281bf014e0294055916f03c6153c0128553062e480415990850295154e90280a7019e45bc0eb87570aa6389c22682370282062c03881e301564fc405281bf0c8642ac22487ba8a9f153c68947bb84b630e438784ab09420e4c0128469188a224a33bcaf915c62ccc558444d8e2e1c2438a87010899154e0eb916f0eae481405580a5014e06fc71380cf00e21c240f1826b233219dc14b814b0bbe154c0129223275519de90280ab00e209ac0f180a5014e06fc184831702820d2c0eb90ab0f76112433b5043a08641e41de9056a353163470790cda0aa0efc81f467798721c2438784ab094243cc1a48b0715d62ab45628a8f160a18b42c686768f7730e41a584250e121704387851f095612841c990f3004a0d242348371031a135c8668a9316022c3c5648ae315622c2c39092af03361eea8ccc701240a02ac8b793f103ae1d5c03886430e121b6c067836b06960d9c29584d7240a02ac9f880710c86078c21280a7037e1c3c61c84ab09fa1284854921506120c5c8d48a93160e2b24571899723322bba8d4d0cd15d6264c5478b050c5a03fc9ec50cd8e4e148440f881b10b21ed48668a9127d629ca866d0cd0b1a025c33d862d154d43365638aff255e2aba512c29714493d5e43a83f898a7193c0cc4a418c1a449a0ccc39f080a1f9c3f1880310360664931478d834e2a92038c78d00e2065c62985d3148138f638b871504f609f49124d0181de0ccc15d4c7f80aa0ed2629c0710f1a4e420d3c64f073e069c24b4a478152250250fc449019d2246155929a8f1b01c4061878d00de07b23c6d21b03ae1e343f2c0a901951e3603892288c0b032c146c0a9245108ee04281c880e30a340cb823b00e22e4c3878d750c0a0a6c8e989110536241c18686510e4a2e4c2ee8925094a163452389288c0b0a340cb823b00e22e4c3878d75155e24bc5c985dd15c202842e084a508562ccc57b428d8e1e08ec0cb8071172635d42ee85c11272113c146829b23a616344888907061a34041338e74851b1c3c11d819700e22e4c6ba8b0b160a2abc548892f0e4e194418692dd103e4cb4576407181860a342248070889b459c10a428d80ea075c061844d051a18149038a608c0b481c1468a5d149a2914186823b14be18140cb85c123524dcc1338e36851b01d40eb80c3089a0a32302c5a50c090a360cb828f04760a3458242978af608da146c23b032e0a3c5858aaf00ea030c5488297051a424c99f811f155e09bc03a87090e1e177c302854d0af2128487985411c4e0d245769359158d0a5e03a90930476065c1478af70b8217a4570428d8b4a154411d8b0b032e030c57686430c5a287c133825f1c7908ee0cb870f0ba60a5c3c693bd094a0a346a28317018617342e7870f023a0c0c9f082a90ba6065c2e887090e02170411d889b1202295452c855708560284327839f056a18342028a4514a21f9c3f2834d10061edc93190f7033e296c195869514c613e4629836d0dbd08ee387811d0606065c061823b1ead0a3625285d30ba217041468901149a29543748a58851b07642e887010b820dec1468925122224a405186511666109444885351266489c27b871f124e23849ef892a912310948f5478da19a0a5e2e9819701861c3c44893e3277a4f4c6a2831704760a5c2e989010ba2295421780a10e4e17342e780c30b82479452c92dd073e31fa11dc5cd0b9e1c3c90093e1055207cc2e887170e121c542e0828d124a2204051917b056a241c48d834d047609dc3c687b721ee0ca4495815318a623829edc46709414f4e0cb93d30ba60a5c39385d31202291452692dd061a194440f932d14ad4f4e0cb828d125a241c7aac9110ca20c3439385d1124a1c2421389270c5a4f6c42f8678912317342e785d3032e030c38793e3277a4fcc7aa92011eae226c2ab82b511220dbc14c4f578b9a173c2e9819701860a344998881120e155c1ad86270c1a0ad4448836f123608ec7ab4f558ba6065c9e98f55148a0c3452653d38ba2065c146892d12662494483891106b60c349e953f3862e0c240cb93f31eab174c7aa8296a7e70c242e88197051a24b44998925120e0d6c9e9c42727a54f8e061844b00e13d564808a63149a3d5452b506785820c1a826d067077a4132937c1ad24dd01c60f88071019d4f764bc862d131945a61c98391118245a445851c9835e472284cd0990d8d4f4600d83b4a77b29841468930a6b318b49de4a1f943e065a5fec39d0941283e2878a0f17f94826313872727c5414e26e815510e13d560e78dfc9c6f097c71c4a1f9ef2097474348918b4a0942444c4f725d50a667aa8e3684b71c2438086dc8343232414c8888832f065c2548a27032e068412d870f0e020c74253868b0ba222442e090530c1a3c7c50f51e58e1e30bc86b812918724f8425050538342) (ReplayFast.packedGroup 6 0x2154289943a89f7153c8b087090b82047c08e85072806503c3d084fb25311e86289871f266a508456b91e9158d0b8e2a7916103525014a08862701160764038850105c60dc413685a5023a503c18686410f510b8e0d494050a02153c8b094110c4e022c03882590642223ca078651061a19047df82e31ca23fbc7a6859b228242e441c8c371fd90b8ea028627046a07e491688570b1a1e84576941501fe0b8a7dfc1a9280a153c8b0940f061a01c413587a99cbe3efc05e82351bc1141e2a7908700e2078c84f4501a8220d74a0a41a9811607642a780710e2e1c542e0870f120e140448d92250a0e24cc1a8869503520c5c08e9201185e169413681e327e6458c0bf8bab210a072405793f083534584a038907263a503c15591e9035206943d482f0a44b153c280808b03b250c448d9161280e241c03885c112660dc434a826d0b4a047c08e9403263a4a9ca0745018a9e1c04483808b03b2421c03887170e121c5419988e1111e14041b386dd124e078c0f280ff27ea18341a281b9192a50b4497488f83b21c3c18b811d24020acc0f193f30222052a280c54f22c2241c499862700e2421c19988e1147e501c98e940f0ca224bc49380ff09d60b8c3d187a110d6215c44786ca8117153c8b080710a02022c91292cd0a9e4584280808b280a4f64a0a85bd02a60d3c473942aa44b4f640e79405282216f41a88695288650aa2d2c7170e2a169412b9225010207228f4c3770ca20c3415586fb0f5e1ef43bec2f1033e0caa045c54f210e01c4199808b06ce09b40f181e5048e1df49fa8e138e121c0436e87170e2a18341a281ad0372058464a802500da45da3bec0710a9e421c199808b06ce09b412381e3213e16940f28709045e08d43be834503720584012805d0af2177c209840d21560fd23bec7010e124b2436e43338e121c5438781d102ba0d944ad818b068a091c087810d2446427ca238b2c8117153c8b08501280a504431393d9210e01c4387941509d247a4a0f8d45023a480415a8c2f04120acc9d5826d0666078c0f28a4127e600945ee90fb011606c43be8e13017a3a029d5c2b503c64eaaa0fc54f22c24f64a0281cf281e0c34a0f51e98a9e45849ec8501280a073c184941e8a03153c9ec80710a0247a449992cd0a9e246c4839161259723840a9834f11ce249a8f4c54f1236241c9ec916106a21a548f4890712364b2c34a83510e4e143c38485c10e1e1ed497f864f0ca224a4a07811f240230bc15490c521ee0cac250892b029a30e420984d4a5971a541a887270a1e170418b940f0ca24bfc8f4c86523d2453a280c54f120e4f6484380710e2e1c2438a870f259624cc28081d102ba0d944ad818b068a091c087810d213e488c0e4944780a602cc6a293f1057d14068b0862727b21c9c7a888e109d20d74280892ea597153c38091610e4e421c03887090e1e0d9c36e86e104da186c26b81e303ca11147a891c1103e2164a2392cb240230bc92d52cba2c24c74965544786120c5c965c6790ca2503a222c7090e020d9c36e92cb0c1a1112a22c1cf2381510e312923b89ca4aaa484c427121145968b2914e8c3f0e7c30f92d4947f24cc1ae890691e3170438784a1073a19e430fc8f1241d167e3938a6b10361f8c202881f10b2442c2878651012e20ac33c85710b3e187c315877107460f1451f808f011a1d1491d811520a5510686292d6a87f17042028403073a0f549e4543d8b3215c42ad87730b421d2c13b9377809207f2966c36b0e121c0496647a9a6ee1ea2a1dd2ff0b79426684c922aa81f503c4885439869e0d444cc543786a22b22532c0a1013e2992a1ac35d15b150ce2f685eb20f9154e08e81330aa54cd61868725052a296c99a8a50a8631c0438491eb0a0610f436d8893a7e2224c321542fa0da14ac83d4a69852a29a2a16c7090e021b842958ee4a8574cc45765429952a0c34559542790564bfca12c69315854ece53993b314fd2cce3f18b33152a29fc1ce92ff25ae193c545542394c629141a88a50a7cb3d44393893311c24f94483542186a22b1aa0fc727282a4f94a084a0b9416149a1ffc7270c9e0ffaa0ec0f308e913e627c86daa837373c1df8fcc98a724c44808925125a24a405184270e4e314aa0cd1eb0c81502ea058a72a81f503c557531da63a24c2a0bcc7f094123de5598a6315ca23dc57d46b590561ad433a5415932a504e14a8974a8232c3414a8a62a21f0124887540f852a2932a06c72319194e263169388a813073ca04540b948a2a1c47b8a8aa8131c9c21a83fe91ef028c47b467794ce19dc2158ae2a80f1c9449743ad875a0172a02ca91052a2912a01d40312514f669ec892ca807296414a8af6a7b34f6458251619262458458553d9852a297215bc70f056e0c0c9ec918ea7931c2438793c8a803028c13b4b6182a62d829ffc71f16114ff61c8838d27f7112c1fa454f80ea153a9fcc2b306e14fde07992d695e71c5c38a80eb23391116384870106d61112283c7090e02141c57953f58e121c04222c6430db9076e0ed80ab088a03429f9c23504620c12119c30304660c1a912c085244945168a283d0a7d7264c56283571611283e53f8a8d12f20ddc50753e38c861b6a9ecc02305814f4e2bc83b8a017402c2f39008a757496c90a9224a70b2a2c53f8a8d109a2a229b9c0ab08394d665488ac7069e)) (q (ReplayFast.packedGroup 6 0x17442e087bb06960dac193837b013e154c5518aa711d226022a9c727039e14a440f88590ca219e431693dd116a22dc2cf8ada864f225c44c8a5514a229344ba80a106ee167a178c727039e17442e08529103e206c40187e30b4a0dec04f82f10f1a2aa2178c727039e14a440f88591036143c2e887090b82194433c861b22fe0dac193811705e21d22193c8bd11762b742cf898e85e31eac2e0865105e220ac19388b10aa62b022d2c89b14b229342a9c67f231d13ee39381cf0a1e17442e0870f114229fc5398a87148a28448c783770ca210bc08f852910361f8c415920f0d3a0e749ed8a8c888b169413642ed891a06a4199808b0ba21c042a78071160e4b3c5718a670a1e073c5648ab106ee0bb42228af9022e06ac403887a888b2ac45308ac91526022c2e88ae3119e01c408f81e5231e2bbc222881b0a461c2438084d709ce1b841b58996888b1c242e0870f0f6a1f8c907839d0942119c3058b0122fe0d2c95742ed82a6055c4cb8b0106d643e20d4c3330116174403887090b820d9c0f2917f04da06a4222861b03c608e4123848d09f6154c4638a8f14ca2ab48c78379061a384c306822f046a456c2fa814d03720584212802500ba0e7456f8a5d13262bac28a8405039603fc3f387ed0f461e440d582df05da09da2a9c08b24ee022c246807106660d9c38081e5088a078c136824709f61c248bf81a90e4e1b8426b944510361f8c2a9861f103e21643dd85bc8c3f0c2418688ab1c26463a2dec70906ce45fc30d85d10b822d6455488bd1176296456e898f06f2027c2cf45538ba2170438788a1150e2914508918f085e483c3058bfc89f7123438083330e1201c41b386e109ae022c0f281a922fe17442a785c10e1e233c58392cf15c6463c0e7860b0cee148c2508a6110360e74746448d8a9e24b43d083330116153c2468f55120112362a789068667022c2e880710b821c3c2a987a9091a078c0f28333062e351490093f3056e0aa48628a410bea2b5c21284fb0c3e4ffc5848a8f0c4e07e42de866f158a2bd41bb83510d2a144c41586fb0f3e1ef41708d4101ee458c4c9461f8ba21c242e0850f039e1c9c30f88a70c4e07e42de866f0a52206c3f192ff14a22af41bd9247284e22a61ea888e914f1c9c0e785d10b822bec5318a2315c9223e0b384d48c3f1c9c2878b3324b916f66e780bd1ca113ee5838b0f152650dc0e78ac90d2a2bbc272862f25550cce246808b0ba217041998b0727fe2c245478aad158a2b7c1a884fa866712343d485c1039e16f430f888f0c4e0ccc18688a68667189c19988a795462a9c1a8869524750cce393850f1bfa0ccc55f488f8e4e073c55984352852194495a8af08c3f1c9c28785c1152a4ecc40d944509ca2a222dec1cf011617442a792cf161e2a4ca1b872315922bbc34a84e50c5e4a8c362448d8f52154c04585d100e21c3c190848d062e351490085bd0726233c56b88c70e1217042878727117e22cc8b488d51136193c3498b7706f644fa2dec2b50b7912363d4855301161744447848d16122a3c55683790ca20c3430f8a5d1856174456f862727fe01c447890f30ba22b7c28a93ff0e121704916885510561a4c57e8169068a09ac1a4461f891a1ea404585d11856123452e808b0ba22b7c57a8a8f111e2ab41868b090c4e4ffc2e0861e891b223c3d48553011601c447b8435039e1c9c19085d104b2085c2e088d1091a189c7df830d149a2a9445388a9013e314c4c0835d09d234cc9be8c8d103e206c40e88590f161f8c4219247229e1bb4347943d0ce93efe2e8848d039e1c9c7df80a118a6234e78c88d313013efe2e88aa511a719447df448d839e1c9c2e0870f14e62a1c32880a118a625e42748d33191a207c1ce87fb09421144544862523160ef424648d1839e1c9c2e885c1156650a454a88d111a6298c5728379013e314c2cf899898a71c242e0870f03a20d948a9815d068a135c8798bfd191923de44787a9011623dc5088435039e314c55490578ca20c347dfc7272431314e31381cf0e4e17442e085070a520c3440f881b10061f8c3c64a118ba21704a0548f78ba2170447b488f8f52154c04585d10a9e01c458392cf161e2b8c5338a93039e12ac447845121e628441b2899709d234cc40f87fb27aa2bba508c5530a9e2c1c038808b0ba21ea49678b0f15c6299c0e7888f1526233c2e785cd0e2e1c2438a81e5068a155c0f181ad037205740b4860b132e325428590ed15dd223e2e0870f09420e7457784e528191ea6045870f142235142a9888f0ba20c5c90090c515ae153c3d44ad78e1e415c2504a11911e153c2e08931126624b448d890712221c7c287833386a20cca447c08b0b9e1734038854f0e1e223c18b9201056a07944408556911f1e842a9808b0ba2153c038931d111e24b44808925084e244432885d1124a241c49986270e3e23c48798a1106ca3c644704a118e1242fc9f2488f8a9e022c3d4c5d10b82314a3d0c54f126116f60f2918e8a0f1c9c5088b5889f71454199c69523d10b8e547910b150d06a60f1811d023206dc1368345048e0afc2aa909e8117022ca1881a9280a022c0ec854f210e458403885c10e1e504438f862705c60ccc27d85a504da0d2c25285072806503c289864f062e48049f985bd0552458c97f80f70f3e0b82283c30d0ca21c7c252922d2806) (q (ReplayFast.packedGroup 6 0x15142d58ee89ca3095c9908f969c7b141471e810d021e3f9471e812f094a07542828e51021e0e0428b8b2d0392057c0ad8fbf048a375c76890731eaa28241f58fcea0e749fc143905b8bba47927f2cdd72349394671e81411c7a04bc7f2810f021a0e040ea85171ca207bc2a491a5237609b2728ce3d025e39440ea85050a2e08dc1018dd71da1416623c848520e53b46087810d070246947684fe59c7a043c0868e510702075428b812f028248fc0f48549046e46941018ed18392056c9114e3d9da217740ea8505031a056c0af8c451ca2311c0a58e3d03720a041178fcfa2520fe271eced103aa1414623819304d638f27dfd15104aa3e5e2a28ee9a1560fe2768c50503aa06340ae815b037242f425481931dd23b427aac43d25a13ba6282872f06d6095476cc5450aa21a849f14ed183aa14140c681b9217a05740c9826b06dd394609f8e509cdb00948d2804f050d394628281d5031a06e40af815b1cda455c21e84a91ca23b6485e824507d63b4276ccc451da3001c1fc4e5182b605740dc8e5100e242f2736c1d50a0a06340dc815b02be057438082871cda42f2746d15107f139b638084a50a62394493f824508420fac1fb4e51a2a209542a2839b07f128260368a089c2715149624dfd86a22afa6ebc391071a0fe26e7c11d029537267fb900f0796376256bcad71dc5369e81f847d207136262a686429adb249449789291262171432794070b1a19d442f88050fd6069a689ca21212a2a2233ec64f0cf9314e51092d915d930ae457904697fb28ac8e98b0a97cb28345bdca910536241a5bbc54d18fd2d8603b804b00a21082374c5c50dd127de028807693eb27dc2c689f496b30dac3714b418e121bf42f94b33823a0c1a085c71905dd041639885f88007042c0018104964f037c06e8f9695af3b341de8ed891ef0e3c47b4abd93162af41ab8ae49593258c4f5835713b12ac63948723161916962d289e4955308641138f14874b3f3c1d28fc907763f42533c219044e3caa428c02f10a12996392932c9497172c9074a118cbe2c9a507c66720b111ae2c092de8247048c23549b58ac2292a2bdce4d1c920ef472341f78af607da47bc5790aad23c60288c3891a32bac4c684dd15d122f61dd83c7200519de0278676917713b4409c8130f9122de2418e64916b120c75c48afa0e6120477a48ad82e225b2454cdaf0442364a453cd730442359244cc8991c2a08846d348998456087c79b4897893203d2447c579081a177a3f6cd670796391a3ddc1cd12c51eb66b683bd1ae51ea61e583bf20b51e862c98591168101fe03f93148f3f121423c8e0c8f3301248964791805a4e023c6cea71d6e11fc757467f861e285233bc57b042119be337848b09023f92337cfcd09063f12315c0dd01be36ea30fc61f1b06362423f8d908c3f187c24584811c19187e6f884831bd116f62ff86368b4b2c141498a5c8b43344c93780d317fe31fa2cfc4ab0aa7047c250454f9f8637241e58fd889f73b4c1e48d8c896f12dc6ee8dd1078e375a25bc4b7079a0f2c7fa44b78f323fea249c617283912362cd826100f6494404a44458fd2491a1d3d17302950e967e783c707823f02199c7170e2a0ca60768470864f3ba423f8ed085e3055426e8b7a85db4ae421991e285c70efc73642e187c6107215bc64f092509de120815d06ca0d1a0d4c69302aa138c25b40fd9a66439491540f98c4e18b4578408b868e26d41a14047811647fc04585d100e21c04384870f066606a418b811d24020aa417681e3088a4314178832703ca0adc010939f22fe1b6c1a58047151e29945628adf132603f43b48c2b01f103f60e584d727de2baa07cc7090b821ed43f190f7080622a457e40478e021c2418b870f240204740f181e5056e00849cf86db09ae45fc1a582c10ba235148628ad7088a0aa40f9872705c6511440f881b103a1e8c88084350fc61e2c39381cf0bfa01e42e080fd04ee073c05085c1191a1ed487b80790e121c3c88583d5008e223c4c84047870e1ed487b8377039e143c07c8b6102a6023c944874906521a6c02381df24f109de4c593ef15b503f612c8985158222b452888af157a03e404f8277248e483c89783a7074a1e1c2d087450c5603f417042e38e4e43140f185d10e12170454582e303ca193c1ea82b7111e283a193c2f10e1e06a46a2808b0ba20c5c90082ed00e20ccc15487010a9e1c5c3848715119e2c1c96781e522f618348bf86db06962b2426b81cf0a46206c3da90f709fa2c02178c54f125a1e840d4811d05da01c419984450a9e246c965890685db06a418b870f24020ccc04580710e120d9c15a81e50c8645fa0d4c08b0ba212341788c2b091a0bc45568a8f0352022c2e8833305da01c40f288c7231e2b141558adf061a29941938af5023e2bac31684fb15fa11144c981cb0aa511160e8836b0889154e1a790f7251a4b1a27dd3ed08ce264ca1f834f01fe1f9c3d18be4864f0bc45568a8f0352022c2e882ed158a0aac52e8adf061a170494d87ad0fd60e7c90742f1891a10d4038808b0352123417681e509f61c9c0e785d10b821c3c178830d115629345528aa3231e0c9c554811f154e14a440d87e31012483c1ce84a108a2119c55584d927050c9e0458a4d0ba22a9439381cf0b82288a178c071011606a424682ed03ca0ccc27d82f1023e) (ReplayFast.packedGroup 6 0xe3c4a348d98ba21c2421287f9087620dc590850f11b22cec5ee843708ce24fc26a81ad221a0e6c1fa4b4b88ce2f72590c8370a26143c598483789521294003883709ee14442898b490a062cbc3128b4a906f129441b843b084a2f1425280070a2a144c58885150a262c843128c9b1645251e20d90bb09320eac0dc859509a91aae9e4841a8b2b1a9c355855688771454289843b172a0f8c2ca89471642143c58e800719362c8c3128b10928f144c287851509522c7221dcb9507c6165421d87f9000e129428a850f128e2c52681c62d152d326e39790e8972b165441b84a50b2a10ec3fc80070a22143c4a38b34968f340c1dd8ce2928f351c242848919c64c6461448378a22144c2878425168a20dc5a3873523d920de2898511084a001c41b8b49165e14442878513168a18948f58b4a906f14442878513168a474421b89468b2b145428885130a1e10942ca883716362d142968b9503b72d1c21b81db128d2e5628885130a2a17ec58d48378a2a144c28784f707c62c722cac83707e2165425285150a22143c5928bd7084a03044a780ab23e520de2528595000e14442878b350792122c23f883709322e5241bc43b106d2e568b98b9c967b1c3c20984a0906f0eec68147ef894a2cd2319c5150a222c4a2f2c3c91751165600385150a1e13dc27e83e3162a2cac3178a96887718cc1e38bd70c662e5400391e3078e17942ae85150a1e0f345c78149167a326c33982270b2a20dc3f7843a8c671fe4319520f84b242d25cac3c70ff20f041e68cc907362e528f1d1e3078e33a28f4c81509dd478e3fc839b079a2eba679c49919e5462e5f1918b17b62dd42a68c3e967b01442b783b7187e2cf23fcc56d0ff1474e09f8c2c820b1744082519784d21d8a3fcc7f9000d0f7628a851107b9462e5f18bb926162f6a8bdc3db1aa9329e288850f22f52fce28885130bfe11723fcc54317e60f241e383bb1752340c61d84991a76144c2ff851108fe11743fc8767027e05246148ca700664eba5f9c54319c60f041e68cc9171e30ec24c8b3d99b2143c09f8149094e12946078c9b090619cc59e44ed8a22144c2ff847b09da2fcc22e44ed8a22143c35d847b09d9455e288851308fe17fc8ab880ca2f71aec2765173827e307a8abd19708b90f6e28a85110b320f6a1eec07d07b9001e0038cef078e356a003c00722ad117e288851301be117a21dc0c1087545a639a85faa2af2ecc1e68d5a96b314245ac51418b320f8285ac03f216944fe3948526a25f47742a191f094ef00dc0278a76a25b18e431d8bdca1f30dfc32e871aa1db016c876507f8cb61a2a7acd07f042936ae7ac8f61078a36aa876c581076942fe19c92bea12b490c15e508d8c4a4f1a307c6130c1e1c6a842d351229d3f6e30486070e353efe2b586449e271a941a44ee98e46139431786952552148232bc6590cae155a76cc31b10d139469b690c707bd34f632e8d7491cb1ca44724c198e561b6a472c1cf087214a2431c139249e00023a0c46d09a913ce24490d1102613ca0fcc4a503f11a86a1589268d3f0ec48f285358afa1c6a0fcc5050a2e07542548c190a6a07e4397869f031a056c0af8ed907d63ba401f83f88d3f04bc34f819103920dac38692410db51a7e0af815b02fe1b8437186a10d3e0fac7ed864283f314d460c850503aa145c0fc874110c614c41b78d3d0322064c0ad810f07ee0fac2a2908c8e83489c28281f91bae14d460c89411c7a075428b886306de064c09f874090c70574596812f03191d060ea84a90a2e0dbc69e8191032606ec0ad810f0282218c728922311ca46643a04e51876247942be911f0e3535b64f4858d13cd07e629a850503f200dc4728d6d02be056c7288e139c264772728c505183207e46b68037128238f4913806d210e49626b6c1d5027e06323a0c64122c23f9407c940f061a42520fcc50503aa14d460c89411c7a12a4913851703f244a46b68e51002600541fc83eb0a9608443a04e51a25207bc2a1854507f20fac00d8211210935b60af818d021e04bc0f781c90a8e1c348ae8c6a83f3306428281d50a2e07940f190ab03f2057c0c6929f07f20fa484f81c9055e07cc72841f983c6079485585050952190429a8c19128238f49138fbf24fe42fc21291611fca03e48218f131ada16340fc50e5861a503a85fc1e303ca423685583fa9f7f078c0f290ab0a0a075429a8c19046e050409a818d02b605646eb83f907d600942a583b100b914d6282843d0a6a004c47283fa9ca3050411b4535887a306428281d50a6a1c0485d83e7211a1084911818d02b200941f28bd3007e470a60cc1d50a0a06e40c68c19087a02bc05983f70722488a60cc5051832020c7df4c1983aa14140dc818d1ca238f460c80b69ca3112409f80ce9833014c0df81b90a2e071460c804b0a0a07540c684a9211639441b5810f1c7a489c0a09085046e07ba84ad41b1fa942160f287418c8245847e788190b2639743a08fe5a80a241a774c3f90ada3ba27e7c9e713820a544764e519ca214148458e3d06de487405b8053037e06e428b81c51832012c28281d5031a050491382370ed5394672881d50a0a06e40c6908b06ca3e5c7e783eb25d61abc1a484a508e53f3e2828fbf83aa06e40c6810f11ca14141fc4f978a8a48fa728c1d50a0a06e40c6810f211638f472883652796)))) (q (q (ReplayFast.packedGroup 6 0x251e157821d19c107d61c0837d264233346738bd50f1216641c487f904b207d405e8b8d04d632bc47b8c7b128e20fc3ad897311b230324b9c02f02e202624a3cce70ff209641c0837d264233342cc880b986e33820fac38106fa4c846668ce717aa16643fc825904d632bc47b8c7b03ea4c44405936d19da1d7442090b691ef0df41bf8b7d26864d0466b8ced10a230320fac7f904d632bc1c0837d264233346738599071209640fa88d991b233b416686011369236667387170e0a46fc11a8ce10be632642f388d7858a2a420faccaf07020df49908ccd17aa1e241c487f904b20abc0ee81b303760dfc606818b005e03740b8936d0ea61ce40fa898090170e041be9321199a339c5ea878907121fe412c82af03ba2e34988804326da1d4c3e887392282038406e84ad19ae45c460647f999ce1fe42f38ce08ff3339c5ea82670e2e1c142f98a288fe705c44b9479982e225e23bbc5cb24411cf6927931a88ef0bbc23b83c1079a34ba23bcd2908ee235c66f41df83be01ec39c447785de35341f68d170b322fa403e8389020e156c02087f3005e11dc5d193b519fe4c5c6a887f90e7a313c11891288e7b07743cc447797d2010401787f31a9a156c08383ed1a2e166403e83890a36146428e880b078a33fc22c81dd07620ecc39e80110a9a00743bb877308ee352469c82e50c060afc64348d791ae20045d148d785de0ef468e480b8a3614740218045197d20061e582ee8b7b11fc84e8f330b791fce06f80dd0fe51fe630085ff0fe7321c9528d388fb71c8c938477d82c603d2303c9b30479179618682ab0ca21a542f28855245917963d387b50ef9154e23580b521d9076e4058800800f10940ed800709525062286c4fd164910ee0b388d883b7144c287851503b62c742a98607093e12642f288d70a222c94003843b1c3a1534286870505c21a1449c863d176213f490b450d83b6154c303850f0a2a10ec70e854d11e2144c58e849d093217942888b25000e14343ed863d0d4613f438d81bb0a711f6e0ed850f0a2a144c2538b1c8c0f1794212839b019e076c2a985e52156004c1da854d1872001c212893905c217c22a9c50f03b614542f28513163a001c2a984a70c85154e28785150a262c7430586070aa51aae65d8cb1090e302a2f2c0070ad2150c0ed8a6d1c3a10ea170c7310e5a18f20edc1db05c2001c21286852526119e3698640883b11e469d41db83b614442878afc83b70b8428885130e6a12940ed42e1800e143c21282e1083a179435586090c161f6c2338b950ff242ec2e887f316751f6e20e82e10a22143c1f18b348d57179421287db0d5623dc5ee83e3128d23de3ed83e3000e15a441bc42507e91aae1c98391071e1aaa3edc41d0a220b8459045e5883a144c28782e11661107625282e10a22144c5e98b2e85c3109417091ed083a140c170441d800e107433586408bab0dc41f18c9a8b4305a43578344883b1074170c2e10a26143c57a44cf9a7e1204674441d97a60b8428885130b410b8620e82e1094a144428780ab129e10dc8618b50887710ec2f28ce2883b0b840dc8d25094e190400342e1883a109441b841d05c212640038425094e104c26784fd0c8110ee1e383cd171d0b8621282e0883b10943ed843b217610742ea8007084a23dc2b483f488771f6c2128a9b000e10ec4fe849914d927f625289fc953717641d5842094db2d1c1e383c1199127f63ed84a7000e1444287842516a6047c59e8421075610ec4fe8381055e4c8c5b2827114d927f62878511084a047c59e83910be22d4421b858d129e338c69d83e703ae0f242408f5b175230a407292568fb71f6c00389fd0c161834288850d0a1e129408f8b3d1fb60dfc1578b6716c62ae4173814116d127f6003860b0a1a047c59e8fdb16da120423e8b6b07e22dba3edc425083e42ec2e885110a1e1fcc5a884a313fa001c305860d0bfa1f6a4fec7f30a222d5c2c9804713f91fce003860b0c1a17f42f687db8a22144c68d8c8b1a76038423287f30fb645ea21dc3910ad210ea46cc163004920de1f190ba8ff306e420a84d48b4312a45a4443b87ca155a003c5110a1e20dc21d8513168a23640038a9b0c5a129c5a944678836107438781bf094110ee594883708761fe4289850f08ce2d6c1c9910d0b422d2c5a745a1965210ec21285a109fa340a2d0c43b165220dc2338b5b221a17442ec87170a26143c2128499187e2d3421b894903ae1682886c5130a1e109485d841b037212646928b4e96b7119c594883708761fe42128b5b0d560e3c4a3843b0e1213542128b29106e119c5ad86ab08321c5c24f84cf0a1e45cc21b84fd221a25628b9c43b1652174441b8467084a133c28784fd16b92d6e21284cf0a26143c27e8b4e88cf236441b80070a26143c3178a990876119c21287f916521aac1c78947106e236459480070c4a109421d84670d561c245ad84d508321c5c24f843722e644360d6838f176244325adc5d10a1e129c5ad51738a1e129c4ab4467884a001c3fc843b106e2364594862f072643a424c846717ba106a874c5130a1e2a62681c41b083a1c2494344cf899a133c3849290993705a49064b29906e2364003850f0a2a144c58e84a71a062ca25e2c4fd09992e562888b218a1e2cd246cc8370a22143c59a88370a2a143c58a84250ff210ec59088d90836) (ReplayFast.packedGroup 6 0x231c391850f0846006444d837b071a0e449fe88c90b8e028c1fa8441116614840cd881b105e1f8c9498d5d25210c561c783912491008e00f81f91105007e1c68391062a231c00f81cb110211241fa401f8aaa008c467871f0846068400c889b06f64a4c18a88c7114220c43db8d4105521bec0a980a307220e4c0d58113094a22fc08b88ab0a92230427b84cd0e0e48041838317003d2286288851511822f4c459455587260e444588c9b1182152601188cf0e3e4a4c00c889b06f6068418a88c7094a22fc9ef88b888470e441c9869524b90c560d08023119e1c7c949801911360dec1c883930a1e073427491c11036208c41792ff24b9068600c889b071e0e442e085c70b96232491288b28147006444d838f0722027c0518881116611049b940238952231c0e6872307220e4c45c8023193622c40a983570d2a4a22011c8b90952231c460928d09d207343918d5724c2470200cc8a10342006444183930722008c64d88c102aa23543498315118e1c8c1ae81cd250e22e2011c023062b291c71e40238342006445888d511060e341c888c7106e16fa00cce3d243a22e446381a11106139c00c8895039a38f41c683911bae4fec1fa84fd11921094460913f02aa207488088a106b2447200cc1a11106231c0e68e3d071a0e4400c88b107ea0fe421284d724e2207445c910127de228200cc0a90aaa008c2a4801904820d9c140919303de080415f41a1a54a38f40d08dd709ae02a46fa88b124de230446a831511921c8421188b30b8a1a541bb914d084a14541c68a47118e22e4290819b103620bc4049293109a4a4218ac9b51c79068671e80a9062a0682952c38d07224a8e28483f8834306849038e3c8343068444a504d8e4e1482817d04d205d34761ab8d1ca53334cc2df85c89c7b0e341c88e3d07f149e6120826c9c7b38f42e9929924f14a7e22783f4a5330e341c8852b07e94a4e1c783930ca2193c45592d7117d44f687c865b115622fc08b913d0a4548ee91d88c08d1b1a3426a4e3d9c7a43bc71e838f072646742f986ff0b3d4a46467928d894e22fa938c4d70a4543be39a90ee9c7b220493c8e3d11920e341c883f909ee141428188c11106235445c81550d2649c4390928991424a1e07f862f0edd49e693c927b871a0e441fa52798846113a938c35d11411b1e1ab86c69c7b072c71e8882978b0e441c986a3178949be27f923a88471774211525d91621a4c64d88c088470e3c1c880b50845494683784811ddd49262e8841aa477057c94f522b878a408a912c43f0835488605a86e48b7b15942de5219a73e43140778538a42f150c2a68788a41b184c237520ba12e272a8f1c1d1165947862a990bc9c6b074471a51d1887e43b28e7d0ed237710fc2fa4c3d987a06328cec731236d45ee2f580fca2e74a7461c8286a0171c6c263900a8faf110487643d18fae0f428a2ceb31f9212047f0510d90464b726a8cd512133014401b8076a02b1cc469785f2a017183c23a4fcb86ca46ca7d8c3051db315f43338c3a825704ac0c64d519aa2110476c4f078e5216348a24ed983ae47846a8c051076a286e2a191dc942f286c2f28a169a9b073426e919a9a93021c1f54d3b894e30ea69cc9c114962772697c5d111e134a65488907053a272a17cc2f9239d347639184e92131345e2a2932a9a074d2c3ef879a99ff1b641fd4ced8c1611d2673c6390c76155a2f6cce70bda3ec2673d0310bd64112670c9e916160a744984cdf853a277a66bc381015a021c0e44ccd86ba2b2a65fd083201532ee135914a995f09ac97d4c9984be09c42cd8c1d001208f2645c2352611321e684803124f531ee2a583ea8ec709943b14c65907604e2627c0c102e20002606ca5705262bb2605ca570522249a5b1c55116c5206640c8a5f052224ba5f4c21d1e0d2f562e9804686471bfc9ba423f86464d5411f407f80fe42cc3cd4bb78ba24f4a5d1c0a9050d2e360508d5d0fd223925bec30f14e52dbe0e793b096db1cb48db4b6b823a365a5b4c1970be52d9e333937e96cb12ec2494b63848a219a3dcc35105564abc3dc929a8f071e0c3c982a2854308742f38267149e1e0c3c982a096b709bc6594b57880e43b25a6d01509163fe25a5c65d1db12d261ae86270d952d1e0a9835702f52cf6a2090d6965315142a88644964327ac14e8932957325e4a1c898495371c3438286e094db121484e4a5384e2252a527c271196529260198bf493fb146c92449b581520c560e983148d87038c088812f2375188e31185b30d8526ce2a1854d0c8917961a885e48477093c040823a897b12f4237478d9d6a12047e5466f8cde1e324a3c49325ad23de74186731d0d19de387867706090f067fd8ff507823fc246cd20b0001202e2b1855f0aca41f23fcc37f0242467432e83028fe749640c54789a31e17ca14fd36703f507d614f8bb718f607d49ae8ce706fa1c5c382837f070233842f985e714a6293c1558a48853f07d46328ce726ba32cc85c88390b361fe412c880a83eb1fe412c8ce706fa0e049908ccd071216645ea81f5053e02f45c6826b195e23dc63d88d90fe50a7e3fc829f04d632ba14fc7f903ea0d2c6738bd511ee31ec3f9838106fa4c8466687890b320e2412c829f012a2364988429f8ff2251c0fa82590eaa1e4c14f47f386962f540d981bb070230340c582cb0fe5)) (q (ReplayFast.packedGroup 6 0x8dc894442d80820bbc08382cf01ba078438a81c708b208d46458caf2252477485e8c7519e2150c5fc8c1b00f60e14019842d18b63434138821d00920a7a22cc04109c611dc9ad82ef059e0aa45da8459042e08bc62d8bf9017a0f2c67890b504d631d489e82710bce1e0a22cc2ef059e44a4524438d8e2a071c177804105aa0b441c6810b14ea11646628b8504d642f41e28c1b17692e1685a83bd19e10e36177804105aa2e141688cc517921c4418487030d16070c0f983051a0a1c540e38287212e0e342f992b6979309ac5fc8c75054235825c2c041058e0b442b582ef03e60c246348c7118f22f245c2826b18be0a846484b8583e242d401b8c7d07962e12638c4e308ee15ac38881c3060a1c5438581bd0c1a3efc15f82bd0db2005c1a381f103de092400c8237276a1962634c4e308ee448c321860d18f130865468a8f09b62a525d3cc7107d52e7e66893a718d12e6e31b853d216d29261e58cf081a7071c28b81b50a3a034c49c8b9a9343113c1fd48d18abe00cc1cc480194924342271c4e30a2e14648b488d089c7138c23e804089c7138c9c789a119b6121c610813f10022e7a4d0d3bb09c7138c26b870b0e061b6a271d1691342138c5d349a18a2e146437d89a109b2137c4d849a18a32145c37d89ad09ca26aa271d1690a2e146427189a11345138e28b851909d2138c59a516989ae06f40da8d050319453626f8afca287006c03b513f84ce17ba89ecc91059e3582897c37d0a2e1cbc352840288c3037c2408460a25b43cc64d512b87be42bc86e511d8d464bda221c44322d130ce27f815f2149016602c8c32a22f343c0c650ff9db2063287ec0890b56094a851c1d122ee062a850c0b30049427e0e79442a10f11ac20f90ec8f0709743c18cb29fbf172ca004fd1948a2a1c539877715153f3e56f8a5d155a1ddc57a4fc192ea26044c58777131d339e29a85f2967b2cf48768a0e8a6b1c3c380868a880715e429a41db83b6100a00cc01919cd3d9e00c92169e3700649504b6380322d8a2cac0190b291e2600c87888877006421d47f380321fca736c0191cd93b6600c92588caf006432b4ed180323b42732c019242138f600c912c9bef006492d4deb803246625eec01917b92ec600c8bb09baf006492b4dc780324b9a69ac019251534c600c92e89a5b00648954d278032488a691c0192285343e00c92729a0700648d64cf58032463a433c01910cd337e00c9116832b00640ca4cd3803243fa65bc0192141323600c909e990700648514025803200922abc0190aad31b62c692f4941318bc27286c4915722ac1fa44cd839a13321d0c651074119f6392867c8c2702c450444bd8c2612f2269c6a309a529b62b28a6c983708c4897474182c61d02608c00718352f860038cd29733001c5cc4bc5800e34b2523c0071a4d288e0038c829417001c63649b5800e2f8246ac0071a61233e0038d0e9193001c69148c7800e34d2460c00719e9109e00c91a48333109c0cc48bf8e3e4f3245cc1cd233522ce0e78a0a854b087415248b18e464b6a455c3fb09fe0faa450c0ab2175226e3979234912b001c65b488380624c6a373cf1306d9076e0ed884c8d9700640eb80cf24d6495a364c6cb0dce1b22440c727012d21f624c927e90e31a04342871a895f097c2574837a4fe20be76c88689033121c2408fde8cef174c33b46598cb2160a3b9c1b1037206323a7c03900ed1bee27084eb09ce2d5236fc35715291a5e0e681cb1259195640c8fce8c532bb466f89268bd317a46e883c51ff517a61df83bd1bb9171e1e28fc08acf172c2f44555a78630441e28f1a8a93371c1de8dca8a4f0efc1e58fd08807195420144cd89ce4fba259c7310d15125638486de88cb0f2c7b3444b8ca20c3487e442f8c9e114c0cfc495033e45d2211c6a506ce45fa202d2d70955100e229937a87b307440c543d79bd637dc1de8e0e8743164c187940887270efc81543918e5a0e3e5ea85f2871b01d48ca43838b96288a18ac3c5204106860ae83408337157c2f38d0282af144c2888464822b1d4c3e8933a814702f403e80950eaa008e3a78068803f15d49bb401980320e0c1c6838f072621f444d837b003e23540118115118e143c93d8425062a220c0e6839104b2028c0d08441178a055c22588b31182232426e8729269a323451188710336206c1d088bf02261f8c25084030c92196c1eb882f119e1a5c25989bd0b1a40e42b190de8723225400c889b24f6008c225828f11910c5600f92a511a9055e00f88d5178a2304011814d02aa055c44188b10a120da497641158046007c90e88d48047006484380191136220404f801f11aa0dec43e8383071a0e3c1c883930bc21cb40d088b91bae135c28484fd0a06220c46088c703960554288831507ea10fc4599271103e206c41088230fc61d243af84050806044c1d083a3073e0f641eb88bf0a364b5c25088ab0c921c1c387913d022a233c393882f0d2e12cc0118091011e004442087730272162431483970acd008e1c68393018a0efc732401f885e108c01188c7003e220c26b84db247510be1c68391106d0c562128439085e232418a88b28847008c4638723099a22040e785271036152401188c71102073c00c889b0e46143c211837b071a0e440d083f5105610fc94988b3119e288c9464549899a006484344cd8046) (q (ReplayFast.packedGroup 6 0xef46c24ecb9b060f1476546618cca19842ab4ef18702092c19b8c8d01a5395e2a882c29cab169c0854e4f92660a6c58648f791ee2c12708c9fd22f137ee18e80709a9b113c1804cd1890a3a125e7c91105362aba47bc29b125922363c780f48d1303d42134683837206fc2138897220d16c634186890215099612c8265222222320f6c03703da030c78d8287003a467a14cc0c3050d099644680370b6208d412c829903e215141298d4d0ad6030c1328cd100364f2c72b80c908822f3a132c26504c623dc74392f905a624ee548828f1489223612c90b5111a09941318ef08b6324ec12c90b51bf6384401b823103e24a742a18e1d1caa0ef42d88267202d384649d8259216a22364468e4e943b384472d493b84c609947418f5904b242d450e8237253a00dc0f885431c3a24ea50ec26504c6096485a8e69046228727acc26304ca096485a82351de339a450e8e829cdf4be495b4e55a00a099c72a4dfb9ffa099c7294cd180da2e4c2fa843f053205145e78cc1810202da5e7d20f05322f3c1338cc1202e3ff46fd8cd0979f2f3c6fd85b09caf483c12c829921fa0fd26fdc3b31c3a127c87880d2917b1c1438b85f287830f0445e9009077a40026d6c3bd20ba19cc7e94dab9cde395c6f783bd1bf511966d58ef108ca36b2778c3bd077e36ba2d8c5b11cb5335624c83b2911b3354133888d1cb5335666a90169ddb195c3454cf1825e04ec06945e98bd233c47f84ed1a1da0f0a3f6c7ed1c993b3e1f985f49cdb389c30e4e4f9bbe099c6b44e458a6a4be26e9c65d0d15358639685f3018601c467a86390a6923de131826511ee3a1c1698a9291ef099413188f69a9b353413282631c9d353672282671f79343e39586dc9a1b00747364d058e0e1bf43454cfb80a243b48b94cf1a0060f2c6e94ce583a23d6a2d8c5b11ca50ae615c855699bf04340c74cdb8cae06f266bc69f0aad33561e58ffc99a30ef48024ccb8bea4ada662c435151d32b60a2813301a532ae76c80d29947039c0124ca1a2924c9a64ec1d3192f05740c64c9599a61b6a648c30d155931f686c8a0c98f30fac63bc43b09a131d614192b698e306cc0e280d098d309242d64c6385222912231c53d0b2e118c25683ea98bf4c9c0ef8752921324244864c5ba6424bac9d24c4b88ee0afa265c4cb1883169c1f54c0985222962602d0e121b92fe60b2802497eb034467b80f51a612f660b2816100491ec601487b0888b11146994bcd8362484a5e4c37f023a034a5dac6ff236d2e7e94791b6868733941a14b898702047c0e887031eb6052c0398ed8970b075c05480d2965b45e41fa4a758216001435f4a4989d60332364c62509d61b22144c4270511015e02b805301a521e60fb91e108d50c9e19388791dda1214767487988f211ec76b4327864e3bc2438c5d1087e42ec20f93ca85f30324063811d06363c7c0698bb10e220be46e3808502d5016604280d2800b001402c4403800a100a424c005222d1fe600288708f1f001484a4745800a335a095c00502551c6e002900a8e3300148f142f9800a0be2361c0050d851c5600290d28477001411d4711800a1fe2194c00506511c2e0028c048e070014768460f800a183a34fc0051fb517fe002869e8a3b00147ac451b800a472a28cc00521f1145e0028c9489c700148604477800a490a22cc005165903b600280ec885b0014687438d800a4912026c00500990e2e002887885df001442441c9800a459a0e3c005219106f60028cde825b001409640e3800a038a085c0050e35034e00281c8819b1c7c3c74041852224a2007c00500b20ed2002cd050a3a146c0699387000a01043818711001e0bbc01983bd23220524345938f19f6120406f8bf50199001600280d30e06145c28d87110956007e0a4868a800b4eec5ec93bb02160014017801e821701f403d8b9e803f4e3c9dd8cdb01be034c9da8ccb021601240a48c9d05de08840ee81f307161d143bd801f05ce15ac63e860d18e2190a0dac1551a99041e545839f150d0106020814901a72a1438a87030be64e6c0da81c701960bbc28b851d1272034c1e58cd4819b157c88a4041871a06f465680cd192e0b5c02040cd871a146428d842d18ee4e2c65181bd195a0bbc22c804109062f343858c6319560e340de8cad020e146428d842d18ee4e2c65185ff0716138c23b80cd04c2166c3e288391882342465083f319391c2e135939488b30e3428c851b085a31dc9c58ca3037a32b43858c9d08fe32ac22c82ef020e17fc1c58bcd1a121f140668c6304d60cc40f88015002e09542a882c08e170e3465586b3037a32b4177855d020e146428d842d18ee4e2c65185ff071642d412c826b18c6179c066859b189511660de838d195a10b463b8cab0a8a0bbc08385190a364e2c65185ff071601042b68c9d21a21f140668c6304d60cc486a802104a9070e3068644837b0e342168c770c1a1c440e1810b03e60c1415f80172122302415e82ef0ad607c40f784590e2a146c388851d037a155c11b93870b0506f638581bd24e910b621682cb008110b61c68041059e10b464b93b7198910b6020842d0e320bba416c01303dd1c661c682cf195a116638c838d179a00bc2718477271e328c2b586d90a2e1464285816d08b200dc98b81f1193a09641358cab090220b4631445983e60e345c483cb193a) (ReplayFast.packedGroup 6 0x96485a812b1726099412c81e71bf6115471380cf088215bc789836d1e5a142463f90a50a8648fa2b7c56f03e2004c00b93ad076915be2a185470f860ed222ac25904ca2e4c06790fd0bb60db41be86a5051e0fe422086d71d950a3e009801b24ca07c20f3c12b1bf631240958b9304ca0964936823706ea0dbc1be8dfb1c4e033c796840f03a6003c2a1923f193a135c0f88027002e15bc2a6893b0612109405c82170696112461e8fbf03ce115418e828f1e2e2c349e78b049bf736ac13382e29b5b1c1c19a83069b1f072428e4d0da1e640ea0f3c1e715d91d5e01d875693fb4ca415f45dba38e3cb40e98369038a08ea0fbc6d12005079e1478a56825704ac0fb81e721ce475c53b41e783ce07dc095826504b21dac8ef8f8f0e021c2406181c71a4627f40a485da83ef07dc09590e7025646d40f3825921da34320fbc12b03ce09643b591df1f1e07dc686d12104bd336e330810a979f1c1c19a830293fb0dbc15a834292170e0414190bd00a6312a45fc05304251eb600d89fc86e7150c00742e3979e1eb41e582e283db00141d9412b921604ac0f3825903d904ae4858279009e22fc0f3890b025646dc396838104ca09643a783731959242e09591b70e5a1bfc1328259121604741ba836f0662336c38c490b83ce04ac8db87310e5a174c132825922420dcc4858287036206fc0588375063e1c0c8b14373866e45441b9818307f1242e12c812b236e1cc439a872d04f20e041328cf10e2a242c1ba48bfa43604ae12c81e70ed602a41c08d8f03ae22fc2848f2d1b8e04aa45fc2651a1a09641b645db8bb622fa6c7c25903ce1dac132836f1a1b075c0548381066e3bc4069806f238d33ae08d805c99b709e41834c4b8392084a5e7ce611cce0f146b549a1890e0c9a4a1c327091641c20f3c1e716da250c12c89a103ce250c8e290e700a602b4132825906ea349c1178bcc9287079c5b6894293fb004c686494593fa198c2ab4943928a017c0f385d304ca096401b8231046a467478d929d0b76468c3c08021003a02740d881bf216a0dd41b781f1066247d42b585f5236e1094871871d0e6a349c07a8bcf04ca0d2c255846912862a245788ae915de2bac55384db061a4f3a4a1c26504b20dd41a5818d09ae250c6258c91951e32445834c4b84ca0d2c96e88b3103a099c4218c4b15262c0458786931411312ea14908d1b592f3e212931d123925160f38b6d12892dee1e583c5204240a423d9022928b079c1328259233a46dc39a837506de074412583371bf2349c1d3826504b20dd40f391b703a237e46938f2f0dfe35d439a871d0bea1094184891d84ca09641ba81d10696063426b84ff123a250c5788a8915de4f3c5754943928a42345bd8b071602073c4a14b7b8a4a2a3c57e8aad0d2642142254525839e427c3768524928b2c245878a9515664f5c96e49438d264aaa48ec933125a241c498892b09b64f3a485c1d1074d115630f8e8b008607ec22a806891ef28442554683928a242c4a189130bca247213dc4d909ca2c0a0f3c25903ce268447b8bcf04ca1a0c9408237040a080c13d8b7b217a1c2406185351a4622fc3068cea96f72f340568d2684f72dec12c90b504f52f3e4d08f2e84bf119412f8daa934300dc1188283018607c247bc259216a079c1c0826506da0dd43528683250208dc10288bf23be42f45bd81b9069209ec3958c4b01ce2f3213dc25917fa2f3c13d48bf80e2175c372c0190a691a0e12c81e7045e37ec14142dd9ce239ac1df8d768533165416e427d9de63b541e58d8e84f71fb4133879483cf099412c90b503ce09ec1b49151254509ee13d81e7240e096485a826506de393c198824b04fa4a7411b8037053201b40f88d270a8615ac3418fdb14660fd427f93a484fb092c0f3920704b242d41188205040609e46938719188e4a54372427b83ce07449038b7b04b209941a58309045e0c743c0900b00e22ff472782870c4e06fc0588703031a135c89181f9117e314c7e988f683cf481c5bd8259216a09941b683750662092c19b83391342079c11b8037053201b40f88c8d004a09f42b5918d253a0e0412c813f01ea38fc73e8bcf274a2ff4126c72b2239079e90389a104b209941b6824d06620dd45bd8381040a080413d90430076079c66d855717fa2f3c8008e3ea08709ec13c82030402481c4d0826504b20db419c833704960cc41ba8b7b216a0e040f88ef1191a00942a3856b04b204ec07a8e7d1c7e2f3c5fe84a70e564cbc36d4bcf861a2f3a4d0c26504b20db419c8375216a0e04117831d253a01c481789a10daa1a7c2a0502f8a0613f49d2929e93434a7436d872f1341402e12c826506d2454485a92a29e1712ec9d24e3f9c7e3c2a802d3a51fe313f41fd4f838a06113a71fcff1059e3e0c1338e3ea0031b5434f4299806e08c414c81f09cfb09941fc86d70216183c8004e238902122c73e4e1f9c3e38a423f8e22a0071b5c0855001893644742374ff19c36099c75a4fdb84b2314c12c929d1fb612a45fe8625208636b41338e29090e39aa6d6d0491b5a41f27edc8f7089e24e4272902e8dcb0f0c295844f07de1b927e9c62526d241340e79433125d3d667ac848709123f327accfc709163fa27a1c4851d61391e723825d1e853b6e7a4825d1c993b2e20183b49b0b36147698d8d077e3b6a6c2cecb0796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40f690d9229032e2e8a55ec37f257603ae0758abc9ecf173c2c143279ece0c9c244903ca22f464c4e54d6da22e35b28cdc6cd0d4631041fc5095a12a4b5a7c7c2851f1d46664dd82c1067609b24e8c0ef01d6274415e51958b460faa8c9ca9105262912883c72b0d15305694b8c15220d464600c850a9cab4fc434f45a38b4639528c7c54523b946260cb91df245145d66208c450a31169e2d185a70b6145a625d84709943166c65041d383a63f2a1afc35f152906f631d81bc9317262c9238974a22f164c88b8b0a982b4a5c60a848720f1459e3958eec99b70dfc66d5115a22a26528a4c48b26890b0e19d933705852cb62a585451659199633291f090c71b040bb8862a2870a744964c0d981a277a89ec0510d7d449e89393208c331c3c384861917b9449e2d093a49e170fd478583fa90df21bc1fd41b38366062a7dccfb91f760ef47db5121a58634d288bc5910b1a27a288ac963052625d2883d047091240fa87cd11f03910a16981804f260202a414250b38cc2399261ac79b216630d287ad2f31cc906be0d7818aa0cf13ac9ea4dfb823a419a504c7231411066e038819a8e0707443814d2b9bf634aa636c72518d92da60388b6896c715145b1499f8062267a61bc071186d0a9e03882a6854701c415145b7807616da095c72502552e160e690f48e830e045c24121824247d2218c43123a9184e08d86128d4f1a9c3a050d58662151c1358545242a09520e4c1f303910a7e0ee829ea1a70d749434f0780e24d8a627c4331e0d098e1318c4e8c471c943114b498e3e2d22774c3511dd1065e0388196a193009415cc1610571302e60589de965b15445964fdd9f863ab42458fdc8987130c1fa50c1802a450a7fbc60d1fed425e84b8b08996f32dc18150a7a4c6265a2dbc5b7175540f623e89a120791e661688798a12f2a3c1ae8992a12b185c85390c4987b30f45845085950e491c522507184d64ea21a3c24706910ae615c8346957b03bc06949f1a6da493c86e49d5957a4faa3bec4bb0ef9270e4f889ed13aa159c4e140bf8042059405f4fd99f7608a46e14ac193d2274c4ec89eb0bca272a257c0430ae612ba55ecabd15f63f041ab8723039a29441c18ac09e4f3c0410e8fba97d32fa47ec43bb87763c9a828c5551b35410e1388782a06f0aec50882bc8573092415c83448dbf1b7c53f4ccda8723332811cafb06ba3f4212eccf504b9408604282569ecf41c44a19037064d0bbe39688bd25e63d9c72282ef0031032606480c701a5402e3068124928b251408550038e623d9a7e9c0710e623f4a695cd2b14592bce57982baa0031cb43704ff78c1603d232bc0710e622da200fc657003d3f6e1888a2a9fa7065c2fc4f698e4e18b49f39184812f025c50a4c5198a2436a7a2c48b09063fda78bc0ed08e93c4e0b08dd68dcf1b9c1ba4ef19792021c6eb467f8cfe28aa262c37d09893b6e2358fb09cfb4bac239828e83930abc0e44e7198ae11ac97083b0898b2f6465641678a9a059c262802502c2447a730cdfb12f10d4e1a9897882cf059c0b286b097eb47245fa4afb95ca2acc57d856714c5393e4f2856713c1392627487da9c8f198c2c14dcb88da14e24e8c37d01a50cde84b8336939f006436e49ad894e47922f8c7050e2e17c226cc4d91359153e2a789cf079a0f247e449cf9b8a0f1c6e544c387d6130c1fd49cd810e10ec1f549c9a0a240cc1de9068937f273c4e489bf13a2159c4e64b7d890e412219ccffd1bbe0f2c80b4337a4162df45494251867209441be840304a20cdc007425184a2093c2a593d09bf70d641ad899897272e4c16482d51d3d2e4e77382c71f512d7633092008c430214310491d83f20dd2437c4f710dd20061fa83fb09ee4e921a1c48b1001099e393918925b9099627f8e3484bb16b42ab41e7810a0952095c7270e3e2d72061c99712f20c344c0407180e204ac12c939100e204ac90d926c80e30d0c2fa807104b200dc06181e7087e438c0f840c380e2030c1a185f504b209940958145026601b445e823b066e32b4040843f016d079e03880c3068608d401b82592296391409593bd04ce42d40f3867304b90dce8d5868b0cba085219cc5a906710d0e038812b04b201d495b428f8d5e4b9212ec28f06860ef4742825d1eed0d0e7b2825d1cd50a3e738825d1ed1079e7238edb077a392412e8f44818701d4038c25903ce17d4147872d0be6030c03885d10b9e173400c8bbb07e60d0a147c1e704b20a3c3988f670be6030c2e890b5068707c400983b51bf50a3e0f385f5172604ac132825927220a3c11b836f216a0d0c8e8825e8687096485a812b04ca0cc47278dfa851f2e4c09581e704b201c42f993910dfa17d4132836f216a0a3c1a1825f087e0c5c2b7428f84b2099485a81e700e20dbc0958b93272208bc2f987350e3a17d445e90fd051e0cc46fd837316ce0edc1d9854b10e10dce132825906ea07441b7815d0612109421f83731239393e6248e3fa1ae49fa19cc33904a138de3079158993b051c9194c3d951e189c5834b93a436079a49dc1b3038a032a3ebc24f04a200542a281f086e748fc0bf83728f871a7c893426784ce38dc741426784ba099c7ba4669800a0eda2edc021016d115634f86430a8619a2106c0570419079e12c90b503ce04ac5c980cf24da37ec22a87d7046d115618b926c83cf) (ReplayFast.packedGroup 6 0x15e62bc8c3aa1433544478929d008d07b65ff81eca12f17a417181711b0937ce2978c489b6f0ef46db4de59be637fc1de8de49ce32d9c7384e6b83f20dc255cce6b15720f1c1e48e16a11718bc839d411126514be8da852ea0df41cc05880b5076541ae43391fb1f11419687685e89e6b080c3814d879d9a3b8c1e58d8696ef383c10d8f348a5f2ddc87685430a5d416689682bc80ab020402a80b694f34c8404490c8892f194408b849714f222024abd1cb004924864ab89211219048e43381231f13109c1404e9f9d3e3afc80682cf1f1115562aa834f286940a610e82291b5124864ac89150bca2482810c7270cf1176e71d85170bb6044251fc61f017a22da280cfe50a0228fa0eac1d50a0a06448a99020a0472a2455f834f13193fe63308b3296ef46d4876886716ee0a0274fcff91d3e0b5c7d44ff985960b347734fc1890a3ae2764cec9090e3ffa344c281037206fc3444f5b8362062a788c427217933366989202957337c41e690468dbf1b7c6668ab88dbf1b7c55c4b5f86ba27aa095c12b0e461ca45af45df8bbe042a761c0af214139ae788906a892b1c0424a4b3396660c7a579c3ab1c8d10663c7903708322bca718c14107b1388e35382ba830b06140c080d28bbf07242ef4e1fa062419423f906a9bfb4ab4323861512b530ae1e58de0867f034c19f91ac970b1a8c9064b4d82e239fa578d0f90421275625183b293a3376c7fc83cb2025271e82c903908f6411a4c3d079207e11fc837479f8f3e37a423d8df092d337f45784967969a3b0a4a4c921122a253c0ed894892c34534584495f9362137c4d549458d4a1e3a3cac95f12ce25a40ed89608aab26c41a8898689c71c1c38787131289108e4e882be86472e144db405d9a4e458a013c05d05de01744e385350ba226b43ca823704b2108c191837102da09ac2b581ef004e36ac17184652636166c3a9875d217221045278c370aaa3692191c05d138e12a425385d1135a14d42e9823708461cc45a583230bd210948df90a313a9108e02e879518561b94211868109c530ae3ca805d169630ac1b2815d2146271c384939d0a6930ae3ca823700ba30ac4e3853504d63efc8df9177226530ae02e84a9094e1cc48db837d1696271c38485d10bfe0c8c2f48425212e408c7e049c7a5f201723f6c2d504551ea661591a11dd611fc76947958cae0172115c9c70f5240a41e290468383165426a405d846e48d43ca81c1046e08ac8df805d06d619fe5a0917e80bb070411b822b00ba0d94477867f1581017611582370f2a444c2a2812f021e07443f681912116056c0af8ed9247a01723f6c22b038208dc3ca91130a8e1514097810f021a07440c0867f168222f413691d1057e289404080d28f2b23bc0e0822b21460dac0e88dcf1f9608dc56041c19ac208dc91a822b03820744293812f0f2a06240bf836f06fa11640028d2701060fe23cac7ed038204bc3ca85270456043c08681d1024e48fc13485431c660df40ae9210838308ac0e081d122ee2f347ad920e9a73020c6934b87a8522c3a45bc5fb1c3d20b65448aa7061a2bba2fdce23116e39aa115cd39045608dc2fd843f246a08dc3968527170e2d0441690ea9a7319fc11582370bf614ac39691b7243610fc2558d390da21b6419b852709322e1c7658e3b242934e611582370bf60cdc21f82370e5a149c5c38b4122fe20b6765856b10592e1e0fa8ca507962e1a2fdc72d0a9e0f0c2fd8c57066d19fe9798868845708dc9798869066e08dc33f85f5087e1094115921b11de149c1ce8d3921ce090413592369a7323b44f48d3913c919fe718823725e619fa718c23711de38c233fc86900e219fa91bcac9024d48d69798869066d34e65b7881b0fc634e2919c1d122ee0632912c0bd1ca1488e5478a9512f22a1c2228a44a42f1c9c33a45f18be20b541648e9a8be33b241638f90871b0e348eb85f0a42b19bc6054e539ba202f4729521383b2373a908c00501a6003c0578024a41f489c25551cb991a0172856c66110d1229e85681388bef32348b14059810201622f8c38d114d171e1fd91cb07e91526073870a864717dc2fd85f10bfe0f0a115c735088e0fd42fd83230be208ac2d1801b10dd149e2e385270a91436e24d871a8fbf1f7c86d4cc5998a241a905c6e509c5481e36787f88dcb17342e786e49fb70cf47ed4fb79d723d661e58ec4824f3eec7db83cb1b8502ce09380b2875b1d6c00040b381660eb251fca3f11c13d0e7ac8ea71e863ada6e2c0bd2085171e7e485c71b893df61678f7ca3eb00c49a448a98b364d22115c5f7078617ec765421f915208ac10f8ef8a3cb1a941b651e3832649043714e99859a0b5c74c4e11a64638428f0c9cb13b20d444f551df90aa19d23c6c78d1fc5183e307846ea3af09242ab51d5843208946cd51d18ba63c6a8e5c3e30a15359e00e8d668cff19fc4db4fdb8b521ac262bd0ed18ad38c603889b6970b3f6c50645c98b922e12182c6610609315e50783b118ae15f418248a7a46e155a111c223114e08ac10f8e309c574c641fa4d67803605ac02b42239c9a359c1118e2aa3830aa486b51ad81d60b028d2d2eb21e6168226cc6fb09ca1362260c3fb07ea130462051a3958a0d44584519f955a2bf457a81db158940162398326836f40141fa41af836e06ba0c3c1870306034a8c9c43b09a9)) (q (ReplayFast.packedGroup 6 0x16f6285804703ed0b6603a81e7240a06e40df83170956198c05583f303c633345088541045e0fbc26b842502820c2410b80f5055240dc82c850b0d660d9c35286dd0e3a079c12c921b05b216f45498a890f52163454845bd817216f43d488b71d16187c1e58029008637c403485e718ca1d422ded21b01722bb42de858d15dd16f6779885123a10b666e4833905b216f454488b51ffd0b664a38521103e1e8c42c82d905b6120c5768aef154e179c440494793262bac30f80ff1f6d198e90280ab243612ac18b8141014a07140df81b903ce01d405c8a8503ca078c6668a1107f215044a389710e6e198c24d84692329198e25580f50b3e40dc383870f0cc60c84708825e92e32a1405c86b30dc609ac4b7cd8505c600bc7f34947837e06e463f84990a9603d41f592eb206d093e2c6867a83cf093c03a921b051a079c8f949419d1e3cc42408f208f431e844fa45a980ea01bc0eb85a9015234c42a9930127ee40e22d4c075260601ac5d885a90426426c2a6857f05f212822d4c0752606075c86b84d301d62aa4843456f9d5a3f0c2408fd685f3075c5d88f1683cf093c063813300ea01bc035856f207a4c0c26281e705f2486c8c4456f849e031c4a0824f00ea15bc981903c8adf11041278075095604cc0a4903d0192031c8768f131762079c269c94721ad093e0eb84f5049e0c748e381d70296032c05480a7014a08dc99f803b0a86328c78f8214862b03fc6c2424f9c9a075c06580a90ade4f2c2a2933f03ae032c2b780a92796152c2d485450aa2029487e824f1c4e050418b8643216a07c400b82bf068a0dd40eb80cb0156389c63f84d308ea01c4510861f0f52361411583cb09060c522b7c0cf0892075c06580a9014e02948e38e27127612ac2b7814b007648fc11b8ca30a86435c28e496ba11a290c50946e792d6139c27289708adf12ac0a08317045e2a140eb80cb0156389c05c86e70ade45ac4b78d8918fd15be190856f068125be038921b017245ac24c896f14423724787847f22f925be689915f225a4d62373ca851c4e02e41b686e7064215be2b7825e92d728f4275896e89c3115408541db93f225ac4eb89fb13b613840ed4bf99f8e20647584315862a37a211dc12f01c633c45fc823a8b7b28746e485bd185640628f2c6db23ca1b8a84ac72b0a6a341477686db07de16b2823ca0f169612aa4f9c30b1429270e4e189f29b13150c6c44f4f9b0a0b442f4480b8d5e202a792d09521ad202e94292ea89c7138c250455d901615748238561208915762ad855c9e1f3c3c7fe455d8aba41226f8cf4f1da936c670a821b1e6d36a61e58db11b5238649148e00895f3c948238df1095e3d927a7c2d720912f0e2b08bc29e1f3fec6e88f0f095e3d3a1afcd2b06bd0f261e48dbd078e36d21e4c3cd07923e62914c271033531ee63d83b0a42b0acc914826d231e095a1afc35f141940e617f83030afe46f2644d3f91a61309e6ac8c272292322250cca19069e25b276fc93b2429214613488511a1200c43e7875d26da00040b88ede90a33b4c81c8851208d425e84b9114a42b389c0f64ef3a02e3bcc16b907ca3a3389416b8e84a2d70b8c2f48d8500e222b289dc46505c636146d5802f0b364c9c3a9875d21721f3c4208a4f1a1230dc790425f85c63614017825e9fcf36ac11585611fcd097e12f846505c632846d54fe79b560b8c24684649caf1af46d54ba781e22e9a1a6c34d06a539360eb84f4974f021c2648ba695573f9c75981731c9927be1988e57277127161868aaa8c0b27144fc89d70eee27ba27ad21b0c090b0e0b984f4850b034c07582c283cf01d4980916b050a1d042a581e69e2705947894fc5837e03d47614acb9596241a7c3cfff1f0e0b3c75c44db925624b426d89329e4f3d8c03d8e689b4706e48e24b7796ee08a410e8da29e2b01c451545f98e6217e2730c20125390d7e1af8e609477065c95b83810215285e50b8a3a9de301c45064bb780e228822fccbb70bf138b61c283872039381e23e8fc4963b143c28985151639372e1488a609983381c05e8e788573008415c8256993347445474c639bba086c78a49038082240a579c153065d2b2e63189ca938f09e46604987938e261a226ce3b24021132257c21b095d257e10e8c988587021416149439286135c4af435b86b638b20b1c1631b952ade2ec8af28257147c09544cb810e132a35ac71f0d69007e395801e88ab1bfc22a42f985f22d2a257c5e7095d059e2a581669553075c77849cf95523c9a4d0c72b139d250e1ca894292bf0e544d044d9956e13644af42218cde1ea41108e8a86b301ec98d913b04790d361ac834d13090d6e1a6835b159548460cb8c7486a729fc1a98a0c9b9f0c5c6e7520f8402283a906d2c304161c3c73251fb852a246a271c6ff09c547460e789069ea318946704e09839e3d423cfc79f1c113dee54985f18be23dea488c7250bdd0c3e1878910a39700ec28b519f81d60aea853d0a71525254e0e28717217525368cf8aea8e9f013c3a7492396422c3248cc923129a24640ed8952a343080c69a4ff99ff20c7a8bfc01726ca15349b54ae594c6491c572514d8a621cda7e0c4891f8144b62c687a8a1f3073c2834421837210844e6433585ee0cd408550eb9d861082486c90d121e10d454e490d886e10cc48641c188760702864c2431f11) (q (ReplayFast.packedGroup 6 0x2142007c251014a486c0e98f2f06d60c7c8a680a503ae3cb471380a7015642942958c3309562bc45b38667218a4b5c007911f14e909460528e6d05b2075c3f280a524363cb471382230156429429580f3095614241f983ef05f243b424c8251017201c47788a2114861ea46d484af20910be60388ef11442290c11542d983ae029490d80b903a648141b58e270446029c055914d214a30cc1f982d9001e447c76542d984b208bc13588b4851b2f3479642239c4e39b49ad90a484230bfc3329200841b486c14641e788060eda0edcb6725c20ee2079c6d70e6d032e3d482290c3d029606581d7223631c4065821105b2075c06791c919ee03cc05284a703da2a140ed822103ae033c50d91bc83b7306c0f340a581e6032c0eb80d1014a472467b8bff019e01bc10882d9243608340ed84a5243a07b454282232072322490a86ca8447033c9808221874a089c10c83bb1e41076e90d82d90196075c06880a5019e04fc03791c9042212ac2d48a850d96076c2348ff117ea2904110420d85b2032c067806f03ae03448e482110d96083490e822320720acc64486df1836273a111d30103cd083610880cb2392033c25585a903cf299c5f440f38196075c8e48cf717fe486c07984a905da032c16c80cf2392075c67b8bff01e62a1425484a703da04fc90d81e718362d2a0f3c9df137e2b5c07f911481e703cc16c921b13ce10a44ee40f383ce0b6406580cf027e075c0688d51042201bc54280f323921b2c106921d0446075c81c82b319122b241e0422385b2084406580cf150a354419b83a4841b032c36582d9019e075c068813f014a472410884ab0b52411c0ed8469066e15ba0edc3f5231e0faa079d21b04b202e43d0888b12ca27b473a8ee3209e1b2c0b8802f0746035c1e08c5f04d63db2065c0cb01e6084416c81db26124c4a0edc1d701e6032c063813303ce076c5d8806f00d60b6426284a904222a1410687111e3e1124890420d88823e3c9d2822283b7032c063806f00d603cc16c81d7098a08340eb80f3094e032c063813317620ca416c81db027e084490d9301150a4c24110c2211819076e06580f3018e01bc035821105b2075c26281db05f23e3c85e87111e3e11269cf853485f3032c063813317620b6422080f3095208440f393a5150a088e1fc850b261209ac10fcd051a1d076e0eb80f3094e032c063813317620ca4037806b05b2131409f84a903b6083678f8b4b23e215348d641db888210944e181db0f762a1410684d70f2a148c40e89bf220213344ec420d93864c2419340cb81e608440eb91c70296032c78f803b0961032e0eb81e705b224ec10680b9042203cc22087e51c4e471c2538edf0296032c05280a7150a12a417c83ef089200ec8df87572226088c47790a91a0a15642a291d51132135451280310a1609ac359848d043d1126713921b138626fc26b84250c0a1eec9cb9115099a27642248b5f0a1617a440586af08e641c2224c6a525c60d9c124875113410be601d91bf222642a468283f90a8a31e2106c7e51c4e0832079c21108821124255811f03ae0be41bf8c5721ae4b5c26980f3109e375c1d3803b19990be616c81e70422110422484ab116e15fc4a38a85027e047c17c494783ce0b6410884ab116e075c713893b041a0cdc47748b7823e075c1c087e501522ec467d84d31f1e090c6eb80ed09421bfc383870f038e2e8a2bfc4490956047c10882d90afe031c45b837f1db62ec426948b783ce0b6410884490956047c2bf806b00de04fc45b83f305f3031c90d8337261247742a38c0d222a445c07f866f180e0be245bc0c7098a486c5608a8504b21acc1fc932126120cdc6b68f491f923fac7f685bd1d6515fe22484ab0422075c06583a7014a029c2bf90d70e8300ec65146dd8a86444a2bfc2d90422075c0658449074e110454283372226149c2a18c7e86172a241858aa68423084425381350282052416c81d724361f9476f8a850afd198e3528d0e84bf0ecc8d783b08423097c0a482d903ae1f9498385410ad6362400985510c1a08447fc457f981a445418a911684bf04d42bf87410292287c2558a850cc6097c36e47518a86152c2a681ef23fa289236ec14902820b6490d875084bf1b74542814903ce287c25581350afe486c16c814104d61cdc12f48b592de08ac846913a84bf033c49d81d7019602e418f83710cce0c8412f88518aa636b453a46dd8cc62a140a481e7143e12ac84981350afe1d0490d82d902821b743a8c7510932425a3a8c7a918191b763598a85095605240eb80cb028202e41358367063e199c4b78c7f0aa6150c2a681ef002e37ea331c2d9243635b22dec59b178515fe0dc814924050b6616c9205014e029403a81bf03ae0c740a5803b19463c7c54280ab015207140dc921b0afe1a1472a82371f7e466c6c7457f83ce0b6490280a7014a01d40df81d7063a052c01d8ca31e3e02a40dc857f046e341410a854b144915fe0f38075240a06e405382d903ae0c740df80a5029600ec65180cf03ca09ac682909520e1126e36f85e885b3481405580a9014e02940df807503ae0b640a58a1f095600ec65190a921ae08dc10a90ed0afe167a16cc075019e01d450f9205028202ac05481c503ce01d4255866307e6078c6668a110a820b6424c849b08d216f46c285e904560b8c0b882d712f1) (ReplayFast.packedGroup 6 0x113c25293871289251e007929d089e129483789459dba0ef48558ed6916f3bd46a88edd077a22dc76b4909a222242477a8231001e25140388bfd0b1a28a24a2c00f0952129c95b8a85253a41bc6a64909a22208d475b921b14ee01c49798e451a8a31f245bc56d23b922d67148ef50bce156c0388e97269620e485c8cb3149e09bc60d8e9091330fbc910465fa1e6416464d8e22871f1cd41c742998cbe0a62446c909085610d454b488b832625b2271cc8309c5220e3848c6b188921c65348b3a90a32654a0988e08dff1bfc383870f0c39213e0078654904b356435e8d5290270df41c08a508fcb003c51d46578cb2155a2d3d32504ad115e2d086df09fe064a0d6c37d035a06e40ae91ca8413082485643f78062115a1adc48700664d3a1aac35b152a1acc719835514fd0dce86e807d263d0b660ae8dfd0681041683792d081030574082837d195a0b64253808120de068654283c28103020400781d11f960b647e992b6820b02040d0800f020a0dcc05a92b6820b0dcc16c810486e70b6404081a1150a0df497783f5115615142d389a7179906861b292fc81030b640ae837d03a204bc086810f19e23b0c1fb84ff034201640408249150a22aa0d0c4a705b2043c0ae837d19e204342138ec306e605040e8895b034237f45a580571a4e020c682930f07e902069d280810a8a38aa1fbc4a705b2043c0ae837d19e204342138ec306e607448a9437386ca06241fb808321fa39f41f583fb0a8a4c6216cc15d06fa0dcc3f28373087e003c0e8815d03160b641b292b685b30dcc2548813094e0b621b9c4a902ba0df40e8800f089e1cc432b813f028204340878cf1084e0dcc427802700ae340c4e392551049213e9878e4486e708dc227873102ba0df402b89c706e649548998fbe904b26cc8d5465783a23f2c254800f0cae113a409c15d06fa074400783ed07de32740c6813f021a043c67884271d86020c05b844f00a6009a3f2c10d021e12ba053c0a71da91eee5ec91548f43497c412479f9fb2089c1128ddc8f2f45848728fe486870b541a14795801e27da3abc04f00ed188686b83b681931d5c064825904d63ed47218f3f0b3618846e08029017a4c9c3ae8841186e3eca310c75701923ed41358f3f0b36390c7d982a1186e3bfc41c8c1b21722d6a064ce43216a3e747d980c907963702064cfb3216a3e743ab8c93134e444411885430a8a3ed477f82a11e7e0f1c31083bd1f523e8470e9295253a101c0648871256d1d5e3ab8f910f2a3e143cb8071032e28341688ea3234e3ecc7da85e714524bcc97c928321b11e5e3ab8f910f2a3e140388a0d05a23a8c91f8fb31f6a15142f38a29168235847b78e328eaf390c3ab8dc11f221e547c28fb3006e2a147ce83bd1f42014409f8ea3028a1e5a3ccc7f312f11e5e3f987988eaf09647da87571f223ecc3ca8f85044a02f401485e710c60a9c7d787970eb64db41f88fa28f2b3ecc0a48dc107962a147ce47579f660f2c7ce439b8736150c69d4751810e32b238cd03d2721162e4b1835d13950196115871121da0ff455c8b5700e2162c83e8e1720c23a1403380651ca1162e03882290b16164470c8e01225635da388d0291cb91b2e396876a8d5f431496b90368ccb1bfc599461d82161fe493481948c1f1a8c3fc460780fa420492792388c0b3a648b78eb6897329fc25c8a8c8b530a7c9878b588b4b0434898430b8616277a14fc36b053d06ce0dd81b28aff0dac5ac91bf053d15be6f7821b1e45156631c878889eb36242b58cd689c3183c44644d5887a4e92262c813073112c69278882895f3b0c678448d878a407223bcd050db511b662b92d688931a1c96443c98a8e150c70243bba1e64bac95e43b9832e39ba0dec1f3055e06f20cfc85f100a1f040cf43878c821b3c270435386a61ca4501435393fe1c94500434d88da31da024c57500910ca690d88ec85ff006c00a8077801e01da17cc62527ce4da217bc10b05ee1e3a11dcc8d05f10206097810f021a074417c801b01021c0c11d42f984aa094c213871885b341bc91042b1859e0ac214fc50903250a3600b801d00ed094602580b68447126472342218f3e2dec4c3420d9b7e36c20fecc63045208746cc41ed88d639c20ebcde11ffe0f2c80c41d38a121b8a079c3c91b723e941e58f9481a31cac12d89451a1d02ae1a68a1906a502a623b8fdb0215029e0b88e68809309c40248606814b0e1c1388049053d01d6838837480df15cc0fe406ba23a310436d400f801e04fc035400f801e06ec052861d001e01ac03a82af03e640f4035807526120294007806b029201d41b582af06fa1c141bf8713150a4c1434581f5184e0874560406b9276003e007813f150a01ac05581d701a2003c03a820c80d7003c03a9309001e01bc03a80a70156075c06880a500d61fcc1b580a9243635446069117074a0c0416a862f15ae306c7728221140902ae052800f018e371c65640a78292003e06780a5001e04340878d311e59003e052828d014e003c0eb831d09e9029e0528e6d014a0a3405281d7278a003c3438135063a0c6c052836b1e5e12a425381d72436060c5ff81ed07e6303488b85a5045618bc57d400f814a075c0079177074e14ac852400f814a39b40078251026a02940eb921b1e5a389c11190a50a5603cc28483f309560c7c1b782f90cce)))) (q (q (ReplayFast.packedGroup 6 0xdf49908d1900e21c5c3828d530be6158c0ea86b3153642c41fe800f1f060fd20eac09b06fa32f436f81f5013607146378d530e2e1c142f9838106fa4c8468c8beb00fa32f4038816d2472181c3a988250fa22ca41ef81d507fa0fd40efc00f089d071611c82af04e201c404d838104da281a0bac06d00e600920a1c56304c212c49a54131855e4d7c5e340a7801e1e5a04dc1f517d600c403882af06fa026c1358d5318de158c527878721721d6c41c931b0eca4d4a04dc071055e07cc1bf83810e32026c6528237162e4c4c63e409b8e1a0df438b81c50e0a1c4c97d836d1e5a17cc51d409389324ce2034c2c90c69013613585ac809305240268def1cd202f473480491ffa05c407b8def00d24114114874d05ae0b2c6f893c108923e6a034c0491ffa411410b822f046a3c8c6f78071008615cc02680f700d2024c13781fb0ef639a405383ac8127024c7b18069046a01341178f2300e2085c02480f71ffa029c7348def005641142b9804303ba36ac1e6903300021d4c3ba92c105ca026c816838900fa1ce406e80df1a1a3e6a04dc0890b560fbc20391c30776449a049c069046a37bc0269045045e3c8c2b9804300e2085c0248ffd047209c45298f070ef217b43c2879b205a0fbc8208175013639a2034c2351bde02f47344049809a01a41358e69009205b40b9904101261b641ba409380d232bc6f78e69017a01c4135804902da412400788f3059e2c7c7cd406980d205246f7406980e201a4791822f00be21e46d540699cd23c9c0f9802900be3d8c05e80688093012411a8def045e3c8c0389045012641243438e69017a026c135896d229600541d6877b129609bc3eb825306d2345a049ce6903ea01240078071046a37bc1178f23042e411405e809b04d6065c479896d10fe024c03c807d217e40b42d8915111fa0da431388fe812700a42b9804303ba024c3a987750e72252c96080d704de0b9415689ef1f35026e01480bd00e23d8c7938a530136024a024c049009b050476a4049829201247cd8e69005e41146f7804d04d607ac0f485450a8e4f0400a801704aa0b3c19082b10f3a4494867903b130e4562026cdef00923e6c06e8e69005e41147b18f2700e202f404987530eaa1dd43c98a531e460134137846b1b5501368228f630eea294c79190b9017a08a4038802f047a0a8c29f91470bda077c0228b57204d0126734804925f607ac86a8f631e4e01c447540499cd200bc0fa904504b209ac7b18f2711d600dc59b88b71aa2151c79181310286409c0778573043a034c0528049009a035c8a38083004923ae01790451bde02f404987530eea294c79191051b551d364ae8e6d11d515be240907480eb368c03a40699e4615bc021827100d21d3485c8775047a14ec9c949a1817a024a4cbc57121c1261e24c83c5204d26062f380bd13e125c64b8817502e6396a4b8cb4d20252596017896492df0fec1fc843f2749259601580331ad525867a2917c85330a642ab495b94c627ac14889328743264c4b188e1132e0e844c046378d7a15845cd44fb8c6e14f45e143059b0e13ec6c383cd060918de2b086371e66342211fc6bd0ac2166c9a9883921720354300823e92a736346de82b11c2d0b7e2f4822b05ae361216dc2df05b603dc537403980721d5a4a3c00f14ed228666986e0912311fc4164863803a005c03b48078c523d4449147af8b5242d222ac70f08a916962b190dc867f1c3419f44978e5e125a1a3c1190b4905960b283468dcf014c4e34661871238b230ac00f1c11183e86d8e3681df03bc8cc44558e26115213dc27b12c10cfe30a833e8533153414c44f984d2218a270c01918310ebe0f181e5049237dc15a8661075d125e35184f888df0c7417743af83ca4fcc2ab83af1bd500f601e90a888971274837441f8b1627aa1d5c96d0dce28d42748a308737074487f43059b1a0f1c6c140af8bb2228420f8ccb0bb2228420f80af0bea1952057c5f50bb2106c1d588a1083e02bc25494031fca45842be8581073a3514a0787970d42194c31688070ffe1ebc42a889118da112c839912f158d02be2ec841b0756228420f80af0b0215f46a2839d28064f648b0940f0f2e299432984970ffe163440d92dd125d02be2ec90bb015e06fc0dc841b07560ebc2c088a112a6107c2a6854b0a860c74182823703c60e6c7f28025027e1a84237894712b63efc3fc86850c1e1a94270495b9fca22d407f82c710a2032404082bc928f152c2a1861b0c5e459c839446f8bb2106c1ce88a1083e0eaca01854b0a86160485d81bf060a503c32988070f5e1a847f281b912a6153494d82a91f8a11bc30791672116251a307c60f1f7d251e7e68fdd078e3fb24a1c00d020522de1e491dc916b22d46c88ef5128622da4a2c4071c39028e02180710145250e4a188b51b21250e7148ef51dee179c2ad80bd005201c44f88ee107da0f3477349098ac6314245bc3cb1dad22d645b8ef5150a3b5c1de8edd1a5e17cc3968d51029239141c78b411dee486c53b805102663ec40a289091d6e25147738037087e4e1c70e8223105a250c1f788b5232609ac3f9850a928b49dc45bcef5116e0f1c5428ed6916f00dc45b82351212079477389451dea003c53b89471d6e01b47488c31026605145428ed7077a3b747d8840f281e034c1738bd9233e03224a2c00f1dea) (ReplayFast.packedGroup 6 0x1c4604d8d6681d7026c07541878136061a2d1c09b0b4507de04d81f68cd3026c334470d81361f0a385c09b19e11c1604d8cac8df7026c76546c38136312a2d8c09b0b611a7e04d8ce480af026c02b400581360012201c09b0805194e04d88488c8f026c3fc463781361e3a31ac09b0e3518c604d86c28c43026c38a460781361c2a2ffc09b0d3d17ae04d85fe8a3b026c28e451b8136146a2d6c09b172d145e04d851681db026c076442d813610b229fc09b10e504b604d812c81c7026c071410b8136042a069c09b01a5136626c8e030df62ce42748b34839b13a40e68d3322062d1a29dc0ff0c5a22d2258c02124d2190c0b183ea895f0d3c0cd44a3837e505a1e6c09b00b2095a1adc00f256d0ac61ad831b0cba12cc158435b832e026c3fc8b4105610c861ba808106dd0ac6007876b1a7a4ada149c3e32441098e1158e570bd1089e11280c905ae3a746be83cb1d41089616582cd1169060604d810d021e0604257421d802a00840ff420d802a08320d9c3650365086e11781e503c6095210cc09b03a232aa106c021219107fe8d08f1a83fb005c1598cb6826f0374163835a8213026c00781450a3503be990826c81ab003c56540098012052410b91290136002401b80d5042e4c248ee91110a8e01dc02581091f923fb409f8cad1d6603bc8a48f808213026c06a800904323c8479c813f195a3a3c07791491df9035610e8227042e00246a881491e0a0ef48948f02812b07443f94009842e01c425884a30062089409b8009043a025410685e71a124e043e288a91b3a03546c9826b234e499c0f591511af21c4486a83210562365204ac009043a12c42af8137044a128c0188071042e07f410685e71a124e043e787cb0f9236743ae883310760f3409c87110d8246fc5bb8d7904c60fbc6cf4009826e089425184b1043644dc0fe8da5006201c410b8d090f8a1f3c3ba87670eba025438891bf260e36346c5801712e60004004800d05220a7408491f5059614ec6de81ff05ca423a04acd090f9220ec3e588330f9e1d743e28775006201c410b863709f61d8c85b82cd1b1a0a74149853b1b7a444c04a85470012191c17281fe843704dc6d28225094612c410b820d1a121f1485c80d5149e36bc13591a724ce07ac0f4854521aa00549bc8952826f089425884a3006201c410b8229017a086c2d6871124ce14fc1358f371df204dc684453f8452086c05e853f1d1e01c40fe81711e6e236468445ad8452086c25884a3044a02f429f8e8f00e216b40fe8f3709f70b5c35e84fa8b5b00c479b8d090f8a1f3c06a875d264e4db477c8f2904d64544190833105623bf229fc03100e2085c8df91a71e6e1c4468487cf0f921d7441d932700024db477c8f2904d607f43b181770bd62ddc1f78f2a844b12c429f82250452086c47785ad02823a3a2d6c39501ee122c4a083c90e2114fe258853f1b4a086447781411b1a122c24087110792382a29fc4b1044e0874477853f028235e229fc48b09021c441e48da08963085c2588229043644a479044b1842e12c410e91291b3512c610b91291bd9128e89c8d73227208746b243cd8d7a42dc09c853d0b1e18c21e4c60b0a810eb6012824703e10e2667a92f8850b08bc1e481ee819f05049208fc3071209ac7318ff5050a379c06780bd075a3e541628906875b46fc920803b0ad618345d5820721210e268df8217248209647ae85ed1cc640cc1c48de7221202f482187831e3a09bc81883c5203e016c2c08c490c4218345d5832119410e264c4903105423c72170c00f1fc9081e6fb820703a90a168df82350bea17b47e1828511ae3e52142c989237e08d4920803b0ad618345d581d52121066e0cd8a851d71066e0078f591b0229dc0cd41dda1721dd44af419b9d8e3a240ee8e9304e23b140cd8ebd077a3aec1e382e1080e3afa0eec09b1eb236047448ec5077a3aec6a88235006e01442b98ec70bce01c40ee8563070a0b8494e83c71d7e04cc0a28407081e3ec402c8ebd01a60a1401285990b4a03c474d883918aa3b02170cf591b023b141de8ebb1aa208d4752800f078e387462b88f1270e3afc2a1854d094e1294111844f1d8217cc44882e111690e062ab82570d520ae21bfd0731fca18bc350437da53a41bc251844e8683009c32a42af9f4e23ea156c06d02950956120906a847b47fc11e4253801e302a11ec1fb086e2bb20fdc00f124d07d600786a083ab092412390b2836709041a081b90f41050e036807317b104c60b9800281372a14007813107020df499087170e0a026c2f981f507f2135c1fa8425256e3f94135837f281e050c0fd83bd027e14ac0d993d90c2a148c40f880310b2194ca0184a70d42029c8b0862d0377194481041438292026c0fa814307962eb20a1c1f507020df4098809b0e2e1c142f987d704d606ec2f383cb171638c49ac4131801e075445e81fb027e0e047f2837f281e026c0fa82af047a029c173931326861a84647813118ba300407f85e7028508f6038809b03ea31845e58ca9180e00c42f3814301fe22a20fdc2af03e60e0411b8027127619520eac09b03ea05240ea83cb170107560a487170e0a026c2f982af04e215cc0fa855f070a0df41bf838112763f94409940f055607545b98bad17064d1c43b41d581360f2c0fa41c5869e246a04dc1f5013607146378beb0702)) (q (ReplayFast.packedGroup 6 0x2d1218cc3ef08bd081e1ab876e835b2fbc30690910ad646fc920803b1f7e06b49648319040e4b8a22fc25b08be30445e283cb0ff1117e0ab825b0062144428788d508be291c24387d91019117e5e284bd118208fc22f88c904b6182c1ca8499265e0fd225ec3bd04b512ee25e81e688bf055c12d848108be1fd43e58d0911a9096e542825b19c5103603880291341096e2068cdd02ae33a425d8cb10d8209a412d8815107a179c09c44bb8976333c674840d17c2055c2f384c5171e0f1405e82291992101c5ab88491886010c2b990431e0e319c1378c5a898b33a40ab823f162e26241358c430542319a25dc40d23b511f603883da88f711f422f440d99d2055c28a847b199e0f7c2cc87d11072103223dc3ef17c1103661b8ce287b70f748638bfa84b7144428781770d8213c20abc23f07b62ee412d930f17ad038630180e102ad096e1ed8bb904b60f2c5f643db97da0f6c5ed840d077a2f5a206c23f262e0f145ba43db87b62dd41e58a8517ad0f6e4da83db17ce08fc289850f262e2f5c24388d10f8a1fc422f8be309324e1c21e8b3087b726d41ed83f317ad0f6e1ed848117c62fb44da852b047e0f2c1de8b7517b644f424c84bd0c8e12aa1edc3db17ae00cc4da83ef17be0b345f843db87e626d212dc13f16e908fe542823f17ae0f6c12d823f0f0612145f343db84b611ec206802d07b511ee11f8bd6881b08fc5eb8783001e096c11f8bf117ce2dd424284ed194e0f6c40880330e7629dc5df881323150f6e3c18565047e2fc45f384c5194d0b3651b83da84b7096c11f878307de2fc45eb8bdf0b320f6c3ee87d10fea1f1441c90d1177210345f982cc881b08fc5f8878308fe0b365f180e9193e2f4403890b684b726d411fc783081a235411f8a470d761e84286423f881a1e0c46a823f0a1a11ec46485110a26143c1ca848b0fae12ec3f78b2e847f10343c188d508f623242b085150a22304407486690076225413486bd2162233c1f884bb16ca45a45118499059a08fc5058f0b21d6096c581466981d2327a23dc47b0a1b2a145f0447b8062455a206c7830cd21584206847b0062455c1cc879d0f962054653850d1a220fbc69b450d8f0619a4206847b006215841cc87cb102a329c3e2873b0f3a14344128d148a1b1e0c334840d08f61e5c35e85610f3a0fbc65a850d0a562e52286c50f09ee13fc3e189a3087e11043cd893f0a1a28c23cbc0310ac20e643e58815194e1f1439d8797104b21241f78cfd077e204c5d0894718991e5e018856107321f2c40a8ca70f3a14442878d150a562cd427e8b3e88f72a143cb8ccf081a19a43c1851508f6337435d8ca7102a20f499e8c67104a135424b83e3163120965ca83e30f8714542878b1488f711ec3cbc40d0f0619a428a83df0fba20546538a8519ba1454288879709ee10f458947978a2a14442878b15166a10fc22084fd167624fc59f85b50d7a28c4658850d84d612268da887088f70fbc667440d8f0619a42b08a85091211ec206851507de1f0c667440d891211ec295850d0f0619a42b085150062455c2458825081a21841f787970f86305a430ccf9183e0efc09f8b9c881b14541f78499093a103c206849f1a22307c0c290b104b209a465c81f706e9209628885130a1e2d3c27e8b4490271454289910e8f2f122423d852b0a1a03a40c0803b0221143628a85110a1e1434595447b950a11ec3c187970cd11226542847b0f0619a4244879799ba1e5c01891571a6e33741fc884919fa04fc1df8ba0891312243c1479b8b6a02444aa44898912129c84644898a5618bc874447b8f06121423d84890f362a1466c479b89ae1e6c5428cc910920fe23cdca85181e1e6c1e28ce28f8701c485846698cd22a1467446698f0615944098d07104a34fc24c88491a3e1e743e18485185a45746a5938d0a9a12fc09d86689093126420383b3163a2e9c2998004904b1e0c2b2847f0f3a2fcc68f87f507de1f2c5368d4a902700c43c18565102634fc23f936117e5204e1df8baf0f0615944098d4b0a56209424591d2904b1444287879d166a12ec68f48138f0614442878a6d090a1f2c40a84ef02e6474a3fcc13f17311f663e5817323d11f5e4da88cf17c215943e1c48b0f391e86288850f14da121445d479d87ba1f6484e479b827e2e3a3cbc4850916308a3c3c9e5052229723c1c7831abd1e16014807124491e0e6ad8bf70f0a2ecc1e587828f0b356c2ad8785118e145401b805100ee08c462c80710bce0a84639878719de1e3c690840707de02242d5938707d6353c4e6849909a2350c5a0847915d91e3e1ef90af0b491e1e463851507da44ac69047859a16356c1de8783950a33ba38dc0830e351dee34a94248e271164389477992d22a22199c333273211c23bac07300da08623b2c40f00a208623b1c0050765071647081c5120d18a600786288ea7189c7f64583a4a6160c4504751832e42f495b474d817a2182195c1530655072e4b681cb11e91ce65438a9114e61ba454546ff882a1c1204dc09b0dfd1c6e04d875080b3026c02c44f5813613d21c3c09b070d187604d861c81a3026c06842f781360bda0f3c09b03cd1c6604d91ca8153026c05447178136467a19ac09b0669177e04d85de8833026c20c4185813606122edc09b0bb5183e04d860e8a93026c2a447158136481a389c09b2359) (q (ReplayFast.packedGroup 6 0x17602e81d10a1207b41b581e3092a07fc0ac8cde80bb14240e981ed1776063c14190bd040606fc056823100b9063e284818f22a242d41fc418f83a214240ae925506d2092c158818f1bf2349a166c1d1031a311c0dc877522ed0ac63528670855f1cac23b425b855e10d421b8a3883a7074c11fc72d27d217ca0e9c1d306d214245dd8b590f5e07b4117800f07f2454463a4233821e0862103c323141a0ac44f989b683db15fc00781ad8ed61b2c5b441a58ad6026c0d691bf248206fc01d8141060604fc0d28e3b022200841368237037209e410a85a722b626ca0d2c13f001e05048df924100760434761826d0dce08da0cecfc11d9105e600788f882af39d42f38e7682731cc431d8558825b01c43d840e18dfe02ba048ce3f1be5001e048845f07de03840ab825b0a22143c09c8179000e05cc2778811102a1fc43e5847b1a12024422f8d07109234fa003c12d04b6304c0038b79079630a20bcc12d097a30a40ab825b0062145428885130a1e05cc2778811102e205439d87670f96427429b8a71075104e6070825b0272001c67e83bd1a8d001e22f80070a62024411f840700a21afc87189d50df617fc31986a30c7904e65d0825b0796351a070c25b0272121c2408d3701c233f425e8d46827304b412d8c2308f2307c0ce80e18122212422f409182f2117c2958007825a117c12d8157047e1454288850f000e038459289ab034a0e5c220894f012204e40f693a30a161acc1038171182e42c461642078a2a330c8588cb483db05e409cc0e10a22143c12d81a5000e26ac28a8b2508be055c11f840b080e0fbc0f68173027233f43058475077e03c43828ba083db0384288850f04b6117c0968515164a101c60983bd18510696288850f01c22cd20cecc13097a30a2070c45f02ae08fc30d86f10a2a0694375850f01c2135c1f784fd033a326c1038233162a2cfc0f68ad3088210fc0b8893f0d8a21943da832d04721222119c0e108be0fbc09681570466305c61683dd0b321f4441c8c37185108ce10380e109fa08fc289850f01fe19042538a98840f067407084fd08be0fbc003815704b600c428a85130a1e26a44ce89a313620c6421f89af0b6a0d641ed84811a2107b6096815704b600c460b82cd18590676070823f0c1613f47df823e8273096c0ab8173027103861c5921b0bc2001c096845f04b6055c28a85110a26143c21f899d126e02441c281ed01c234248fa87c50a7a1fc422e8c1f02e634da070c1ed0a2a143c003838b08be10fc4ce8157243624dc048838507c61784096825b047e186c37881a5033a1bac0708b2b0ede13ac09cc4811a6d038697585150a1e08fc3598139152e486441c80ff18061fc40708c1e83db096c1ca838b0a2a117c21f850f000e26740ab921b126e024451783e3163a04b43e186ab040e2cac3968367152e431456880ff180646dc61482ab097a0f2c55a8c1316f2199c094823303d9081e28a850f000e267437881a5033a1bac103438b801e0e2a1f1c12d02ae05c40bb8c22870b04b41c281568717117c0bc83e3089d0e1661681731a9505e612d839507f1001e0bc845f087e05b412d83950a22144c287800707de13fc2848b4516a22d5459a835909020e146aa84cf077a1264683438582ae096c01885b507b6346c68884bd19e50d66096815704b600c460b8c2d0b6a0f6a003c25b072a0fe4288845f02f2110428783e3129e10fc5a884c5080e102c204812d03260d2c623816d02ae096c018823f0c36001c37c86f70de20694375869f02b2057456a838516a6163433a885510ba1ed4423832d12220a5489f859b06b10e1632d86850c6a128218cc12d04b60e5411f8c2d099e11a40498d07077a35520bcc1790a22143c28a8b25025a117c1f78e3482f314442878515164a096c1ca84ff07f104b611f81790c16457409683e8840f434c54b412d863204b412d839509fa0fe20bcc12d04b60e541fc8319025a326c103845f02ae096c01885150a1e13f427f8179134622144ce89b1087e26bc23e825b072e08fc18c812d19362fbc1c28d111a3e320407086030b5e1fdc3b885851a3505e618c84fd09ae081c09680f708be055c11f861b0de214540d2819d0dd6143c1c581790ed21db43da886d0d8a2cac56c8441065a256411c8091147a13f41368fbf0d4e327a1c5c31909fe13f4103850f0aaa2a04103831909fe143c27e855506ae2a7a18cc2070a22143c28a8b250a262d1422f8157001e129c4a78b53027e10fc5a8858d017a2ea2103c5150a22144c18c8207094a2c6a103c23f040e182c252915c840f04b418c80f709ee326c0fc9371094a081a18cc43d08bd04b622f812d087a0c62103c23f0c361bc428a81a5033a1bac2898b1113362c8c1038acc863304b428a8513094a2b72096c45f0632003c227838b0a22143c28a8b25098a096c1ca823f025a0fa62538640825b2d5c39686a308061bec63f89451c76009c0af812c87170e2c18c845f04b60e540a0800f027e009c227438b898a129c11f83190a1e14542888b2507d2117c007812f0276113c979859f098e13243858057016e0e2c396864087cf43b496b4319847e0c641f1917086330f8c22f84070632131412d85110a1e10fc1f38b51083a128401d8c82883b14442878b35072a196c5a9813f0b1a10748d444c58a22144c2878b1d07c6) (ReplayFast.packedGroup 6 0x49a0c2c189030a09b421383cc80af050402b823306ca0574086810f03a2109c13b885317921aa4211405784660d94136823302ba060408681d1001e091c693842d00ae195411dd129004d08ce0c081ac83434ac44344181828218cc2a58633027e06040d08e45046e4c3c31f41a18c66129c0bf81d1001e043408786311d861d8c09f81f9089e06820c0c51d0c6604fc02e823b01020ee429a8a8525f206042f4813f0465060609f89690ac218bc0c08ab88a3b18cc007805d0a3a14d497c90728ac308ac16985268a3b18cc0408bef1e3e01744d9813f03a20ee40bf851d046d0ee6319808103a204bc02e8b29079a09b400783b90c6508ee11d805d1529152e09784a70ce108ee086810f025e15842a58f3503fe0a247cb823a8a97003c7f285610c6604fc3598081021a074439886071e3e183c2a1854b13663bb2307c7310c1e2ca4673460f8e62339c3988647261e17fc01386b102be14722b0c6670c66129c097813f0d6602040e8853517de26cc9878f1f0c1e0b842e880270a3a05fc2b0460fa0b6183a333c633094e04bc04081f9001e199c29a8bef1e3e19a41708671a0de183a334c5d30ba222347e846678d6618cc0408355021a043c0ff92f905c118fe08781d1031205fc31883f900ae34e2119c233046d06060fc800f089e060431ac40707f108ce93f811f046518ce09f805d0c8207e40388237150a04bc25582330a4e08ac26486330e163c94416908d170d18ce0078a85021a043c76180530dce349c04183f9193e09b2119c10d021e016c8768ec30465183e30987028c0b09a44564603804a080c78d45df80661d0c1cc43318d5a31a2063c0c706610ab6009920c8237046c1564261806209822e4c47d0c0907f601081fc8a27486c2894209862e082222bc34b08ad1136387844c8b5f29e487e457582d2202a052c5750149098613089088423047410845a99812240a2d3c4a90c8116562ca8eef1da611e477545959b4e121c9284585801e33822bfc36f00ba0db22b0c3b10bd106f60de91068ab3245421989168aab10d45824549949a29141868a608a7b1ccc6e9429983ca0a6229cc00f1a5114de3838bcf0a920c0a28cca8d152a06a44bc40879d86009404390ba8a2b4bbc043c08701a5144e2e985d1273114467be8fcc8a1f003c5fe425b801e06b412d831d17f9096e0078be50a1e096c277450f801e143403888f5039e28a421c81ad062e415c50a425b801e06b418b807109e21434184805d0396096c294881f10b22854514858d110114360388a2686d31cac93f8369037a41fa278c725145113be0388a2c89db1c7c9df86c4899f189c12744c992d626e2263c0f709ae05cc44544c5801e096a25ec6850da62ef21eec60d03da1912074c0e90c160f7224ad2fd0431122630a86971325120e320908d116911f616982d1116911ee5fc88191c0d11de40484ff27090a4e149844e88bf2a844518a83114a1722078c0f10f49117600e9158825704ac294402b805e00ac6b4430f91da0c3c4984347802e03d41a38bd906e10de61bc83771545084e38882128883129c8ac42238e7a4d2a05cca851d4e3acc70d82231d5a0f2c6bf80b91aa20ef4754422384462a1475342098a86152c1044223878e3aca05cca851d4e00c475a8eb3046200dc03885e7077a3aa4028913d01720fbc20389451d620ecc11184911d5e11e438d8d09269200943e2853d01ae2d0a05cca851d4e3acc75a80310bce08c41de8ea9227a0144038855b1d560fe43c7938113e214ac1fe80b9089e38741d9924d25f2088c8dc866e85f31d5c00442838f6e0a0a0d6c00f035a0be40cb92f90ed50be6220876b00e211740388a2b145a2edc47a81cf136e081c2c982f888bb111c51344418bea1daa20ec4332699083e1078008880b1b34369810a87d31e1c49643e388e6283c87943dd80763efc02e811087b7134429c89b30b290ea6038874c872f2264227438b84d60a021c2cc390be50da6383865b03cd0d665b190b2869f07b431f42ab8556032219ac4a1081e128a198c40b04a10cb67b28f5f09063a5217ec43f07f50bee6e589e88567272c4b1834f13b107b6007860d03da0d9c15982c083db183436c8a8507f20bf417d86d50d9e15ac91f89a724ce07b43c48dcf0a66113a17eca8519fd0bee007860d057e0ace00b8a850c1a1b641fc83fb06d215141598325057e0eec1b3833100420d641f542b386d218ec54286d907f60fe430689bb0566349421e840709261012159c3690a8a2a1436c83f90c1a26ec36a832d06ce0cc41598385066a08fc30782fd05f614e414483eb0106034c0a28027256d0e1636c8a8507f20e14196c6d90daa1834160921906590e161b3819686d32a1436c83f90daa1b3c306836903da4b2432e85190b46348c67a85df16950da654286d907f2183436a86cf057e0eec01088750c390d66205843f0ea10cb601083eb22ea151425841ed97ba0f9466d405d80ba07b2003c0070d690c8e00387cc8633001c97f42b1800e1d220d5c00703550a0e00388308497001c415423f8daa1b3c08541d3a1f60fe202ec50903a2074c02e92410f5e478c166818d1c6a1b5418e815b24d23d5c27a423b83a2016411d41d383a216a41b58509032615fc96692b304da0fe4086810f03fe4c8202ecb5900b9063e6518cb680bb003c02e823f256d))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c00580c905ca01be0388395247217ea005c2db042e00cc3b3810101b6035c005800309024d5c3df874b046a08c401b81d500de182c2b582838c86182c22042758c163efa037cfab190a3bec7bf857300de30749c982eb04ea3cf465d8f8b1f5a01c41b183610d6e1ae4141832e83ab15ac0e183dd2296026c847939f185e07543dd42e5846a08c41f142db8ece000c01993570202085c16d80d709021ecc07b839505ca0c2c0498313862636dc6de4313877e0f2c7cf430b9b760c061e58faa85cb15ac0e1860d0892190c04d908f273e482c395866b05ca1a9430e8313001e484c5ee844f0a9d0b6e240848b01ee032416d88af0796383216dc39508e6126411542b5890e000a0e1c56b038509ee13d8636847b0c24416800f124e08f404f80a114ae0b6c56d423d801e249c11e805f056a2b6c99882db9eaa129441b42b595de163414e89df2662483c5738d5d0fa64732105c0130036082c7324285850a08c41e1401f803e0ad496885f506b50ad62fa81b7003e0d6a0dbc2b5050a003c1e18b2d036e3c2c40083f512721c6c4e484c31156130416d82410dbe09ac1e042db806e065c0c08c530c06387c099813f0ad63fdc323863c856b003c1e1801f128e4842155c5c50e52442a00fc01f050b0f0c01b800f0786051428d8077218217d432a92d10f5a175c261401f8786052400783c3006e01b41fa871b004a17d40f28947027e051409983a5050a0c0415582b507ca42cc1bf801f014d0ad603685f504a203ac07685ad274a09b41a391eb1fca24e45c942ab801e0f0c01b806d07ea1c6c01280d707f617d40f28947027e09649688b6304aa0fac455886f09fa24e456b82d5068617b454e845f12f90a161e1803700da0fd438d802507f607944a3813f0266026c732828525a22d8c12a83eb064a1df2142c3c3128e00dc1fa871b03ca026c73285f5074a029c00783c3006e01b41fa871b004a251c09f81330d0a12a42d182850e0a1dd44e684211c7a171a142c1b904a23fdc20b865684f70aec289871684e7154415a825684cb1c2437e870c8303179c0388a2880ff04fc0a28149128e00dc132807f0302439c2dd8b6d04d60904025901b0fe61b7a0c0c149128e01fc97988691c8a3fbc19b807f04e6135c0c08149128e4bcc4348e45006e04fc1328fef02663cec036838f0a9232445c3827109d23de4061826b092909ce0a4894700fe4bcc43485f5084a391402f8037027e22d47f78145001e41f479d942f150a41241de905d00a21e5485083910be64c742a48c91170e1c740e782730fb622cc1a5847d02e21e6203fc947006e052409f88b504ca3fbc0a2800f20fa3cec13d865500da07947f282d1203609ac7438f7904e20aac83d8a8520920f1c007807120da0a1422783fd07de01fc83142ab89ae05cc87f8974850b22d400790ab285e2df4350427b928e41f494e827b094a2a148379049077a417213dc00f089e0bb48364265801e01c483e826514524adca19858d253a41b49998bfc84cb065c7f7807125f24bcc4348c7c84674a04121835884430ec41d9854d08b90776073804f02210646142801322fd06166c680bd1c4906065dd924c82ff17242f8415f81fe02e2093c04f2145043e2cd8c3703ba20e2086c08100ba0dba066c04f03f2043c1a58a8f021a203c3de80cd01022b14093826515f9049e87b92af05523c7c55640cd821a203c3de81f9151e0334087834b009e0744093818d1c6a057457e8ac521ee4abc1548aad025f435c255412783f22c1c086880910ca2a3c087834b09ae1424584914f0d26049a086c1f9021a07e4575812f09ae057c0408ac5024e21340bf415f825e13fc0fc8b07021e04bc26b8a8f019a2bac1a58afd02be2b140fc8181021d057e349914f10ca1ed42f2884d21ee2ab48e08af4825f07e45758a8f0c5e1acc066804f03a2063471a82cd02ba2bf413d89e5158a213457a84a7160e19041888fe8824f13fc57e40cd83f22bac087834b009e0744547805d161218bc0af818d1c6a057457e827b0ef62b14093812f06362c1c066886d0f824e0c2288a85064d04be0978a8e824f2c24184864106362ab40938afc82bf07e4547805d1612043c0af831d062e2c1c55685e5158a06061b2850c82bf13fc0fc8a8f00ba2c241848afd02be2ab418f8081024e2b120bfc4a715e9057e0fc805d16122bf4349810f0306135c5758a8f0c5e0c241a581d106362c1c066886b0f46057c15482da82bf043c1a581f900ba2c245758afd0d26135c18d8b07019a21b43e081d103062f240d68365158a21349c18af508a22d9c2a992d6825f2ab468082aa824f129c3dc8af4821f07e4547805d009e0f640af819309ae074496991b303f22bac584862f23462bf4562804f021e129c4a68af508e23c7c229939f2021043e5758b090c5e1a745838641229e21b43e0938308a22a148be410d80ba2c22078d4211521034e02e864080af116438b404f80ae08cc0c0810d021e07440f78545009e04bc0c2404f8466043c0c081ef0a8e15148948057021a013c069817f02b603c413682571e364a7444183f881a707440c8810d030244a408781410466013c1358f89001e04fc1a0404f8466050402e810f030207bc2a385450a8646fc8948057021a07445b58d0301a608640bf815b01e2013c02d826d04ae0ab4110830b0ef2) (ReplayFast.packedGroup 6 0x3d0205fc43f1c3a15f42a69387202a34bc039806d00e2015c90d8c7d249a2d0404a826d014b04fc02acb4121da34bc70e857d270e047c039805503fe16ec20681b9206e225a02ac07300da486c02a90f10e0902561b8826b17b2103405f80b70e09015e04a9015005f47fc02b802f012a34bc04c806d00e63b6403881d1009e31f4648924d170e062c1a58365105a0e6c27284ff0149027603981330ec9026604a805700e6047462b87650be90256017805700da01cc76c807103a2013c8ff80950316043463e839b09fe0b9204ad1ff00ae46ec017806d243601cc76c81d1009e17d414f809507363f2c21292f30696135c27f81330e0a0274135894727e6439c05292f90966129c2e0861b0192295c04c893d127e24d42b389128193026448c89490e46148440e88430d8a1bb434a8acf0332247a04cc0cd15f6073c04c40a5a436324498e8b87105a073c84680998ef64aaa017c5f500ae01b40398ed903a2013c0c5843f150a02e4038816d07361424017901521da315c9c386410aba12643378a8914423f2c13590370772144406f85de805f015c036804f243601cc1cd83ef09fe3b640e8818b087e2a1405c807102da15ec017870508e209ac052894725f24674253833304a20ee403c80df01321d643ae90cb1082040c8a2878d090220d461b40a580ae0744027843f00da486c0398ed907361424542821708e23f2c8ff84ab0d5e19040f2855d0e0a02e42bd802f00e205b44a3812304a201e404c87590eba432c3e780a515122a4c54a93570c4a0322052c5110732122c07d8f4d1faa0294786405780ae0744027921b00e20a3410882070576047490d828d042209ec09791ff03421d3c25582fd167909ee0e88731010209ec303811d0ced0846097821124360174398828d2182074432984412186391498b8b291a920fe2108c057066e48045da8210825f015c8ff846707ce04bc19b43e7809e074402b807107ce081e7e5820687cf119c90d828d23fe431415d811d034217d421f83e70955119e239921b03a21cc4040804f08cd015e0e8804f243611d423d850909fe120c02b87310102119e984828d08ce14d430340578266486c14681d1009e47fc32084ab08ce124c23682bf00ae153430884a288cf05fc01b84668907486c2e8843f006e2d8223dc5f524364304542843f0882384a23ac04f08f611d45428f43151111d654484ff08f6013c90d828d150a19bc23a854723b911ee02781ad053e1904239d19d01a911c64d3856d0a86251c9798869162e11c40388c7d08e630fc6b084c9243d11ce4a392f310d211c44d3856d162e04fc0388c7d0cde2882238cb171c89119e0c1851a864b3d0c99c832488bf354400f44238fbe32ca173c0b5030d055e0ab847085a3119c118d26909e9055e11880710bea055c514423188be39d41ca801f027e38842398235046220bc7178e4b03ca108c3368e7905a22a4c2c692c91c820b9c2fa8a7a85a30b441638e59069e3902211c47308be003c1ca801f00a204fc7108235028a08c44178e4b094e30ec83793870bf23f942a680af082a0b1c2118e4088e7003c22f83951ade426400f4191845e0642238c45f072a35ba22fca851cc5100653587e90801117634a8a4888b7170c43b44598e5e10f48f64449809e48ca220c04f1c690f5e1eb8431a19a0f2c915416182c21c1208dc10b093a046a216c559086a10dc55d4427928e3b4203ac26b00e90b66120836502ba37d416c8f5a884345ec68e416386ca49e2035c5030e5e078c0f2806b07d6226c1358163040612c401241639f12058c433441783c607941008232881b47e412081b9037e14bc8fb43e3801e05fc7f243dd801e16721e6c96103350f060fb81870a150d061b886df03350a961b38662822b166408a936c854313c4515404388b6010a139c27323ae0b02067cd5108d60d02021c5f50bda398c150826f20620f340678235045e379c78e80bd00860a92067c2a1003e14bc1e0826b019e3f0a1e6c01f1aa2279c1148de6819f3fd40678a90854317b400783cd1fea398c1508de7017a24ba1e6c3c1079a003c7f281e5019e3f0c1ee8ecd05ae0b2c81a84491f290f7606781411f85033e16982d1206a033c76643cd803e11ac00483cc85430f0460d826b1e3a40cc8188e6305423d721e6c5ed13cd0f1e0078be4878340cc81885f503010efe24584fa877b10c43f4911887733c247f08fe3021e3d1a1d8c6df04aa14021d2c599186d0dfe2ad802900e226021b1c50b07de464a077c6cd0d4a1b3c07783f886c329448fd8ac6859b013c166428f84820a3a1acc02500b23e22112cf87044a032416b8e9c86871b044cc432fa7b245842839402864b11ec05c430b92c60a4447042eb951a271458040e38276038a172c4d309550b7671e823e85b701c494c42b5809e458a10cc1e304310886102929c807b013c01e41d58932088208dc05103cd02ae05586a506bd0426359848281b7013c0e8811b214601cc3f9406f86ce456a005c00f1219000e001800b2611000e019876702020034001848109161d741ca806f01b6383420685fa81b701bc00580330ece040400680030eba11cc24c81ad091609641ca923905b901be00580330ece0404006800309160ad43ae803700de124c888825924723a0425f8108801700cc3b38101001a000c24593570eba)) (q (ReplayFast.packedGroup 6 0x1b5c00f8145029220bc08d81e70df6126420c861880d3012c0f28033150a01b40998145029200dc4a384fd0a060fd428a826d208e05d42d593a5253a0e0412b85d9156e43c403786a50956191c068405990a21a841b080ff095d00f602581490112012c0a484710bea2d048ff805700662a14036803700b2391413a83628067012c0a48037006611c40448a85029201540368094806701a401b800f027e012c036839b00e200cc4b68c5301fe2f92019c04b00da052409f8037128e003c03b929d007a113c2548b63041a07941198255253a0e6c54283fb07f2113c01983eb00d60eec1d883710c823dec0018fb90b1a3d2a03bc00f00d200dc09f804b00da0e6c4288fe501fe1a82034ca85006e04fc025806d073605244a383fb00d211c45a092f300aa0fe40f28f670e3605d403b80c702c20d04044c2ef072101de04590e680d30fec038813f006e251c0078069256e28a494e844f0952314c5fe858d22963052034c3fb006e003c09f804b00da0e6c4a381e500d24a7412a820d16c6113c1a084a900d60fe2034c04b07f6052409f80b9006e01b41cd8133028a251c1fc871b018e05d455e81610b5a029c990834110ea09b438a82ae8097251c004803703de151c98481e9028a003c28d814d00ee012c14690c1029204fc4a38069057e022402b91ff0b7639144e589e5074227a42e488e7181502266948655071605fa034d0f5055a195201eca8507f500ce1d984a5089d00ae6ef80030bce01c42ad80331ba235a406b83f307da376c6ea859921ba20e441f87d10eb64cec6ec803d0336358c0158bfa806735a46ef80331a121f143e883950bd203ec87680031b3215cc6b48ddf006634243e3873f0126157c0048cc6806701a40198069091602246f0409380d205040498ddb1ad201a46ef8d090f9620543e287f10cd60c2406b800f084a066c0c98d63014a238c6f0856b0c820f2432186b31bb217f416190f908c1024e6b48ddf1a121f2441d800301ae0fbc1d28dd480d301c406b812700d214ac049810f0245024e1ca80e30336122c2408de11bb215ac04940e3807642a40888dd901c611fc0d28de080d3049c6e18ddb00d23784097848708f2066c0748dd8825f370c09380691bc204bc01d81318276069428b412f9ad2000c2af909d0f9e1d9c03880310336358c4a183f680d3376c001855f1ad219cc2428a6d0f9620cc0348db3022a066c6b182d512f5043e08783ef1ba9043e6b4807d021e377a091c0030abe42746b4411580760772049c4bd0bd2024c24c801d0975043e2cc87c50f921f4441d83e1210212b44a840fb9ad2035c1fe840701f5043624393488207060400140fb87be375206bca85096d0326676859e81870c4c7cc8f93078a36d204cc11d01320ad205fd165246102de7f781811fd9029630d86bb0dc62692044c48107923762019c1410335000e0198fbb0112322c00140898112404c80b8e5b150a3fec0398ddd0a560fbc803807d00e202dc3ae812c800704f40019018811302240cd803302823eea044c089203200cc7dd90171cb62a147fd84871a121f3c3ae8c8b07523772044d0171cb62a147fd848709ae03dc1fc8971133e3d4c2d580890326186c00186bb0dc613cc256897f23860b7a019ca851ff6405c052819b0066396c05f9013090e20343e78767026202fc8099017150a3fec052819b0066121c40687cf0ece158c4b881371f1a396c16a90190ad618349d08103201e035c14140bf9cb6405c052819b150a3fec01980730a560fbc803807d017e20343e287cf0f921f443b3883b228212b4061810302da142c35980712101030e06f80dd201e124c7c640bf80e202940cd8a851ff6396c03983ef200e14ac80b8033016e1d745fd80ff014a066c5428ffb091640642b58481201e12f43058e5b00e60fbc803807d001e1e240968ddd128e28cc94e8fe4816f158c3f0884107b90296184813f014a405c6ee8e5b005201cc11b8071017a02dc80980bf200e0fb4060cb570bd102fe72d859926da04543ae900f108203a442d9018816f396c03980b707e63fea05bcddd00e60e541f790070f0a0ff483240a5827e0c243cf813f0e8e17a40078e5b027e377403980bd065206b4136803b06121954120844b048616dc65b909b06fa0c3a039c5f5197e40240078e5b018224ba001c00302923eea001c19b150a3fec86887cf05aa45247c680732026396c0b9800280e702940cd80731cb5029609f819b202e01c45428ffb21a21f143e8848b1cb600c400783ef200e0f7c9c083fd0bc228ca039c00f20120b5465f80c10bea243a02cc05500e601b409981450bea02541f784d7087e4bcc5a0842500ae47fc90d894703ca4fcc7b38641014a083402c826d04ba0d2c1b881650c2e197c25080b717aa17cc38e84891fa23f3c57d920915c62be41c18a60816f2e1c648872301863f4417592f105aa06d2052d2f3128e3d9c9f981e50bea10948ff8025014a2d8c47b8556814b486c09f8057016e03ac0b080ed06e212840bf8fd0812b17d421f92f31682015c90d83f90e3600944a381e51ece022c873826d016e05841b8408b87f225bc1a6917880ab01548dd8c5680ab17d421f90e3017e38742be854d270e34bc039806d00ae486c9268b41134e025405286df17b2022c1d6834501ce0152052d0ed1f763ef4780810f014a) (q (ReplayFast.packedGroup 6 0x47406a92f322520104067830708d600dc06185e9023705041658d84819f213c04a801d01aa02748948041019e27ac313811b0066075c8f0858b0282051c8d9411b803a01044278a41019f19fc2b592c8813b007417d8068812b025404e8291052a279c0678033236208ea067c095013a0a4414a89e725e6010400e80cf249a19fc2e7811a819f025404e8291052a279c9798041003a27ac01991290246033c1314123a3722904092411b8ad6402c321409d803a01a406380d50622002423591291836149a04ac0931382002442785f503e602544e0801d05f61c9c21f8a5500ce164c535881f0efe08b418880d4806f00dc3ab409582aa059a020c0d5069600740d6811b008201741b280950522051404e80690c4e1a5418880cd0b26094c33d9351141103c626b844102650256020805d109e046c1a5801d244e059c04982fb028a0c442928a568083213c08d834b003a06b40208291012a0d9c4ba82fb14a2054c07888e714ad025608d8041052225d408d804105220074530811b06220104148884f028a189c38f8f1902ce110c2528a550246019c2158593073e0f4496a4041812606b4020809506ce013204ac01d109e01a404a834b06e202740a9825311ce03c68f7816680830074034809501e21c7c313811b06220dec42780410c9e4b5442f8855100a1fac78c816708861cd404585cb034e092c212869323da13dc02540f18236025418884a501e102560e580948237031c08d896300ba27ac0d6836513b21a5400e89e903f2059c1a5909f04a505568ff884e8237213c0b6825301fe055422191ef04a600744f5810903b200ec08d415584a603fc00e89e90c5a213c1a581670e4e239c273918502aa054c40f89d913c61fec24784510aea17d2078cf1902cd007600c801d109d032e135852e80cb14e4078835113b20a7404e401d803a006429c81490d0e2a140d686290196017409b862f00ca08ac297824104d6081c1a889d881970064314801d0a7205243438a850282032c4f3896301fe0c1413e8d8502be179c43e87a8819700240658065032221f4128401d803a00640d6818f253a46d412282410952082c3838609094e49fc082922102e60fb4358805d05ba4c242f481610565082e0c785dd0c8e00720c7c019031d007600c801d253a063e25484a7150a41bc073c1df003d007600c801d0a6a197410581ad031e14f489484a71e3e083c93f8181003d007600e804f035a341429a801d0076039c12a8019035a09ac687813f0dbe081e103822884ab42f436e88be81cf09dc1208e3b1e222f640738348803b14d46828019035a007412091f9236a242c3998bcd150a077c22f401da136006429c85351a0a06b400e817f225209ac00f91b512161ccc0ef401d85760af400e936e841f40143144019841e1cc48ce85f325e6174400c868b063612a425389c113ba393c4e94233809e04ec08d40198e6217cc2e690030032070c2fa820f0e6217cc2e8919d084a3c7c25389c113ba274c3bb89e0841f083c18d823284a3030c1678d8484671cc42f99003233a083c9798e450dca070c092420fa0064674107422993ce44a413580030bce3ff40198211879600aa103c02b0452000a0b0d359053a05820d5c555010d027e1bd809f035500960278ca3004a03949d4418f807634d4010818e83cf45b42c1400f801e0b82087c10f160901660e2812105c2035c2f280ea801f003c02c40cf801e033a0e5c00f061507160078360834b003c19741a1801e24820ccc00f0859062e00784888303003c1cb4173801e0a4a0b3c00f07d1059600781ca82c3003c0e2415f801e0df20a2c00f12b5050e0078806827b003c4284137801e248a099c00f09b504be0078c988247003c2d44121801e41ca08dc00f0bb504460078cc4821f003c8a140fb801e1a0a020c00f008103be0078b2081db003c62940eb801e503a071c00f2805038600793d881af003c8b040d1801e241a063c00f11d902e600788fe815f003c47940a7801e23d2052c00f11f90276007891a812b003c46f4093801e2402045c00f1249021e007892e80ef003c470406f801e2412036c00f125101ae007892c80d3003c498404d801e24ca025c00f125500f61fc85a3087a0faa019c037128e003c09f8149028a012c0368033150a00f4026806900d6109451983ef253a4adc83993d903ca3f94037807708223b0c0438fcb0d423ba41b04087a7b241cc95b88510c2a16fc1b081210662503c82b91610cb2142c353855680ef04cc00787050eea050c42885bf06c101be0078425013a103c42887050b7e050c1b0406b806e04fc025806d00662a140268069007a05244a3801f105e01ac25384990e6e428408d826500de19bc0538947009600cc542801f00d6129c850804d007a00dc03680690e6e046c94e9173015a1302037caed105a3732035c04b150a007c026803d00da04cc0a28149027e00dc83783b3076e15e42a1854d015e021c322841501da03ac1a383e280d31294295852d003e0ecc0f383b702ce0382026c03d00662a144a3804d001e4adc908929d205d0136025805d007a00cc5428149027e251c0078069146614ac94e83ef208e013405388511fca057c350404d83ca1cac0358d05043e3bb429a804c80d71cac94e80ef1c7a1872034c04b03ca00cc542806d128e01a41b386d90da2) (ReplayFast.packedGroup 6 0x237418b929d0332048406b85e50389016602781d1008206340ae81930ee6012404b800500320c5c1b788dd04d60a0402c4097812e01040a48135000a07e40e8804f07f6077c0c9818d0ee60fe40ae840706de08641178cea812f01040248019084a0fea020c04100930c7400e404194fa05240208a8515720124542804114fa0524002804f014a29f40a48a8515720f0c04b80cb0265029655c830505ae12da020c425003207e400281df084a04d402080a505ce04ca052c041000a07e405281df063a04cc117929c814b013c97e831703a246cc38b8041063a190474f80499526029454a4041863a19040a48135000a0c5c184804109ae0d2c0c380491562148440f881d10b2210c0558b0b161e44d434984ff160102ae12781bb155d01260fc809701c20b6405a81a103be3302020c31d0c820c5c02781d125a646cc15d8149000a07e41178a85157201540ef929d05c1006618f8019000a0c240fc8097109e14e42c28137021e00242c9862705ea19ec0d9885f00ca208c9e78b6f01e10066002830903f2279c00e89e906a6017429c89e501de133c063910d10bd001602480ab008201c400c85090c8205242f0804f02da17d41f9855d000a36ac6c282e312ca088c1358464800b01040248183029217d421f83f3084a02ac00c85090c82135c02781d1073a00141c290ed19aa1c74135852f019a148440d87e3015e187c3d48a3f1d160f2c0498271065902be52b8a4b15b502963128a888093012400cc31d00310126020804f0a12190402485f507e600cc13182df152902561f981490bd101260178033009201040fc84ab09323b3c020850903a2013c18f92fd023a1904052805505ea0cfc389854d0aa2151c2dd8094814b01042848641009e2a4c54489cb0b261ea2024c0410a12190402785e103a205b418b91cf005e09648c085f525fa4b4c8d9826d07e610fc2dd81750576095c0ea80550b2e0294024862b164e037406f8300814b066c13e8983116901262ae896502021d84865883b0f9616e419c80490ef243442b74055844e089410880028083010402781928083015402781d1014a0dac0c68773188e05640ad8041062e0c743ba85f516824bcc11781e312ae190454280ae816f2b8c5528627037502be1ce804f03a206340ad844107f20f54203887518f6042c24c871d064e03ec066840115b5010602780a50ee6010413591c4814b15fc02ac04f03a2325a017c097005702ac02a802b005e064c0cb924d00e20d7c0cd80a5216a2742052c4c7216a2872017c141005d00ae017814100e200bc18481ad063a025c1c78197249a135c05b835f145a02ac02a802b02ca029405e8a7d0992397a052c0a502f2482405740b783a2135c055802f035a025c2fa8425032e493418e838f062e0c2403891b306aa28b45068a17279e28aa055c02f029202ac01781ad012e17d421f8197249a0dd42bf815d03a2013c1a58425063a0e3c1848071031a288432084d707e608ac51681d5147e02940bc93cf015d02ae0d6802f012e065c926831d00e2132204bc02f00aa01c412d81f912da0f1c1ad8141094a41bc07680ff150a361202ac149005f00bc0cb81ad019e03941028055037a1c1c101836925f212a404b90b5003d025e0c081df09c20f949104055805e065c97c83c700e228a419084ef00aa25b41af90830006179c254850d116218bc0764055805e06b419080da805f01c4515809700e206b40728b9f18fa46dc38e8b6d00aa00bc15a8237022607cc50a865105e61e9c42a84c90cf1015604b8071035a03945cf8c7d16da0d7c1ba80031f7a156c06780ab00aa2a147dc40ab800617d42f0802b216a0f2c060409781ca01c451480b700ba059404b8103016e143c1e3805d00e228a407281ad0e5e03b431680cf0b1a08040018c7d01563fb409187e4820702dc28783c700ba01c451480e5035a0db435281030e5e03b43f2862d019e16341008c7d1fda048e2528454820702dc038805d02ca28a407280978a1a01c4150850f012e461c20e4097835a01c4067858d040231f404b40b7878e01c451481470a1e02dc0fc8d2b0b1a000a05bc14709de143c31381ad00e21434081804f03a2190405b80330245040e277807112da34ac0b281031c91051e48e850d09de05540388a290696131428787290a42207c42c86270b1a051c376921682ab135c0d6807109d20b344b64147a2ca4132072c0e5032e06b4038835b25f217d41c78f15084a14340a3804f005e02648b19177046e044c0f9818d09ae413440f87ab02460bcc50a40c1805601c450e83390182394c7f9802913e1051e1ad803300e2065c92690b506ea0d7c0158147143903960cb8071027607441ad896d249a3bc41ba835f033603fc5db40858076013c385808501ca10ec5ec816a828f02f405341458cfa0c2420b413385c2048431380d6824b0b5418241239b9e31f208dc82d1e9636140618595058e4c3206ac19d12cd033e0198236813b06b401b809d0482431400e841f06e2290489485b7079a277a04ec09d006e033c8e290e701621d040c880331799033e8948037236a14bc0ef81b6813b00dc05681ad048608348e291b50a5e077c8948284812b07bc13682b9002a09ca01bc01d012a0c7c8948041013a0354067800908d60bd40048593006e000c08d80c2819f007404a884f063e)))) (q (q (ReplayFast.packedGroup 6 0x9ac00190010d8201ec66888a6809301cc12c85e1006209ac001900100f202f427c807b20f201240a08eee80f705043438a4108ad01e670786c1114e121c0a08d8c80e717846f68e67207e02f427c826b000500360178259000217842fa83ef042e00cc117800d1e4237b40398e66801b00cc0068e7f1ee6383c05e8260801b00cc0068e391ae60b8c2cd802d269211e40ea8e7a801b00c4019807b1b5e119405e808d114e47d46848c870d761f1400680791eee1fc423183c91ee1023623c81d51ee101ee018859b04c204340a08184800300bc741807b046a01c42fa83ef20ee178410b8e15017a09ac0018177000202063aa8793054d01ee74182170bc23dd4019822f00f6385479b812d017a09c43aa8793054501ce6e28f6080c72d5c2934061a1da149a02fc06101a20044548829b053a28344e584a91526129402f40618022026202fc0d100be02840088a91151635743f3885907fa03740a282e080bf017c00884a90131017e54380110132017c0088a91152616341e382e124fa03b421e83710dbe01ca02fc1f900bd00468ff8a8f01022a5439181110bea10fc543805f12f201c45068d33103620243f1878b113e178444e82db14fe04bc008834b04da08e41208249048e291401b838314963f7c0f281e315160e740f992f309c6129c7b38451177a4f8414c8518802317d421f8a8701a2004405e808c802303445478081152a1c8c08885f5087e2a1c050805f12f201c45068d33103a440440d87e3113e178444e82db14fe13a409788b302fa2e440bd806100c603dc0a781510262004452292230fc2292c8a083c51d05020604780d080bf027c02f8080813f027c04c408180162a3c0738111009e0744097814b023e14a408084491036020426b8476813f17d421f808d150d02665488a8f01ce0444097889d113e03440388539078e0b84294809f103e206c41080bd01761f5442c87b50fc6202404c839d0a5e2f0411c8241150e29fc730929d018a0ddc53981f312f2054c0e682b1152a01fc549858d0ca20f3c44086750aca0ba457986ef0d321a6c741857721bd026604f805f01b22a2c08f809912f2002c15a409981a20f1c170809f022202f404c927d020502660688a8f05c2027c0738111025e14a440d8809017a0264081c1df02ad026604c8a8e81b303445478539078e0b8404f80e7022204bc294881b101202ec5488b8d150e398493e80c525a229cc1bc897902e6045c8298a8c813f0b841e38a8f01ce04440978529011a206c543880924fa46d411c809f12f2031602e853905c20f1c94e820324fa02d4110800b171204141db817318424e1204fca7f152204440978a8f01a203f454a807f1526313c1ce8099a5a248840b983d5151a137425c408d951e039c088812f0a52206c3f1881f0faa03441fe808d1522077c1558bc107aa041c1fa839507a616342538a92811b2a3c07380d1022204bc294881f1006023c04689790016074404c804f00ae052c539811f10f62a2a047d24d00fe174c023408d81a2044454780e7025e14a4410875f014203140b685e100e2283440d8809113a227c54a84e905b629fc04681030246174c8fc813123ce02c40568741051e2a32046c89f01a22a3c08885e1113a2a5416d8a7f011a023c0b683fd00e2283440e8843103620243f1882701ce04bc07b816f02e204c452290850706292c04f8a8b073a0e8c08980d925e6129c250801115262a2422887e10d9206a48a041318ba609048fc803321ce09b45e68191168201d2091ca8f01ce04444bc889f0bc2227454a82db14fe13a40388a0d020609bc2e9824123f200cc13680b1015a0d2c0da8a8d186a0a3c3a08d7a82072a3c0738111025e14a440d87e3103e1fec522838314962a2c1ce92f3023e129c2508a9315121144312848e81cf0344393872315262a5403fc4a9001e01fc2538af5003a0c7404482af01c234f48378aad03024b44081407f886a048c02e818b01ce003c03f84e70a46207488093ef026e0a94017407f803a10d4091805d0316039c237802f15da01fc0988ae880ff239440e910110361ed4394803f06ce0d2c00781b523b204dc05e90f7059e01fc01985e71c2d04de01f834b001e1cac55f92c7223a2b0a098c00f0499048e02e818b007e003c395807112da0d9c0918077130a10d4253898d131e2dfc88e8990824701744c940e7803a003c073831d055d039e073846f007e1b440fb85b10cb6033c170927f03022a1400f40e7801e0c7429a403f803a0c7410f800f950a048c073872b0dc21a94091863b0c721a1c098803f03de07c409c803300ba2f34696800e826300fc02e8130824718ec01f81ef027200cc07386390d0208fc16e8d230d0e0a5c0e9403f8d0200fc11f801d03c6065a085d17709a100fe073803f00761cac370801500ba1a9431d88a102720fec1fc919b080e079c00e8205001d039e54286390c76042c67a8bdd095226b4073410b8d9a191a081cadf160a1ba4035410183a207e41d340fb86ae1172057c6fd015d03c61b5812681db140c22c40e5809e0f6206fc01d0b0901fe03f8e18808f011c01b40dd8e720342065c4b10c8103060108380815f1c2429b40ab837e0cd204bc01d028501663988664809309a41df4041809e17da005c05d000a010404b804903f20744027818d02ba016400582ed2252) (ReplayFast.packedGroup 6 0x1cbc17f803900790346397870f2306197411840cd8db62e1419340c98b1e1d4a062c6d5070d02f639791e480b31b5436c85ff0c1621d420480590f020f6a032c2ab0b8a0f54346824a80a3003c9348d8909fa019405e840500a212741db40518da61b3427e800f24d20194062850300a2016c05984aa818b0fac00d86fa817b104c5b88c3880cb0fc41f7801e8003000403240bb800204ca05cc001023502de00081c4816300040d240a380022bb2050c00113cd027e00081aa813b00040954099800205ca04bc001012d0256000810e811f0004449408d800235b2044c0010241021e000914c810b000431440818002037a03ec00106b501ee000888e80f300040754075800207d2039c00101c501be00080e080c7000406b4061800235c202cc00121f5015e0008a5e80a7000457040498002021a020c001132900c60008b0a805b000457f402b800201ba014c00112ed009e0008af6804b000458640198002077a00bc00105c204841a881c48027000429c401192c600044ca829d00ed0036000813d03ea035c29d82e0800b09e4042400180260014008803100020c7c17a800d006e2d045b6807506e9004e0008037236e0034019801300221bf4380872d06ea0dc4020824123f204c402980ad00760092009c03100520624080401180020034015826b21ce00da006c00100ae006401d8033000244a40098d8505c617a46d5800d0c0a00b40088036801b06bc00640138032005c00980270bea10fc000825f21da0ed409481db0a86153416081eb009248bc01b40498032004c2fa843f0709006601680270bea10fc000803323fe018400c825f21da315c09480590012003404e40198bea018400081e9005a10948948033006200dc0088019009101860008057a36e00da016c67f0e5a17d421f8001225200c48ff856b260e004c00a80172336400437d84fd01360322013c03100020c7c19b85f5087e00cc8948061004d00a6014802c809300a4093404583b2052a020c001006d00c6000801c802348bc24d40018002050400892f31aea000487785f5005e086c5b6822f03c6174c0ff90e704d616ec0dc81b101ca1b7c05881bf253a2a145a080310082142c2348763012901060088001233a43bc2fa802f04362d045b68a85045e439c0f185d303fe16ec0dc81bf01624bcc13580e51aea00cc01890c50c821b7c06a8055151100c607a836300920fe2000c0110ba600bc10e803303c6010411b8a8516da09bc2fa80010bc210fc8768dab05c6156c2118465048209ac24d40298292015a008c02900620044722873116d200cc0f283890c16022497c81c30ba208dc8768a8523fe2d042fa83ef059a0f5c226810b09b100c60088e450e622da401981e5071217f4044900325f217340e185d1046e43b4542807123fe00042f083f90cc236ac17180c30ab600c40f0837f00fa43742cc8839107e20a43e8875b0ae245046f184ad247205b48c840319bca0f2c2464029863a0046017806304da2f549268031002200141b8401180c609b401885f523fe2f549268029084a004402283d5061217cc38e8365031614a440f881b10b21f8c18b843f15ca262c05b8f19088a2982031ca85006200a413593210bea018c0b483ef12dd018e18b8b410bea0d1487991bb274a0fbc26840498c420fbc20583bb274901168ff8bd5249a2c2452e8b0700520f5401883090bea109418b8011155a1944916885f0fd6491c8dd8ade805300c41848bd5249a2a1403891ff0bea109400085e107f2135c18b8011008a00a45838aad187a297458488c3118a0d74328922d09da217c42b86910d1e10fc3f5884315be2d242c38589180a491a022c01100620c5c54283f909ae0c245ea85f30e3a493403891ff0bea109400085e10a42207c40d88590fc6011421f8005016e062c02488d3214e232c53088cd25561f6c52592470d221a3c2ad899721b90126313908d15dd01162fa842517aa17cc38e8a8507f2135c290881f10b200440188317061249345598b0f01f206ea018c031150a00cc11b91cf17aa49342fa800107de0f5c6d58063008a190411540458ce61aec5874031950a00cc11b91cf17aa00041fc82d10a4e08ac339866d15263c546c282c903c60774061402d800a1122014c0cd1325008e0668974801b001415a4001a37600340008033046e43b454282e2801b000406790ed006617d4223800d0bc2000401183ef07e601c40148dff1bda01f42b185a500620dcc41c816d0fa2450425680890a1500a603885e1042e00a405e802d01024db2016c3932095008e0118e0f150a10c2011c001088e0b34542808900e200342f0802d009202f4011846504d625b40bc84e90171008e014800d0bc2085c1309327204a1d540228022809337b401883ab04d611942cd88db1152043470b84791b1a03a4705402d800605dc1a1400d800200cc2fa8237087e43b45428daa80032a1410b85e100020034733902b00fa00cc6f680bd010204b2006c00107ea10fc0178033001a00b40a087a903aa3614245822a805b29f43438390801b00cc12c85e1001a3a0c73987911ae500361178033042e1784018800d20be3cdc0518e14801b00c412c9381114e203445486b30f923dac53e883b04d641848cb8002800346ec017800d274a052412c80010bc217d41f78b4100e601246b98e7f005a)) (q (ReplayFast.packedGroup 6 0xc7400d80db12ea295c0108057012610e402f835d0c5e03fc005819b0b42469432f909107de4032010c01514ba001c01b831d00261acc00d865d185e07f40104015802a298c52e80b7007e298402f8a5700ae024c01b862d11ca207c40e8859220201142668a4d12ea0c5c06d401594c6297401f803714c2295c009805f0c5a024c02b88e5103e21640228a4d002a082418b826d04920794060827316b9006e53180b7003600ac02f8a5708663ba200dc05714ae139488c881d108602dc34a805f2846282200ac0150036091c3dd402594c6001e049800714c1004e0388a06800f015c472881f10b2163400387230d6602ec33a867b0ca2193c184807900e604a401982b4800f001ca098028800f017c1ae84e9039e018c02b843922324df405f881f1036178c2f386ed0de62164003400b80ae01d452d400984de4c82002c0050282033c00040058282045402f800900661d1c066809100b649fc2c09295093a001429f4009806605042b591bf01d2045411b80830012026c0a0803b01a649a45ae859f027637cc62482790a2d00263a3800f0d0a3efc2ff8009003e0fd420984268013045402f8033184a006429380c30812177416283f9089a06242f44001803a00240008095001600240098439013d004e005805f00020204188808d053a2dbc40f93890145002e034800900d601c4053808d0002017c188801300d2017c18880490016013c14f804d0c820322009c0771ed20212004c0010022009400481f900ce01340fd8077095201a402f8083062203fc06481410211002600e8013094a05240168027072a07e4431808d004a000401884a50a56007c93f8008806300c460a93390b2900c64c6823d155500b60098001006a0be2009c08d002646fc70b8011012d004e0468011004e0e5404286410025009e0198025002200042c880271c1e13dc2958505008610a421b804d011607ec02584a9094a1c84349806900da00e45d286250c9e170419140278002009400880ef0b2212a40088e150d76190470b4025806200b45e9805309ee01240008067002200940fc84a900820234252802701460e7c2759055270e383a018c0a3003a004401284df095a00c4046871f0c4a1294013806125ea193c0cf40398e4201b4025806900ee193c01c858f0c4a477a01cc4530ffe202415b84b5073a0f5420d4001810219ac06380a1011a10dc00089eb0022279414a8b6f1382207c40d807110b21ed44db803913c201744b1803d04ce093c3768309066e435c154805900060cac1b389d880b30d2c93c82b2807b017c040862d13bd00e605080810cd6023400089eb002227940638071136e10dc0e783ff061200cc078896300be0284040866b011a00044f5801113ca031c14a89c1171a27742ee80b5086e2dbc40f885918da073c1ff8491103a440416982d505e20a1c4f1927f01324b42000c001007a278405080390b6a26dc040866b011a1c9406381f912c6277c31284eb25ea217c42b88050f82210c21780fb052a278c4ec89c109ee016201ec4a5000100e606380a1086e0204335808d0e4a41a421e89dd0b8a17bc422884b10061fac0d384a513c100064f280a1010219ac04680c7039e1acc21b809d103e21643928001137a1bd406886748003279405080810cd602340638295138201c44db803912c6058c4ec869500020d2c84f89de80030004001403993ca0284040866b011a031c14a89c100e226dc0e786b3086e027440e88432202206c44384e90072276412091b504da277400c834b077a3db402f8c35258e277a01cc4e90b6600e4210803d03990346313805e819b149c11582c90185032e31a8018818b049455c40bd80fa149a057c17f00bd02b600c801e811f361429382c70185020e00885a680fb1fb46c2407588724bc202cc2411cf9011618681ba807b1934325887680731ed43948b470d2a3504363831906ae03f431191350c02116a010c26d03ca078c1d640139b1a37b42458e168023140c009801123d62a1444d826d09aa0fe2009c011007e47ac39786e30dc245b49258d89114215a403e843d1d1a42f4056919a802300e4010822f004200e454284a524fe05040a481f90026021418a8010807312a4397802100721b6c24b80ed150a0fe462084cb0106188201cd1eb087a1cbc01084a503b205048f58a850d9e17ac30d8149061210940048039047e0e1c3248dcf13d20284392867910be20143f589dd0b8a069c4f040399b1207b409a870f011e2ccc30985410ad60fe4065874506b2078c02c4021a3d61cbc01c84a9094a2a1401e843d00421b3c2f580cf00120cdc4ef8527027e218c1924021a3d600e421e8a850e5e129436d8bbb092e0fe462084cb09aa005401080830e160a240668074807b463443481ed230500e68f581f9007200f4157843d017a034410281f903c608cc006403d950a02bc022803d094a49fc05cc0330a4d011639786cf0392003c0fc8e3b042a076425280c504fe1c6201ec04503b2046401e4045801e07b405791eb087a43b42529339006602e201cc0af0e5e07e401c86cf03921b0c0e38d971c76011201cc0af0e5e1b6c35284972306426c54280d5066e00e429340d5a3d61cbc0fc91ab0a66084a057c11d015d034639781f9192a07948f240af81a20c0c0f6872f0db602bc0ec803d8066052a01cc49723d6) (q (ReplayFast.packedGroup 5 0x140018a850016001c1fd83f500a229f2003c425000e09b4005822f0612000c542861b03c60794019800f001a004402e818b0032009c004802300720b440598ab700620fe2006c00b14fa000a003c00300160f241178a8503c60794007826b069e448c01a83fb000e003c8918a85019600442988d17004a1c32005c003150a017c019800f046e0034005801307f60fd4028864080272a140078c2516ae0b441fc400d800600cc11b8a8500be0794007826b069e02440474007801e19049348643032a0044305859e8007017c019800700062a1405240038006003c009826b0066000c003805f150a003c1fd801f060a2ae401682cf004600ec07986d70da20bda003ca8500be000c117800704da0794019800f00aa0b7c0068087002a00dc19d833d0046100c1c6400d801e004402e8019001a009a00ac2df001e00540138029094a006200ac0170076075a003c003001e001c009c03706ca0032003ca8504d6000c117830900be00cc00380111cd5001e00782590026008400d8007019608ac2328d851b56189c13885bd20a1001e007801b0696109426b93cf005601740064003950a017c0198003018a153a001c033046e017c0f181e5017a016c5ab927f21da21f42c0849d0156127c0e0801d04da02bc00183af000e005401e400380be00cc11b80bd10fa2d5c0f2805b03c616040e0801d007e02bc93f849d184a09b4007804100ba000a01fc03f0cdd000e05190230006179c19c4041810e02a200ec033017a2d5c1fc852b24fe127c43e8581093a02ac61283c0801f007418e84a7001e033c93f8a850171003e542805f019e00cc00284a724fe01f4047800f0385002e002800a807f11f41e640098d4a1b3400483f8800f49e400340138026001a006c26f0019005e1378016807b09bc4fe403b84de02ea01cc26f016100de10d8006806b1a24003403184de16ba016c52f000d00ae1378088805341bc0034027a53a001a012c26f00f5008e1378046804309bc037401b84de018a00ac26f2111004e8da852f0159002e7a78526800f295c00580070022298c02b851f00262984145801514b231b442f88570f821ff4421802309d6355c07d848f14b602dc2288888802b129400340138952001a005ca57000e147c01180ff00bd001e52e800b14c2001c1a58013004a0dac4ba805f06ce02dc4748a568017024c005807f14c5002e52e8013000e1acc00d836512ea017c0058a5d00ae1ca404984390026001c359801b06ca25d4274834b1172068c0a681b514b634cc40e8843103e1fec40d805f14ae2824376906708a217540328a54801703fc52b400794ba005400386b3006e) (ReplayFast.packedGroup 0 0x2f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35124 : (runProg 6 (evenMask 217) (s35124,get4 s35124 0) p35124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h70 h76 h82 h88 h90 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35124 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7698,(R u1 Z4 1)⟩,⟨Z948,Z5308,Z948,Z948⟩,⟨Z1999,Z6118,Z1999,Z1999⟩,⟨(R u49 Z2921 49),Z6862,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4008 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z5528 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z6419,Z2145,Z2145⟩,⟨(R u108 Z3100 108),(R Z7033 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4802 u32 32) u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1389,(R (R Z5745 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2384,(R Z6590 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z7332,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R (R Z5116 u32 32) u96 96),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5970,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6737,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z7575 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,Z7735,(R u65 Z28 65)⟩,⟨Z979,(R (R (R Z5366 u32 32) u96 96) u106 106),Z979,Z979⟩,⟨Z2028,Z6148,Z2028,Z2028⟩,⟨Z2972,(R Z6894 u70 70),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z5585 u90 90),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2241,Z6468,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7104 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4845,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z5826,Z1447,Z1447⟩,⟨(R Z2475 u44 44),Z6627,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),(R Z7359 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5173 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1771 36),Z6015,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2719 49),Z6773,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3564,Z7604,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R Z7764 u118 118),Z88⟩,⟨Z1051,Z5416,Z1051,Z1051⟩,⟨(R u102 Z2060 102),Z6254,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6964 u70 70),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4536 u32 32) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5657 u32 32) u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2329,(R Z6526 u118 118),Z2329,Z2329⟩,⟨Z3197,Z7122,Z3197,Z3197⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4886 u106 106),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1494,(R Z5850 u106 106),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R Z6668 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7423,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5211 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1824 36),(R Z6040 u70 70),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2806,Z6817,Z2806,Z2806⟩,⟨Z3613,Z7643,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3866,(R Z7816 u116 116),(R u36 Z148 36)⟩,⟨Z1086,(R (R Z5462 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2107,Z6302,Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z6992 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4757 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1313 u18 18),(R (R Z5729 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2355,(R Z6558 u116 116),Z2355,Z2355⟩,⟨(R Z3227 u118 118),Z7151,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z5061,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1521 u32 32),Z5882,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2546 49),(R Z6712 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3415,(R Z7450 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5262 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z6075 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,Z6838,Z2859,Z2859⟩,⟨Z3670,(R Z7675 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7715 u116 116),(R u1 Z8 1)⟩,⟨Z952,Z5323,Z952,Z952⟩,⟨Z2006,Z6124,Z2006,Z2006⟩,⟨(R u113 Z2943 113),Z6870,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4212 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R (R (R (R Z5535 u32 32) u90 90) u96 96) u106 106),Z1181,Z1181⟩,⟨Z2155,(R Z6438 u116 116),Z2155,Z2155⟩,⟨(R u108 Z3116 108),Z7057,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z484,(R Z4818 u90 90),Z484,Z484⟩,⟨Z1394,(R (R Z5749 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u102 Z2394 102),(R Z6596 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),Z7337,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z716,Z5137,Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5984,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2661 36),Z6742,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3525,Z7581,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7740,(R u1 Z36 1)⟩,⟨(R u24 Z989 24),(R (R Z5370 u32 32) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u36 Z2036 36),(R Z6159 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2979,(R Z6900 u70 70),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4427 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,(R (R Z5602 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6486 u118 118),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3163 127),Z7109,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4853 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,Z5833,Z1468,Z1468⟩,⟨(R Z2479 u44 44),Z6640,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7374 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),Z5179,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1791,(R Z6019 u116 116),Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6778,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3574,Z7617,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7768 u118 118),(R u1 Z104 1)⟩,⟨Z1058,(R Z5428 u90 90),Z1058,Z1058⟩,⟨(R u102 Z2071 102),Z6262,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3018,(R Z6973 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z397,(R (R Z4544 u32 32) u96 96),Z397,Z397⟩,⟨Z1292,(R (R Z5661 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2339,Z6535,Z2339,Z2339⟩,⟨Z3202,Z7127,Z3202,Z3202⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4890,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1499,Z5855,Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z6692 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7431 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),(R Z5222 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1831 36),(R Z6052 u70 70),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2824 63),Z6822,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3635,(R Z7649 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R (R Z7830 u116 116) u118 118),(R Z162 u12 12)⟩,⟨Z1096,(R Z5490 u106 106),Z1096,Z1096⟩,⟨Z2122,Z6312,Z2122,Z2122⟩,⟨Z3068,(R (R Z6999 u70 70) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),Z4769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1344,Z1344⟩,⟨Z2364,(R Z6563 u118 118),Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z7159,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5068,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z5907,Z1536,Z1536⟩,⟨(R u113 Z2575 113),(R Z6720 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,Z7460,Z3451,Z3451⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5266 u32 32) u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u102 Z1906 102),(R Z6088 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2874 24),Z6842,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3684,Z7684,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,Z7722,(R u1 Z18 1)⟩,⟨(R Z966 u81 81),(R Z5337 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2013,Z6132,Z2013,Z2013⟩,⟨(R u113 Z2953 113),(R Z6879 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,(R (R Z4269 u32 32) u96 96),Z261,Z261⟩,⟨(R u24 Z1188 24),(R (R (R Z5539 u32 32) u90 90) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2189,(R Z6444 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z7067,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4827 u32 32) u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1409,(R Z5817 u106 106),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6607,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z7346,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z5143 u32 32) u96 96),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2666 36),Z6747,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3543,Z7587,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R Z7751 u116 116),(R u1 Z42 1)⟩,⟨(R u82 Z999 82),(R Z5399 u106 106),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2040,Z6166,Z2040,Z2040⟩,⟨Z2986,(R (R Z6929 u70 70) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4472 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1260,(R (R Z5606 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2303,Z6495,Z2303,Z2303⟩,⟨Z3175,Z7114,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4857 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1478,(R Z5839 u106 106),Z1478,Z1478⟩,⟨(R u108 Z2497 108),(R Z6647 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3295 127),(R Z7385 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5189,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z6024 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2762,Z6792,Z2762,Z2762⟩,⟨Z3585,(R (R Z7630 u116 116) u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R Z7780 u118 118),(R u65 Z118 65)⟩,⟨(R Z1071 u81 81),(R (R Z5443 u32 32) u96 96),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2083,(R Z6282 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6981 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4549 u32 32) u96 96),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1300,Z5683,Z1300,Z1300⟩,⟨Z2344,Z6540,Z2344,Z2344⟩,⟨Z3213,Z7133,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z620 15),Z4895,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1507,Z5863,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6700,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,Z7437,Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5231 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6059 u70 70),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2840 127),Z6829,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3642,(R Z7657 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z179,Z3880,Z7839,Z179⟩,⟨(R u24 Z1130 24),Z5503,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2131 u106 106),(R Z6340 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3082,(R Z7008 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z450 65),Z4784,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1364,Z1364⟩,⟨(R Z2372 u38 38),Z6568,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3239 63),Z7169,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,Z5087,Z688,Z688⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5942 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6727 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z7476 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5292 u106 106),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u102 Z1955 102),(R (R Z6095 u70 70) u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2906 u116 116) u118 118),Z6847,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3697,Z7688,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7731 u116 116),(R u65 Z23 65)⟩,⟨(R u24 Z975 24),(R (R Z5352 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2022,Z6140,Z2022,Z2022⟩,⟨Z2961,(R Z6883 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4327 u32 32) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1195 24),(R Z5573 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2217 108),Z6454,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3137 63),Z7095,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4837,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1429,(R Z5822 u106 106),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6618 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),Z7352,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5147 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),Z6003,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),Z6768,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3551,(R Z7594 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R Z7756 u116 116),(R u65 Z65 65)⟩,⟨Z1023,Z5412,Z1023,Z1023⟩,⟨Z2050,Z6244,Z2050,Z2050⟩,⟨Z2992,(R (R Z6943 u70 70) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z353,(R (R (R Z4528 u32 32) u96 96) u106 106),Z353,Z353⟩,⟨Z1280,Z5643,Z1280,Z1280⟩,⟨Z2319,Z6511,Z2319,Z2319⟩,⟨Z3192,Z7118,Z3192,Z3192⟩⟩,⟨⟨(R u76 Z603 76),Z4880,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1482,(R Z5846 u106 106),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6660,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z7396 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R Z5201 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z6031 u70 70),Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z6811,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3593,Z7634,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R (R Z7794 u116 116) u118 118),(R u65 Z129 65)⟩,⟨Z1076,(R (R Z5458 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2095,Z6291,Z2095,Z2095⟩,⟨(R u127 Z3049 127),(R Z6985 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4660 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1309 u18 18),Z5704,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2349,Z6547,Z2349,Z2349⟩,⟨Z3222,Z7138,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z645 79),Z4900,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1517,Z5867,Z1517,Z1517⟩,⟨Z2541,(R Z6706 u116 116),Z2541,Z2541⟩,⟨Z3376,Z7444,Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5247 u32 32) u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1886,(R Z6064 u70 70),Z1886,Z1886⟩,⟨(R u127 Z2849 127),Z6833,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,(R Z7670 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z3885,(R Z7850 u116 116),Z194⟩,⟨Z1167,(R Z5516 u90 90),Z1167,Z1167⟩,⟨Z2141,Z6408,Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z7021 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z465,Z4795,Z465,Z465⟩,⟨Z1381,(R (R Z5741 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2377,Z6579,Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z7304 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z694,(R (R (R Z5104 u32 32) u90 90) u96 96),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5959,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6732,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R Z7488 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z939,Z5299,Z939,Z939⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6100 u70 70),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6853 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3706,Z7693,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7702 u116 116),(R u1 Z5 1)⟩,⟨Z949,Z5310,Z949,Z949⟩,⟨Z2001,Z6119,Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z6866 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4148 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z5529 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z6423,Z2146,Z2146⟩,⟨(R u108 Z3107 108),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z481 u12 12),Z4807,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1390,(R (R Z5746 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u102 Z2388 102),(R Z6591 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3251 127),Z7333,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z707,Z5126,Z707,Z707⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨(R Z2645 u116 116),Z6738,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3519,(R Z7576 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7737,(R u65 Z32 65)⟩,⟨Z980,(R (R Z5367 u32 32) u96 96),Z980,Z980⟩,⟨Z2029,Z6155,Z2029,Z2029⟩,⟨Z2976,(R Z6895 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),(R Z4409 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1205 24),(R (R Z5587 u32 32) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 Z2274 108),Z6472,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3153 127),Z7106,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4848,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z5827,Z1452,Z1452⟩,⟨(R Z2476 u44 44),Z6631,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7360 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z5174 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u36 Z1772 36),Z6016,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2738 113),Z6775,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,Z7611,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7765,(R u1 Z91 1)⟩,⟨Z1052,Z5417,Z1052,Z1052⟩,⟨Z2064,Z6255,Z2064,Z2064⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6970 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4537 u32 32) u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R Z1287 u81 81),(R (R Z5658 u32 32) u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2330,(R Z6527 u118 118),Z2330,Z2330⟩,⟨Z3198,Z7124,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z608 76),(R Z4887 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1495,(R Z5851 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z6671,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7424,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R Z5215 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1825 36),(R Z6042 u70 70),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2811 63),Z6818,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,Z7645,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3868,(R Z7817 u118 118),(R u36 Z154 36)⟩,⟨(R u24 Z1090 24),(R (R Z5463 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2108,Z6304,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z6994 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4761 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1314 u18 18),(R (R Z5730 u32 32) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2358,(R Z6559 u116 116),Z2358,Z2358⟩,⟨(R Z3228 u118 118),(R Z7155 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5062 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1526 u32 32),Z5883,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2547 49),(R Z6713 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7451 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z5263 u32 32) u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u102 Z1899 102),(R Z6079 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u24 Z2863 24),Z6839,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3680,(R Z7676 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z7716 u118 118),(R u1 Z9 1)⟩,⟨Z960,Z5324,Z960,Z960⟩,⟨Z2007,Z6127,Z2007,Z2007⟩,⟨(R u113 Z2946 113),(R Z6871 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4227 u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 Z1183 24),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2156,(R Z6439 u116 116),Z2156,Z2156⟩,⟨(R Z3119 u116 116),Z7058,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4819 u90 90) u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1396,(R (R Z5750 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2397 u106 106),Z6599,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),(R Z7340 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z5140 u32 32) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5986,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2663 36),Z6744,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3536,Z7582,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7745 u116 116),(R u1 Z37 1)⟩,⟨Z990,(R (R Z5371 u32 32) u96 96),Z990,Z990⟩,⟨(R u36 Z2037 36),(R Z6160 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2980,(R Z6920 u70 70),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4428 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1236,(R (R Z5603 u32 32) u96 96),Z1236,Z1236⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z6488 u118 118),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u127 Z3164 127),Z7110,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4854 u32 32) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1470,Z5834,Z1470,Z1470⟩,⟨(R u108 Z2491 108),(R Z6641 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3291 127),(R Z7380 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5183,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z6020 u116 116),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6783,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7620 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R Z7773 u116 116),(R u65 Z115 65)⟩,⟨Z1063,(R Z5430 u90 90),Z1063,Z1063⟩,⟨(R u102 Z2072 102),Z6278,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3019 63),(R Z6975 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4545 u32 32) u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1294,(R (R Z5662 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2341,Z6536,Z2341,Z2341⟩,⟨Z3203,Z7128,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z612 76),Z4891,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1500,Z5856,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R Z6695 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z7432 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1834 36),(R Z6054 u70 70),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2826 63),(R Z6826 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R Z7650 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3876,(R Z7831 u116 116),(R u76 Z172 76)⟩,⟨(R u82 Z1107 82),(R Z5492 u106 106),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2125,Z6316,Z2125,Z2125⟩,⟨Z3071,(R Z7000 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4770 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R (R Z5734 u32 32) u96 96) u106 106),Z1350,Z1350⟩,⟨Z2367,(R Z6564 u118 118),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R Z7160 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,Z5069,Z669,Z669⟩,⟨Z1546,Z5915,Z1546,Z1546⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6721 u70 70),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3452,(R Z7465 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5267 u32 32) u96 96),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1923,(R (R Z6090 u70 70) u116 116),Z1923,Z1923⟩,⟨(R u24 Z2875 24),Z6844,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3686,(R (R Z7685 u116 116) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R Z7727 u116 116),(R u65 Z19 65)⟩,⟨(R Z967 u81 81),(R Z5339 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2015,Z6135,Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6880,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z268,(R (R Z4271 u32 32) u96 96),Z268,Z268⟩,⟨(R u24 Z1189 24),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2210 u44 44),Z6446,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),Z7071,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z4831 u106 106),Z512,Z512⟩,⟨(R Z1418 u12 12),(R Z5818 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7349,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z5144 u32 32) u96 96),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2667 36),Z6764,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3546,Z7588,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R Z7752 u118 118),(R u1 Z44 1)⟩,⟨Z1004,(R Z5401 u106 106),Z1004,Z1004⟩,⟨(R u36 Z2047 36),Z6168,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2987,(R (R Z6930 u70 70) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4524 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,(R (R Z5607 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2312,Z6500,Z2312,Z2312⟩,⟨Z3177,(R Z7115 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4858 u32 32) u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1479,(R Z5840 u106 106),Z1479,Z1479⟩,⟨(R u108 Z2498 108),(R Z6648 u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3296 127),Z7387,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5193,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),Z6027,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2764,Z6807,Z2764,Z2764⟩,⟨Z3587,(R Z7631 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7781,(R u65 Z126 65)⟩,⟨(R Z1072 u81 81),Z5451,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2084,(R Z6284 u116 116),Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z6982 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4551 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1301,(R Z5689 u106 106),Z1301,Z1301⟩,⟨Z2345,Z6543,Z2345,Z2345⟩,⟨Z3215,(R Z7134 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4897,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,Z5864,Z1508,Z1508⟩,⟨(R u113 Z2535 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z7441 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5236 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6060 u70 70),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u127 Z2841 127),Z6830,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3652,(R Z7658 u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3881,(R Z7841 u116 116),(R u76 Z181 76)⟩,⟨(R u24 Z1135 24),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2133 u106 106),Z6347,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,(R (R Z7013 u70 70) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R Z4785 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R (R Z5738 u32 32) u96 96),Z1366,Z1366⟩,⟨(R Z2373 u38 38),Z6571,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3240 63),(R (R Z7170 u116 116) u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z689,(R Z5088 u90 90),Z689,Z689⟩,⟨(R Z1550 u96 96),(R Z5954 u70 70),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z6728 u70 70) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7483 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z5294 u106 106),Z917,Z917⟩,⟨(R u102 Z1961 102),(R (R Z6096 u70 70) u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6848,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3701,Z7689,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7732 u118 118),(R u65 Z24 65)⟩,⟨(R u24 Z976 24),Z5359,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2024,Z6143,Z2024,Z2024⟩,⟨Z2965,(R Z6889 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4328 u32 32) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1198 24),(R Z5577 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2218 108),Z6455,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3139 63),Z7096,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4838 u32 32) u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1430 76),Z5823,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6619 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z7353,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5166,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6004,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2707 49),Z6769,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7595 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3813,(R Z7757 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1025,Z5413,Z1025,Z1025⟩,⟨(R Z2054 u38 38),Z6246,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3002,(R (R Z6944 u70 70) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4529 u32 32) u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5647,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2326,Z6519,Z2326,Z2326⟩,⟨Z3194,Z7119,Z3194,Z3194⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4881,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1490,(R Z5847 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z6663 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z7397 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),Z5205,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1819 36),(R Z6032 u70 70),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2777 u38 38),Z6812,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3595,(R Z7640 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7795 u116 116),(R u65 Z130 65)⟩,⟨(R u24 Z1078 24),(R (R Z5459 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2096,Z6292,Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R (R Z6989 u70 70) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4661 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1310 u18 18),(R (R (R Z5725 u32 32) u96 96) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2351,Z6548,Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z7142 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4901,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1518,Z5869,Z1518,Z1518⟩,⟨(R u49 Z2542 49),(R Z6707 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,Z7445,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z793 79),Z5254,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1892 u38 38),(R Z6067 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),Z6835,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,(R Z7671 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,(R Z7851 u118 118),(R u1 Z200 1)⟩,⟨Z1168,(R Z5518 u90 90),Z1168,Z1168⟩,⟨Z2142,Z6410,Z2142,Z2142⟩,⟨(R Z3095 u44 44),(R (R Z7024 u70 70) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z469,Z4796,Z469,Z469⟩,⟨Z1382,(R (R Z5742 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2378,Z6580,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z7326,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,(R (R Z5108 u90 90) u106 106),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5960,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6733,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7567,Z3505,Z3505⟩⟩,⟨⟨Z940,Z5303,Z940,Z940⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z6106,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6854 u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3710,(R Z7694 u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R Z7703 u118 118),(R u1 Z6 1)⟩,⟨Z950,Z5311,Z950,Z950⟩,⟨Z2002,Z6120,Z2002,Z2002⟩,⟨Z2935,(R Z6867 u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z237 65),Z4173,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R Z5531 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2153,Z6425,Z2153,Z2153⟩,⟨(R u108 Z3109 108),(R (R Z7035 u70 70) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z482 u12 12),Z4810,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1392,(R (R Z5747 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u102 Z2389 102),(R Z6592 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3252 127),Z7334,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,(R (R Z5127 u32 32) u96 96),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2653 36),Z6739,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3521,Z7577,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3763,(R Z7738 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z987 24),(R (R Z5368 u32 32) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨Z2977,(R (R Z6898 u70 70) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),(R Z4411 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u24 Z1207 24) u32 32),(R (R Z5600 u32 32) u96 96),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6482 u116 116),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3154 127),Z7107,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4851 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z5828,Z1464,Z1464⟩,⟨(R Z2477 u44 44),Z6632,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),Z7361,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5177 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,(R Z6017 u116 116),Z1782,Z1782⟩,⟨(R u113 Z2739 113),(R Z6776 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3569,(R Z7615 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R (R Z7766 u116 116) u118 118),(R u1 Z92 1)⟩,⟨Z1053,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1053,Z1053⟩,⟨Z2065,Z6256,Z2065,Z2065⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6971 u70 70),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z375,(R (R Z4539 u32 32) u96 96),Z375,Z375⟩,⟨Z1289,(R (R Z5659 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2331,Z6532,Z2331,Z2331⟩,⟨Z3200,(R Z7125 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4888 u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1496,Z5853,Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6672,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7425,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),Z5218,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1828 36),(R Z6044 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2814 63),Z6819,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,Z7646,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3873,(R Z7820 u116 116),(R u36 Z157 36)⟩,⟨(R u24 Z1091 24),Z5484,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2109,Z6310,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6995 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4765,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5731 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2360,(R Z6560 u116 116),Z2360,Z2360⟩,⟨(R Z3229 u118 118),(R Z7156 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5066 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1534,Z5895,Z1534,Z1534⟩,⟨(R u49 Z2549 49),(R Z6715 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z7452,Z3418,Z3418⟩⟩,⟨⟨(R u82 Z903 82),(R (R Z5264 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u102 Z1900 102),(R Z6080 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2871,Z6840,Z2871,Z2871⟩,⟨Z3682,Z7677,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7717,(R u1 Z12 1)⟩,⟨(R Z964 u81 81),(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2009,Z6130,Z2009,Z2009⟩,⟨(R u113 Z2947 113),Z6873,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,Z4241,Z249,Z249⟩,⟨(R u24 Z1185 24),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2157 u44 44),(R Z6440 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3124,Z7062,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z486 76),(R Z4822 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1398,(R (R Z5751 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z7342,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5141 u32 32) u96 96) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2664 36),(R Z6745 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3538,(R Z7585 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7746 u118 118),(R u1 Z39 1)⟩,⟨(R Z994 u18 18),(R (R Z5372 u32 32) u96 96),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2038,(R Z6163 u118 118),Z2038,Z2038⟩,⟨Z2981,(R Z6921 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4469 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1238,(R (R Z5604 u32 32) u96 96),Z1238,Z1238⟩,⟨Z2295,Z6492,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z7111,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4855 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1471,Z5835,Z1471,Z1471⟩,⟨(R u108 Z2492 108),(R Z6643 u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3292 127),(R Z7381 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5186,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z6022 u118 118),Z1809,Z1809⟩,⟨(R Z2750 u118 118),Z6784,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3578,(R Z7621 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,Z7778,(R u65 Z116 65)⟩,⟨Z1064,(R (R Z5432 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2076,Z6279,Z2076,Z2076⟩,⟨(R u63 Z3023 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4547 u32 32) u96 96),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1295,Z5681,Z1295,Z1295⟩,⟨Z2342,Z6538,Z2342,Z2342⟩,⟨Z3209,Z7130,Z3209,Z3209⟩⟩,⟨⟨Z618,Z4893,Z618,Z618⟩,⟨Z1505,Z5857,Z1505,Z1505⟩,⟨(R u113 Z2531 113),(R Z6696 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,Z7433,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),(R Z5227 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1837 36),(R Z6056 u70 70),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2834 127),(R Z6827 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3639,Z7651,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3878,(R Z7832 u118 118),(R u76 Z175 76)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5499,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2128,Z6323,Z2128,Z2128⟩,⟨Z3073,(R (R Z7006 u70 70) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4773 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1355,Z1355⟩,⟨(R Z2369 u38 38),Z6566,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),Z7162,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R (R Z5077 u32 32) u96 96),Z671,Z671⟩,⟨(R (R Z1547 u90 90) u96 96),Z5931,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6722 u70 70),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3456,(R Z7471 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5285 u106 106),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u102 Z1951 102),(R (R Z6091 u70 70) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2878 24),(R Z6845 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3688,(R Z7686 u116 116),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,Z7729,(R u65 Z20 65)⟩,⟨(R Z969 u81 81),(R (R Z5341 u32 32) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4272 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1192 24),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2212 u44 44),Z6448,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),Z7072,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4834,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5819 u106 106),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6615,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7350 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z5145 u32 32) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1712,Z5995,Z1712,Z1712⟩,⟨Z2669,Z6766,Z2669,Z2669⟩,⟨Z3547,Z7590,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7753,(R u65 Z63 65)⟩,⟨(R u82 Z1010 82),(R Z5402 u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u36 Z2048 36),Z6234,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2989,(R Z6934 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4525 u32 32) u96 96) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,Z5628,Z1274,Z1274⟩,⟨Z2317,Z6503,Z2317,Z2317⟩,⟨Z3182,(R Z7116 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4876 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1480,(R Z5843 u106 106),Z1480,Z1480⟩,⟨Z2504,Z6651,Z2504,Z2504⟩,⟨(R u127 Z3298 127),(R Z7392 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5194 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),Z6028,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2768,Z6808,Z2768,Z2768⟩,⟨Z3589,(R Z7632 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R Z7791 u116 116),(R u65 Z127 65)⟩,⟨(R Z1074 u81 81),(R (R Z5456 u32 32) u96 96),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2089,(R Z6286 u118 118),Z2089,Z2089⟩,⟨(R u63 Z3037 63),(R Z6983 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4552 u32 32) u96 96),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1304,Z5698,Z1304,Z1304⟩,⟨Z2347,Z6544,Z2347,Z2347⟩,⟨Z3216,(R Z7135 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z622 15),Z4898,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,Z5865,Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R Z7442 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z788 79),(R Z5240 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R Z6062 u70 70),Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6831,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3654,Z7659,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3882,(R Z7842 u118 118),(R u76 Z184 76)⟩,⟨(R u24 Z1136 24),(R (R Z5514 u90 90) u106 106),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2134 u106 106),Z6348,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u44 44),(R (R Z7019 u70 70) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4788 u32 32) u96 96),Z455,Z455⟩,⟨Z1369,(R (R Z5739 u32 32) u96 96),Z1369,Z1369⟩,⟨(R Z2374 u38 38),Z6575,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3241 63),(R Z7171 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,(R (R Z5091 u32 32) u96 96),Z690,Z690⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5955 u70 70),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z7486 u116 116) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z934,(R Z5295 u106 106),Z934,Z934⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z6098 u70 70),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6849,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3703,Z7690,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7733,(R u65 Z25 65)⟩,⟨(R u24 Z977 24),Z5360,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2025,Z6144,Z2025,Z2025⟩,⟨Z2966,(R Z6890 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z300,(R (R (R Z4377 u32 32) u90 90) u96 96),Z300,Z300⟩,⟨(R u24 Z1201 24),(R Z5581 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2223 108),Z6456,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3140 63),Z7097,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4842 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1440 76),Z5824,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7355,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),Z5168,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z6007,Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z6771,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3560,Z7596,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,Z7758,(R u65 Z70 65)⟩,⟨Z1046,Z5414,Z1046,Z1046⟩,⟨(R u102 Z2058 102),Z6248,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3012 u106 106),(R Z6945 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4531 u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5655 u32 32) u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2327,(R Z6522 u116 116),Z2327,Z2327⟩,⟨Z3195,Z7120,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z605 76),(R Z4883 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1491,(R Z5848 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6664 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,Z7417,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z750 79),Z5207,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1821 36),(R Z6038 u70 70),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2778 u38 38),(R Z6815 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3596,(R Z7641 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3862,(R Z7796 u118 118),Z139⟩,⟨(R u24 Z1079 24),(R (R Z5460 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2104,Z6298,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4681,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R (R Z5726 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2352,Z6555,Z2352,Z2352⟩,⟨(R Z3225 u118 118),Z7144,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5059 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,Z5870,Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R Z6708 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,Z7446,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5260 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z6068 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6836 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3666,Z7672,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3930 u32 32) u96 96),(R (R Z7852 u116 116) u118 118),(R u1 Z201 1)⟩,⟨Z1171,(R Z5520 u90 90),Z1171,Z1171⟩,⟨Z2143,Z6412,Z2143,Z2143⟩,⟨(R Z3096 u44 44),(R Z7026 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z476,Z4797,Z476,Z476⟩,⟨Z1383,(R (R Z5743 u32 32) u96 96),Z1383,Z1383⟩,⟨(R u102 Z2382 102),Z6587,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),(R Z7329 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R Z5112 u90 90),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5966,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6735,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,Z7568,Z3506,Z3506⟩⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨Z2912,Z6855,Z2912,Z2912⟩,⟨Z3713,(R Z7695 u118 118),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,(R Z7709 u116 116),(R u1 Z7 1)⟩,⟨Z951,(R (R Z5316 u32 32) u96 96),Z951,Z951⟩,⟨Z2004,Z6122,Z2004,Z2004⟩,⟨(R u113 Z2940 113),Z6868,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4211 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5534 u32 32) u90 90) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,Z6436,Z2154,Z2154⟩,⟨(R u108 Z3113 108),(R (R Z7036 u70 70) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1393,(R (R Z5748 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2390,(R Z6595 u118 118),Z2390,Z2390⟩,⟨(R u127 Z3253 127),Z7336,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z713,Z5134,Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5982,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2655 36),Z6741,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3524,Z7578,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7739 u118 118),Z35⟩,⟨(R u24 Z988 24),(R (R Z5369 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u36 Z2035 36),(R Z6158 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2978,(R (R Z6899 u70 70) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4425 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R (R Z5601 u32 32) u96 96) u106 106),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6483 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3162 127),Z7108,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1466,Z5832,Z1466,Z1466⟩,⟨Z2478,Z6639,Z2478,Z2478⟩,⟨(R u63 Z3270 63),(R Z7367 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),Z5178,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R Z6018 u116 116),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6777 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R Z7616 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R Z7767 u116 116),(R u1 Z103 1)⟩,⟨Z1057,(R (R Z5424 u90 90) u106 106),Z1057,Z1057⟩,⟨(R u102 Z2070 102),Z6260,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6972 u70 70),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z386,(R (R Z4540 u32 32) u96 96),Z386,Z386⟩,⟨Z1291,(R (R Z5660 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2338,Z6534,Z2338,Z2338⟩,⟨Z3201,(R Z7126 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4889,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1497,Z5854,Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R Z6691 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7428,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),Z5219,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1830 36),(R Z6050 u70 70),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2815 63),Z6820,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,Z7648,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3874,(R Z7827 u116 116),(R u36 Z160 36)⟩,⟨(R u24 Z1092 24),Z5486,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2121,Z6311,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4768,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1343,Z1343⟩,⟨Z2361,(R Z6562 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3232 63),Z7157,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5067,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1535,Z5903,Z1535,Z1535⟩,⟨(R Z2567 u18 18),(R Z6719 u70 70),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3420,(R Z7458 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z5265 u32 32) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1901 102),(R Z6087 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2872 24),Z6841,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3683,(R Z7682 u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R Z7720 u116 116),(R u1 Z15 1)⟩,⟨(R Z965 u81 81),(R (R Z5333 u90 90) u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2010,Z6131,Z2010,Z2010⟩,⟨(R u113 Z2952 113),(R Z6878 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,Z4243,Z258,Z258⟩,⟨(R u24 Z1186 24),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2159 u44 44),(R Z6442 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3125 63),(R Z7065 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4823 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1403,(R (R Z5752 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6603,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7343,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,(R (R Z5142 u32 32) u96 96),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z6746 u118 118),Z2665,Z2665⟩,⟨Z3542,(R Z7586 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7750,(R u1 Z40 1)⟩,⟨(R u82 Z998 82),Z5393,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2039,(R Z6164 u118 118),Z2039,Z2039⟩,⟨Z2984,(R Z6925 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4471 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1259,(R (R Z5605 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2300,Z6494,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z7112,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4856 u32 32) u96 96),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1473,(R Z5838 u106 106),Z1473,Z1473⟩,⟨(R u108 Z2493 108),(R Z6644 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3293 127),Z7382,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5187,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,(R Z6023 u118 118),Z1810,Z1810⟩,⟨Z2755,(R Z6790 u116 116),Z2755,Z2755⟩,⟨Z3579,Z7629,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R Z7779 u116 116),(R u65 Z117 65)⟩,⟨(R Z1070 u81 81),Z5440,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2081 u100 100),Z6280,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3024 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4548 u32 32) u96 96),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1298,Z5682,Z1298,Z1298⟩,⟨Z2343,Z6539,Z2343,Z2343⟩,⟨Z3210,Z7131,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z619 15),Z4894,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1506,Z5859,Z1506,Z1506⟩,⟨(R u113 Z2532 113),Z6699,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z7434,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),(R Z5229 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6058 u70 70),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u127 Z2837 127),Z6828,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3641,Z7653,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3879,(R Z7837 u116 116),(R u76 Z178 76)⟩,⟨Z1129,Z5500,Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R Z6338 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3080,(R (R Z7007 u70 70) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),Z4781,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1363,Z1363⟩,⟨(R Z2370 u38 38),Z6567,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),(R Z7167 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z676,Z5084,Z676,Z676⟩,⟨(R (R Z1548 u90 90) u96 96),Z5939,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2594,(R Z6724 u70 70),Z2594,Z2594⟩,⟨Z3458,(R Z7472 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5288,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1952 102),(R (R Z6092 u70 70) u116 116),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2880,(R Z6846 u118 118),Z2880,Z2880⟩,⟨Z3694,(R Z7687 u118 118),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R (R Z7730 u116 116) u118 118),(R u65 Z21 65)⟩,⟨Z970,Z5348,Z970,Z970⟩,⟨Z2019,Z6139,Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6882 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4325 u32 32) u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1194 24),(R Z5562 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2214 u44 44),Z6452,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3136 63),Z7081,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4835,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1428 76),(R Z5820 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6616,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7351 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5146 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1726 36),Z5996,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2700,Z6767,Z2700,Z2700⟩,⟨Z3550,Z7591,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3799,Z7755,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5405,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u36 Z2049 36),Z6242,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2990,(R Z6935 u70 70),Z2990,Z2990⟩⟩,⟨⟨Z349,(R (R (R Z4527 u32 32) u96 96) u106 106),Z349,Z349⟩,⟨Z1277,(R Z5636 u106 106),Z1277,Z1277⟩,⟨Z2318,Z6507,Z2318,Z2318⟩,⟨Z3186,Z7117,Z3186,Z3186⟩⟩,⟨⟨(R u76 Z602 76),Z4879,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1481,(R Z5844 u106 106),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6659,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u96 96),(R (R Z7395 u116 116) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5197 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R Z6030 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2775,Z6809,Z2775,Z2775⟩,⟨Z3591,Z7633,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,Z7793,(R u65 Z128 65)⟩,⟨(R Z1075 u81 81),(R (R (R Z5457 u32 32) u96 96) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2090,Z6290,Z2090,Z2090⟩,⟨(R u127 Z3045 127),(R Z6984 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨Z1307,Z5699,Z1307,Z1307⟩,⟨Z2348,Z6546,Z2348,Z2348⟩,⟨Z3219,Z7136,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z634 15),Z4899,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5866,Z1510,Z1510⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6704 u116 116) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3375,Z7443,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5243,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1885,(R Z6063 u70 70),Z1885,Z1885⟩,⟨(R u127 Z2847 127),Z6832,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3656,Z7667,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3883,(R (R Z7849 u116 116) u118 118),(R Z190 u100 100)⟩,⟨Z1155,(R Z5515 u90 90),Z1155,Z1155⟩,⟨Z2135,Z6404,Z2135,Z2135⟩,⟨Z3093,(R (R Z7020 u70 70) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z459,Z4793,Z459,Z459⟩,⟨Z1371,(R (R Z5740 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u102 Z2376 102),Z6576,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3242 63),(R Z7172 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,Z5099,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5956 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2619,(R Z6730 u70 70),Z2619,Z2619⟩,⟨Z3500,(R Z7487 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z935,(R Z5296 u106 106),Z935,Z935⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z6099 u70 70),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6852,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3704,Z7691,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,Z7734,(R u65 Z27 65)⟩,⟨Z978,(R (R Z5365 u32 32) u96 96),Z978,Z978⟩,⟨Z2027,Z6147,Z2027,Z2027⟩,⟨Z2969,(R Z6891 u70 70),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5583 u90 90),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R u108 Z2224 108),Z6460,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3151 127),Z7100,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4843,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5825,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2454,(R Z6623 u118 118),Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z7356,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z5169,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),Z6008,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2717 49),Z6772,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3563,(R Z7602 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3816,(R Z7763 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1048,Z5415,Z1048,Z1048⟩,⟨(R u102 Z2059 102),Z6250,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3013 u90 90),(R Z6959 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z366,(R (R Z4532 u32 32) u96 96),Z366,Z366⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5656 u32 32) u96 96) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2328,(R Z6524 u116 116),Z2328,Z2328⟩,⟨Z3196,Z7121,Z3196,Z3196⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4885 u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1492,(R Z5849 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2519 49),(R Z6667 u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3320,Z7422,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z5208 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1822 36),(R Z6039 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2779 u38 38),(R Z6816 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3604,Z7642,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R (R Z7815 u116 116) u118 118),Z141⟩,⟨(R u24 Z1080 24),(R (R Z5461 u32 32) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2105,Z6300,Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R Z6991 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4753,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1312 u18 18),(R (R Z5728 u32 32) u96 96),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2354,Z6556,Z2354,Z2354⟩,⟨Z3226,(R Z7149 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z648 79),Z5060,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1520,Z5872,Z1520,Z1520⟩,⟨(R u49 Z2544 49),(R Z6711 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z7447,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z6071 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z6837 u118 118),Z2855,Z2855⟩,⟨Z3668,Z7674,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3987,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1174,Z1174⟩,⟨Z2144,Z6416,Z2144,Z2144⟩,⟨(R Z3097 u44 44),(R (R Z7031 u70 70) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z478,Z4798,Z478,Z478⟩,⟨Z1388,(R (R Z5744 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u102 Z2383 102),Z6588,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),Z7331,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z703,(R Z5114 u90 90),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5968,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6736,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,Z7572,Z3510,Z3510⟩⟩,⟨⟨Z943,Z5307,Z943,Z943⟩,⟨Z1978,Z6112,Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R Z6860 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3716,Z7696,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35124 ok35124)
