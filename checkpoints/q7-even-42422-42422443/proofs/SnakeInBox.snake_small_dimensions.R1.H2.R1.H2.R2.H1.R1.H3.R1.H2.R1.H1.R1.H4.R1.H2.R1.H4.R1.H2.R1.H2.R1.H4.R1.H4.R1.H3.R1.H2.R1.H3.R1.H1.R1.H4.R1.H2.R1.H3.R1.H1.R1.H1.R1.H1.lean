import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 113262180548666) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 7231952413996934955016) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224480056519836713138) (lf 909830486070214716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 102265520816186) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 138555109113976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076821) (lf 1044912086343942156) (lf 51133264076821) (lf 51133264076821)) (lf 16980599019)) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 14966669354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053652125) (lf 101166478721066) (lf 139103053652125) (lf 139103053652125)) (lf 17249018049)) (node (node (lf 85837127537679366701088780) (lf 13825065000) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026932878448541828) (lf 107758515585092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196222757368004648) (lf 127558113624156) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3547567))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 101164465455116) (lf 7449731143) (lf 7449731143)) (node (lf 1135043461982863588) (lf 8117513256112264724548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42332338626565) (lf 13691543628) (lf 42332338626565) (lf 42332338626565)) (node (lf 11363716797751741530132) (lf 122604674023432) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038389123694614) (lf 115458653700116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 114852565098911132447113276)) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 11658900736126696718364) (lf 13557555274) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942187) (lf 127555295051826) (lf 942187) (lf 942187)) (lf 3178765)) (node (node (lf 121508719730829) (lf 112161863598126) (lf 121508719730829) (lf 121508719730829)) (node (lf 15637995717) (lf 1004418179181199434) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 1098969576328855590) (lf 16040943787) (lf 16040943787)) (lf 3293515))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 12617859212) (lf 131955086458956) (lf 12617859212) (lf 12617859212)) (node (lf 184723188580368) (lf 7231952416195958210572) (lf 184723188580368) (lf 184723188580368)) (node (lf 16577781943) (lf 1098993765584666706) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 76972190007308) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961290) (lf 9002839851673342902292) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056887)) (node (node (lf 12416376981) (lf 1116978477548601372) (lf 12416376981) (lf 12416376981)) (node (lf 1581247) (lf 1826924) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 115461338054716) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 1564833) (lf 1135012667535654964) (lf 1564833) (lf 1564833)) (node (lf 120410416455883) (lf 1099000918718709842) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 882806687940509752) (lf 7449927727) (lf 7449927727)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 112161125400628) (lf 13356032135) (lf 13356032135)) (node (lf 1974447) (lf 1080981565829988436) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 7453367388276404027404) (lf 981902380672499858) (lf 981902380672499858)) (lf 141303956283577)) (node (node (lf 18143082815497) (lf 8043618164838932889616) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023593) (lf 1004413777510744084) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 1098959680724205588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 10537361555) (lf 138546787024936) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 1004410480989077554) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 13288439878) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 1319069) (lf 864791189650931766) (lf 1319069) (lf 1319069)) (node (lf 5167996997) (lf 630578720528236552) (lf 5167996997) (lf 5167996997)) (node (lf 16175194345) (lf 990893079266000952) (lf 16175194345) (lf 16175194345)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 1035927981531652258) (lf 117660227125306) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793849541) (lf 9002956938666584981512) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867109) (lf 990895278289256508) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403029131) (lf 1135009371618508858) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 105015977697340) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045637) (lf 990868891083964428) (lf 64327672045637) (lf 64327672045637)) (lf 16846315707)) (node (node (lf 14161240211) (lf 85765396955164) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 12819300408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763637916) (lf 11409227818) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3187075)) (node (node (lf 103914386186389) (lf 138546787287080) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854511682) (lf 1044942872669577284) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016103) (lf 16375513196) (lf 16712016103) (lf 16712016103)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 89619861766160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 113263388508236) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717199) (lf 111060070252556) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555110105316) (lf 107759388000324) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731940491) (lf 1080977167783411747) (lf 9731940491) (lf 9731940491)) (node (lf 31339772796951) (lf 666609717040283660) (lf 31339772796951) (lf 31339772796951)) (node (lf 999917328870719638) (lf 9932996628) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105067049149)) (node (node (lf 3691175943) (lf 8855274910680699322396) (lf 3691175943) (lf 3691175943)) (node (lf 12685107357) (lf 14093639762) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 107764488110136) (lf 1925349) (lf 1925349)) (lf 3490065)) (node (node (lf 8117414157133615939724) (lf 119858445107246) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15570878660) (lf 1004423676739420234) (lf 15570878660) (lf 15570878660)) (node (lf 1126030764498567338) (lf 8117414162626811232298) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211601))) (node (node (node (lf 2617319431) (lf 119857706909736) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 13825114190) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 828739303156154380) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077785) (lf 127550597431384) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956875) (lf 702640710196887568) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 76973062479884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 9002857866071852417044) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007711)) (node (node (lf 12416360585) (lf 131951865233436) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 882796792805621798) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 12617351228) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 1564827) (lf 1135019264605519924) (lf 1564827) (lf 1564827)) (node (lf 120410282221707) (lf 7248535640) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 8117459206319666413624) (lf 16175194319) (lf 16175194319)) (lf 3277145))) (node (node (node (lf 22541129293829) (lf 131952334995508) (lf 22541129293829) (lf 22541129293829)) (node (lf 131954281660560) (lf 16643981396) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076883) (lf 882782500026875916) (lf 51133264076883) (lf 51133264076883)) (lf 9445854497302812360888)) (node (node (lf 9731956877) (lf 112159850332176) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 122605479329812) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 101166210285606) (lf 51133398294557) (lf 51133398294557)) (lf 9445859000902036996286)) (node (node (lf 12550627475) (lf 12214255656) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1004410481391730744) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 127556905664586) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 1581217) (lf 9150503894947532996662) (lf 1581217) (lf 1581217)) (node (lf 51132458688581) (lf 97865662087176) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679251) (lf 990893080339775544) (lf 7852679251) (lf 7852679251)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 112163071557696) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027460) (lf 7231790286609372577804) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528305913909) (lf 9003056046445689634876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 12818907144) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 91269397528596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9298289549712696230074)) (node (node (lf 46732801122323) (lf 10469310492) (lf 46732801122323) (lf 46732801122323)) (node (lf 68723839311931) (lf 12819333180) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 101167015591986) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 88521223348365) (lf 16643981352) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430101703) (lf 1004413780866187334) (lf 14430101703) (lf 14430101703)) (node (lf 16712081641) (lf 801732000385220646) (lf 16712081641) (lf 16712081641)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 10939924496) (lf 4630585349) (lf 4630585349)) (node (lf 15772115115) (lf 13690896460) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998050958) (lf 127552744914956) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 1098986069003436100) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940485) (lf 1597524) (lf 9731940485) (lf 9731940485)) (node (lf 93694038668630720082395158) (lf 1004393985764278284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 9002758786880050085908) (lf 66526426882133) (lf 66526426882133)) (lf 139104664395965)) (node (node (lf 1499287) (lf 864776895999770652) (lf 1499287) (lf 1499287)) (node (lf 16980123837) (lf 1826904) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 12348751928) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 221207) (lf 864791188308672564) (lf 221207) (lf 221207)) (node (lf 15570878600) (lf 1099000918181838922) (lf 15570878600) (lf 15570878600)) (node (lf 13429734148749317144652) (lf 7748479288848530505784) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342673))) (node (node (node (lf 9597689991) (lf 1597480) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 119860592590926) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 9002839847275296391180) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943320) (lf 1099005860212736104) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892706443) (lf 79170474672144) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813353) (lf 14966489108) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 8117450179329202356244) (lf 138003542139083) (lf 138003542139083)) (lf 2105583)) (node (node (lf 101165808402580) (lf 9298275991627431346204) (lf 101165808402580) (lf 101165808402580)) (node (lf 11806492703664705601568) (lf 122606687289382) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 13154058308) (lf 15638241477) (lf 15638241477)) (lf 3309867)) (node (node (lf 1826967) (lf 131948912214068) (lf 1826967) (lf 1826967)) (node (lf 129206509461643) (lf 120953527591004) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 8560199078488010473528) (lf 16040911055) (lf 16040911055)) (lf 3473755))) (node (node (node (lf 1188972292932182022) (lf 981884785264377910) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 63225878454323) (lf 131955757547606) (lf 63225878454323) (lf 63225878454323)) (node (lf 51132995625029) (lf 7748542315054057996300) (lf 51132995625029) (lf 51132995625029)) (lf 1153058410180968632)) (node (node (lf 1204243) (lf 113259361976336) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 81371108990996) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556749) (lf 111061815083046) (lf 68725718556749) (lf 68725718556749)) (lf 8658067521)) (node (node (lf 14698373275) (lf 918839882200645672) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 882808887433527356) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 120960372670546) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522875)) (node (node (lf 1368227) (lf 119858981978166) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 108860778528776) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846332147) (lf 7453367414664683094076) (lf 16846332147) (lf 16846332147)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 1333096278779019272) (lf 12885590080) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 990904631520952460) (lf 666609717912698892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676543674628493180980) (lf 8117477227315245695044) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7453250302387237781643) (lf 1080971125838446656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 1004413776705437704) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254343) (lf 103364025614356) (lf 65426915254343) (lf 65426915254343)) (lf 68727329366077)) (node (node (lf 10182981046450943836164) (lf 918820090991247388) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221977629) (lf 13154115652) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 111062620389426) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 121508719763613) (lf 11677368366) (lf 121508719763613) (lf 121508719763613)) (node (lf 14430036103) (lf 990900776048754758) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 846767996659007526) (lf 7315742795) (lf 7315742795)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 89620667072540) (lf 9463472261) (lf 9463472261)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 5302231057) (lf 6789203536828359393292) (lf 5302231057) (lf 5302231057)) (node (lf 16712130743) (lf 1044946171472969802) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093893) (lf 14631329882) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957911) (lf 1004411577950584844) (lf 101717107957911) (lf 101717107957911)) (node (lf 189124053770326) (lf 801722104780570644) (lf 189124053770326) (lf 189124053770326)) (lf 1153060609606779068)) (node (node (lf 12282159239) (lf 113260167282716) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 15570108511) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 134152767569976) (lf 1925283) (lf 1925283)) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 1135009369000722484) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 1004423677276291154) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 846777892263657528) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 13087653934) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 138552290541646) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 846753701665669132) (lf 120410953375891) (lf 120410953375891)) (lf 136905775554793)) (node (node (lf 7600842263877932630150) (lf 79170474770448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 1004410478975811604) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 945837291514511380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 1269787) (lf 105557411659816) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 122606687453222) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 134153572876356) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 1318945) (lf 16107044916) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 127550597431391) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 8117513249515194957880) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 1122437) (lf 1116992774085738550) (lf 1122437) (lf 1122437)) (node (lf 133602945163411) (lf 136354072559706) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 9002920912068589207564) (lf 46734814781461) (lf 46734814781461)) (lf 8255332443)) (node (node (lf 5570453523) (lf 1116971880478834704) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393243) (lf 11140849702) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788973043788) (lf 127554489745446) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 17249050873)) (node (node (lf 51129237020685) (lf 112155823800360) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 909834883244310596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738601) (lf 14764703832) (lf 66527500738601) (lf 66527500738601)) (lf 3408193)) (node (node (lf 30239724216359) (lf 864793388674187322) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167947789) (lf 127552476479496) (lf 5167947789) (lf 5167947789)) (node (lf 16577880243) (lf 882808888305942588) (lf 16577880243) (lf 16577880243)) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 12482936890) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 828737104132898824) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007157) (lf 945859281747066940) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 12483584058) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 9298276037806919712880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610181) (lf 76973062422540) (lf 64327403610181) (lf 64327403610181)) (lf 16980599003)) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 12819251250) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944780) (lf 103365502009386) (lf 138553297944780) (lf 138553297944780)) (lf 17248952513)) (node (node (lf 85837127663781805736280084) (lf 117653516222504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 122608700555332) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 134155183489116) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178821))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 32438747488267) (lf 136352327729216) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644899552838074382) (lf 103363488743436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138555110105330) (lf 945863681135755332) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 42333143965709) (lf 13691805772) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950966136852) (lf 990866691188293640) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804116164807) (lf 9932832788) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792886373586534460)) (node (node (lf 85771907383428) (lf 7527109337371195686940) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 13556768842) (lf 12953559227) (lf 12953559227)) (node (lf 942115) (lf 11946262578) (lf 942115) (lf 942115)) (lf 3293453)) (node (node (lf 6936696433977169445004) (lf 113261375242286) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277897) (lf 111057050468426) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 9003001991155533185062) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 184725470298128) (lf 7305739392490930634764) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577650871) (lf 9003002015344788996178) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 16912769148) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 122604942458892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104575551798932480008470554) (lf 7231970434992514236436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056879)) (node (node (lf 12416376969) (lf 1134992876326518812) (lf 12416376969) (lf 12416376969)) (node (lf 1564859) (lf 16376127604) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 12617187388) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 1826977) (lf 112155823800372) (lf 1826977) (lf 1826977)) (node (lf 129206509478091) (lf 120952655151192) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 8117450199120411656248) (lf 7449731119) (lf 7449731119)) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 113260637044788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581201) (lf 14630469716) (lf 1581201) (lf 1581201)) (node (lf 1089988771729391762) (lf 7748515293456293724172) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 136905641238713)) (node (node (lf 1140957193) (lf 864770298930003984) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 945837291984273428) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 9003001981259928535060) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 10537361547) (lf 864791188308672552) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 122607492595762) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 134153707094086) (lf 15638257863) (lf 15638257863)) (lf 3408183)) (node (node (lf 10805813393) (lf 105565330604086) (lf 10805813393) (lf 10805813393)) (node (lf 6241755211) (lf 81372987424776) (lf 6241755211) (lf 6241755211)) (node (lf 17248952553) (lf 101162318233656) (lf 17248952553) (lf 17248952553)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 119859250413626) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 74774039166984) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867093) (lf 1044938474623008828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 927848738507571264) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 107764958093380) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 9003001976861882023948) (lf 51132995510293) (lf 51132995510293)) (lf 16846250203)) (node (node (lf 14161436819) (lf 837755296490520604) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 12348809272) (lf 1548349) (lf 1548349)) (node (lf 138553297830044) (lf 127554758180906) (lf 138553297830044) (lf 138553297830044)) (lf 3195139)) (node (node (lf 121506572230805) (lf 14362001448) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 107759388057668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 6936777503711955402790) (lf 136905372803301) (lf 136905372803301)) (lf 3293509))) (node (node (node (lf 1089541) (lf 819744752043212816) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 8855365009061525962828) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 115458116829196) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 1098986069003272260) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 1080977171206242382) (lf 10537246859) (lf 10537246859)) (node (lf 65424767508531) (lf 12818939916) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951382) (lf 134150351650836) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719069)) (node (node (lf 5838921751) (lf 9150422815860589019164) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 14966997074) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 108863999754296) (lf 1990885) (lf 1990885)) (lf 3227925)) (node (node (lf 8117414155484147122316) (lf 131953073193006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13289160840) (lf 1044946171204460618) (lf 13289160840) (lf 13289160840)) (node (lf 68727060930637) (lf 9003001993354556440618) (lf 68727060930637) (lf 68727060930637)) (lf 3244369))) (node (node (node (lf 4764803079) (lf 327715) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 1080977167783460942) (lf 11745452199) (lf 11745452199)) (node (lf 63227623530515) (lf 8117396131735627300876) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306077753) (lf 134148204101720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 85771570872336) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 122604942622732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 7453367392674450538516) (lf 121510733439179) (lf 121510733439179)) (lf 115457138689183988937637950)) (node (node (lf 12416458889) (lf 136349911810076) (lf 12416458889) (lf 12416458889)) (node (lf 11806208975238779568160) (lf 1004413778718703654) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 134153036005436) (lf 7315693637) (lf 7315693637)) (lf 3375401)) (node (node (lf 1826971) (lf 113255335444532) (lf 1826971) (lf 1826971)) (node (lf 129206375243915) (lf 14966161496) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194287) (lf 891813888537444408) (lf 16175194287) (lf 16175194287)) (lf 3359067))) (node (node (node (lf 1188959098322862084) (lf 138549404860468) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 16912449620) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 9002893890470824935436) (lf 48933972369477) (lf 48933972369477)) (lf 1153058410315284664)) (node (node (lf 9731940489) (lf 927820693713305616) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 990873288258060308) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605901) (lf 103365233573926) (lf 68725718605901) (lf 68725718605901)) (lf 2105473)) (node (node (lf 14698111123) (lf 1116992771199516712) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1004418177973239864) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 13556875338) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 319523) (lf 12214501430) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 101164197019656) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 9003002001051137835064) (lf 7852679219) (lf 7852679219)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 9150503900445091135552) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 7453151215494289850380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727329169461) (lf 7453376426261984362564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476885643) (lf 12885450816) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 9127583752) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 93468420816916) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 46732801187861) (lf 1134992876326158364) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504349) (lf 12617244732) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 103366038880306) (lf 778319) (lf 778319)) (lf 3318163)) (node (node (lf 103914654638229) (lf 16912449576) (lf 103914654638229) (lf 103914654638229)) (node (lf 15503843527) (lf 1004418178912763974) (lf 15503843527) (lf 15503843527)) (node (lf 1117024664621465828) (lf 9002812839971183280166) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 13087408144) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 1080976068271833164) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998018190) (lf 9396125708) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 909835983628353606) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537279629) (lf 14362632278) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407855638) (lf 846753702135431180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486510676) (lf 7231925398996240449556) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1153060609606975708)) (node (node (lf 1761431) (lf 105563585773596) (lf 1761431) (lf 1761431)) (node (lf 139101174472861) (lf 14765514844) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 120958627840056) (lf 1892547) (lf 1892547)) (lf 3375389)) (node (node (lf 221199) (lf 12214255668) (lf 221199) (lf 221199)) (node (lf 15570862216) (lf 115455096979538) (lf 15570862216) (lf 15570862216)) (node (lf 13429788193594314408012) (lf 846777890921480248) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3162451))) (node (node (node (lf 10134560903) (lf 131952334995496) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 8855419053356566134862) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 7231970430594467725324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 113643749955258445950943288)) (node (node (lf 11745222791) (lf 9664004112) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 1004393986301149204) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 882786898073387028) (lf 121510733373595) (lf 121510733373595)) (lf 2105567)) (node (node (lf 101165137297544) (lf 11677319208) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806492703664705568800) (lf 1004423674323501094) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 120959433146436) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 1564815) (lf 138546787287092) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 122610311331932) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 909828287046959160) (lf 16040911023) (lf 16040911023)) (lf 3490139))) (node (node (node (lf 1188972292932182020) (lf 12215148598) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 92487031301390908245950482) (lf 136353804124246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045651) (lf 909804096448970764) (lf 64327672045651) (lf 64327672045651)) (lf 2056315)) (node (node (lf 3422724115) (lf 9150512881256066826256) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 122605479493652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 115459861659686) (lf 51132995575837) (lf 51132995575837)) (lf 8658034801)) (node (node (lf 8043618171440365453450) (lf 12885426216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565911115702338) (lf 1044938474623066172) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 127557442535506) (lf 1908841) (lf 1908841)) (lf 3244349)) (node (node (lf 1400995) (lf 131953610063926) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 115457848393736) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 7748515319844572790844) (lf 16443662547) (lf 16443662547)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 1333122668064743462) (lf 1135012667535818816) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120960037978252) (lf 9002677717688710758412) (lf 120960037978252) (lf 120960037978252)) (node (lf 139104933028083) (lf 909834884116725828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608782356) (lf 945830694914506760) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65426781003799) (lf 107762072190996) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658419804)) (node (node (lf 10182981059645083369476) (lf 85767544537116) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311925) (lf 14966882372) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 115460666966066) (lf 876645) (lf 876645)) (lf 3260681)) (node (node (lf 103914386137229) (lf 9150404811357684154414) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 1004423676470984774) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 9002857875967457067046) (lf 7315742763) (lf 7315742763)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 819744752848519196) (lf 10000343173) (lf 10000343173)) (node (lf 1400973) (lf 8855401037858544992332) (lf 1400973) (lf 1400973)) (node (lf 7583948817) (lf 7231925394598193938444) (lf 7583948817) (lf 7583948817)) (node (lf 16577880279) (lf 1098989367538319434) (lf 16577880279) (lf 16577880279))) (node (node (lf 13758472325) (lf 16107462768) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669491) (lf 1004413776973873164) (lf 135802102669491) (lf 135802102669491)) (node (lf 189124053770324) (lf 7231952420594004721684) (lf 189124053770324) (lf 189124053770324)) (lf 1139548161054572732)) (node (node (lf 14429642887) (lf 9298086840443081441308) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 15571083368) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 107764756545596) (lf 1990851) (lf 1990851)) (lf 3522845)) (node (node (lf 1319067) (lf 918839882200645684) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 1044950569250971730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 9002857885863061717048) (lf 7584211023) (lf 7584211023)) (lf 3342675))) (node (node (node (lf 13355835527) (lf 100066497314868) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 9150666037728258162766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 846753703007846412) (lf 133605092909203) (lf 133605092909203)) (lf 136905775554745)) (node (node (lf 1187857) (lf 9664102416) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 891794096455729172) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 8117513229723985657876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415)) (node (node (lf 3959660571) (lf 112155286732840) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 1004410480452206634) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 111063962566726) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 2214830097) (lf 16643981364) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 134155384815724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211053) (lf 8560235107285029503032) (lf 7584211053) (lf 7584211053)) (lf 3514795))) (node (node (node (lf 1187977) (lf 1135007172595253302) (lf 1187977) (lf 1187977)) (node (lf 133603213598867) (lf 138553095848026) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 945832894810177548) (lf 64327135158293) (lf 64327135158293)) (lf 8255266907)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 14966636582) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 11140956198) (lf 139103053766861) (lf 139103053766861)) (lf 17249050865)) (node (node (lf 51131384569877) (lf 13690830888) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 1004413780731969604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 15570108504) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 88859811084653856798556166) (lf 8043645209526441345082) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628109) (lf 9127690248) (lf 7315628109) (lf 7315628109)) (node (lf 16846315731) (lf 9002893916859104002108) (lf 16846315731) (lf 16846315731)) (lf 3309941))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 127005338427527) (lf 1116994970223018042) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 828737105475076104) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867123) (lf 8117513251714218213436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 13087752250) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 105013293342740) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 1098955282677694476) (lf 48933972254741) (lf 48933972254741)) (lf 16980598971)) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 11946156082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510666272924) (lf 107763548586026) (lf 121510666272924) (lf 121510666272924)) (lf 1157563659344281792)) (node (node (lf 85837127663781805736280076) (lf 688168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 990899676537126980) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 15570141288) (lf 136905372803303) (lf 136905372803303)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 138551351017536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 107761535320076) (lf 131405532717255) (lf 131405532717255)) (node (lf 136355885498596) (lf 9002956971651933814852) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9887797105876965343236) (lf 13825761358) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 1004423672310235144) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 120956211920916) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245789)) (node (node (lf 1237015) (lf 837755298235498524) (lf 1237015) (lf 1237015)) (node (lf 106115557187741) (lf 14966931530) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 134152364916786) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 11677630510) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15637995657) (lf 122609103208522) (lf 15637995657) (lf 15637995657)) (node (lf 16846250155) (lf 7453313361573549899818) (lf 16846250155) (lf 16846250155)) (lf 3490127))) (node (node (node (lf 882786900221427845) (lf 1134996726765027356) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11142112669538808283150) (lf 138552156323916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 184725470281744) (lf 7453313345080875483148) (lf 184725470281744) (lf 184725470281744)) (node (lf 9150697582724241866934) (lf 1044956066809086040) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301739535) (lf 16913031292) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 990868890211549196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 7748479269057321205780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056863)) (node (node (lf 10805747849) (lf 117658213859356) (lf 10805747849) (lf 10805747849)) (node (lf 1564855) (lf 16375513183) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 120958896275516) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 1269911) (lf 981896874993221684) (lf 1269911) (lf 1269911)) (node (lf 113813212455051) (lf 122610311200856) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 882806689282687032) (lf 16175194347) (lf 16175194347)) (lf 3178841))) (node (node (node (lf 1122313) (lf 117658683621428) (lf 1122313) (lf 1122313)) (node (lf 1974465) (lf 1117012562409111636) (lf 1974465) (lf 1974465)) (node (lf 1089990970752647314) (lf 882782498684698636) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141303956185273)) (node (node (lf 2214731789) (lf 105562780467216) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184567) (lf 1004418175557320724) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398294605) (lf 93469628776486) (lf 51133398294605) (lf 51133398294605)) (lf 1958111)) (node (node (lf 12550643867) (lf 918834384642424872) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 1044932977064927282) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 115462277578826) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 12953329821) (lf 9150449851752004452406) (lf 12953329821) (lf 12953329821)) (node (lf 7315497035) (lf 7453151213295266594824) (lf 7315497035) (lf 7315497035)) (node (lf 140753663541480) (lf 1098979471933505592) (lf 140753663541480) (lf 140753663541480)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 8855419042361449857082) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 81373255860236) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867061) (lf 1098981670956761148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624254603) (lf 105564055699520) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 12818677855) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 9003056020057410568204) (lf 64327672045589) (lf 64327672045589)) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 864776894657396764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026805) (lf 14966784056) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 11409391658) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 121506572230797) (lf 14630469672) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 122608700719172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 7231925408891845099558) (lf 16175145189) (lf 16175145189)) (lf 3342661))) (node (node (node (lf 872488965) (lf 837759150552727568) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 963882476215369804) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770998051014) (lf 9395961868) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 990899677409542212) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093899) (lf 1117005968225271886) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 9396019212) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 7231871355800711905300) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719037)) (node (node (lf 1237139) (lf 9297996768450533867548) (lf 1237139) (lf 1237139)) (node (lf 139100906021021) (lf 1564760) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 111063023042616) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 138550143057966) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127556637982856) (lf 111057922941002) (lf 127556637982856) (lf 127556637982856)) (node (lf 110016824881924623630630988) (lf 6936804531906789441586) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3260753))) (node (node (node (lf 2617368583) (lf 1335336) (lf 2617368583) (lf 2617368583)) (node (lf 11745452175) (lf 117661569302606) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 8560117989505461846028) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305946681) (lf 9003056064037875679324) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892722831) (lf 8855139796094808195088) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 12819005460) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 7748515297854340235284) (lf 138003542139091) (lf 138003542139091)) (lf 2105595)) (node (node (lf 828750302433935496) (lf 138548935098396) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11806492703664705601592) (lf 1004418176765280294) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 111063828348996) (lf 7852564549) (lf 7852564549)) (lf 3424553)) (node (node (lf 1237135) (lf 13825065012) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 134155384815704) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 909828285704781880) (lf 16040943823) (lf 16040943823)) (lf 3391835))) (node (node (node (lf 9740061023700435124228) (lf 864791194952532022) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 1135043453861691476) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 7453376395475658784780) (lf 64327403610195) (lf 64327403610195)) (lf 1121531563521933496)) (node (node (lf 10805715085) (lf 7896134284241535614992) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 1004423673115541524) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 107763280150566) (lf 51133398229021) (lf 51133398229021)) (lf 8658067577)) (node (node (lf 12550627467) (lf 864793387331960872) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 105015709204536) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 134153975529546) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 352291) (lf 1116992771199762486) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 103363220307976) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 1044936275868319800) (lf 7718199347) (lf 7718199347)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 9298077853035035983936) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713499443340) (lf 7748299120674179547148) (lf 112713499443340) (lf 112713499443340)) (node (lf 112434676557187077582389332) (lf 891820485607211076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624369291) (lf 13087801408) (lf 13624369291) (lf 13624369291)) (node (lf 64325524332597) (lf 14966390792) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 97866467393556) (lf 48934106587207) (lf 48934106587207)) (lf 68727732084845)) (node (node (lf 46732801122309) (lf 783712102706954268) (lf 46732801122309) (lf 46732801122309)) (node (lf 68723570860085) (lf 14966816828) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 107764085456946) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 121506840682645) (lf 1135043453861691432) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165191) (lf 108858027212870) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 8117414160427787976742) (lf 1925227) (lf 1925227)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 1116982327450206224) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 1117004865827668044) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 134149814779916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 945866979670638666) (lf 16712130791) (lf 16712130791))) (node (node (lf 13758505101) (lf 14362894422) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407757334) (lf 882782499154460684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189121973370964) (lf 7453286327881157722132) (lf 189121973370964) (lf 189121973370964)) (lf 1153060609606975676)) (node (node (lf 12282159251) (lf 112160655638556) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 14764728412) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 127555697705016) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 778267) (lf 918836583665713204) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 122609640079442) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 8117414170323392626744) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195219))) (node (node (node (lf 11208302727) (lf 138549404860456) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 131955220676686) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 7453331359479384997900) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 113643749955258445950812216)) (node (node (lf 13892706439) (lf 95667175669776) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558569) (lf 846758100181942292) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 9002893894868871446548) (lf 138003407855819) (lf 138003407855819)) (lf 2105535)) (node (node (lf 101165808402568) (lf 100059182432296) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953559225) (lf 1044926379995160614) (lf 12953559225) (lf 12953559225)) (node (lf 134155989721284) (lf 127556503011396) (lf 134155989721284) (lf 134155989721284)) (lf 3440943)) (node (node (lf 1826959) (lf 14362001460) (lf 1826959) (lf 1826959)) (node (lf 8634058124478226456770) (lf 1098999263142838335) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 9002920936257845018680) (lf 16040714415) (lf 16040714415)) (lf 3539291))) (node (node (node (lf 9731907719) (lf 13087719478) (lf 9731907719) (lf 9731907719)) (node (lf 102816619585683) (lf 138552827412566) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 8117477196528920117260) (lf 51132995624981) (lf 51132995624981)) (lf 8389615707)) (node (node (lf 5570207763) (lf 963849490866536464) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648923) (lf 1099000914557960212) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 11140792358) (lf 68725718556701) (lf 68725718556701)) (lf 8658034753)) (node (node (lf 1286173) (lf 1116998268757737512) (lf 1286173) (lf 1286173)) (node (lf 11953868503918561476612) (lf 103361341546556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642343) (lf 14093746258) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (node (lf 6241755205) (lf 9127526408) (lf 6241755205) (lf 6241755205)) (node (lf 16443662515) (lf 882808886963765308) (lf 16443662515) (lf 16443662515)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378440712) (lf 117660629778496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 91268860657676) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 9002920942854914785348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 1135012670153392192) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716799950966136882) (lf 1004418174752014344) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215151174) (lf 108861583835156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 114852675792889672658288700)) (node (node (lf 83418980840616371454885892) (lf 10469408796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311901) (lf 13288333382) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 11946098738) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 121506572181645) (lf 102266258800686) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486173319) (lf 1044943972181205062) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 882796792335859750) (lf 7181262891) (lf 7181262891)) (lf 3195211))) (node (node (node (lf 13221568645) (lf 837759151358033948) (lf 13221568645) (lf 13221568645)) (node (lf 12684976269) (lf 119860458373196) (lf 12684976269) (lf 12684976269)) (node (lf 7583932433) (lf 7453286323483111211020) (lf 7583932433) (lf 7583932433)) (node (lf 16577880247) (lf 990907372917162066) (lf 16577880247) (lf 16577880247))) (node (node (lf 13758603405) (lf 16107724912) (lf 13758603405) (lf 13758603405)) (node (lf 101717107859607) (lf 945832893937762316) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 7748461254658811691028) (lf 1794139) (lf 1794139)) (lf 1153060609204125884)) (node (node (lf 14429905047) (lf 963856087936303132) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 1564780) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 108864268189756) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 1319063) (lf 105558753935412) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 115455969452114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 7453367412465659838520) (lf 7584210991) (lf 7584210991)) (lf 3375445))) (node (node (node (lf 11208417415) (lf 102265520603188) (lf 11208417415) (lf 11208417415)) (node (lf 1581231) (lf 981902372551442516) (lf 1581231) (lf 1581231)) (node (lf 133605361344659) (lf 9002857861673805905932) (lf 133605361344659) (lf 133605361344659)) (lf 136905775456441)) (node (node (lf 1140973581) (lf 1134986279256490000) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023605) (lf 1004411578487455764) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 9002956945263654748180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 6107144219) (lf 5637570600) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 122606955724842) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 13288276038) (lf 6912794663) (lf 6912794663)) (lf 3375413)) (node (node (lf 4362346525) (lf 16912449588) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 76974940848136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211049) (lf 945857084065988664) (lf 7584211049) (lf 7584211049)) (lf 3162467))) (node (node (node (lf 1138699) (lf 864793393975787578) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 136355548954736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133264076869) (lf 9002956940865608237068) (lf 51133264076869) (lf 51133264076869)) (lf 8255135803)) (node (node (lf 10403094675) (lf 8855401004873196158992) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 12819185706) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733389981) (lf 134151559610406) (lf 121510733389981) (lf 121510733389981)) (lf 17249050817)) (node (node (lf 51131384569869) (lf 1117004865827602472) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369609413) (lf 945863680263340100) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860044900) (lf 884824) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506497)) (node (node (lf 88859811120682653817520134) (lf 105565599039546) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241755149) (lf 134149546344456) (lf 6241755149) (lf 6241755149)) (node (lf 16846315699) (lf 8117459208518689669180) (lf 16846315699) (lf 16846315699)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 819750800901554310) (lf 1135009369000935482) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468941) (lf 7305757404690416893960) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528306159701) (lf 9002956967253887303740) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9597722763) (lf 1080966176089964602) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 105015306608690) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610133) (lf 8560280119092047478796) (lf 64327403610133) (lf 64327403610133)) (lf 16846315739)) (node (node (lf 12013756563) (lf 9150666003643397701648) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 14966734898) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944732) (lf 111062083518506) (lf 138553297944732) (lf 138553297944732)) (lf 3162371)) (node (node (lf 86322065875085) (lf 136347495596072) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 1004423676336767044) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145191) (lf 134155988795496) (lf 16175145191) (lf 16175145191)) (lf 3227973))) (node (node (node (lf 1597587) (lf 89619861667856) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 927853679062138956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 108861046964236) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754148) (lf 990899676335767620) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887797112474035109892) (lf 13826023502) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772796967) (lf 1044909887320743944) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 127553281785876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139105067245757)) (node (node (lf 3691175955) (lf 102265050841116) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472891) (lf 14094426194) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 103366441533496) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 8117414157133615939732) (lf 117659421818926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15637979273) (lf 990902975072010314) (lf 15637979273) (lf 15637979273)) (node (lf 15772246187) (lf 828755795830571050) (lf 15772246187) (lf 15772246187)) (lf 3178833))) (node (node (node (lf 1105927) (lf 105564055535656) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 9298276018015710412876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 7748461250260765179916) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1098999263142838360) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 1117024659922944112) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1044912086343999500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 846758099712180244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007735)) (node (node (lf 12416458901) (lf 119857237147676) (lf 12416458901) (lf 12416458901)) (node (lf 1564847) (lf 16376389748) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 127555966140476) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 1269903) (lf 13690830900) (lf 1269903) (lf 1269903)) (node (lf 129207314784459) (lf 127550328922200) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 9002893914660080746552) (lf 16175194343) (lf 16175194343)) (lf 3211609))) (node (node (node (lf 22541129293831) (lf 1335348) (lf 22541129293831) (lf 22541129293831)) (node (lf 1974417) (lf 16107044948) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 8117450174931155845132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153058410315284712)) (node (node (lf 10035172900632860393480) (lf 7600977371862391160848) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 81370236518420) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 97867675353126) (lf 68725718605909) (lf 68725718605909)) (lf 1958079)) (node (node (lf 14698127515) (lf 100061195714600) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 97863783407666) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 13556711498) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 1319057) (lf 112162400469046) (lf 1319057) (lf 1319057)) (node (lf 5167996941) (lf 91268592222216) (lf 5167996941) (lf 5167996941)) (node (lf 1990771) (lf 8560280143281303289912) (lf 1990771) (lf 1990771)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 138550948364346) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 6936642381429482881036) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528306044981) (lf 9003002003250161090620) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11476787339) (lf 12885426211) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 666607518017028104) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 1098955282677858316) (lf 64327135043605) (lf 64327135043605)) (lf 16846119099)) (node (node (lf 1220629) (lf 85767544438812) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 12616982588) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 134151828045866) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 121508719730843) (lf 16107044904) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504384708614) (lf 1099000917779185732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 7748434242956652068902) (lf 16712016101) (lf 16712016101)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 878307490117713936) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 981896874993287244) (lf 12550758539) (lf 12550758539)) (node (lf 999912930287337614) (lf 120955675049996) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 9003002007648207601732) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758472331) (lf 1335380) (lf 13758472331) (lf 13758472331)) (node (lf 65424633258007) (lf 14966423564) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 747678907909849108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224522429)) (node (node (lf 1237127) (lf 7527136358968959959068) (lf 1237127) (lf 1237127)) (node (lf 12953559197) (lf 778328) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 115461069619256) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 778273) (lf 837769590141796404) (lf 778273) (lf 778273)) (node (lf 127556637982856) (lf 122609103372362) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 882803390747803698) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293521))) (node (node (node (lf 4765048839) (lf 548904) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 8855401038958056620110) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 828739304498331660) (lf 50033618214931) (lf 50033618214931)) (node (lf 66527500640313) (lf 1098999263142969436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222795) (lf 9297861653864642740240) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 9932890132) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439131) (lf 882786896731209748) (lf 121510733439131) (lf 121510733439131)) (lf 2105591)) (node (node (lf 87970997764232) (lf 9298239962830412316700) (lf 87970997764232) (lf 87970997764232)) (node (lf 96718788228421268288241696) (lf 91265841168422) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 115461874925636) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 1564823) (lf 688180) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 1044956066809110620) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 8117477220718175928376) (lf 16040943791) (lf 16040943791)) (lf 3440987))) (node (node (node (lf 1188972292462395396) (lf 918834390481076278) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 32439150206995) (lf 119861129461846) (lf 32439150206995) (lf 32439150206995)) (node (lf 48933972369429) (lf 891789699281633292) (lf 48933972369429) (lf 48933972369429)) (lf 1153058410315186360)) (node (node (lf 720655664502898824) (lf 8043708236831480463376) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 1044916484390510612) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 108862791794726) (lf 68725718605853) (lf 68725718605853)) (lf 8658067569)) (node (node (lf 14698111115) (lf 12482723880) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 122607895248952) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 14093582418) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 417827) (lf 117659958689846) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 107761266884616) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577896691) (lf 1098979471933669432) (lf 16577896691) (lf 16577896691)) (lf 3260781)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 113262583201856) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960038027404) (lf 666609716570521612) (lf 120960038027404) (lf 120960038027404)) (node (lf 112434528969722038816768052) (lf 7748542345840383574084) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624500363) (lf 1080969474624847936) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 846751503112175624) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587159) (lf 101165002326036) (lf 48934106587159) (lf 48934106587159)) (lf 68727329366109)) (node (node (lf 10182836931262867980292) (lf 95667980976156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 13154902084) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 108863597101106) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 121506840682637) (lf 837765192095268910) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503909063) (lf 122608834773062) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 8560136018197622521894) (lf 7449976939) (lf 7449976939)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 89620666974236) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 1135019264605585484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948877) (lf 6567788564747913576460) (lf 7583948877) (lf 7583948877)) (node (lf 16712130775) (lf 111057922883658) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246853) (lf 14631067738) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 1004410478438940684) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510676) (lf 8117369114535909539860) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 9445872513900345000124)) (node (node (lf 14429642899) (lf 9298077833243826683932) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730652) (lf 14967079004) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 12348915768) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 188431) (lf 12482723892) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 990907373118521426) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314358860) (lf 8560136028093227171896) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 136353267253326) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 7748479264659274694668) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445145505848)) (node (node (lf 13892968591) (lf 819734300642934800) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 882786897200971796) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 909808495837659156) (lf 120410684874907) (lf 120410684874907)) (lf 2056439)) (node (node (lf 101165808386184) (lf 102258474123304) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953559201) (lf 1044957720237375526) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 13154222148) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 8191210140627507527822) (lf 14630469684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043708269824413548682) (lf 1099000919389798492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 945857082723811384) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277149))) (node (node (node (lf 1122439) (lf 1080963977066709046) (lf 1122439) (lf 1122439)) (node (lf 133603213631667) (lf 131956025983066) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 909804097791148044) (lf 64327135158341) (lf 64327135158341)) (lf 8389615675)) (node (node (lf 5570256915) (lf 9664364560) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393267) (lf 12819152934) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718491165) (lf 120957419880486) (lf 68725718491165) (lf 68725718491165)) (lf 8657969217)) (node (node (lf 33537050976269) (lf 1135012667535654952) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 1004411581708681284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 134154512400466) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)) (node (node (lf 1368103) (lf 7527136375461634375738) (lf 1368103) (lf 1368103)) (node (lf 7315497029) (lf 120955406614536) (lf 7315497029) (lf 7315497029)) (node (lf 16577880275) (lf 8117450201319434911804) (lf 16577880275) (lf 16577880275)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1333122668064743432) (lf 119859653066816) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5302214727) (lf 97865930522636) (lf 5302214727) (lf 5302214727)) (node (lf 1135043461982863588) (lf 945863679793578052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559941) (lf 112155823800355) (lf 15944059559941) (lf 15944059559941)) (node (lf 93091568025198314593337364) (lf 74773166751752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 111060607123476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672121417788)) (node (node (lf 10537312403) (lf 819740899725983772) (lf 10537312403) (lf 10537312403)) (node (lf 68723570810909) (lf 14966898758) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 120958225186866) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 121508719730837) (lf 105564793733166) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 1099000917913403462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 9002893904764476096550) (lf 16040943819) (lf 16040943819)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 10000375941) (lf 10000375941)) (node (lf 1548429) (lf 8855419052257054507084) (lf 1548429) (lf 1548429)) (node (lf 184725470298188) (lf 801717706734059532) (lf 184725470298188) (lf 184725470298188)) (node (lf 16577781975) (lf 115455969394770) (lf 16577781975) (lf 16577781975))) (node (node (lf 7526974222789667537028) (lf 16644333688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669479) (lf 1004418175020449804) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 828743701202665492) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 10134659209) (lf 10469670940) (lf 10134659209) (lf 10134659209)) (node (lf 516143) (lf 884831) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 111063291478076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)) (node (node (lf 1319055) (lf 12885426228) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 122609640243282) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960495) (lf 7748515317645549535288) (lf 7449960495) (lf 7449960495)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 105564055535668) (lf 13355901063) (lf 13355901063)) (node (lf 1433745) (lf 14362001492) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 7305793435686459179020) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 141303956283625)) (node (node (lf 1140973577) (lf 819734302656217104) (lf 1140973577) (lf 1140973577)) (node (lf 66524279119913) (lf 909808494965243924) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 990873288056700948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 6107389979) (lf 426024) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 846774592856358962) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 127556637229126) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 4362346513) (lf 7527136373262611120182) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 6789032397843495747592) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 9002956965054864048184) (lf 7584194665) (lf 7584194665)) (lf 3309923))) (node (node (node (lf 1812045835) (lf 918836589504331834) (lf 1812045835) (lf 1812045835)) (node (lf 1089973376620322978) (lf 138554572243056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672078421) (lf 990868890010189836) (lf 64327672078421) (lf 64327672078421)) (lf 16980599027)) (node (node (lf 12013707411) (lf 119856431841296) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 11409285162) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 97867943788586) (lf 139103053766813) (lf 139103053766813)) (lf 17249018097)) (node (node (lf 85835946946058649289785356) (lf 113255335444520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13758931077) (lf 1004418178778546244) (lf 13758931077) (lf 13758931077)) (node (lf 13282160193960349040680) (lf 16375513176) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522881)) (node (node (lf 88859811120685952352403462) (lf 112162668904506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315496973) (lf 9002758780282980319240) (lf 7315496973) (lf 7315496973)) (node (lf 16309182643) (lf 8117477222917199183932) (lf 16309182643) (lf 16309182643)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p33455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75a7cac0610ade0e7a3cbc1e7015203a43cb453381a6033c014437986c20de200fc533003e082a732c3450c7204c41634d9d82da399266ccf870bc932be657846d090e120c6664caf995e11ec23b8cce995f33642478e1e8d6f1a0c27f86b688c70dbc2314cad995a36742478cae995b121c2418cac9f2704cc7b94f9183ba0c3c0ad81828e771e0439d4f8f82be19f422484c49f1b1a141814f8b896228727c4c4b113153e1e2e385c50a7d3e161a2813105853e0e0b08028900720144014f818aca164a7bfc3eb080a31e27beccd51c5611bc7124f7b8d9e1b5c3594f7986c200dc08d8f2106f1118e2ff84629eef058c05581a29eeb1bec35a4f738a2e18fc1cb84ac9ee3145c4f28f5b0c7e12b2231c10b08c5315e2748a78981f315c607847918a53dbe0ae844909853db61b685a70a7d3aa60208ea8860b0d0c1824f6b837607140a64f6988ca117c09b84ac870310241c04f6783c207140d34f65820211927b1cf571eb53d862378b309ebf3d7c23884691aa13d7e6b7847d1a9d3d7659b8b2b08d22cc27adc05504193d6628a851708bd3d5e2b685690dd13d56114830284e707bc1394f5383c205327a7c36f0202118a702cf4f1c093d4634283049c0b38142378e089e9f120423a817b1c053b3637d8ecc9e9b1bf41ae4f4b86de118a38ec7e70fb21c727a4c1e702a93d1e09882c89e8b07c42b282089e87030c124430786860c1a7a0c3430d0a0c1a63bc165035131d6376860d0d3931862e985cf0a7d12de24a84b686eb0d841ba422783da020411343e998c20fa463383eb19110fa66308c7507d231a263ac3ef18c331dc63a840118c138661fc83e71c313cfe74987209e7b1b5c366866e9e771bbc34e4f39826612aa79bc3430be217d41844e8786ca16747438f2c9e6b0fc41f68e2c9e6700d47954f31837607140a74f2f868617c42fa83029e5b07b404282269e57152c1bd4f29880a152c2cd836103da020401a82270e9e0dea3c5c7d90f153c9e0dd81c502a91cbe3ec872e9e4b178c2f086e89e471ac43114f218f1a1cc63ba873093cb15bc4f24f1f8226060a78ec6dd0db2081412d4f1b8dfa1ae278cc5bd067e030c1234f178de20d3a35ec0bd016602ac35e805900513c561b083f70a960dda789c0811d853c4677586f90dd13c3e1b585190a2e0e7a786c65d0cca1ba2785c48702353c2604282248eb7202c3ad4f0783ce3c1606680ee9e0734a41088cec82af355c2a48d5882a7054c0de81569e03042c23342b3867a0aca338c6710f093bfe01883769dfb0dac02d80d7073d3bee15b89e49df300a473b8279058d3bde04683d69deb059c0b183d69de71ddc3a9c81d0ea53bc60e081d301dd1cd640987349ddf07a4776c13302a93b563178ed49dd71a0433f853e9dd3167c2eb420b83e2082a773c08d07b127960f889e49dcb168c1ec83d500461a1c29f4ee38a9e198c2c94ee18d0613fc35c4edf8b7a07e412444318a32035c2184edd811a0f6a76dc4ff1db30cd435d4ed786621ad276ac33d03f216f412481b705693b4e09881e905c60552768c67d02be0bca767c3430d1a3b362e286e89d9714541a1868f0dd13b262ff810b050106b62f7853f0c6a18920d5c1ab037606b238cc55d009e0e3a338c80d0e3119b633886cf0cd93b1e37d86b29d8b1a5c20385b49d8700b41ff8ec181c6029275fc7090f053af62cc85b09d77166c2d84eb983c2054275bc3770b6a3ad63c387ed8ffa1fb2758c6990c311d3e758874e9d67190c09e82c68f371e6c758c80b0f053abe0a2813f03ad3ab62a68037091e0dea755c53b0a563aa620783809d4f17f434782829d4b190c09e84aa8e5b1fd43964ea38f36202c3904ea18cb2197c3744e9f8d061372002c3e500093a2e1b68e8a8b6f159415e805d041916ce2db851b0b653a760a38e9b8282075a74cc59907de16d2745c5a7012e0f6207dc0fd01f6075a218c5d50861396e28c85d508691af60c381910156075c07d8e5a8d771aec36686bc9cb707c405f8029030e064472d4e6f83ea39ba002c00500063a2a74bc51908611e5e73a81d68e931d243ec87969d073a0c3a74e9590161e6a3c7c36907011c26384878e9d030da47404d078b3616646834e9390161d3a748c02102453a3e3c8879c9d13166c74447b78266075a387c70f0f6d3a3600280010fc715641c6470d8e1a1f8a3c8c70d0f213a2e2cc83bc9d131fa42da4e87877a1c4c3a84e858b6a1e6c741c80b0fd13a062a983809cff08fc69d47a181fe048a389c7130f411d1e40587469cfb156c2c04e7b8202048a73cc137027600a273bc139026a00a273ac12f025a00a2739c68302ce13724f2c061041925d628a83c108610d4619c835092d7023c12682368c5303fc14046238c5214ac311496392c60b7416782db12d5258e4b189e505a225d24b1c2d305be258a738ce7108d211f46df4e719b8211c46eb4e6f81fe17d41404e6d837a07140d44e6b83c204c40aa4e6982c6059c1ed4e67880a37c2731c6d50da6062c0ca81d69cc306fc0e381a89cbf397c7308e631a95399636a86cd045e0c1a72fce5f052a0a1c6924e638516344a730cd271cbf34e41478d109cbb016472dc05d03ad396653c84b114dd394e0208e529caf00fc0914cdb88d611f466d4e559caa395c0168c0c9caf2f8c72ac02f00662f72729c40b0701) (ReplayFast.packedGroup 6 0x412e0e384dea0931c943c647118e221d42823c70d0f0901d60d58e61035201d40774f838a3210cc0eb83951f0501d601d807520354116346904384620c1a805c3432015410601d8053005140fe1c8842ca07b3834663848f1be93f263418fc8a0770e5421750398e6a061281bcf45206b27941d8503382620542818c529205f14dc312501f845e407a816c391075140ae2a78624a0530d440c290278e721df2812c2290481408e35c85530cfe1892810c201203f09d4014501d84523d0280dc16102c600a280cc5f31e9d405e0b28f40a02b1b3c36b86b8a0271c943f95011817a31dc0d486b902c61a04807c2370481403631d86e8a0171a2418290098bf21ba2803c5c3048d401601a80a6a007169411b50018d1a0c1a7e8c31d1fa13ffe36f825a8f6f145c3db4ffd86a21a7c7fdc7f90ef13f8e0908fe29ff3059c7e44ff78e1a1faa7fac1cd02993fce11685a89fe339dc16440b18d1e1382054c0b1015200a27f7c50b09bd3fb609882c69fd700fc05f4fe98d1205a413d83089fcf1cec40c4fe582be131a7f1c11f00513f8613a82c29fbf06fc0e6814e9fbb15947ec4fdb872614fa7ecc05504153f5e39c87669fab172c2f24fd38aca082a7e8c6f106a13f3e0b384de9f9b071c0774fcb82ba13bc33a84c69f930f0426f4f0780f63c1a7e3c3c501313f161e084309f870f040b8868f09bd3f061c8842e9f7f0e442198fbd8dbe12b27ddc1dd1f731bdc1a84fb78bde18927dac7290ef93ece0a9813105d53e9e11f841a9f4302d420d4f9982ba19d422484c49f1f170c1244f7d8aca3d6a7b8c70f0f113dbe33a84c49ed307340aa4f638f161d0a7aac41b082a0f04283405380a2014c0eb4f478e221d0a3eec1b90fb93d0e2e484329e6b15347d04f338b921792795c39109593c5e08585ff05053c2e007801b02451e5e05887968d7b00fc35e4259868e0962784c36f1ed13be61a28ef89d6f0d8475b4eff868a3d1a772c1f11ec53b5616c8ed49d9b07c47cc4ec583e23dc2743ccaf1ef920962878f6e904700bc78548218a923b1240fc3431f4d20762878f8e90270fcc79a4811880a3cca406c6811d99202e0428e8687030db41c04805867e3d0a3fec3471ea91fde19c8f168fc70d8479547db86c23bfa3ecc59d1e111f4e1b187e28f030db4772435386720d4a123c33f048d08960f6822487130d8c1c4438f86c60e3a15ac33d056907f60f581fc83f707ac0fd41ff83d607fa124c33f0491091619f8244877b0d941de42b1867a0ac21a7c339069d0d3619c834c86970ce41a5437786c20dda1b9c36106e50dee1b0837a88a70d9c229438b86c60e2a1c6c363071911461b384508987143c26144c78a1e131a260c50f09811cf63c0873c8eff1e043bf47718f021dc23b4c7810ed106e63ed81b88e731f6c39c47a58fb61e923bac7db0fa51ca63ed8728801b1dd400647258eea1c9238fc7750e3d1c463ec87108f5f1f643d747238fb21c8a3dcc7d90f711d5e3fb87568ebf20143af47c1900a1f023fcc81310211f3640987cc8e8b20743a24715903a1c523e5c81d0f951efe40e87be8ed720743b54761903a1d823fac7f50ff11f5e3fa87d68f931fd43e447ab8ffa1eaa3cfc7fd0f3d1dce3fe87728f8f20343e347a9901a1ea2292c80b0a491c1e40587068f67202c3d946cb90421b2a40dc8250d951f7e40f86ca8fbb208c365474590361b2a292c7dd0a491d0e3ef852483731d0c0dc47418e8206e239ec74503711c5639e81b8801b1c5400647118e220032385c70b00191c1e383800c9f63106c1ed4faf80861e3a179c33b05e5132628784c8898b143c262449d8a22127224fc511093d128628884a08847144c21143bb86ca0eea1dfc365077d0ee61b283b888ab0d9c22a4cdb890a336a7c6c3431f193a7e28a8e9e9e9b0d047a64f5b83e23d6a754c3691d513ce628b8f389edb07cc7b64f5186863d427b2c36f1ec93bee2b78efa9e5b16747964f1d81a63c7277ac36d1de93bde1b68ef69e0317fc7804edd86da3b72756c3611d593a9e0fa8ea69da30cec7684ee786da3b9a38cc3630e313aae0208eaa9ce713fc739425b868e096a21ac5190869394e1b68e5289b3145426c43dd86da0f721ebc36d07ad0f561b683d48c5307d4314442f8a3210ba216c519085910ce28c8432858b0d1416242c9868a0b22165c3450595117e1b7845e86130d0c184430386860c0a180c343060108360f8820c841307c4104420f83e2083a4b5c1f312d509f60fa827c850307d4140446786de119a230c36f08c1081e0f88206895f145c25744ad8a2e12b2255c51709550b0e1a282c2858f0d14163428583ea0a1213fc1f504fd0a0e0fa8282846f07cc11b439f86d60e7a1ecc36d07b10f6e1b683da88cb0dbc23244a78a2e129a254c51709510d761a0835c9f2b17244ba44e18a2a138226ec51509b9136e28a84da89bf145426f4e6986da39a27acc36b1f2939961738e649d930dbc7ac4ea58a2e3a92759c1f51d9136861a28eb28b6f07c42db4d9f80863a0239fc73f037132c66568cb11b4212146cf4fad806e0de27d5c54f0b263ea629886208e9b20143a647c38fb61f0a3b2c8050ec93e9e11483009f4b05940d14fa382920eca7d0c61706f23e7e3c587fa9f3b03cc7bc4f9b8e5e1fea7ccc0590a66082a7cbc05500c20eba12cc6e904b2)) (q (ReplayFast.packedGroup 6 0x9fa790cf210231450637286d30bc91f1e3e38784a27f075428b81c30a322934538843b11f601ec077513d8dee0d327fdcffb0d3944ee0808466a273145c28a9132a26f17cc764513583461412899c10108c13c061b78f00a2631a3c0b883069ffb1bc433a8ffca237152c88d512f861a0a4476850478dfe19ba2bfd0470afd44b632782130b013f360dd8fcc8c2f151430b512b97d20a445f1512985da089a475c41f11d5449e37f8667224b1b7c2f25121888e138c89051238d061362890c4d9097e0fc451751018b4e0f6a868c3ff21a11fce125820a81ef1c943f990d8814b020c1f980a480ff0d9c07b807f0e0d43ee28181670a1543ce281850b21c7059c2704ec3800e3b0a86cc5990bbe43ca814c0830b3240a2865c55921c5431e15b820ca13b1a1435a502987e60ef2758c73102353a1609984a8965b10141bb4b278c864272581c01907b12b361cf805707652786041859907e63a141de49b9845e05b418049af89963d9238acfd10e2a1dda4cbc1dd205120261f585990b691fee3bf88088e5f1cbc5818b1715562c9c4dc8acd0ff6121459647fb96220a3458b8af706860d141a387fb15fa0bbc4cb8eb1135d1fee588828d01e61fea4dcc72f162e2aac5938b1116060d141a090c7165a26e4865826d061a2782865cb17165a26e458886dd06861b541a089f906320c6c4928a07033a1ae24dcc03f08d611f44dc50c786862c9c588872f16062aac11d8afd05de0d144d78af7068e265c758c1f912ad2cce20690d896431bd41a947fba1ee43ec5908b3d0b2a0fac2a587fa964f08fc55549b9964e2ccc08089b8968714a488049c1820242f24dcc19d02451cbe890872f15551fee01b834306820dec3c687870e621fb408e85b5063a1ee618b89f88e5f431c5938b1706860d141a3834104fa41b413f80f100422b342f385370bea08dc5a18afd0e5e1fec19b81a10f722ccc34b8b3c8ff72d0c5938b17159a1a4c3dccb3d0b361fec3c587b907be3ab23fdc7f121951ee623c87b90f16115475684bd07d63b74590472f96862c9c58b8acd16221fec3978b3c8ff71b7436a86b48e5f123c01b834306820a6434c8eb1137227043fd830f0e5d448658b854b1679447e0098021017d446e1bd8eb50b613ac623d85e91d61441e1a1834520d943ee1a1834721f543be1a3834104d120862cd8820a1c7012c8834af7a1c62bdc37386d521de17941a3834122353a6605384ef1d3101b6036871d0afd447620f83bca23702d41345119883e020c1de4005883e00147478e8ca22f3a3c1de4af795ee43bc85986e70daa44561a383411de2444e2f28268a2230d1c1a08ef104d1443e2f98f4aa21b03d408d50e395ee4384871510b8a6e08da338c67106f1442601883790ce201b2872c74f06ed438e87290e315ed441e20f838ca20b03e43834f9d891e3e72881c34506820baa880c5370c4143fe1a18345068e09fc13e85310036083a87ec123066a189a87dc08b046d43e604080a4a1c7438c8598a90a1c7019487183aca1ef0d0c1a390f58b4e025c11b50e595ee0d141a390e50a4e0822879c3e50b6143c62cd8524a1df438457b472f8e5e0472876c59d077943ae009878ea1cf003c3c750e5a1ca2bda411c0f30522439c7cd8822a1cf151414890e6a1d30e3c28f84528f2b114c387c70f0f291c2e3c8870aa1cf17ac30b50e5868a0d1c3c7800f040d438e1a283470ade018410750e1868a0d1c7a250df8b22199a86ec019017d436e2a88faea1b3132c76e50d7810a16741df50d5861e0c7450350d38996140a30bc649090e185a868c5df0b61433e2a98ea8a19b0e9c0a750cb87ee16d2864c5f30c3d431e1a18345021617fc14250c580821e3a861c5f504fd430680980a6a17f020405342278b36089a85ec19d1cad42ee2f680f908a542e62c88268a16f17cc7b250b58daa1b8c33350b3868a0d1c858c055040d41c60df81c720e11fde188812b0c6209b416782b30fee1d843bb50af88b612ba804c5fd20111a7e33b869e9fb73a5c21983cd1fb542b6099814ea15702440438414a1530124018806f0ce20dd2853c1710d1e1372852c0c9019600a27dacfb506a5428e0ad867705e542861958f40a13f19041654e518c6204ac15a4def8eca1db260bc4ef09d229aa0bec17d1bda1934728417d8c92193c6f7417b82f605f460b509d827a12ba84dc62d0ca942660b081a29c3338641f45097821204140eb5095920610e452b5093868605940eb509182ca0c1a847c167078e137a846ca7d120610ec52b508b8baa035c2194f9f9f3e18527e3c0d11f8d418e0959062a11341b472f50879de6091a80bc32d202d3f9633e8fe4a107420c481508582ca3d42841ca7d087a290a840c5f50c4941fe0ef8f190dee1d4c3bb8352a0fb05742748f1ea03b059480e5079a0f205ac13e50799d6641e413f507ba09e060a753c2831d4e17fc26e50798bfa137283bc135058541d605e832918ed41ce161863d050541c605e81a2a0df09b476850678256419a836c0ff04f941ae09e84aca0d304cc25650678a220cec318826d05661da63b4881aa0cb0dbc1b684daa0c718c41595061879205bc26f50578782415a82fc6130226338a82ec12b0c621f7282dc283058d41660b581d6a0af1b34368905589be414e0e38e96a0a33f9c0c2504f8e721dba826c1331e55) (ReplayFast.packedGroup 6 0x43c5cd8ba9034a15cc07b8f5d17892ea637286d30a3215cc8aa8ba517a62f2a529c36516b244dc22686e50da614642b98a5317522afc5dc80f722aa2e6c5d08bbf17a7179420f85df14952ea622683650ae612548a0913e94a711345298469092a2d4e28b8a5e94a7138c1b291370386072c2b98abf01ee05e40878b9b034a24fa1b2cb59226e294c22690cf06c929862a990c486cb2a9437286d30a2e14642b985e506ca2ee45d48bd314bb177c20f8495149d0d9637286d30ae6179428c8a5d06ca29845a98ba094c3145c24a846914c1297652e86e50da615cc2f28515177e44262ef8a7694bb145c28a849508d22972529cb59219e2a9489b844d0a2a14642b98ba5178a2ed425f91411796177c20f8a52a1f3125485d50f185c60542865c30b0345431e89b8b7ea09317d43104f61960e0a3458a4b59889a0e0c2b983a89697433c8b24ab195622d2c22685190ae62d648a08b538bbe107c52a4a618bbe2982558c44d070615cc558915507512ac62b9844d07063d845588b5301ed3d8655283a896a711341c1857317360ea40878b530386072c5528ab1034a3d760bc893e9e1f0d541754e99845242825ebd13716552e6e7b08b311656121c89b8b469723120423a8bb491df03bc477444d8a2e14642264b87856e0baa5a6c10f038607440a74af381ea11bc08d4aed821e053a570c2b70502006c8634adda2722b42569c5170a322d347ac8b928e2f1d1c38b444f8a2e14642274aa58a2a14642058ef695431f842be4a998e121c62532c1ed0a8643c251dc28106110d965d784bf177d03de5688b4101ee2cec37286d306ca44e47ae85e50bbe299a410c4ef14c50d968ae8b0122aa2c6c20280350a860ddc2cd8081080a00d41b2472386c212244108eb51021179e0ba8122877f1e3439290f8876f107c8b643658a2a28ea07bc3b706ca2d0459283f30b32020c2f38b3b0a8644e404d86e50da6145407b869313c216d43f88723014a029c0ba85050bca1054071841f077e28fe1d18b1e81ef0edc5a08b3b0a86179c592808307e61454283817501ee029a51dc78d0f0e1c943f680a70b6a05d48a84a2f82ea141a0fdc55b009208540fd43bf8a86145c54c8a9d010616642ef90d90fd23a541df8a67089229c22f3cb25005a00d45a08b3b1636179c54a48a98c9e423244fc54706ed181e0cf851522a5179e1d18005163d113e2ad8559089b2bec7ac8b1e87e341241bb436596762b841f8836515b2151c01a83ed06ee1e0c74a841f20522bca209c515226a1ac4281436586ca2cec22786e50da6145c28a851907ce107c2098af30bca150c2cc85df205222a45298a4f0f3a3a54389837d0e1a1fa43a18a4b0afa16b42f3844d0c0e191c3498ec90c3e3372209c51914510fc60e881c315ba0fc456c83a3029d0fc65798ae116760fb41b8809b0dca1b4c2f284150bbe29021dbc3b707e2104c576444f8a2e14642ad855915a63d6456e441395ea2cec36986e115d2199c3248a3a87e30edc1f88413113e28bc22748ef883e038c477444fa2721b4c37085150cce113c51f84bf08d2299251fcbc1147711fc5344a33953a0e8c5c9444f8a2a2f345da8473089d28be1f883b70826227c89c8515145e2f345e08a2788d2289a517cb3b0c922ed42399176913f44e45c8441387e20edc59d86d30dc2199c2098b7b171e2e0c324847f113e12fc516d13916fd227e28a8a6488271b841db86d30cce0fc459d8547006a227c8a487830e122d1c209864b0c922dbc51681491542085402480e3221128b659d8a2d174a05248658aa0945b145c28c8b511eb22e5a513c4bf14c5227e244847d1799104e2098bb1179a11f489c85151782113e25f8a648827122453443f1876e2ea41f8913917722cec37286d30a2e14545e983f30bca177c51f8a3b089228ca1f8cbd722722ee41f88b87178a11b455243f181360dc420943b781362cec5688b9b22f20fc45c3841307da00d459d8547226e2ee404183650a2e145428c8e99145a28bc513889f06f6113422783b70f061c1c2928047070e3c3a74cc3ed006a2cec89b8bb901061b94369851717a63a6422485df0bca28ea74cc5990a8e0efc74a878306ed0fc68bc80830db60fc48bd917d0a8e00d48908e9906ee1e3439280a722ff14542748a3c9d3344dc74c8bbea24311c4890517d87e244dc28a8b7f097e28f28bdc09b082545e689b8ba117522dec2388403013610645184b9b9b3e026c20b4aa58136075428b81c314be12545cd83a301de45cc5525177897e14545314b918136075428b81c317422e945d4846914be12545c883a301de45cc54c4e99880e00d41bd87830f1a1e1c74a87250fda3a62787c5571e1e2e6a8bac0ff05053a660418599077e020c74c5135a19e070c0e585151b3e44d28b9c0e311ed45c624a8a5ea2df103477b516d809e15741c6516b9d9214ac3c751698f3e40a2477c5170a2a1464476844911dd459e02b8f0ea2cb1b6c3698515081e140c28281a10d69458e0098460a2c3145c28a851907ae0f54010853708cd3ac6758878ca2bf0b8c1ae515d8a2a14648adc0970b4e0f728acc0ff22af17d414151558812453a8a9c6b10a0d45463498506a29f145428c83d707aa0044294878ea29b1fd430a514b8a2e1454780514988060dea7cdcf9b0c31451e2fa8626a28b031c80351438592))) (q (q (ReplayFast.packedGroup 6 0x11dc65e528b87c235aa944c0f508f23de2943c6d90da21ad2942c6b5219e1ae2941d28317f22f9c1098beaa5074a0c10b821119f14a0e67482151a694a062a585471b0949fe2b4820aa4fb15a4129820a9e6b00c479a527ba4f6123c23c8ddea4f7371c23d8dbea4f313ec0b946198fea17a430c527797da351c10a8ceaa4d70c3c9355275884a3ba2939ce7502a949c623584831811471e0fa91c691bb17fc46e526f8a96055a936c5a10bad49ae0ad8996a4d3313c1f38dd2a4cf003c91c5265a12e1182931c6f706a549860de81cd01dd1276316849ca4bf0dac1b483aaa4bb4974188831d124d4976507830f1299496e05a8414a4b308a40b28329060d495e33a815d09de13128e4c52b050541f62b391c89e3f076c2718f1f1431413e1898ed1209e41f28c3c3351dc1386e0e281cd013239d270cc6e70dca168411b923d011e075a409d18703620bca1f4c3e91c32204c20384031c35495678b8b2683fb013c0fe5253866a1b6436885010d711a7e2d5869ea4a33dcc29f524f84da282291fc6f5247d493601c80be9fcf0c7c7f3524b863e283a924c43914a9479e3fd909aa347479c8d149fb8cea27ea923c3290609471e8e3802891bb042c23248cf86623c6a464c8cf06360c7446448cf919e0c6446e4ed78db21b4476b5245802a008c05f5243872a018a86ec00f21b949062cd8eb6a3cb1b6436f91e4a47f1bb451251c78dce1b9408191c6a47b024c901523b926627f418b8a24a473159c1cf4cd387da334a8eec51123b9348e65482911a4548de2fa8280a46b033421752338dea2882918c05d242d480e2d08236a3ef480c8fb492d861a0c6418d892ca45f418c13689fca45b0c1411b522b9442285c21b8a10a4531bc4540520d89ee13bc51e417f83ba0c64906902702fd254618c831b12a1253e18c831b129d485e37386d90dca1b4490b522786120cda912c59f07b1488e044808703ad4886007801101b1487e0078122a43b041c17a827ca43709b4831521988ba137290bcf57041d485609e92010595484e3258e46a26b19d45054fe78cea13bc0ae8fe68e6f056c3088113226a1cdc0bf5211863241f2907cacd075148360ee8319069d482e8988504a41314c429b85d69fcf060c7f38c74a40f0b1c162813904151dbe3b782f2a3c313d48f04f1f82b60c4c78f4f9983e207d416247df8a223e6433a87cd8f9a1f7a902c55f0b2541ee80e831702b641ea875c5d121d537e6376860b0ca9316e7008c5b1bf1480e1b7836b094d48060fa836f0bfe14fa8ffc13105ce3d228fec2991afd47ee1488d1ca3f319f40af84c4a3ef39e425651f584d618028f9c5f30c4947c60b38464a3df0c4433b91ed8c161a728f5c0d903ad47a627d84de931318443068988a3cf1b1c63a51cf895a473c2534a47948e18444e451e589c2071425751e38cea05748f0c69d1fce060a8efc61313b52576306860b12b9477633b8768a3b713fc7e74801900219524d1c9a10872268a8ecc021003603628ebc13d05954756095849ea3a71b4436f8666a3a3329c6c382911a411da619e86310ed239428e7c13708c947360e282caa397137c26c816b1e9520063fc8800856b1d9415a51c98722175a8e3c10703ad47160b8816908c9470e09e82c8a3833a4c11251bf900619428d2c107234946f63e68778a377138428351b980ba08328dbc2911925345e6b18c9d0522345a8dacf17059546ce6ab8c3307da35aa8d8d1951aae0fe461951af89f61aca8d6c0f31e8d46ae0b88308a3530184105519d80ba4672895d12b17f9469e3fd8656a34b0bd414147378ebe1cda8d1c6ed0c1a19528d0cc91233f0a4467347e39d6a1f8a8cec2bd0419466e0178bee9c97192c7255199a12e119a7b1cf631d5931562068ee698a731541f58c52a32f465c6a683f31849465e20283eb185146561fb83ff1849316e1f68c5a9c7738c471d83ed191d463e08182808aff15fc1bb517f823a002c053502182c2043235ec1f10d793c260fa90209d933b247844ef98a763be275bc54b1d6d45de31d918ea1a3077c8bb4b2d806a2cb2859c54321a1417e27a905e9dcb42cc772516b8906464a86cc10722d520262a58808a15f150c86c4f9989d23e62412c4e910493b7e19f8edea14713cc8bf508f8c7642ba80ec31721453fe6195901c9fa313f48474fc983ba3f42739c4fb1f912d5e27e8ff890230d8440847d983da1f62558c5151ce522265588b5690fb21f48ca8889061e21128cac311063a20f243ec87d113a0c5c41f42258102166c11251938a9a0de28c8c4cb07b5463e29e853b1cf200a41cc84aca31b03ec091407583c601d28c5c3c501a210ba835c64320d546262af85610dd11fce2b287f2a30f18bc1595185845244c28c1c16709b946060e281bd034945f62cf83dca2f7016c0eb4423818e170c211517999460a3468e517786963bcc402516b839607248b2d0090505458e0f8836b0ade3baa1f7c3ef08020fac6ff43ef9bee0fbc6f851518a2229ca8a4c30d061e247289ac26d053d44862d380970a0213fc1ed50eb8b9a14fa863c09509a60f6a82cc6d10db21aca7aec6f90ccd2f4e28a9058978b07941ae4bb988de121c24290c7171d28ae1f2841f14552ea629590ea84e717ac1394b5985222c1a529c5170a2a458c8b54365889a070c0e5857316b20d945298ac301ee) (ReplayFast.packedGroup 6 0xf0c29f4b35966a2df42478ae2966b11dc59a51e5885a10bc36f917f839a12ba829c42d085e1b640e384e0a09714445388511246a2ccc756c8fb09f610f451c4b3588f62b5a599c42d085e1b648254b2f89b2136c36c9052816305c40584b298a1e298a591c51114bd2c668f2842c96271a1c345853e9617172474b44b389662e141fb8bd089670fd42594b058dbe10942574aff8ac218ec29f4ac5849615ba3f3c25f0add1ebe1ef83fb07fe1e3c0208ac488832d1459f85df0a8a144c5978649088210fc3d487af0fd61f9c2be851d0b61110659f8b4508822c6459f83ff155a0f7c13990c495f31a5c2d944418a8a0fdc2208b2e959f00f43c74ac99e0e23ea550ca9f090e2a3a549caeb090e2f0a3ebc47f091a2b9a27cc3fd159112e6289850f0a2229bc1c88a508887067c091427384e614a45a284f909722cfc2ef87d715422a4c5918edd16662ca411f8b130d32110c0ce84ff159e11ec535444395422c8c04680410a2602fc11d80db15fe110c2cd87a90fd64c02549ca9316692a8628983e5261610fc3d4879c9527177c28983fb0d2e10fc3d487eb0b651f5e2ef851307be102c21f87a71d2a4c2c59147ad8a26144452691510b921eae37f85e48eb71bfc31b86668973144c59f8aad0bbe0ffc21f87ad0f92144425c8b2e8a831c2455044f984e6154459c427384e62c6225cc649097112ce1fd8b8a88831444241864906e61f1c25943bb8a26143c1dd4273968a09cc3ad84f915261e143d487831d2a14a42a0851300624c5c59f83f7261611040718aad16522ccc591475b8a822a4c01887db262e3c5498a44f989f2120c2448bc289f31e243eb8b3f07ee13e459a4273968a2cfc1fb854104e61e0c98c837284e71ecc139847708a109ce59f83f71d2a4c2c295854104e61d6c1b987ab0f111d6e24184890eb51eae3eb87c90a2212d427c875b97862ecc4d78ba284e72cfc1fb8e9526161eac294851316462ca4567848f1d5a00dc3c687890f0a1cc439287d70f5210fc27c8b3516662ab4139875b162605dc14c917e8eb700dc75b82390b362bfa139c5d90eb63a4c2938699162608e457f8225044e090c17682691fb20d5457c8f1716162c1414b80f3054e09ca27cc50f09f14c561fa9314a62f11dc98b47ab8f564c662418b2ea62b0fe41f093148f57036c2a087ab07ee2cfa98bc3791ee2114298ac52917a22b245d68b331779114628785110bd211423d5c51308821eac1b9531380aa1fca988c08d00514c3e045802889f31a5c27c530d810e023474b530b8a26143c2cc83b88777020c1dd53098fd242ba983c101005149461b4837d24a1160e32785829db3140476c53058c7641a2981c3a1081248d2980c6990a9216ba97fc43b1399440630d861d21d539761a286390dd1162e04b91008b0b162c2c2853e841f397410752fd8c7e12b297dcc9b0522345297cd00904fd477e30591de946f17ec2fb86e8946b18ec37485fb095d270e51b89c30c1a28d297bc5650419413e136904e8f571eac3c352f58be217bc37452f38cc63c8a8f3c1df0dea479c1a9469b8cea139c34d4f8f8b2217925b7c305021a1a3c344845e818f031c7c74b6d96de2db40eb52f183f2201239ac7350ef20d2a977c6350c6614fa976c6f903d20ba4198835c9bcb375c6f284771b814bae1738efea5d318dc973c3911e56073421952e58b22411a751c0a51d4640a2970c58925c14b8e341867f0dae3d7430e91cf072e3baa970c58f1dd54b7e37c86b2a5bb0e4484551b7981a0a4460f4cffa36e33fa011c02307b54b6e04d872ea5b3186c7ae52d78c6e12b296ac31d132d01ce22e84e080e301cc0008070931315ac37449879312261a969cf3103492656090811f068e14cc0eb81631fc5261e4ed89870c262652968c1f104b53ffe7ff82caa59f0c5418d89f8a59b077c1a852cb9ff60d42964c13102994b1e2f9845ea34f469c1a952c58b460f52961c1e906b94b0636c86cd0bc946d609e906b1d4a15bc8da52bf83d20cc47a652bda576161c77552bb8db21b342c685e4a477162c2c28eea93a304c4165436586ca2cea3d1c2e90c491d0e4e888d90876272a225c367077a1e8c389800d08961d0a8d9c36b236548ce4868977062e25b28edd25d2475470e4c6899309de2442596c54b165946a63799232a2d700c48b5508f8d06476a842c643238515be2b791a8a02304dc8474fd18d163f424f4c32d2109277e280901085af0b5c4f489df142527a616a82e113d1277e16c89dea57335ec1098cf4a56f0ffc1f28c44a367159c29f5197a32e46ca620d2b707ee0ffc62052b79b8a0fe462752b59d6a0dca6dec3e51b790efe1df837699ef084c67b44cf899e05ca959c1f304814ac62cf83d4a42b485475252af8286075a2afc55f0bad4ab63a98edea5570e448354cdd9d0e32bc242846b19b94aa62bd8a68a54f015493f52a589da298a48ac91f03f2245254cca990f054a8e23d8c62a54313a44c6529ba5360b5417089f4a5274a4c5fb4da58ad208224b2c5990b36369216bc97d12e20b5c4b2529f9a6e2fec1088cfa98e70ffc1f28c72a53b10dc52b4f3f9e263cfc112528fa51e2fea94dca2305b2278a94cc97312d20b5c4c850ed810a43b294bc21119f94a56618821518394a4e6c0821519ed4a466b88ca508f6360a947ccfb042a3612946ccbb1982)) (q (ReplayFast.packedGroup 6 0x12be2a785e488831e442208a73095e2a34545842d09960f3431f863703a6143413992f5135212e4550c5530a9e0ea24d4c273135214b43124a9f8ff6194a4d4c36d04e626a490b4a9b84e62f0c1fa83fd17022b042a98e52951b11043c884af204e2a2e36b84a3116d12be0e981cd0a1a1ba41c884af09aa10b2539c441078240fa52bc7e91d7526a62a984b2934f234c21e898e8faf2a2c1fb8a8c8f6b17cc79c479188820e442194557a5ea17cc2f781cf095512e61b685f3114214fa252cb8b179211ac23e8bbd09962f42228c3f70bbe2e221ddc2730aa60eec5d683e11715110636f904c87770f941fb8b7887731b4436792e6873714c429a839b242d09ce25c844104e62d1428883b9077611444d48a57094a0dbc2ab83911166118c3c88e9721d611743da8a730c2227523dac3910a22172436886df14ae10c44d388b3074a0e54335898b0ade1ed465681f913de0b2c17281bd04d202a478247b58a2217244ea85110c2629d48478e571e0e1e7e17482688f2314441dc8557072222cc1c984a506de11441398b450a1a074c21587911e9e17dc4ea86110c2645447888a748f2307340df84510aae2d1422083bb13520e940a7455787722d1425c83bb08a2295c288842d085e1b7c2e481cd1e56412c53a861313a912965a284b90776114452b83b920a62d1425c83bb08a2295c1dc8b2f09c62cd40878441135209cc288836b07220e541c983a511662c4c45b84e121c63a5c0b7816b128a1724014855714e200fc53a8fcd1d5911461dc8511094a11422abc511116606bc0588e9714121b7c87591f520f5114622883b90a221e42228c3b9097209cc288836f0aae0ee428884a487770ee425c82730a220eec22884a506d214442abca5f08ae22bc90b44518a220ee422083bb168a11442ab83a10f23409c52f45578a220ec4252c39114bd1146289851107460e9c8458b9d177611443da879107121c642ab8fd916a90eee2208b45077612941d3930087772d1413984b907721f5c1dd836908822a6c54f83a1085a48d421786df0f3e073406880d51e560ee42e48369097209cc28888b321d629c422e8029087a0dfc51c4a9f978e121c5774a9b8fae0da4288804302021e3c54d8b3307220e5445980291626418254dc101008613f40914a938722413436f842c8f3f144441888fb0722115c90b44a5968a09cc25c83b90fae1104288879f165e3aa47d784a5153e11b45dd8a9315352a7e1dc84410a222f1c54f8a9387424c0c071902711f51f5e1e0878f00861f5c54984cb0f3f1e7c243847b17651e7e573846d15c5129655e846d15810eee1b483b9097209cc28885310a6a0e4c2e89217085a10cc1e080cd14721e3c47d803d087a0ec42c38a7087734c542528aa70742144c13984410972144452688a5114e48c45be8a49168a143c589931708ae14fc2ca83bb172a2a7c5d1804b07161e4c3cf83b907ca2f221ddc51304e612e45a284a52462292423f83bb15422b1c55143bb8a2609cc22084b90a22293445288a7094a2df45248b45090e11fc589931708ae14fc2ca8aa70742143c1dd8ba717322a4c025838b00861e4c3c7879f07be0ee21ddc51304e6144425c8b45094a2df455383a11d522b1c5548adb15be0f9c1dd804b1d1e0e2a563c5131f5e13ec9858a58954f144c1398441246212945be8a49168a2f1c5538bab08fe2f3c7548ac717b2038c0168ea2a62f13840e284a907424c065e3846d17752df62898b7d1491439e0b5802896fb12949188513114e22942888a4d097211041398b4521ce2f1c1d8846d07320e5c5be8bbaa1cf09cc2528513114e22942888a4d09722d149808457262a14fc5be83c721cd4c5628885131f262932980c4a50742144c2888e8514992df622c8457099614fc1e9802900861f5c54944a58a2612e45a28a49094a295e52b848308fe11b45c284cb16f9295e5c0847709122ecc2658bc2894b144c5a28a49262a4c042898273097248c41d983ab0ac6144452688a7114a295c22b853f0946129428692e91452053c0e081e7262d4c062898511149a12e452b8459168a4c04008930b14b2423c091531791e2203421e8a54a617144c9858a48a603144c5a28a4926024c5652c930b8c262732980c5110a26293425c8a5708b22294453923107560e64014803f0766158c13984570a7e4ba48cb8a2894af144c5a28273097248c41d983ab0ac614445268a49114a229c58984e1038a12ac31b8a56a4632d141398441097248c42898a4913520e9498049a993522f1a980c513149214445268133168a14442898a4d25ae295e52b861113994ba61e384fb082148c62898511149a0e8c1d3803d178e29243c7847f179e13ec52c813325ae182c52b5217a1d610b421983cd039a4bf429f48b7838e109c27044b98a26143c28888b714de294425c90278952129c0e686df08652d3e813834e8047008c29f4b498726174421949a989062e2245bc50f14c6143c2898a510972422c4d4851114de41ac4f88273168a22dc51e921714ee10f447f9235019a10cc36f859f095a0f6c91880110f1e26340fc8b4f09062d2290bc5130a1e29442888a6f0b924ba453c861113ad22de287851314a212e484589a90a2229bc83589f1116e0dbc8c59301039a39e409d843306fe485c1d5803b131a07e46565301a5fa3cac36f863b085a) (q (ReplayFast.packedGroup 6 0x2fc259416f82de439a3ebc03926211b261cd85130a22293413986c90bde41a2364c39b0a2606bc2888a4d04e604cc96b862487171444289839b149a0e2c29883970d910e2e1c58513073606bc45388a50a222934139853f0be61e9e2f78f3887170e6c289850f14a20e2c27f81af04e61e5e29b86268d93144c1cd82730a1e29441c584ff035e187c2888a4d0aaf18dc83444b387fe0fdc55a44af826611060f0814e871709cc1cd85130a1e29442888a4d035e0e2c4528791114e3f447c9853e87170e2c0d790c504e60e2c6cf85130736143c52883bb82ce11021c5c39b0a260e2c1dd841a888307840d243bb817a144c1cd838b896628a20d7cb3f04e6153c0d785df167106be1dd839b0a26143c52882730aa606bc2598a290792106c45388a50a22293452a843f0f4e1ea438487eb088202e4257918308b200a4023839907162c72257c6cd0db212ba220c51314aa11041328a168883144c49c85531452106c04d85b30a2606d4362831d132e13d452441af877609cc294839b0a26143c52886030d9206bc36284e318aa2ab42ab8a2909fa13ec49c844114b2285c18e92ca8aaf09cc2a9879688830e6c28982730a9e154c1dd826514aa143c52884cb14922cfc2ef8bbb171211ac5e343bb84e6154c1cd85130a1e294430186c9036a06bc36283bb1452104420a84fd09c613ec04d893914b21144185831708822802228d0510d390e6e1cd83b90fae155c1cd86d10d9a09cc228881920ae0f043558e971352187c0df81cd203219840a8481988a2144445988b50fae155c1cd86d104e628e440c8a71087a23ec0668fda90331bfc37d861e88a314441cd82730aa61b140d781b50d921f5c2a78451147212cc35583a90776109c1e788b3116a1b54368850b14be12941ff83f7156a02dc0cb8e751f051146366860320ae0f045ab84e30d5610544a28a7501361144538870325aa28723ebc39b0a1e14441dc8a6e8aaf1f5c287839b0d9e1b4413985f30a2229bc1c885568faf09cc2f9839b0da21b34367851113520f043eb84dd2306071440c84ab1536297c4a284f3176e11bc2358aeb1b3e2e1240cc39b0d9a1b4413985f313520f043eb84dd038e10cc288839114711f5e1cd82730d561b3436885f313520f043eb88190dfe188a4d4c42d116e3a5a40cc51114e229d452f85f3147243ec2d584e1094a2f245de8d9f08de2bc23ebc39b04e617cc3678f388aaf45fc219439b84e61f5c1cd85f30aae0e448f2455784e60e6c2f987d70aae04cc58245578a1a155a220c23b22610e6e3eb82730736154c2a7902c87371f5c40c89a908821434457839a93530dbc1b6836b16310e6e875839b242e2c4c29f83cd1d2e074c54586e89033110459447d788822c8a3d6c391204d1e5e1ff83f917151e462f885f32305114627183c109fa10544a2809b08a20c2c18b8a0909f305c40588463135111468288f3a8883114432382730c46143c288844114de09cc286868309f21e4427f84fb14721e5c1dd87ad1d2e10b40e980cd116e4bd47a58013223e1e3c8cb47ad8a22143c53784fb14720eec27f894504e61a0c45988b521d617cc4ea84e1022605ac3d790bd1b3e465a3cbc5110882143c537827309f21e4427d8a39116622d428684d31032154c2a787d71e6629c421e87ad0f2e23ea40cc50f0a221104537827308a2191c27c879109a613ec51c84ff128a1a0c40c87af1b3e42041828a0913aa0c4c5b883f716e920662878511088229bc27c879109fe251408989d48f5f09cc57883ff07ee2aa48678ad68f23143c2888a6f0d061ae227cc50f0a2229bc34182730d621e441e08a390966154c72987af09f22f423c8d1cb0be62cba228c44104e6180c364850f0a1a06d40d786c50a2229bc45a88b322a211444a289d502261e4418591e114ea1a0c880861b0c3a1ac44f791cb20320f34542881893df1a0c880861b0c3a1ac474f91cb03920f3440cc1ad0dd105fe0da86c5059a052c0bf80e3151d1e46288844108a225144ea811322a2143c53782730a1a1e445448ad5203227bc732881901fe079c0a28e5711f62a5c0718ab293df143c2888a6f13de39bc5af826d14122a1e0b889a98d1e0c1240cc6391cca04c42fa917502e202c4765842903ad1e8e17492c28f230c7c18c8a75143a186c30e87a325850d4640c877f06a1114622085110a1a09cc2878a6f116a22cc8a881e1151a29d40b389d50f2226a4543862708a20c6c50e82e917892a1e28885f50be2399418289ef14120c541368b5e93531104288850d04e6143c53788b5116645440f08a8d0f220c2c22886270be21444220915104e614342878a6f116a22cc0f08a8d0f220c2c22886270bea39944f789d516ae438c8c18a39079a06840d687ad14e2172497a8ecb249e2a1a3d6c511087a2b22228c2730a22154c2a789a90f5a29c42288bbd08f22e2a3c8c50f0a2229bc0b3915104e617cc23186271cca153c3d68a710f221a3c9234a8d82ce1a0c880861d211e2ac427f83cd203206b40d286e91ca64b6a4d4c2730a22154c2a787ad14e211445c58af116ea40640cf8bbd08e22f42228c50f0a2229bc22885df14722dcc27e8fa68f23144450489d513de09fc1368b650bbe2d9a220c791039a11044d4850f14f229ce31b8f2a93531e440e682730c8e0e445508fb71e5512e61d48acf0761) (ReplayFast.packedGroup 6 0x1fba221c16506010d7e7498a56814f414c1af8d09088614ec6a1836b1aba0db46b383691aa2009c00b8707185a020c28d87af014e179c651451b8e421c9474a878d06ee146c88c470786be08ec684453b86d2354401a823b1859110e1af82391a110d7e829836b1aba0dbc6b7836d1ace0da46a8853b004e0d7c0f680850b3a1c4c3a88f2d05da0a0c68e82ef1a86415c3838f5f1af2110c632470781f20dd43c18e950f661c1c1de83872175415e1b48d51006a08fc616471386da359c2ce808506d63574389911ca0a70db46b3836907c23542828c5910751412e10a8cf48887009c00b84429d7f3afc1bc503f8a9616c475a87daa07b1b5c366866a8abb0cbc3d141fd8aba07f2670cce108f23902817c6d70d6940b603d925e905f097c4175027857e0832199c1e506663d32417c25d105d403619886ba9fb7360c68f828b1a653f461b6836f22453e0e42184f5116120be130882e9133044c30991e091170dac1b78e84905f3dc44458899087620ba7b8c5d506d60db406b84349c7b38f471384771c8d3d260b390649e5717242164e5b81ae396a777d1571e2e041c74f4ec18bf6117a756c2e720653a3e0f090929d0713d449a4e4b9ee21152724ce4919560a3c64a4e49851a0a646924e398dd213545944e3786523e92718c2e31f09375e75781a499ab02541ee4cc9a5f63562661d22323d532fe3219214995b17cc3134c8f8df219ba644c4cb0a0d31ce2188a0898d331a49458d5698d30fdc1f28d4c98cb35446b7847919452f662f9846497a3023c04885a8979f1b7c368866e87a303441e84bc9a502355c2a18d54978f186c30e853e978735ec3258d7e977b392c7244aa38e022a8a5ddd03d1776330c2418cc8977712142438dfa976f0d1c067809503ad2ece37e909c975b36fc2368dc69757335423f8cd0974f15ac31b839e97470fe401a8376973b07cc02b836b00724c3a5ccc39f0a5e0f725cac4cb0a112e2e653828d1a412e2621c8a16970b10e44c0445b86d60e5c09b845a9347268c46a445b8956116c29f4b8187f230825becd350c9234e25bcc2430add0f461e88e9696eb172491c4b7382662dc631b84aa96cf08a412d49b185b226c25b2c13123712d7e32191d696af07a49644b558d1a0c225a2c31504da41bc6f79062941328247ac452388de148a59fc24304492ce62d184d107b52cd687a823906092ca651b84648a4703d41b380330096125459485230a3e0e3c3cc87310e3e003408c809d00d52ca607a8033009612542298b290f752cbe2a9862696531cc438f8119014601aa591c5f3163b132c2324b198c724baa32bc4b10cad2c161878fba95e316d47418f2c8f471c043d14aefa4aa36823cbc5290f2d2bae0d390cf03452b9e05e81a895c7103c7d74adf8a6e119256dc51720192b5e72f89da95ab09441054acf80764c1a564cac9091a12046bf4ac99b06121c6bc4ac78382073c0a74ac18de205742778996957b1b1c1794ab5878e472a559c6851e351a7e377869e955b149c298862695531c040f2832f06b90e2e18a838a954f18346a54aa385ca18e43374aa1a4f64a3254bc52f0a6e0a0c903495d92ba2582523ca97191e0fdc63549c39386477c5234a9b87fa0fec6344a9787f20ffc7184a8f8dbe4a9c164475d87ee1d72546cdc11bae11e465f4a8b87fe0fdc63243e787ce38e2544cc7319060f9c71b4a858a5e14a42c94a6f8a6a14b42c94a5583e64b42504cea513c927be835856f21090a7e16e831b0c1a0a7a40cc639058d204e80d81a28f5f00cc0bb80a68ebb0fe41fa8c888d9300ec8c6818b1d5d1b1609883450dd20b2c17f90d88bdf166c2da4513a02642fa252c7db0f1a1c94760439b8816010405f438b85a609b433b860d07161d7414e438b8ec21dac4094273864e3d420dac637094d06be1a385d30dd105fe1cd82730a261444526817f026606bc25585ef0c6e40aa0d7c5110a260e6c5268273035e1b241cb817f114e22942f9853f20561444289839b149a09cc0d7838b0d920e5c0bf83a112720e94099850f14a2229c4528b130a1a06d436285910cc629547a48eef1dda23c450b81c1087a3a84514859f25d2104420a8a5909c6026c96a417f8a22144c1cd8a4d094a18dc13987b50a260e6c2888a4d094a18dc2878a5107163ce422c817f09660ecc3d3c043024512ce01d812282ff1444289839b149a143c52884a50c6e3ce422c88a50d920e5c0d788a70a7e29245898399096605fc1d1807900520f4c26f8513073622942888a4d0d920e5c0d788a70a7e29241c589390a1e294413989cd0c4e044c97487af145105fe288851307362934099838b1272053c0a989cd03d2079c0898a1702fe23c2259c16f00f23cc2252c5110a260e6c52681af04e612940e286250be617bc25544a58a260e6c0d7850f14a2229c4528511149a1b241cb8b1304e612cc26e84a509f61e9c30f44a5835e0e6c289850f14a2229c4528511149a1b241cb8b1309661384252801104e640bc1ec44b384e606bc8f944a58a260e6c0d7850f14a2229c4528511149a1b241cb8b13073209cc25984a5076512ce3c784b309ba0e0427044b38be6116430f802909f64182252c1af04e647cc03d86c907461444289839b149a29240d7850f14a2229c452839716260e2c13984dd09c23ce42f7861f0a7e13ec1e984a51452))))) (q (q (q (ReplayFast.packedGroup 6 0x478a41dc33513bd1da62888768906f18f477c482b89e64a92413c0d5248514e60ee921087df106c27e83dc80471644815401f802e007c4208827108a1bec415853d0a5a14e429a81f304823b8401188a107de3aa4416c83b106d0fbe00b8827003e210442288a10a7a14d429685390df63b84011882b107620ac700852d002a1e3c1f74827905a209a423cdaf07fe30ea415c82b105b07cc55e8840905720ac448882d061a219a422ce17108120b60fa81f3003e3e34441482b84ca209e423882710ae07d40f9801f1f1a20b4443884103ca1bf412189df087a21fa413c8471092209c42988551c6221da413c8471092215c0fa81f110c2209c718882b04da2112430c8571082090c00f884703ca1bf442489df10c238c421e886e90c3213442ac26d10ae07d40f888449093215c4148869003e210442381e50dfa090c4ef843d10c1211e42b824304d121060fa81f3003e3e344208846908b07e467348419106211442042af8eb21d5c0dc82af0d95211e423887310ae07d40f9801f1f1a220c0f8884d03f2362c1368866908f07cc718889110822124418826711761bdc7a68847114207d40f9801f1f1a220c93584f3115d212671888911082211c0f980db1b2d211e0fa81f116be22cc28881dd03e6007c7c6888302b6215c120809b016a20c406188470efa4b341a586f5059a179c45f4847803e215c19f81f503e21ce40dc8185024a0b2c2719014908b0c4c433483b87ca352241bcdf107ee380200fc8371076007c46183111105007e00f88909077007c44888c310761bc442387790ff221149598841017a22841fd8d48908f07d40f8834d059a3cb442648458de220ec41b801f10ae090c0f881f30482026c4268883108202cc13488310186077c966877d0e52039c03292770b2222fc8f788ae9077007c41b817510fa230c448883b110520fe70e8d12907720ec27a88ae90771bc40ad81f31e9a265a41bc857106e21547af887b03f2007c44e81f503e60c040b28845108e0c644354837906e20ec0fa81f30602059400f883f063620e241dc837063a0c7c00f885e906f007c42b883b108e07e441b483b83ea07cc18081651ebe229c4368871158220ea423c1f119d520de0fa81f3060205944538847109220dc560cf4d15813d7e0fa81f103e60c0c18086d7239922660ad88989e9b026c1204e3183ea07c47184d97a48a090200fc8c31b2e219c0fa81f3062a0c7c441801f1081365e42681f104ca22ec7a687a3117e29bc2bd8d969e9b213442b81f503e207e471888729e9307a47a64f2d85aa3e144394f21a57234c2743c21119e922960fa81f11f09215e42b82611149295637d85e4914b3a1c42b8a551176229421d88309d0f097c42b4e3b83be498a719d29517b9389618892cc94ab035c2ea8a5486bf0d7c1124e2183ea07cc1958f8c9c3b0a446a5444383ea07cc19484429c2f02f49594abd81660902159cabd0565229e0b888a69c2b0f0482a4e138a5a14f431346bf8b9e096a351c2e90c451a8635186bf0d4135c600b923b1e4933ce2ea922499b3005c37f859119b133860ce8cdd811a3faa668cf89130931be01b8c6e999b06fc0e383811ca60692657c6350ae131c601b80f518df3c841bc4c63995e3a1c66e8ce098bf1bc47fd834c926f0c6c49b49d384720c22462c21519e5161600b86890d1a161245ec48308da388245cc47f08fa11a471248b589d213d453d48b183ba076c47248a783ea07cc3478308912b0734539488b8b92221637f8f8e90eb138426d86830a15216600b81cd01a203540aa8acf02a10ee61dc8f3290a3214418d8319128521464e9831d1235210e7e681a2814f34ac20f8d2c802f005c05348338dfe437a013c631004d1c5619c815d0e2920be30882dd23cd1ebe0f482e30dfa0c9c1ae46098892127c0d88f6e8c0b18243028f628e4f1a141958f748e4308ec848436f847e1aea1b6ce3b1efe38741f98c6a86d318b43e6881c804f11248ea401f864a110a00bc88b002e0dbc4624017803e22c41b68843004e005c7e888b909d20da21b7c8b106da009c00b8f8306d3048c00f836906de16ea1b6c36d116916ee66d8cd108de38821b6c01f1e9222c445c8449003e0dbc6b8836906de3d7a1b5c4691999007e44588b50e42318c45e87af01360da41b5836d10a240b441985bb1086076c1d580650876229c7b8842f10b2007c0608b1901ce21d495687268b7716ec417851106da0dbc0d0818d18be1e8c43a88950c621bdc0ef82d506a61dec3bb87650e8a418c339826b21c60c1445c867d110931b611f87a298c70da41b5905111161ebc45a4c5f833a065c7564bad817a140a460cbad090611ac6ef48a383c2068c3f7c1c502a11f1e25d87c706e91c8670b87210fdd1ebe3d788c0905f0ce419f882f10b11fbe70988a28b7716ec2de88a71ee22162390c36906d60dbc3f78c6d0e420fcc62f8c628fdf0dac1b78c710fde0fb463d849518dd317e24a8c5e8e430da41b5836d06de1c82636c40507d631b2638c36906d60dbc71184951c2931b61b5836d06de31b424a8c709c2f222c45a4e1386d20db420a4a579c0e11ac6fd47ef86d60db41b78e35092a38ca3d7c4b111611e6e23784851be51c8670b84951c251c4e31c866a8e0f19d4378869c8c33072c37445e78c720b1229dc41f17461e6c814451b8c32) (ReplayFast.packedGroup 6 0x126651282db1325108614f8ae707c6138c0e181cb0a2a02f483a832f066a06944eb8a1f08420b6c4c644218a2a275c53d86132272043c210849908d22dac55f8bc10cc603da24cc1d503a2070c0e58b6d0a2a275c50582e720da27c41368b628843145c28a8e590c462f3214fc51514c62b9c14f833514d50a7e573830b07c6138c28b81c30396143428c86751492297c05e9075065e069450189cf1432043c19d815f0de238045a289eb053e07dc598844d092a107c24c84210f9a132214fc1d10dc20b2c1358ed10eda1d7c14f8b1914d1380616d898495cf0f8c27181c303962b9a6f8c3e309c61b9436985e507421042415c5170a2a29d453d844914d50f8e36d882b0da6138c35c83e2905720ac19a83e29b5f28a421d8a40897f2e9425f8bb487c70f8c28a8b59947a29142738a3088032b445ac8b4687c710041f14d978092012c22647c580961f126c9c5e90bd62d865bf914b16c10f8e1fd83e3175d100628a85191dee453c2008b8d080e2ada200c40108062b2a415c515105624fc49a84e5128d20ae28a90a3105628c26c5c2e70c722c6433785651fb2082c0a98e6b1e15031606290068c13205c3ba88150f821822677c63123a93186049814b255d30ee21d8a6697cf32fc5e3c56f20d51f1624a80f5096a1f1438487b321d1046e08d813709512e8e2a7866320912d5e75980b096270564339830895ff1a0c8d7484da1ae3a5474440c7818e2132567c2f1029d2b062a78626957b017c8bd4a6f8b1e1624159417182e21a3c85384630609277e41a81a4932f22440d249958d9a1b642c285e4931307840d348c783c23dac0d148c3857e191245fc0d50051226633b8898917b1ac42f991c51ea122ee21d88d28237129c835863b050100260008009023522ce13090f4915f06fc0288eec88ab03d422a48ad80c600a217cc2f9066d22ae34186b4914f1b7c3688668914b0cd40d548a1805e01ba44ec5671311005e00b8bc69137005c56747d7802e1f5a44bc0171625225600b8afe82df005c0b74813802e204a448c0172035223600b92e09113005c9714887802e48ea441c01725dd220600b899490ff005c7f8487d802e440243cc017257921ce00b927290e3005c8e3486b802e386a432c017203d218e00b90ea80eb005c03a485f802e429242ec0171fc520f600b8c609073005c7844835802e4102054c017015120a600b8ecc8d7b005c7c345e7802e1af229fc0171e2106b600b81ac8a5b005c7754443802e39da178c0171ce90bb600b8e788053005c01442b3802e14fa158c77b0eee1d943b582b2855f46dc61a40c7803e21c411f82af06aa0bc4152844305d6031c00f853d004a14b40f8801521fa3242063c0c70562384c710885d02262202158ce13003e388419a883c818f07c433188890cc2196c00f82cd03ea031c7098335107209b467340c785da2bdc00f8175066e1a9c37485b9018e217c089888c818f007c185885703ba0d2c868877b0eee1d943a980c7049206dc158826d10523c1c431444385e20a9400f82af06aa0bac178801f055e0d5416688710616215c22185e7106a217c41c81dd06961dec3bb87650ea63944063886510c6216e31b904c8bcf110c4388025002a048c2f3444385e20abc438801f066a110c00f81e106aa0b3457b830b10ae14f4012885f10d61bc41a6877b0eee1d943a98e51018e21944318b7308ca059c44a87b68887007c1788335088621c40fa81f1115e220c461826d0c26364a178c2f1055e0b9c439483583e233f40fa81f1233d179e0f88c9085e30abc16682f1003e0d5444d883510f207d40f8813105961b3c36f85e6906b007c185913d0696231c0ef82671069179e00f82af06aa0b3411f887110ae090c3bd87770e9a1d4c10d80c70ae622b4783911285e3007c157835505d60bc42f348319e26404c2d845e790620abc00f835510fa2242178c26714de007c1578355059a08fc438830b10ae07c467c857b112e1bd41a687770ea6031c78388aa855f0abc43881f119d20bc42f388a510b5179e157887103e233a417882df114a21e2178c2d105b2276a157c1f503e2179c157888703e207d44388ce7003e14f4012852d002a216c144828b192243f467e42af90e207c467482af05a20b54414826311210abe323801f047e21c40f88c1d02fe215c0618871067e07d40f881f301c6039443f803507f222742a58ce519ce166c5d18eb70f061e1c74987ed044e3aec33b82f10b7a1bbc1578ede913b07c467d487f90e207c444e887f19f522760f881f319c921fe43881f10b362f9c67683a3074e33bc67c85df0a8621fa443c87103e233a243fc55921663fdc2be487b979e221243bc5df23a121c600f887106aa224443b887110f620c443ec01f06aa215c1218269003e0c2c16681df06961dec40181f103ea2d7c459813116320b2c45f862b0d9e1b7c37a85e50ae6195c457487b90ee07c40fa8267163229bc5af886f003a14d403d8f07073e0ec243bc85703f221ca438c85703f22294439486f847e007a436c2131a150fbe1f7841490d300d461748678b2218dc823461983921862430c1df06a521563788e2490a711fc45e453b8a9614ea41bc53d106d212634191e8908b0b8c5ab439b811a0e6a039c16b00e51cde31992d887a317341e84533802e090c42b853285a70b4c39b484189de)) (q (ReplayFast.packedGroup 6 0x70e5988a950a4a070c01789db11d600bc28b88ef89622752475c02f139d1e9e1d585630b251db612582408e3714ac2c941d195ba2caa0e1c6470386198c0e845ed977217b45c78af508d644e45e045ed9772120c2368a2d15b10746017829f166e2d1c3b68b4d15a244e4595846d1e6a2c6c5a588ea8387074436981c30dc2199c57685ec8c0f1534573452583a2070c0aa44bf9fa609847c041d58a6218920e5c36106c62dda017c1d5053e2cdc0e881c30a4a053c0cf810f039600bc07f90bd0246003c58f8aaf153a03da0e5cb31039612fc28b8b47165611b48b845258a4a052456881cb16562cc430383a50e36125458f471b83962cac2378b528c0f1b4c25f86e10cce2cec5a38b310c9212fc0e58b2b168e11ec53444bf83aa149414f8b37226e1ac4303871b005e2e8c59d8365089e2cac5988b1b08f200dc2a383790f061e343c287090e3e1c344158b1f097e459c29390490c8e15f4396c5df168112fe25f8a951b2e2282017c02f160d1c6e0ea829f166e1ac401785530c4e17d4583460783aa0a7c59b860715a1075629281d50e5a2cc40178b070e3617b40e58b2b06ca2cec3d3846f0a2e45c451f47a79682150c5958b3108de113c58d87a7006e0de48b387850a4e1c3484086470f9b177c2be47a796562c7c5a08b1b1056152c01b8ebe8e5b1c6c0ea8525169a17b238dc1d50a4a00bc331854f21022c1a0eacb47162a07542f4852505322b4438d8b1b0a9a11dc3968b3b166205243248a9522d62d043c4869922991cb60ea871b16360a64568802f160e149459887cd0f061c243d38afb0aca0adc7ad872c8f9b14948b5814915291e9e59881d50e5a0e944158b1e8e5b2a540ea871b163600c423b829915a200bc58380ff03960a7c59b8517217a2abc598916b0f1a1c7c54c86db14bd1c6e14c8ad10a4a0a7c59b8b4b155e052459880f708da23aa0eacb2b0397111c89b91390f9900be0e5802f051e0a345a38b0d0bda153c14f8b37226e07540e18ad11656052454a871b089a0e0c1d5915515c62c9455788ef11d51c6e13586e103a207dc16586630a9e189429882eb04ca3b8a2f6c29f166e44dc28a8b3b15a203dc1b28b2b155e2cc4867819d16361414235814907be2a5425f90a8805f09ac3d38f61005e14960e58b0c880311bc387402f8f4e03cc087826b03de0a7c59b851515ca2cec20091370d620d945988b2b0bda11bc3878525152a12fc017804911421c6c3968a2f0231149689b8b2b08de0d9c2278a3f163600dc2a383790f0614942648b4095cb043c135829f15ca2cda3d3cb150f4e2b42572d2f308011e9e0e58b0d053e2cdc30387a7168e2cc411f8aaf22722cac2368149152a00b44758b1b22d61e0c3c687b30e3e43e42268a998092038c03548eb952a2abc14f8b3703aa070c28c90db08120e840778b25163e038c47546db9656125422641cb83962dfc14f8b37168e0a5458a819f0db603fc16681d103862daa36dca99160d072e14f8b37059a07443708b63058e17d40e5810f15ca1ac45c841cb96da0d9416686e103a22d8c16485651f32153c16385f505660a7c59b86db03962b44303904322b12d8e16681d103862d8c0a84b6d859a2db4572829f166e2dfc3588ad105122c1c2fa8b918da61b843118ac10cdd2dfe5a3829715a12db616686e103a207dc1648b630da619ac16686e103a207dc1648b6315322d1c583829520da2c54191896296d7048c01d815496c70a7c59b8e6f0c0e2c1c1438b1495d33e5c1064ae785223e72572cb0d15a20a4c58a4ad3965644345684a9d8a2e14644f84a9985162d1a4f8c563073d1c3e24a882b0e1e42ea4e9c2e9066d22a64e983368f4f03dc3d3482b892a1c62410cafb16822c7c58d8aaf16562cc4408849515311f3628a851708023c0459547a7847e2aba3b6c5e90bd6126624c8b2a899316642cd8b2522ba2c0224cd14b160d108613483e38472096a14fc29f08420f8c27186db0da63e9c35c429f83a2070c14f814f0992126489b8517165628fc8b88b308a1b30ec524429f8992154c210829f07c6138c36d86d30dc2145428c80430a1a0e9c0a4866f0d72048c31280210a6e0f743b6450d8992146428a829f008607440e18155024600842a9850d0c4a14dc1ee842107c6138c36d86d30d721db611f84168a1b1264264866316760d944c284bf842a2a5224cc4c9053e1264286847508d21db425f83a1074e07440e185150a322ba45cb87a700420554331902b083e14dc1ee8ba4897f13243b6850d08d211d489b83e30a2a2cec07b914117962b0c20584bf22111db6286847108d22e0a286c4c9226e14345bf847d176914362649137084214343698ae5176a1b9437085190eda0e9c03d81491676295433788a916d51db62649137053e12642868ae50086048c00d8021177e074428b81c30a2a146454e81550eda2e4c5698b991be20e8459d85df042a263a3b6d1370a2a14641c1841f07622e8433183dd0a6e40aa286c4c9226e2e42264c6d30db6138c3598421853e13242108a6a8993145445a84c909ce2532264c515116a251a24cc49909d2145428c8a508933146449c4421853e24fc28a8820853f0a7c1f184e30386072c05e81a4853f2b9c19a913915ce066c087829f0842139c41589dd065e2afc07b849916d62ed428b8a75096211fc54086631781) (q (ReplayFast.packedGroup 6 0x19841c2482183c220825c8c89f02192e3e1c283090a7619125c6c4a308bd2e0e04780d896f72dec5c18e110c9a382a5c1c64b0c9e38325bfc1e1034515fe01a857e823b3e6c08e4b7b9b7636dc3248db296ef3a2c8cb4b6d803e1bec43c86b496d715b4813487590ea14125b4c6f90d692d8e10688910886075a5b0c1c716bb06fc0d34b5b8dae1b343344b53832e06340eb4b5188b2141a5a7c1e10f6d2d3607f8aec969709ec1594b47910611325a0cd3f083e34f22bfc5470afd2cfe0a581430dc12cee0a5814303ad01b6024855b00d92cde14b8d4a966322440eb4b2b81fe00a2594c55319592c960e381cd02192c7e37c8b1b8a5a1aca58ac89715cd2c361788eb8960f02540eb4b0182de137257dc2310b512be6297823695eb0bb42544af38dc61b543354af1812a02442f342f585ea0bec1204aed8a760a02573c5a307b92b962cd8af095bb225c26f451b8a921a5c28d8af895b31a0c0b94ad3868616141c24795892a03d42f4879510552b4617487010cd52b2e6108d3302f2325a561c1f90ed12afe0b68abd82d200a254ac03f027e05143708a95017e061c0294abb812a0f6a55cc85f01dd2ade0df8ff4955f0d1409881d6954b0b9c31c86f9191e19ac2c4858f002e11342e78d8a907f20fc64c4a9d912a47da54ccf6d08292a5606386e1007e217405f4a6588fa12d252ec4f506c9294e299825a9497017402c81d68b9b071c77a8e690b9a10ca252c03107f2129251fc5451cf928de2a68fac946b17b40c381d6946712b496b8fb6945f024c0eb4a2d8c6e19ba515c9bf064e26da004c00915792276004889c93bf002463049cb8012277a475c0091ae1227e00492f8910300245db48358012330a410c0091bad20360048e388fd30024594479980123a3a0d7c009035d1b1600486c48d930024364473580124992396c00914691ba600491648dcb002444046e18012488a36dc009146d1b4e00492f4841f00241074605801239722f6c0092319179e0048eae8b5b00248c4453f80123c9229dc009201114e600490928a4b002484b4519801220d228bc0092015014e004805284b3002412c451580122032264c0091ead12660048ee488a300242f3444f80123c32226c0090a7d112e0048ea088270024767438d80123a721c4c0091d3503ee00480fa870b002437441d78012075a1b2c6ed23d90a7e0ad867708a107460ee830f169e3e420e1c1dd06321cd429c40f783c246040a8404f801228dc8cc402f910619aa004c1c3009e0dc4004802f013600d407b83a516822b4458f91390a76074478a8b2510421e0c8ae8fdd1d262cfc580402f805e0746004804f03a211ac598402f955e013c51688eb0012013c0178b3b15a2113c89c829f164a0dcc3c1870906ca113420f83890db62cc21b2c04f005e2cec004829f06e61e14386844f15a2070c598912d02922c32017c1c3074a23ac027829f163e2c941b9841f0a490026017804f006e0e1407a847900120d941baceb106e90026027800907ee0f845d74009809e0e1423c8037005e0dd43c6873100122bcc5d24009805e013c01b838508f20dd43c6873115e6013c1c28479006e0dd43c18e950e1200240e183a5172e107c1db90ed16a24c4c5ae4385870a2f5c5a34385809e181c24c804f0a9a0e12004c04f006e2cec14f889f0f0e1fb4004915d009e151c5808b41070f177c75d4385805e4a22004cb25009e00dc59d829f113e1e1c3f687850e1a1e343988547089e043c1b88361005e0e142be8009089a07ac5a084c90b5a18145988b47177244dc56943858e5a2cea004c04f006e2cec14f889f0f1a1cc43c18709089e00bc20f8b9b00120e321b2c04f07f20fdc4758aca853f013c1fb8b4083974254521404f9662072c0e183a706ca0a7c236804f0da61b841c2429f86ca072c14f8b37070e10240e183a3009e1b9436985170a322e7c5ed8bb1092a107c1d38b3b0bca177c527436583960a7c59b83870812070c1d1804f08262e7c5d88bc1083e44e41b28b9b15e9104e0e5804f03861b4c3708b2b22720e9c59d8ad10cce19242438a68870f0e1c0e581c3074e1b4c02786e10cce2cec28c84130bbe2f6c324929d1485104e1c381cb03860e9c369804f0dc2199c37285e516760e8c28c8a7d0c922e7c5ed8a2b17622a948b0913f092a2f021c3c1cb03860e9c59d844f0dca1b4c2f283a3009e145428c8a53179a2e5c5da8bcb06c617a42ef8a2b174a457455283d516ba2b0c2ca83868397072c5c1438794ca1fa485941cb809e17b45c786d30dc2072c1c2cb3b0cce192453441cb83860e940e5804f0bda2e3c36986e116d219ac3268a688397013c5c78b770bda0d9420f8b7b171a15244758ab722ba2d6c040859b03da070c28b814915b200cc52f8b770396013c5c78d93092a0e141c391ad16c10d9601785191395013e58d829f166e44dc0e18519074600f4867855308260e041ef83a716760d948a0844f03d628bc07b803314661e645cb8bcb174a013c2cc85430bbe020c20f844b149528ce0e1806514662e845df8793876e107c8b487928f33070c1d18b1f03860a7c59b83a7226e0e8c867803d0aa60e0459d9141145e03dc0198365005e20ac3cc873115e528be28b851915862b2c55d8abf14ba2ae2516c54b168123ae14f8b370a2a14648b745258f063a54876823b1601) (ReplayFast.packedGroup 6 0x36426b8c3451ae11e063c0838498ff31fc0bb8cdea1c713fc0d550df85f6442c1424a998a5e14a429b8a988c8319047ec50d98c82190c5d183c3073d3b3601a8ecc9b5f36bc47450d782ca402a862c6d70d9a199a851d0a321e942ce2c58a8721e942a636f86d90c02218a852cbb10835428e543915a9c8343d420a471b8a621c6a238c4711c8142764928943062224c2500c1c10345260621d8a009177263c45d8980a12f218c21943bf806a0efa84acea511ba2f1a849ce0d198e1234704492b8af624aa830cd1519360a3469d505d994600cc6165057837a068a107cfdd041d2b4e37f8ad2954b0d1455243878a860e1a44cc315113120be258882e8c13139c3044c7188f231c242cc1bf10b11c560ee8714a02710148094813803e204a372c1e10dc912663678498975f121c5d74889911a22227f4c5fd1fd13f8609a8fe099c310346704ef78bfa3bda039c68700e540fe26584090a520f6c010852b08c913260fb84c88a23144482e47158a1e1c52809c59b207d2dbe0b48b6e85a70c4c1694583842e160a7fac643236938a60f092d290cb07d44324075803e01d26e9c4310add338e278894c999f13cc49f4c8381b2075a5bbc3df16ed2a2e5458e2907f2320a1f0c3f707c2374a5a5c16916952eae23e8ce2974b333c5d28baa9c4f07847bb8b0c86eb00dc1ba4dbf87ee3c0a667ce271c5612346674cbd997a32ec2378dbe9a13424c80943b7876e342273bc0c71ced277e04789de99c7120c6714cbd88d6121465e4e958bea3fd268fd05720c20c6c18e891c94270a3c68f497d858e3e6422149719d2a07c4161495b92b625c416e8f9b12f925c64b882df1425256e4ad8f9b1375424e1fa83fb1b89421e1ea83d70a5e419600c820aa0c326fc18f8932a0af2534512831913b9415650d831f1261414e2ff91c51e2d41467a784e090ff3e6443f45af9d6a16ba5a5c01f16960c1a809cde907ee370a51dc10703ad029605290131d790d3e843834e90bf007c42f416d804205b451d504b826641a43718ece89ef13dc82589bf062627f2825d149063226da27bc9332292249a279c4f309ee29aa821c9691326257c4c8838b12dd41068bc8d42a05b29ac5018311143140a635d88ab0a09409e4af8993063e24425a5c23116960c1280fc5370b4a3a6c1c242ed85da12aa73bc6bd1ced406e44b8feea023007c44386631ee9402e04982368caf18b432b5009a4ba48ca803c55702660e940aa4ffb8c6e323a630cc6107093fde37d86b89feb17cc0864ff18b96369224cc1f10dae2e8c24c4fe985ee09fa7f1c09507ad3f46525820a9f6f16341594fad899a140a7d4c6d320553e762b78d7a9f370b6c17089da9f231a147ba4f8f8d060e127c3c6fb1f0d3e2636c86b89f0f4b0435c4d7b97ea412c6bd47fb8c5a1bd41a687fb0cad3e0e5f6821119d53dfe6938d47042e2fb27b8cd2719d6084c6a34f6f8dea0d3270ec6d71c393d8e55791a51f092a4657b8b0904222a42781c54b256a16c23f8c7f10f161f6c5f54c019e0630027b0c5270f1d3d7e0fb820909932bdc2644f57a24e187466c44138a5e14dc32284129e9b19d462f4f358bca3ccc8be4f2d8dfe178432e8ad2978f2f1c5af4f2587623c4602f814e9e1b07e48ee4f09872e0e645cf4f0782de136a77cc46318c53bde17f810705093bc6183816915da0c0a55dc16f15753bae7e68ef11e0a3802772c6d30c3d3b3e39692fd056515fe2bf8c209d9b00dc6064c3b8c7e30ea676c21319d93afe2e592a693630d0c0eb496392c626c275cc6fb0bca1b649424eb1807e17b26b3c6d50dce179202fc05f02660e7a6aec6cf224901b610a806c99eb149c7d4459d812a05bc1ee43b799ea35746b380858b3a021420f9117076d3abe178802901f60542750c34505662e8c29d920697cf0d143218be70b4a0e12733d2b724d1314e62983f31ccd3a7628288ab0a1526c694c89db05c226c274dc5610c893a565d182c69d1f2e8c7f64e89839a06fc0a84e7d8b6e053a107c1e906823b4c793820e9cf3128c1c24e778b520aca22dd17708b6404273ac68d0d1229ba72ec5ad1dc538e64b78677132538c62a6926f1b113896369862498330c243448c1899c72e94671420f8aca083a710c6df0da219aa63ec343070a104c63e4e1d8b52225270dc6890611384e36b8e129c2f220c3334e138b522e8a708c68f2355382e3808a2c9c0300241cf4df18db63d2a640c3c51d2d192e640864b1909375e01080d89b6f1b4c31285270c8936ce66889909b2f292c1034bc18dae0bdc16546a98d522f026c9d1cb08bd35c65d1838499af01641064cd39a7234441488c9699871be430246a18ff21a82656c12f00c53226264820c990f0afc1c2411b9d66046a63ec6890565318656d863f0565313665191fb1afd30ee1cb85708e2f139c50f406f8e2e01ba453c017114d306e7f4830918331a341594c159fd20c24347845e982707a42f64c11868e227477e4bdb98fe193c6434bbd82fa2ef25ebc479091e31f25e6c5251e952f2e6088c1b08ee30525e0c6af07092efe624864918992ee66698cd6976f304460c83eb18252ed622e85069763142c6448414975f123c2468e26974b121424384811c5d2e8e320863d05652e8617881d6973f225c5cdc16f09bd2e6637c824310ae196c0d78016972f168c1c24b938cb6)))) (q (q (ReplayFast.packedGroup 6 0x8c2c88d311b66076420483df0b1a34c41d591e91ed23c9c2c885e10bc6031c2ec8b4f1bc614fc56d8c61094640ac2ca88c11fa1076601181530b1a07647d783e112f5076601191e91ed2054c2c8858d0bc2178c13080c70a36170c1d0804303b1170e2c3858d0bc2178c0638415047e08ec77288791eea1b4c73b41d99a6236cc8bf8dc08047054c2c385910b1a17842f182610bb2008c0ec85c31b7a3ebc1d58d090ade3122209c6bb082623043dc45c383b2008c8f48f6902a63c9c2c385910b1a17842f1826504c2031c2ec87f107423d0c6988e250e5a2594010801b01fe040458a8fd320ee2cd45c786b30b8525960a9804323d2048c6f88e6b03c23b641048aed20ea170a396c13320963a1439683c71ec922ce2348a5e8b873e146e38a5f143229244d28a6b140627ac37885c31e191fc61ef83ab083615bc11d8c4883b3176413085e10b1a16442c380231e4e031c56e851b23c63da474b8153021e0eac1f0856f00be05540ec81e10fe2290c49a89c71fce28f228dc0c70b1a47a40a985910bc2178c20b8411017608fc11d80bd0742369c6988e251cae43b447744139b7236c46da851b1b75008e0a985870b2216342f085e304c2099c2ec802319c2104c86d8dbd07563104601856f18021fc4610929f04823404349819f2026166c5488b9524e236fa209c15304ce008c6708f270b0e16342f085e304c2031c2ec83df08120eac2b78c0118424a7c01a854b1e2a1e1c3f685b11d76165468082b30472145c45940239ed2054c79385870b1a17841308e970046436c1d5805f0ade05540f090db07c2031c2ec87f10d26406c28440238bc2054c79385870b2216342f18261018e17644b28ae31a62104c4f78ea11cd614dc7a78de30b5246ec11c80231ee9378e2c3858d018e21e46e2c8970a0d104e0a98043074247a47b48f270b0e16442c685e10bc6098413380c7041237047128c2108260acc36d8beb1b8e45ca477c9db11de273a209c5e10bc6099406385370826407c74d88ad0482145408f8336915b026443588ac9b8304cc82590691d0a018c70e8101046600a24b2c3df075610542b789650d261fc228dc4730a352e165c288d29b7b3db4459858b21ee14ec8b448318b3620c26d3c4171c3a02bc8fb43e187c236f46e24c49a53e3a1c6808c010fe2166c781869308fa120c5488dea90ff02ec11d80af081a384c43f4c039b82300c6f18c492026369a7e8cd371e0634a2772c265047e08ec05e840d1dca40246934ee5818e0d0c63e86d71cee14ec18147f1a53e30042d9854b0fe12a465488ee492cb0f7c11d840d253e2a447438c0112ca3c0c2418ee51a71375600d91d49ba337443248dd48d2316943484d9189923f423dac13318c2364436f87b5236547be02185ec9b6f36dc1c250c98aa643228f6c13320d64bf410651eb83e646228f4c1c1039e05527b4c1bf1ed147961cc8062a3c73ebc0a94dc79a7211b46974cc19eb2304435f4cbb998232ec2438dc6a32b465494f4dbfa53e36fc60051bba376105a8f0c5ad05653a1e7438d30a3bb175406b825aa003400415951d7870a227432251d5803205cc52551cd97460b128e5d2071e89471e018806a9bdb151c2a58dec9983120c2428cc0a36f15bc1d851b594de16842d2844aa35f31cc1d8428594760a128d6c56f075546ae7848f649ba7374c7ac4bbf977e31426bac4951ae9467e5258fd2a3333f4c00d8a96a313197c32c91888e331c64674518d9d4a279425384a90ada46e28c4c44d0da62b028bfc9ef040e15bc104813b25f93a1e7438bf4978b1c0c5e2517b94760a0a8bcd1311db945de3808bc4a2e3429c7598a86a2df10f446d514f90c610b282ac93f14320c3c5014a7da4c60d4c8d48a7c99b726dc18889dc90a339d418145bb90a241544de436b99b616ec240836aa2331984369914ea13b0cdc8b485069c5b429c88c4bab97562e92268c41b082a134457347b99c5a42743dc8a1aa2d3384411c8a86a2cf292421189a4a14b27f418a8a2495370fbc852475d8eba2a6a86ac43d249138b686a909c98cf2ddc1204b899712239254dca9b1c5a0ffc6334a7f88da121c6504a5994fe241421d8a58a2cb141c7d351619ade328c23d8d7ea2bb199c36d8a6ea2ab14bc7ad86bea2a32dd42f24937926e26ec48c831d1391453e3488b92a29b07140de81cd07c6068a724cd59051e34526f9cd591aa211b46a74a15890611b46f9483f9c9220fa49bc937142a0c7c4974937863224da662c48508d633128a5cc992293121469d51418baa48e289fc58b086144e679a841489870574261513787260f0c1595057838a415a062c8e91342031451441998332063c0eb4d0f82de138260dc169183533fe44b84dc98e731cc2b74ccb8dbe384a51dc10314752ee62e38570976f33fc68743f3976e2ee41f98405199544b63538626963b464429b8b1ca24b48dc2fa89b1820e040c4d8827ea23b2e5c1ed41ff8ab607fa88cd183066d445e2cf85a3089e2a12889c0170a0d3e3e37e8f8ea21b48243694b978b3e2e5a885cadf07b9442622c8b708f0348943c051018d0a189a87ecae722fa181287dc4091d011c2e041870aa1f3276497f88daa1db03fc72f50eb8d4e4312874c6a52189439e3028c889f7b10bc216908b037e073470c4ecf8b4a16845c94d919f7a3b3a61bcc3707fe) (ReplayFast.packedGroup 6 0x23ce4318e96886f10dc21e843914b510de483843711e523b6476843d0872293a476c8fd086e23b2703c46f090e381a6d7d13302ce36ba92ad0d91cc2018a927c10115e947168e282eaa497064c0c48052a4930c8c5a5524793ee43e2922c8bf0865490e1a1827ca47705bc5eb4c81805222fc64042f9866e0d0c17c52358d92068a919c8bf0fae10ba6eac0c7223e1f5a690cdd504150be60eb82f90709346e17e8dbe851f346c1478d76912b22548344b119a422c42276ca4509da29ea5abcb5704fd435613b90d49f7b43d47de523184fa17f41835223811e016e02d80d896bb39d418245cd886617345ae51f5a3ea0bc44134de59bca00a247fc8ff11ed406e80d8313249529e653c8a8091ff241427388fea43f29a44a584f51501436600f90d91c51295e22f8c62942b285452b4dd79e1617b46eb81229bef1b6c6fb4c77835231dc8055217806200dc5f152158156484605b8028a3f702ac05b91f583c2217456749f9a21a18924dec30d121524c64de89f9062624c28eac6f703a147165d189d0a37710bc21680d524fd36be7a791330a622b72641ca4b057a320a478c8f11b5d43564dc8e2a8c33071c0df81a289573ce437184aa85ff0ae415d82ff0c32075a690c3410686476a673d01f051e356c67382151a413e5e7cb8d46918746344614f979a8619246a54a17840e3d147cb49018876285a478d0d511e210dc48049f794b2183484649a7934e25ea45fc0d1117d24be4dd892f062627da0b4cf8d214205a491b51b3863224d28cac177194d27464e882ea894b020c2525193907e43e28b9c46b090635da6b7cd6f08ee35fa8b7c07304f940263d182689f3f464c2a68f9e9d833484673821517d106560ca818b03ad39e65af904b1d4937de7b284cd1cf2214a188c31118bd37d66fa9009142537d66fa8df69cb717f484842ff83ae0bfc8bd4e2b88860b2a70fc6831d81286e0718c2290a71b6c7a7447188e2214a503ce5b04d122e69678a1b061a281a238c8b908e2122470f4471917211c47155009a01211f423f8d58a14b096c1344cdb99b637ee852831b061a283a6facdf508fa11fc6fd4df59c1a12246fa507583c241d2721cb731d4a0baa255c133095631863678c6099b7336c4df4e3d93ca0eba717d13111ba45ba429ce3d10a638bc2358e429bef382470784831bed45be18183010bf64712528ca51087629da87fc16709b51c5e38b8a24a1ef253427389469def43fc77b4ccf999e28c2876c685113d318636b86df18c143660d4816310b941de3148281025a053a825d04b11b941d60d58c7722e9412e8988f169427284c6a24ef78412365c77b84c8a03f2ff46c3821519f9356e5fe828f17d1346646e91851e2d33c665382991b0d1d266788d191ab61c3c6b241fd8e9207f280dc94d062a249a509ca131b05404e6a190099afe0a3c68e49399292232c21d8938a0031b5c36f86e318c126c64d882809fd7422c4f291dc9fcf1894840863d0595396e8ee89e51cb53f467e88a6a9c3f11cc70f4f159e2a271a7e8c9eb14be280c5a28a629e2b45bc4ec4f0d955a483a747cf7d13ca0ea2670c197031a20d22d8cce10b612b6610484c90d0a2b626e3c5270a5e14c48ba8e8e95b307dc57b8209040e365c264801900362b6210bc2171b01255e4ab8909061e2562635cdc7118d2f5e44b84e092bb261c4ae89da97972f2c5eb92a318d53c0e27a8910991b19343278c8c9d073a0c5224ee5879a2e8a2cbcd5d1dfe258a28bc5170b2e02e275ac52d0d69384e00481d7011e00a26f2c2f100c5378e5d18efe8fc71f8c2d94dc7816e02ac1788f52945f023c5174dc19cbe23ba05cc517200102b605c80ad05e136fe07f86e8960714bc5814dbd9e962a82453c0c70b8a171c4534db98dfe031c30d861d0d7a1792348c2fd0d2136d6543850295a71bfc0638ad30dd136c60ce8fea9b4f166c88d4d0981220f6a670ceb506ed3126848913125892e165c2897a94f313bc53c4c0380622faa5c7c1c700c52e26130856e8047008c1d94adb8dc202fa548c261041523064608de492cb1e3c00987e892071b6c22f487f91ee23ec25889028fe334541458d588b872ff41458be88b5f38346fa84771c05165e11882b28a372e24508434f8a9616bc1bc41d98b2e0d3a011c26504c2099c2c6859102a6008c2e181d90a3633747d787f112c6256c4f78db315151fc6133815304ca164401185c303b2146c66e8261075615bc8ca895a8a3709942c880230b86054c13087f10086146a3f8c1d904ca164401185c302a6163413080c7075615bc4b181311f0a0b2486c80ff243d1cb64c8897305ba257a0ecc1530b1a07647d785910046076439685e11ed23a5c13285c304ce0eac4f890dd232e256a396c26504c227bc4b141d984ca164401181d90b8739ac4b141d983b2054c130804300461644132851b92c6048c098801b01fe3f4c161441385be288a0ecc0230b2216342f0826504c2031c1d58415082215bc43f89628047054c2c6802303b2104c7d7851b1a1225ea28dc26719c231044bd441383b2008c8f481530b2216342f085e3018e104c1d08d310e5a36ca209c51b03b2008c8f481531e4e16442f085e304ca09841d5841b1f4e02ec11d80bd015e34c46d983df0b0e16442c680c70bb20e444f78399162a00a456d8307020240ac84484128a37)) (q (ReplayFast.packedGroup 6 0x5405980a881d321740a840cd83120e22065c71b205503264f48db4816b067c42f819481530054054811f0242079c0638ab88153005405981e71fbe03ba015c36d07e6123c95b401580f600ac0f38015039e074c13380ef047e4b9c36a86dd0d6a2c42015c07b002a074c0f380ef23d22b1c01590b5016a380a015c015220647a2012d2e11ade37ca00ac25f019600541d381e7015205540658267002a15441d3826303ce02a40a780430f423c2c7e98123004a00ac33281011c8647bc07480cd019203f4166817116ba0904801926c82e3032c2c48015074e47fc0f385510152053c0218123004a3c2c7e981010f423ebc087826725ce098c1858239182a0cdc44692df15fe138c0b889d9136e24748ea89be82e305c40e88a1914ce24fc8ea8a0283a3252425286f7069a1dec3b281d1124e248490d894483a3070c0e88a0a894b28744f189fd133e287c22481f904da363a0b8c98512224b4c4b9402b950a471200ac07b03ce05c413181e70152053c77581e701960eac2eb80a9029e199432e856304ce4b2c7218101002a496c93a880c802b079c07780c91e0a175c065858f0cca19741d585630f02465c4e3826701960eac2eb81e701de3c1432e80c90b1e158c3328781232e28c4054814f2596390c0808123005600548ff8eb31f9a3b8c252823924da2be47d68df4894b465c7e681570b1e158c1338c1904820cdc349844d241241f47b28595097a1c1475b8bfb186612946b5470582ae35346ab884d1a09175e0f380cb075602a40a791ad0bae3ac407745d783ce02a40a78f0b05d6099c54285631dc6071c06680e913e2175c84f8e430c863fd446e8ecb04ce1c14850832b1f422ddc51889c7197a46cc9154cbd9a9618445214a8d997a2a32320c2c30c823fb2065c07b0195385e2aa8e169dd703a475840cb83ce032c0b8c0a902a9032e0f383b30152053c02192d90762097c2b780a903ce03bc0658f050766053c02180c91656427c7e6826302460bac0808ba71c863bac91c85270a5e14c43c7922d1726189c87586a502e148b68628f5d115248b2054c12d025e02a493052e782aa198c0ea8ee2991f19b46478626a5c72b04352844aa45b48b412051a1a256474410a91a1203d4b868b98df2a13f2d7c84f839ea4db1624936844e95f3007c7a88af91d6919c60248670a5b303a42f641718482105c8ad817121e94b56282875c9f4313ec7d052d383862632718c68516d1348e6918d8882af38c40ab52d183e2018401452cfa2622ecc28352798d763e3493c4217842e34ca0eac52703a9321e1298c869293252451081c314ed4b362fa92709ec70b8c7c28eff0d9e17e47b1835ca38f0bec6ff4ae587d62b92038c71d00e119c68e380310ce12e2e5c58d46a597158c7754c5ba3b649da629cc5318b521be7168cd4815321bc05452138c9e484a964c5451b0a15246c345458a8a150c6c45231a46241da962c6dd0d69024e0eb8a3b01254b0e0e28337061207cc95ec22f05e14ae60e6810d117d13be277898c971f13845c78d0e98fb31f46df51ad9fba46b2788cf110755119e43c92c0809f013c8ec846699073b2c15d8a868887031c2218c8305954ade1488846a56b178c5cb524380f200a28d3d23f234d30ee2e38c3a823741ac08d50d983c24362724c46308e135ce80986291bf92fce7248d3a920323944808a2095db490c57644eb94d613ac53141398dbe2d7c165813916e923166b988c517e54ace04380d8941b1b6c8eb498198320cda470ca0d13022382957cfd91b8e42c2781cf031325273621c89cca55b01dc5674fab8cc63eaa0d7c017110606ba952c10d0376054289ac021169608da4a6c46b1941251e33b913489db13b449a894d09d6251a7dac1df1f6a039a55ec30113722af2951c8f70872292294ec1e1159d4a667988b7ea52b047c228425784ae2e0a706c9f10755380e6cf8fa288f73834701847b198d085e10b8bf6a51b2f5c2834b2584b62c9452951098726425a86fc4b1128942264778d4289e3273c4ee84e713ad139627284f114f540ee59b91751cbd1f1623787c49bab422459b4c49a1ba375260dce8b1891024e04990de982b009460d463f88c630521c3c3ff070d035606a903a872f18fc1cb4f8f86823e3a5d9c327176504de09b9108965707d45954b6383e22d8a828c89720a1116e295845a9c3b1b7c70e4a35807e28d2288c33d0a21304e1a08c12977b0b345de4c158212305287bd0f7127d143628688f6a5174a046404daf9b5e14ac7a74a7994f2252a942cb370c52397a940c395248949ee94188baa4e722440d44e5b81fe18a472d827c9c032b1c700513fa27e4772700cf31075e42b47005271850209fc0838f40a4df45d431481310f31481e298863d240d49ae03b8812a4d304fc03b86e504d111460fb8af708a12cde9348295852a2cdc64c4295852a0a4c65552699a4e34e414c8c96a4cb01e4931c0770051400636790009ba308a48ba47a78f4e0eca6e6cdd11b9948366f58de10c92379a8fec53304d137fe51d827c9bfb350c8fe8ca29b5341f425344eda41a13b2673cce724ed0e5e1cb84a694ff29fc6bb846f195536566fe8dff1b5202146ca45d187261744216525f81c623fa04cc1630131482e2588a38a37742449054a5b907e3c52527d08b11e1241e0e38abb085d23f6218856f2375) (q (ReplayFast.packedGroup 6 0x3884298852b0bf231ee2268eb305fa43ca630c32920e131666768d28960f093c2af487185fe0ae4583887085ff14ec17f446582de119260cc5df1a692e8659b89da936b177c69b492f957e3d021b4c33b06d1175e36b86cf0992175a491c6cf05762bb2389c70105ca1c4a287c33b09d20da633e850f06d1246637c9028861f24bc1878923061a2462187c30f063226d25c8cf3d179e439a253cc61094d2c9e0e5851b05c22e1251bc48f146d2566171826880db038c036490992120c7c18e89589213242418d890c95df0bac5938ab19e2e2d7a43cc6cf0e062742382ca4b25ed1b1612582688b1742142b78aee8ac71a047f940b3816633820f1c02304d106560228a54816b02d40ca85530d89072684d8a1c832b065405a8553066a007c38281ab0c32415c3c78241002200f489085630f320cd40f181c903561aac120858b0e0a011400f879114aa23c23c8c83d2405162e2fa86d313d2093c90145638aa63a5c2188863240617d44f44195816a154c0228335003e367c02180bd0a02494c80a8e611cda06544f484170482169c04b90f50496158c1d1858b23ea456a2c5cd9f0a022ac43c892512031158e219857122b61e447b641958bea49ba05ac3350d763b6443c8faf0a52010c2b18241250e011452a8195039a074c4b589e901fe02d42c54195866a1aec76c88791f5e149c2b1824122424a1c0228e97032a04fc54ec05f0761065635d81951cc64b1243cc335250e158c76c82410c321aec89080451d2e29543d3c01511e1158e19a86bb033a3b6405980451d724a1c76d86c50a523b7447880c5885a3a5c1d18fde80eb047c8104045866a011403a8191018a02cc05b856321de02ac05e801f152a0bc49734075866a011405b85630156007c03a8663161901d619a80c500ea0114059856321de153c00f8a85240a3e0443c8a9d0f4d17362e68ee6953b02dc19a801f153a069c03b8890953b02cc0df81e514af08ec8524563866a031402280b3016e1aec0ce801f01560bc436e80bd1db62a1476e928708820e942b14a0b8d9e40ba2b1c42d11e1011600a8045066a158c2a786bb048214a4062801f21de162c0ca8a0b045604841784a0b808a0cd42b1854f0d76031487785290482162c0ca826902820cca2c5c24d14ad011619a804503c201e49354045866a158c29490570482149c03a804516fe059400f81bb1122402c12588271e21158e2c58563029203142b1858b002a0cd400f833324d1158e0628a0b0b26158c03a83aa94af25ac5d982689417031400a90ef066a007c50583350482007c30d91b4940325cc16889e28b170cd42c586dd0cc6228a36ec01f1415162e19a90570c32438c3828075018a007c2c98f810196162c2b1804500c622445bf458b874a2a142c9871b0ac2295c84b83d5232e28c20e4c1c9140101d62a886c5074e162c19980c5066a0e84120807504d208b4115908b0dba231a43cc6ab0d4a1b4c8f046dd8aa21b1419a801f1f5e010c2808ed9082e2a748ad9019156101d603a81e30a02436a2c5c335003e162c37c8663111a1ad22c5c5510d8a0cd42c582408d8b02f405b878e8b1703141d383350476032c2b590db2531031619a801f0df621e435c8f750b16031486783a72531031619a801f10f23dd42c685912062099437d8335003e031436e8d7105d5162e37d8335003e2e4443c86b91eea16342c8918704ca3ebc0ce82410bc209842c58ba10d8a0e942164ba19f520d141758022972314045c84a57a39e295a5c8c335003e1bec43c86b88e5f0724397809b16fd1b161d38fdd04ca1bec1338335018a404417586dd068a078409881491eee1b1c0eb86c50dae18f48158f748dbb03141328267066a007c36f86e70b96248494385c90b8a171c00b82eb0262078436e818d016e02ac67084430036455c11d90a08dbb078409883350b961b9c36c86df018a090470c853f1f4638da062c6fb230e09941338335003e2e4437392530b96248494385c90b8a171c958801717420904110919712b6290c28d86f511d21b740624ba184ce065c0c680b70156008c3638ba0972329542c68a550df6099419a801f0b0e14b460c8d711721306637d8335003e29542c38eb50b2240c25c8c6fb003e3ad400b8fa912c62c225bec52f0a5240c458d4b77996a0fac65946b392062e4233fd0b71eca19fc3594185836603740c24b5d80760542570cd3319ee3602327cb7d0c9e19346c3494d9e9611c217fc2ff136111de295852715c10dee1bd848512990dee6a7846f1935000e2f4800b000611dc725837a96473acc85390789623050482b411d8bd603cc08e4af9931e1bcc4c84ab99c1a0eca268c4d1082a3ba41c242c59f320b142fa82b2941722345b449f1a226196432f8b969293388490243f1806a0fc480249459ce2370c6ec846b1bc124863688f8890c33c0c4c2485f8a4a2c8a421c3850576227a406cf4b1e9e04140a847058a0206aa36ecef310c11b1e02880d88d23071c95c45d7857e08222b5c5010d750d3e683834e8acf332c165417b8ace05ec63f4567998e31640bc8e0887db31ec71183ed1c69129637c928721da2da20f1c1e310850db63638df884c7159c93a406d8bbe01b20f3cd5f19f2342c0428d6883a328a48a289a082e348ec28140ef8a761a441c240a99dca332a03dc4a30ad617dc322401580f6) (ReplayFast.packedGroup 6 0xd1c1a082eb1557005485c43f9962e4b6c55583f9006a0d1c1a0801504d208e42ec8afd167a37e62cd85b091f743848cf4439947223ec21c8a4c9be71a9435584c89bc315948e54a3f83e21af42e592071fe116b62d6866e91431bfc7ea4773917e10ba38ec0491142192438e472b8ee61caa38ec71d042a28fa572c54b15c92ebe9438a54814b177c07180a495bf141c20b492b83ba2c82494cba5175e2eac2458e469217424c24384811c1d135e0b084d715be39a238fc90b125624a2035c0e3005a1c7c3928ec300d50af615e8d96856b0ad43aa4dd98ea61d8476a42498b7a09226e3c2a1053a043c8654dc3868a190c28a4d698a5a1ae262ac6d918aa48648be4b1da07e1e3c00880131639355e00a8a94969b0f946b44b07847e3ae222dc53708b528d63718a34925f441c5a64791803e24ba2e7c3670b9d15362d08b068007153400141f383e61e4256ac1e91ec5007600e8d56952b1b8c54a49238dbe248a03ac12d00e92ace02c8ad4864f0c9c5594c3b8b0e30ea12bc05904ad36d60f092549b1f153c8c44d87a3323d126c0c01f21a935de01c9232918715b446145b18a9616c26b7c1f31c2502e600f80b88a2f007c28b4d6b86863bc26afc5531c49116e29e845a9aaf003c9404d4f8a6a371a428c01f10a135362a791ea83fb07f48b64d0b85660f1c73b4d07867a1bb431786ca92ef007c0f0927292c31c744504475808639ea239d29108e632ac23a8d7688e711cc2468ca092273e0c6934909921225dc4b083191225265e0f089969a0b19bc380826899f31bfc8a84a519d06333a47fc26505ad1cc60b383c115ba0e4c59944e78a1a29642738a5111fd16a679e8bcf0b510466019800b86ee1e3439883f10016046267bc5df083e0f94857826f0fd533b6032815299c34ad488b426f8f5210fa006c26f0019331e2a88ea8997b142c283840916a73acc5ab80b122dd2bde0fb8af721ba016402e8b52996b038c5fb4cb380c62afa63dc1c7037e06922e7c1ef2209158e2e785628dc71b8c632c34706823182371cd670b22359c96d83a723d2441c57b81f70dc60d044e84c61802a09a2579ccaf05652b1e08d8462928f031c8fd472f802a1e7a064c72f066a02b40f08ead155a03247ad919d0881032605682e9002a09a4397823921de032419a8797155a251c04381e11d5a430c8ee8ac715e63c945a5c1e1018e01e403b81430332265a579c0c7039a3f7c06980cf00ea490a563c08703c2031c5948e0100f201dc0a18997033209545c984cd2231251e11f872f802a078405680c71eee022442f90cf017a02dc178872f16a623c40b6c01505d205b242fc1e1018e2dfc84c92651e6102260f080c7034e06ac798808902c200e4931437b86f6319213dc94718bd074e16d82cf12d102b606381e102a2054c03c82f11eee07840a88153019219b45e78ead018e01e417881cd065e02ac11c827b10d63a3c0568e808193005406381e103a6198c0a8815300f20e9c2c48ead2372073c0648ac711464604197823904d24774435885f21f222ec480850d05b62a32563c0c703c2074c3318aa982a2054c03c80ab05e1074e06381d3088204bc8fd81d30882054c2db82e9002a09a439081e101923ab40438ac71bfe1974257858f018e46048a686d9107a180439a879989fa23c2390d1dd0baa08ec8a641d3819207847568f7d03a6031c57981e100ee01e47578e21155209ee00a82690456096a0e9c015018e01e403b889103c2050c87781d68193005474482e9019205b606b8268819307840e381d31fbe014c00a80c700f2021c7568e8905d2032401481cd074a4b5c33285890b1e036412a844f112e1aca064c0cf04d1021e0f080c7068605940438ead019209ec0a7879902a2014c2c8858f1cea162403c844f0e4214cc01488bf13be48240b6472186522d2a056c0c7015a10248c0427b810e09ea064c1e1010e03242c2c15104f7078406383291c6e3ddc05b82f0819309ec00a81e1010e03240a187990b0a05941948c611b6a069a13dc1e1010e03240b2834300a6031c390827b065238dc7bb92108e430ca40f0808702ca068c63d90c50e4131ee0f08165010e2bac06480151d5a0a040d3802102861e642c28c6118f644c42814c7b86860bf41148b930d8e265621583a88b0b0d0c06386f9065a1a1480b808f0d6a3fe45c9887d0d8d03260438441025e078406391fb1c6d021e06480870282048400a80c7023e05943cc853305d20ca42c28305132a09a24dccebd010643022c2c2e705d205240f0801520ee39bc2fc86670dfe09a2064c08702821e64090811f0a660ba41a18015018e197413485850a7d021e090811f02ca0d0c0f080c9046a26e42f38087065239824dcc8731cd60ca460d487383c20d0c0b2811f024208bc11ac0c70a3221ca064c121023e0594063819f1372032460d8c7b060a39bc7108235251632ca11ac19d033e048408f8165068607840638533046a48d44394cb3833e306c09081e1018e31fc95e853898ff00547b4808f0d8d31ee1a186d91e7a40f434492e29837059472d83009373048408f81650686078400a80c7163239ac5578a4b0a6622fc5c18fdd1e7a4242064c19f0242047c0f080c7019222fc29c82f11372067c1a18e6f0502396c71085310a5617e404b8c7a8193031c0cf83431836032473782811cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1874102819d202a0114647420580c608141cec01f18d5081603180eb017a2a52031c6630cb61be4770801f002a018c05b80ab017a36e411d82f11c461e7c2b18b99002e1a9478e86e51d9d018e0f080150cb62c44031879f0a2a31941204063962202d40f080150cb61be4770801f0c36187441e8261070a11343528681114a39840d481490dca058c10280631f620e7420c88f084b309644e846e582821b920bfc17f1a0d1f760bf87dc8e7f05fc39f474182fe1d020dcc17f03711cf60bf873c8d9705fc365481b82fe206a3a2c17f0e893b6e35686a707093b6601e8e809dab112c2444ecf96c22c5a73ecb2b12f9337e0908b1684b309646c84bab9efa39f25d2ca4b041924a60988b1687f32eac5d2892907f2337a765c141028e28d275ac2ff107d319e2a786d305652f160f490ac95fb2d3c09088be8dcf45642fa87a10dce0cb4043862293c3150c4f045478a8e0de2555c0bf0282051c37049fb81d63122059c197031a014c05942b5856a201216cc67713f5014675a801500a22aac2c88051065e08fc16c895a95570cbc13442d985b246c2028ceb5059a005416c8aab074a01e40288a9518cd2aae75a8015018e0b340f08aab12b62f14199835d0e361b3c36683a500f201dc7619069152a2bf44bb8af11e9e43ca555c2cd22ee2aac75ac015059a078475a8a951146090409f8a2f1d952a5654a80b715f93ad616c82cd1d6a0b640ba82cd047e2f2462c8d551d9601f41f84ecb859a031c761c07900ee21745864eb5847e2e0246bc0ab16190b661d3803d002a0e8c166805111e235749728eff03960b7c16c89c7139a235a028c0c700ee22440288f430bce09a41978afc963b3eac3568b1c980b30141ff8bde9c0f30841ff8d369ad335a4311447b9932381c23d490b921632625d4c27d175209fa758d2c11d8d3a6e74d8384834708e411d90d703453abe7d984409d23003c00c92ac9d0707840638f77159d23b621b84b111d939ae0638533045639aa738cb7f02c6217a074c0c7024204fc58b405183c2031c0e6805101a203a2735c2f103ad2e065c08c5896bb04cc0f08b1716ba3bb2734c5910e6e3d5a54fcaf1113524ae37a8a9f125535a606586fb091115c680a85711ad12bb66b88aec9cc7152469c4e158b9238526aace631841316662c8d5497032e0473184051b0b36141098cfa9cc730c41098c1c8c8b19141c242bd986246546a341c183820af22d6c1c10b592cee0e08b3a850b07041424235838208d25a5c1c1169533860e08ce090e307044384b3f83822cfa578c1c115e139760e0924a816707040594a2f838228ba359c1c10d6527c60e089f089a3070426844a78382129a5c8c1c117211c160e0870492cb07044b244a583821292421c1c110850bfe0e082fe93f307044fc40cd838203326dbc1c11b6d396e0e091c69c9707048f74e4183823ac2643c1c1190d37fe0e08dfe98fb070463e4a0d83822832027c1c1009d110e0e08442812707040494adb83822b6a690c1c11a41214e0e088529bef07046fb4dd78382375a6dfc1c11b7d240e0e089029adf07046b74d5f8382357a6c8c1c11b211ed60e087b49c6b07048eb4e27838244626c7c1c11b1d37c60e08df09c4b07048bd4d4d83823532711c1c1223928ee0e08a3a833307040cc4e1383823b3a5e6c1c117991e060e08780972f07045cb4e0d83824432701c1c121cd38060e0915c9ba3070475746a983821aa2644c1c119112e4e0e08b929b2f07046cb4b4f83822d3a5a3c1c1168d292e0e08a4a96c707045b140098382002244ec1c11139277e0e089de939707044e548eb838223aa44fc1c1113d20d60e088349043070441047e983821fa2364c1c10d911cd60e087348dd3070437446e183821b8236dc1c10db51b4e0e086d297a707045e945ed838217b23dbc1c10f6d179e0e085e68a7f070429f453b838214ea292c1c10a4914660e0851880a70704029451583821452227c1c1089d11360e0844c88970704225438d83820e321c4c1c1071103ee0e080fa870b07041c241d78382075a6b3c24d2441346e12992a6982f09847ee48b58a0e1034687448ba1ee305c45a8a6287f3122c1fc4c65838228bc11b4bc3a4e23e3259ec0111d212cc601d87a095a7070459f924c81df051c598823915a60704332844f1b7e1a140e080ff124624bc6df8c8301dd2b4e5988665167a052411d823901fe248c569854d1e0a4022598c0ff12462cc400a8bc3167a25640e085e11a3614fa5e1c0150bc60d6c38d8dd104d12cc6598835b05d52b4e0e085e115a52cf60e08229049e36fa598c629125e178438d4b1d838239743538faa962f07040f08b3096130e0c24e48f3a26e23ca57ec0c71c4d2bae24184851955295e4488aea880707844094119880605e408c46e7a0ea1e82371cf611fb11b562a583eb21ca1f62244c1c11f510fe62448caa868f15443c7429384a63f4a143c2870526325204fc5511f4d027604f809d1e8d0d063278bc31a610b5e00a80be839f45e412041c186821b8c16b81cf038243341a34345802a295a1a0c2d70dce1b541a083a1074644521a0c3f9068a0d041d891110b220bac8f443f985ae0e9c1a3cd6718c90d0e2048b1c85af005416b86e70daa179487742d7868e0d045558afd16120fe496d8343068a0d1c1a091b10482390416b4afd868a) (ReplayFast.packedGroup 6 0x417441587090fc232842a1857c880339541738b691eb600cc60f8c1d080230b2650cc33006632a264ece551d9a2d9437f83a70bc930ae650803318552ed6653803318612dee613803319392da606385270a6233625b2cc250066326a54ac5cb0b8e17248329224925718ac6ae8573125529c67e9927f0bc9295e8558801812a075a383d2a314611bc62e585c923b10d4637883510e0d0c5633b826d062a0bca376c6ed10021a72485c56f1b4a10ca41bc42d0ee603fc85446e7952a1b9a387c4690e1d0b1e8a7842f0be617d43484093858e242c17383a3002a0e9c01e801f0292052c03b809314e2021c0448a57081e449c8628ba916d220fc41b4a7180ee00f400f801501262cfc014814b0286242c1d183a715b60e6c11d83df081e29c475c86ff0bca4b0475f8b9b154f122c6ca4a71829232643d1814b05ce00541348a0714e209445534a719b2a29c46a1409392161e8c03b814b028605241d18015074e00f400f8403012609a45b28a33048200a4125824d1c16093c5e98caf0a0e444c8748b688127052c0a182e7074e1bfc44588a100ee005400f82410bca4b045bd8b8301260c1470c4b7b907a48f25b2c077007a05242018c9912161e8c0a583a3002a007c1348a330482422c014824d154f14947024a718902143251fc43b14e128ce4ef8b3f0481242e0a4890b0aa6420400f862303aa14b481881ad007a052c03b8a570746050c51991f31d02326451f83a3074e102c2078eb9124210b47024a3f803e0904517802916de44d44e4824b13a1242e03b8149074600541d3803d154e242c51f4ad784ca0baa485cbaf15ae20fc78a90f9139e0df44858381250e031256bcac708f61434845826906b60b8c5d98ed7113d2a9e4ed883f158e11ec5344a3f947e35748348aa7107e4222553cd5d20d22b1c23d8d431a9623bc3068a6a947f20dc41f8ac708f62a9c5354837803e3c5487c89cf06fa462c23d890b1d520e040148403176a453a163c07707460e9c01e82c71aba4b9441b85530c4a188c2fa8a55147e3bca41bc01f16f62e840a2813f15ae00a409180ab145e0902163c077074600541d3803d003e20dc7808f0311e20df4782903103aa18940d68f5b16ca17d41634f0596f64232781c077074600541d3803d21163c0c3714f019ee23c044d38f03803e462c845802905e209a47a481e90c4605445bd8ad6906f01dc1d18015074e00f433687a30aa63a04134908b1e0219b45c8824b0d9e1be41208c8f155a02bc41b8f5a9e033dc445d4ef39ee235748348db31a85381600a89391c0a14325d0cb7b0cda2e82778c3c3229d2b5e07f8ad69dd7361c3364ee79932349c1448d129147054c00f88a300722c323a0c4771f01091e3a08757048d3b96098918e93930974807483d80ee01e455f4811916224ca3c5c6cf0dae1b7c84886e88233031c41e811880db00b42a1806c8ea30cdc8ed8d268327092c68082431a6e08943a8878b102234a41d38f3f17d506460c882410312064c0eb49c5806e466a4ddc9bb13923d344e2407588b201d2771d1811ea52a0e37a86f115051e5624387949dab182c30889dc9d9f13648c1839a9d6b04248f842f7870a0bdc3744ea19d6a2cda74fcb851e56269a14cc2991951391e2b792929c47182c7234781a1163ef2007c6ff0bca171c6ae92c11e66449c1d983b11d02154c6cf8b29001e00440208cd90f0233e42fa8b7121e607140de81a51151382e116826881d303a420145138a263aea6c3c3a702a5341e1fb8df892e348044b84cb99db633d235ec6bd0a15320632d8edb0c36187441e4bcd8cb22e5c6334ba7806a00c45ee4b998d4a1aac1c2473fa0721cfa3b4c2d10ed12df60f482e9200e382a3f7c1bb0fdd2dde518920b148504d62308f011206006c09a927f05952d6e11c91dc963b1b841204b1183d204c4878471d842a1c72555c4dd1d3e2ab444b4a959b3e010c2fa87a10a022cba51acbcd18c506d60da85f3239d06460c88a34951b08246c38ea08cd319a45ad86391ebd26f676d8622891f328c2478d7e92f3031c640496d84da34924abcb771971243601f8aaa8d7b3e5428346b7a0a244ea1f4c8dd11790b0637c8063066a1ada15cc95705722434189896c85730c644de411990c61b1a081c6bd0bea0cac14181030036008413f8331234a1ab435381f502321b7c93e82c905720ecc81588eb16390ae600a82b91675046611f85f506560a0c010827f1e2e1ac4777915906621ab435381f50c0a3b6c76a884316fa0b047d88bc908320fa44ad8a8d12f22b846aa8c590232325a35ec23f0d6217d40fa855306560a0c13f8eef002600843128e810d7a105a42bc4170f1d1b961e58416899343e484682dd1201082e264820a8d7b1ab4353860510fa43f20f1c3350bea078c13f8283026a058400d802122b2078455781a70d561a948af81e102a20ae6421825504d2172406c41e382ca405c35e85530bea07d437280ff05720ccc0f0926f011e093428c81e285731b9407f8e6f02ca405c35e85530a9e051c0a482b9024235bc1d746e582ca405c11d8b7e8d7b018c8404681818e1af22b1c009174d018e19a8062840b090c42b883c80c7021c03182050ac6228a0f9c1f30481158e1028063003e187412081e1023e04842b18883202a08cc0c582348ac7018c022861b0c3a323a102c0630c36)) (q (ReplayFast.packedGroup 6 0x21e48e4878e801f06a4090811f01322b4c19a819b0616067c02380c70bc2171c2e285c9051e21ac20b82fd001d0d9e00483b0801f02642f086d90da21b7c090811f066a062402381e1001d0bf620b86df02922a3c972906d12c6188c12cce6716b2270c7ed89ba801f031c1d98155001e1e3c8e48258851f031c1ee801915e2024454e8cde8133005413480150352067c023811f0242031c299825b23ba06442e9813f025e050409982f100be0ec490a90d915720264022855106160d1c1e489490c0622ec87c890114b2139c16d827a8353067c08f812103c2005406381a91cd608b40e2818702ce22441308077104e335420b88f0835308e40d442579b6634c20d4c23b03c2067c02390f50242005463b81a91cda14a429b8e0b0b4a3ad47fb879704ae05244138857083611c4383425783c2067c0d4812112ee01dc793422f9cd628bc0988d96833f067c0c5811f217a04840f080c7048239ac1178a4b1b2e21740988a2e845f005408f90bd033e07840c58121048239ac1348047018e08bc2e282330b4a217428c800904ae0a3c5c99030851f14dc8ba82410b4a005413485c521ea3dd414782fd06ce339c2d08aef10fe37ec6118d4919d634fc0718793180d0d9e4428aef1b650bf617e85a1224d0bf657788ee851f404c4af89cf1af616844ed8ed51afd095e063811f0242062c0f0819f217a0904117823305e2075c45f8e6b18fd08be00a811f217a067c0f0818b024209047358269008e25ac364838d155e2d3c01180b504ae37541178e8712bd095e3118b2f0c664b92117cdd511de1644336406992c634c2023c015018e047c090816508a20e3445f8329008e4a5412b8240808f021c00a80470d1209a4196845105d6047c090816502820524194904503c2333c0348f4f0c46031c40081ef1b6649dc947901f0d3229ac23688c483df188c6bd80f992ba35fa034d06b1ade39e2023c32908a20b8c60d81e10242047c0b290450d1209943c582fd045e08ec04386850c4605046b786d7095a1a3c8998015018e0e3445f8ae71706011c6cb8149248e005469281ef1afe23bc6d9887f186a352c6ad828f19fa358c6b6882b00d20d9c07c870a8f170b8c063838d117e052418290770a5648241ad8aec8d130ca40b2811f024207842999259103e2abc34489b088a30ca408f88730482306c228878a93e741cc77f48f993e60b22471c8d911f20b74471478b823e3e143c58efe95f70f1420a4827823e048406388bf104e2c5a0bec17d177a34c2569c5cb14a51a363468afa92f317244bc439d866a0e7209dc13b23c903ae0758ad2838307140e045ad8c6a16b24f4c52719c5116e31d845a865b0cb44f445359d9a2d92101c53504052a0e37b8a8292fb154c8f9454d8bc21532378c1c7194d007600d801c8bfb099c3784301a12205942fe83008ad715ac93c4443888625f2685c0c71a1531f61ef92d483eb07d463e404f8db6013a6c2c149255d36067368db48e6313f43984d538dbe36a253ec34914f934166c28d36830b076c0c246418262190255ec01f1579338e2989108999f18f46c040cd828e0332653c1bb1cb505de0bb8d54852f0a2c14b8c948427325c6538213192132ee6558d250512334a26cc4d9091532be13090b09943306469b4c9d837a07347124c6783d2017c0aa4c2b86aa21a661088691869309628b883d1e4d27a64f4826703c63e425f7cbef04ca256c6988bef184a0e841d18b8904ce2ddc94183911709309613383410aa20e9c8f148ff9ed23d0a1a0c3b107462fbc1a08d5d20d22ddc5f78d5d1a6223fc68d85e50e06256a47fcd3117de3bfc47f434197de420c76c83408b53382c2d44bef985630946cf855317de054a615cc251b3e361a612ceeb00860d1c336417b82f624d25f7c3a309712ed691789be974f07e415a4b7b847e024a5b4cd31090a325a4f9cf850c7a45d2279c4f319c6333a105c6a70d5a3224643820a8b4316842d2844e8407149c2978203239921a61458c1e835f1be4353861d035d09ce5d98e6f04e520669108dd6901b0df41d448018b0e3eda2fcc5f90a7d1e7e185902523b5064e0c98c208ee732ec69846278bc2319a2a0c637018e47dc02b802888a710ac06386d3089a189a200c5e908da1254229438f818e1dca16acba717de00b461241b590d2354a082c3c311063412019c8bf0052200474b40058a4e14c431a8c8e800341747668b65036a39541d3866d0aa62ed41d18b7b0ab2005406380010c8e328420085430bbe00142f9857d19b21f843848e8d071e1074249910f08c6041440c82d50686327c0198c2885ab27cc056880d127222ec0f48acb05aa24020dacecd16ca395432383a7036a0e8c82e840180022ed46158ca116f612542a185df0ab215041c741b59caa3b345b283a3193a39547668b6516d206d42008015195e422c3cf4cafa1f2143452c81150c2632aa64ece551d9a2d941d38b69036a3d7431b87370802117c1d180150df21e7c8458aff11e106d65c9865b16520e8c34181b51c3d2da62008ecd16ca39541d391d30aa617cc333c015040a1e7a200cecd16ca39541d380c716d232742e2840123a6005c5944401993a1b7c37f8ecd16ca39541d384010cce30762a985f50d01100672a8ecd16ca0e8c5bd8c2b1d9a2d9472a83a7176a0b9c5b48f5b0bb2191c2ac84011922) (q (ReplayFast.packedGroup 6 0x4bcc0c58623010e0b9c86189e3137e27f413681e1155a2e9460f8bc90221028650f8bd9014104464b982e713c6003c0ba801501920984445899f0d8e07e403e8d8d186e0fc2033c9bf1432062c5128613001e32ac08a81110056063c27182cd061600540f0819109fa06a41738aaf144603040d58d25036a07dc19489fd0cee09c41b28815101e1d343a9825112e623944478893133e20142e085bf0432086c12280670af2088c7a341b5944626fc30982cd06162d7c4e88f8b0c561bb40cdc677033506ae0158329032213f40d4818b05ce288c91f802b09c628644df8a250c260b3418589fd1e2e19dc1b288151006390c7c581c8835328644df818b144a184c00789e305d6021c4fe826d1a4a067e7598ba918c5064650c89bf0316289430982cd143e06444f182eb010e27f41368b451a4a287446e8b7283370ca44fe419180560c2c0c58a251432287c33a84e305ce288c1b288170eea0ca44fe881d23f228742238e4283170cd401540b393c648744b640a196e62d1450e402b937e003c5bf816703c242640d5801511ca05d40c58a1903221a4c2808a11016a02840158bd903c6018c81890c70166255c42383ff08f20fb2015c00f16fe28640c881ab0a02284405a8c6309ae414c01541919432003c5bf816703c242647d28dfb19323cc40498bbb17b2455c3cd90408317003c5bf81e1002a062c05a801503c2003c5bf818b1f4a37ec0498f30831728640b390991f4a062c5128dfb0c26303c5ec8c5c831728640b18167213206ac2808a110316414c5ec883e831706ac2808bcb03c6018c0c5903107b5062e60783f3051a30fc42383eb187906267688a62830f03fc49181f482e3114c1cf4117999638aa07cc021249d03ce0638e9081670fcc62980f3051a045c395832081330974007832f03c23ddc42f80b7008e02640a18089031a075c132855d0166061c197800f03c23ddc42f80bd04ca005452d8189001e0cbc0f08f7710be02640238143011202cc05b80c700ee00a40c681d7017a0b8c132855d1d6603e454280450e36062c28140f9831a02f405b83a90aaa0e44213842b072603e40b8418981320cbc171800f03c23ddc42f80bd0112099405a8ea91d56140c2948189031709fc5ab823b039d0626007801514b5061e171800f002a031c86786a301961bf40f186a507521a441c8842b1419055600a8f14827700544d341219952324c64c8c95193e0bbc57240f98dfa03e411d90170d65047e29c8dfe8133003c0f0832f1eee228a023c00f03c2053c74180b720ad003e0238015018e047c0908099117e003c13280bd11e103e637e9186808f0054063811f0242026445f800f065e09947308799008e0264007832f048225ac29b81e1002a031c08f81c7011e15742d2852f024214cc0e68e19117e488c7b28235018e0b8c1ad8af50c890266007825d01f207140c880c7024203e4448816702c6062c023800f01322b54836832f04ca157411d923d2016400c29b8a8520623c6c0aa814906b6360409d8e3482ab397c2788ae112ba25546f58d25054e368a07cc047001e026456a906d0aba0cbc2f3838d169e0ccc3118e5f11de3a1c07c4099801e0cbc023811f0242078494a824104ba026486b822f046d0266297820905c62a5c367835c801f011c0f080c7033e003c94a8099030e092c11c8d851cda05520c3c1e10242047c023800f0132061c0c881c5027e04c44f287050761061e0e385331052353c6cb409981320504007811f024200548fe86c5032102660a4800f023e04840f08099038e14cc47d91b6813305040a4804703c2031c0eb8cdf0322058c030824b0bae400c29f83b0801f06a408f812103c2031c0078241030e485405e8d57001202641a383aa813306a40078241017a355c0c381e1018e047c1b39214801f02640cf8335001e06242c8819b16e61d6c4338b291f45066e2c886ff023e066c8c1901923a637c20cdc6d9110906260c48047033e047c0078ea70132031c0cd81b51b6607bc12c828f23061b5c2d1868713a22004941428f9e9617ec29b852b0bee471429f928284b336bc87f41ef8242031c72e82591b5e3c1a0dac189008e067c08f800f1d4e026409081e1018e2d7c3db8f9305d63da44578259173e4aec7e7419b8312011c0cf811f001e3a9c0d4812101322b4c0f081b503362d7c1758eec833706a4090811f01322b4c0c48047033e003c75381b503360cd40638daf1e9613542fb853f03dd06d60a4864100d1066e0c4819f001e026406384db2306168c34380cd90024b02007c11f01320cd40cd8015033e011c00781b5110a106c20b8259019a178c1d08dbf0fd23a141478c2d17ea497c6bc428f8c4621fc17e8451051e32d4617445197f6038c61942fd9a4a30d465a80e317e230243878bfe851f11fc34b8a6a819b067c0cd81b50132105c12c8335001e221406642598312066c08f81e1018e2bc44e540cd8312078406383b103de002442e8091019a2d3c9418db2836b06a4090811f01320cd40c4819b033e05d406381b504b222fc4458afd019a20849418db303dd06d62ec8591068e1d7431189c302ae2d646d58c8b1c9e06d4289425984b20f541eb852915e23ebc1d94259824206a4063819b10d6003c08f8099066a0c2c0cf804703c217943d58623051e05244f9906d12c60962147c1550766) (ReplayFast.packedGroup 6 0x1bbc5be893d1b1624543b4891e88a71e8c229833114d5114e12c8a0304ba269453384530186076c33b815b0b7a1bbc3808b7d14be362c28889ea88a719dc4d285bd0dde1c0446888d916fa23d46c588df05a2419a228c00f1ce1110605e88a4886b0e441e08b328853003c7a943f384d23f4c93f8a5487db09a41f5c35504810f6e1fc875d14610e2e1738feb0e5d0d9e0078402844712c41114365801e11d2199d1db01250cbe55f83068643176c3ef43118bc6189a180c32b0ff90bf611491dc85df04cc03a42d9802a1c1a153c00f1c5103a603b807901d10a5e2ed86951035023e0478097086901661038059121509c6057841682cb1c040b2402f8e0200ba122c0c710010026004842b073d08766248c6880a3005447883a52116087406383a700f201dc02882cd028609c438d8a85120e2cec0688245232e1d748c88429167212a4134835b05c63a6a122c01511e201441d2908b052e03aa028c01500ee0e9447880c700a2091410e83a72361014600a89a700ee01e447883a521163f7410e80c7074e003c58680211aee01446204297813209a2138c01511e20e94845821d074e1cbc03b80c7015a3104122d11f1aed087600a88f1074a422c7ee8079134e091400a89a704e2279c47883a5211626840fc80c700ca15cc10e874b0ec2394414b8a391d0a04cc42c8fbe852f005447883a521161cbc00a89a704e2279c47883a5211626848418dd9148109c600a88f1074a422c138895921163f7458c906b16ee34c2138c01504e2269a147c35905fd0a2600784b284e300541d388f1074a422c8d68079048b23c484582cd018e09a412289e702623e145888a8f01fe4912122c2d11e29079637e81e5048903de00780f684b30c8c3d140ad801e02b2122c25d107508d653482e1130908be31986008447005443f8a3f1499080e86f894a83eb28542d741ef80f201dc06382f1113605420e7cf7d1721032600780c883933a4c98441b58c8242c20d8c15b0cee1f720d5c1d70a4a11920bec17d0cda26420d4c37f08b649420d3c5e30d5e1bf400a876d04d1067e07f800f0245066e33b8310832b23cc84b419186aa308a0c7ccd3052e32ea0c5c4f314a10596441866e82c73ccc06c4161801e262208acfc9237a3f2a088c00f18d503361158b1c816f1a3415940b39e723a141d08d5c805700ac4b94067802a031c17880770d8e2c5a015c02b047608fc05980c7015602dc178811100ee22440148b170bfa0654033904506020334848406793fa003c015823f03c2005406380b7022201dc44881a709c602ac01480f105e202cc130883500ce288c0ba8a25247e19dc4df82df0c1a37ec1c58115012632644f188152556200c50e862d2136194c7c5857918de39fa08acdfb18e9044601580b5818e02ac05b82f100eb003c220406780ea019c015800f018e02240598e69175902ce015801511ca288405e80a1887a284203ac23f0055019e4df8167010e003c0f080670616336c27f81a680cf059c00781e100ce069c27f8a19144a184c05980a11bde01d2059c08713fa003c0f0897301663ab44f140b3854a09b41688dbb218636b203ac08713fa003c0b381e100ce069c27f8a250cee286430984e3002a239416682e70142278c4b98763062a1fe40d8869d1e761b043618a2104c22e9c4cf4067810e27f4015800f03c2068403382e713c609b40798947001e078407980a10ece1f0c1738b2313c6059c01580c7028600e459f8029021a01d42238a1d143218c40958cef09420e0c0598d25090e11fc65b40b380c6198c59483a88143021c015800f03c20b3417389e3176a287409981370dc2053c01c854080cf00ac00781e1018e2aa2015c00f03c200ac1858a1900ce26fc05087d50ee202d404389fd0222287c0b383bb09c613f427f8a250c2602ca088ced120de09ac73289e2816b02843ea8771137e019c015830b001e078405a81a50776071c0b281631ed6287c4fe8ed120de09ac4f18f850c82080c100807916c502d651180a10f96203c4df802b0616138c79180b5144a066c63a40b5943226fc3088501142202d452340a18056028419a8a24814326fc0338a190056003c0f086930c260284271818f0222021c4fe8161143e13f4059c115155a06440598693155a28440438a19137e184c033802b0616078450e818b13fa26fc4f190c304da486c61c876307fe1a820c8c02b031e26fc50081e103172c645598aae822b13f404389bf1432003c0f08cab022a0a246928ead033d058640e91f9143a111c5b94115801e021c4fe89bf00ce286408a89e304da34947598ba91541045600781e11d5904464df80670056003c0f08a23065227f41c5903313c502ce0998150814328644df86130d26019c00781e1034a0eec0ac8165143e1c5c16c8973098a27f440e8447143a2dcc511862305be37aa033ca1900560c2c00781e1137e062c512861300ce06941dd816102ca287c38b82d913fa028405982e714460d9440b877523f2111c23940b3816626fa050ca25059a188c17380a113c5019e0c58a25137e0b34015800f03c2063c0338623155a4bcc04382e713fa278c861897304da2e9460f811108824a3c09683ff014213f450841118056062c033862305ce278c04389fd031e28944df82cd001e050c0888ed9165e13f474a80a0822300ac0c78b3b00ce)))) (q (q (ReplayFast.packedGroup 6 0x274a08bc0c7022d0fb632e83551e5a23ac19b41f1834e1b642f090a90a9a180410283ec822f08fc0d38551074e010c1d08f0f002a045c07f892304720bdc9028a5307d9045e1aa8141001e051c02189d1238a1b5c36f81f109ce3dec1c08239022d139e4548337038e32ca26dcf4522fe481c7a542f78bc2178c17b44d7802a0fb226ac5910e5d134615b835906b63bda264c7ab183a449a262c305066512ce15b90b088f342c400a8b1104d111de1aa87a2889702043888224884b399c60283df07fa0d0c2128faf192d10962128c470f8a310a1fec44b07fe0ff46f4444b989e0fec625442587fe372c2918ddc87c32bac64d84871ab10cce19b833286db0db452e43899a62325c23784871bbd0c564b182eb0ee50c466648aeb18990c0e32e86a9082d0bce94b8d3885c3180410242cf84ba0d6441a42c18b4e1afa158cd1d051635fa149c625206217cc253426d99e6098a115c22b14a5097e1f0808d1881032e2f0920480bf017c06541cf8472260202fc6590cbe16442c481cf001e031c0d3854f04da01446cf83ab00be2e5c5e686d9084a3c2c3da8ab880bf017c6cf83ab1e4e003c00a80c704be142c282861b089a2a9495f8b570561097e6cf91971e4e00540638add216e31cc58c89a714623c544f382d11289017e6cf83ab001e0054063803f18da337486e82690862097c55c805f0a162dc478490b684db16442c481cf002a069c1368f27058202bc636823f04d2153c063865904be003c11d803f07be3c2c6c781230f2e2b0436c82930baa0404255923918aa347c45a923b154d0b0600a80c7039e162432f8659034e09b47b48f270b22003c2a78f0b1b1e0a4c58c8e6f056207a495f825d1c962b047aa8e0c85631b64063826904be093c454824084db196432f85910b12003c0638077074e00ec0a2826d082a106c5e689f115e21b2412a83c109a109b600a80c7034e02bc6368dd104d209546c741cf818e069c2a7815300ee0e9c06585890b22197c32c80ad00a209b40e782930c0a2f342268dc5082109b60d381530196164402880ad0b1201e41d283a700ee1fbc7448015018e09b40f48dd123160ac412e8ee918da1052158c0c71b1d09b632c85910b12031c2a782692116097c1368d4d04b509b60d3854f0db2153410285f30bea386c8ed88a919323b9c6a1879b0e85097e30d8205089908d6101893e83e32f445178389012a159a0d9c6911e85069e33180cb8a9e032c0ea8625206214f4188419383be0774466415f938a326a05fc0152119027e11a8a1880bb017404f8331002a069a04fc05d017e0cc42a8852b0a5207c4537858d05d60afc04f82530d520054028823f0eba0eac518815f072223c204fc25300ba02fc19881f10a5614a453782eb057e1aa404f805c82bf2534238810107f102fe02e83310b1a31840af852b00ba06cc8ba80bf0aa21594022823f03263c2c1068da11e9e23020d9c05d047e06cc05f85510ee6064a0d9c0bf0a56057c2a880451fa63d142c5801b03660a0c0c789ce8367006c7858dbc81db106c51840bf80ba08fc198815f0b1a005413481f10a5614a453780150aa202fc84592dd074a054c8ba8f4f01da21a42e1802501c6238a076c9db12be0b844df40bf83e214ac2948a6f002a1634264405d817e03b402e40bf8a56057c9438a0b0aca2acc35d8045207606cc1418f17003602fc7e987f304c2097c1208f39081a374c21990f88367057c295903b14163784130825f1fda279484590f881db092c12f826101da11dc1208551008a06cc4868a5a836707c405d80af00524b4402a83aa81db03b423b824b0482097c13086bb008a02fc20688fd028e464a076c4770b6e092c120825f04c2159455986bb008a03b407d80bf107e103447e90f881db1b840eb86bb0ad636c452d405d8a56057c35d85291fa6006400d82370506090402e88fb0ad6005457b405d941614ac0af8fd30a52006411b8241250e017407681a78b1a09a202ec565008a09747c78fd31e8a348400d805d06b2416a05fc0130042006c7e987f304be02fc120415f8a560cac0af86bb034e08ec00a832b0d0a1aec0af8d9d17661c9c13491bb06561a1418180bb10722f0a0afc68506561ad2092c0c7110e112a08acf1713a1039e4e781151406039c531815f0cfa299c2298a1911ee077c1868fb90eee1dac179906f08f1039e07382c10249039e2298a1911ee04545018a6b10aa1de43fc87770ed640b40928a67139e078400780e7036627ac18a906f02b2298c0d284e309fa1a7c51840e7824a273c08a8a0308a623dc50c809b01ce27ac0d9c2e70159039e00788550eee1dac3be872903be0c543fb81b314be039c03284ae824b24fc5338453022a280c82a89cf14322c143bd876502b623dc063843b149212cc4f582cf04da486c1588a5f024a29ca259cb050eee1dac4e784b3154a29aa259c15b203a0c5423cc26b1cca27aa08ac8f708a628640638a67010e24fc286843d10b628c452f89cf08f2269484584310baa3f141c983b50786298c08a8a6b154a2d1c1be858f15d20bf223cc1df010e24fc18c8fb90eee1d4c3bd87650efa1bdc19c85bd0186201478c81f704422c644f582cf025618c483181b90e8a09ac58944759cea3cf2232c5bd25e1114e53384530f461c0412c833104ba02644878925134a250c48d86770b7a) (ReplayFast.packedGroup 6 0x12c06381a70aa2162458f8119020a0e841814119801e005449c850d21f2296430984f51b0504361c680fb02e5025e08282e901ce012c06380f3012e00f4086808901261cbc27b8abf103d04360868015020a08e41c588f0821b03cc04b803d009608fc08283a30aae050c1d380e71cca0df420b872f04720e2c440810d0a5e14dc2cf83c722aa2acc22f8b24821b00540638029028616741ee8b3b021a117408c825115e5025e079810505d2039c732804b002a031c0b6809700820e6c56782710116281c478409781e642b47ef810501ce399400a80c70336154c0d386610762279404b872f22822e4c369825b0b4a0acc1c988f0812f04140738e650336069c1d889e5215a3f7c79880f30096031c1bf8417159e025c7e382410e5e48e41f1419b829e04b4798810505d2039c00a81d3039e0904134819b14b5073e2c48105018e012c2a88665163603cc0b68f3105d2039c0e741d3809603cc0b68f31020a0ba40738015218a4b7c0e988a914b5074e079816d029e031c1bf8417159e4b0c0d7c0970481066e1bf8e6a82db251c153410582da04140a9803d01e6012c1d380c70cda3a246e882711d0105b60828153007a03cc1d38f3d002a031c0a88133025a19b48878e891ba21fbc05680e71cca0e6c04b83090482025c1d18bcf086619b42a9803d018e05b4858915504ba06bc199416d812e2f3c0638b2504d205941e588f0820b02b4021816d002a066c3368d9f03ce031c03b800501ce39945788dd119ae012c79e8a9f16020e8c2a981d3211604120e9c819117624e487c850d04ba2b84790890108d213a40e98ddb136a29da0f3cf690bd9066e05683a71ed2392a0b6c0ad008617b47b483a3074e2f3c21680ad002a05b4636893921f2240418c8b7a82db0e9c3368d9f0096105a073c4f3002a3ab407385530bea05b491b9125218641dc010811922022e4a0b6c0e70bea3b940a840e79d5a012c7598473010b0054073404b82da108404284f305ce012c17482cd09c600540f38087218607cc13f830b0502102427e91d3018a43e4286890114b2184c62f819b0cea2382140c42105ce02140f38087175109fe042842105ce079c043827f0a5607846ff84f31d5218620f9c3350949079e0b680850096108417381e70e6e09fc14081071d321cba0f3c421010a0b9c65e416d810a012c264408580961084063808503461eac0b641a38cb619842a98b990da61e5c55682b282db0214025842105ce0054063816d03ce03142048343134e3c540d183b1086600f434841e78c8e23c487c88bb07be474469185450bbe068c68b85590afa1f943f6883f04723aec5db41a3874627948d0416d8096431421082e705d20054021800f0292051c09183b101fa27940b690f91176158c6738f5d115105b62108043001e051c0b685ec80b3422c02c40858096474c04286d90096108417480c70aa6068c20481e7019207cc5948aad0a0e02c46878bd7066608367858f3083e71cdc33341e786fe068e2a990cf010a012c7d78ed91d02032479880110a161cdc3588f5103e5021606386d10dbe20cc36c85c50aa61ed421082e71fe2172c2e385c90bb2012c04284b924ce3a02042c0c7002e154c2108b29219e012c1ef840906fe0b84000820d00ee0e8c0a5923b222605d40d181e7076e02146b28c9f08de1d22042c085184e35842a189b8810b33dc686808519f50b8600a800f028e375a106c0c71e4a3cc40f0928c809710842a8865d074e0b9c06385910b120b84025844f089a225c1b18019041a1cbc115c021002208aa1b1c0c70a060dfc94e850680970e842c8801500960dfc52784d50841012e21083a705c23f7c1d085570b2215440d3865d05ce005402581e1010e37fc39786d92116081430088f109fa1cd2025c5510702012a181d08b0e5d012e21083a705c23f7c79883a10aae16442a881a705d20b3400a80c7085e0c0c3c784631d520f7c000850d1272240487c81c30226345c8958d2319561cbc2a6825306c6012c2a48613048622b45db80f103da21342258c28860710841d382e1002a0e847ef842f0b22069c247850c85c316241d084210aa2069c32e8015018e010c00781471f5e2b8c1b287a102463c2c1c085ed106e48ec8ec85070dba0c0c29682e08843031c27085910aa20e842c483a7015a155c0a98f2700860e0402f8e21207a10847328cc308c64a32210c4e1074e3da40a9855100860e0479380150b22162405680c706ca363c7858c1317ae083428384210db9138633684e10aa616dc86785331cca2f3c4428043070216a42d745b78cda031c3d181650d621e5a2d7c0151ed20ec474b89e524f516a65e784e10cda154c44280430702003c79e8015018e01dc1d18557085a406449c89011a1e454c049831921f1138633685531e7a1fbc0a9803d1db20e042d484fb165213822d4cbcf0cda154c0a987ab015a00f41c08015018e454c28387a30e6e00142d482b28b47056c0dc448f94fe4582188cc63158e0c421f0c3e1091e35420d1ce130345162e2988565228515e619b91db193115ae1958e308abb18445184541965a1f6c5ef45398a1614e229ec6650cba1684700453983164a4a299c0430dcd148e08091ab1e951466207819d0a15144e7858251040d018602a80610761144644b8b0089ff109c194878089e7010c0cf44e7801e)) (q (ReplayFast.packedGroup 6 0x4142275c0150a190bb606382ec89cf005428d44e5818e332a270c0c7162913560638aba8993031c6e844bb818e2b72252c0c7173d12060638e7488ff031c5d14475802a22ea237c0c7161911a60638b4688cf031c552445f802a22c222ec0c719b1113606388588897005441a4017818e005a1cdc0150735111606392508883031c44b416f818e05ba21fc0c7112110be063888c8843031c4444407818e220a201c0c710f91006063886a87f7005446443f5802a48821e5c01521b90eee06391f6876f031c431439f802a447a1cec0c7089906b606381ac8717031c29642f1818e0bc206cc01501b10e2600a88da8053031c01442b3818e0aca1b7c01511a90dae00a88d086c7005443f434f802a239a197c01511d10c9600a88d28607005446542fb802a2392179c01512090b7602f866e80bb017c02e42698676168a133d28300be0bcc5fe421397c20ffc60541e39c660ffc94741a189ca13aa0cec1010511065e2ff89ae831b177c683411980be3572045c0c708cd014e045805f00a5022e029823f16d9014e58386fb1e66099c0298b8500a60ecc01c86fb1e66098413480c709f602bc6ae8a55047e257c11d85c7250e0bec907909508b60bb456b92cd1eca0462029c3b30df63ccc130826900a60f7c27d80af14aa08fc13285c71a364a1c17d92c11aba00e406383a9241e015c84a845b05da00a413f8ad72186258c7b280f10426316408c8b6906e9014e1d980390df60984029869304ce447c86e80eb189249340458d57047e1e440c681b51d7e1ba20c6c5d91e42084c62c8d05006e12141a7416385b60b744c8405384d206340cb86fb04ce06740558053167e011413081631675067637d8269034206340ce819704ce01141328261073a0bec18186a503c63644184cd5d13a10c0e13481a1008a2eba17dcdb9175d09a61b7823f00be3e1a07ac23f0d7102962a18d4881133f5c90d4071a062188c7a8823680db122c2839292803f01b45f6807700e235146a1806b1a7611f41fa801f1a92106c208854b0fae0dcc07887890f9212ec532849301120e9469e84951a822a7c2318c9906ea20fc0d381188113191c0358d3b0a960dcc3c287a91a8e3e5c1d485df14ce10fc5ba8a55083a33d456640719a8a350c0358d3b08fa0fd4518406d80ca35146a1806b1a7611f46a483b300be0c246a5406b9a92024c03583b1011201ac6a385431a86024c5f68a1b0bbe01b46938f7f00e2160a036c06b1a8e0224611809317da01b467583ff01ea00b42a180a51a7e10245c487e704d103d60448c2300d6351c0498bed1a8a101c1d88a1b0bbe01b467584450f621c947898ac51a050226035809307620224867840f1f2e03d40ce8519175e246406dc015210502260358d470bbe150c6a283fb011211143d487eb064a154c7298ebd1a7d02260358d470bbe024c1d880411a86007c06d83031a8a0fec17d83251ca60224533848108d232641978d408113394c69f8d431a8a024c1d88041003e4b0475c8089065e35047678a26865f17cc29140898126022479884df09150c966a18d45064a352a17dcd4306fa154c17d8d4a8607024c06d83b1219e103c7cb80f5033a14645d78919210503d66a58d471a86024c5f68c9917421c744118ceb1df6344a035c3a1060635146638d3d1a86024c5f68c2314360cbc204834321b6350464c80f500be352c03587bb08010cbe0168d3f16823a8a181cd430606138c301832588fe0c2634b86bb14d50c0e02f8d4a85f711fc5184287822628c2140c14b16760bec71242698482092c13484d1216509fe063803904760cba12fca5500be1c9a055c1e10156003c2c240ab815601dc0638079112207840078e89155e32ba055c27100ee031c03c889104fe01f414082870df63b0c821825f074e34141ff80ab1aa90a1e03b827f00fa0f7c13380c71d86008412f83a71e662e1490a8d5507fe3412140c1e1001e3a24557407d80fa09fe13f827104ca258a13fc1e1001e40ca0b9c501088101f603e81e1001e031c03b807902e622447448ec31a6202f41388aaf01d22084010830b1e46138c28084fd11de11841c48a6b14c629a47e886750c1a0c9462f802a80fb09c40f0800f04fe38dc0638ec3004201dc03c88911d122abc13e807d08060cd45f78175138e410c747818f00be2f246aa83f118b109fe01c800f018e235a138c59110f505ce007807702e5091e37d8afe845f0dac51841f38b2222820f3cdf31fb1074e19f8246839f003c771419b801e0eea0b9ce8916b905c6286908d018e225411141199dce04161438c97051a344205bc097028a051c02181e103d206fc0dd804b018e02dc2a98d9f0f420d945b98aab020a11d418283090476105c8ad85a713d2005c454410580be3c2c6cf8553018e0ec4002839f032a186c245833701cf476c6a240b7812e051c025866d074200540dd81e1207a15440638589163e06fc710843300860d9426e848b21f21e847ed40978232041404b836516e60524007804305d2039c73280150762279405b85530cb619842f68f0b02e20e4c44e8aad21d624e487c88bb120205b618c9276816f04140738e650232025c0a483b113ca0d9400782e90096005406390c523a64b7c117816d09ce38b42459293134e22ec1be91370ba202da0b6c16d1a3e49da0b6c95f10c2284a08cc105012e) (q (ReplayFast.packedGroup 6 0x305c2c682651116007407e84510d0e13fc1758b390a0602a429f40fd874a3d0c068858d04ca222c11f8b611672140c1e682450bf2170207cc1771ee1039e6ae904d0b92295403c80e504ca00cc445801d01ce031c2d4861907a22c2c26a83cf1676140c23080ab01fe08bc4ad8d3081cf17246ae904d14aa01e407282650066222c00e812d01f2039c74b81bf02a203f40bd823f0c46465c20a89d11df228c20bdc12d037e05449608d5d16c2204c838823b21e6424408a40fd8b924b046ae8a5501fa142c7aa8691047e09fc08a40fd8b922954208818b01fe05ea073c12d0042357482685c914aa01e407282650066222c00e80fd084e1a5435e80ff01ce3e9c0c5817b96ee35e207fc3df043a1d72073d2c10b92295407f85af04fe0f0424580e681ff3d545bb817a81fb03941d440f984c203942b783a881cb00cc2e480c501f201e41d383a30b7e29546ae82611e863a2407283c101fa2acc25985311d9206ca07ec3a31e860df4666826511160bac4e882750665039601980f907463d0c74481bf01820e9c2e485e50dd601e41dc8d5d14aa0314132888b09723a0429385291566342407280eb047608fc2e6913101260d0c247902c81cb01e474080e516ee270c6bf40e5859a0e8c03280fd07fe36246be83ff059a0d8c07280a3046a114471b802b06162744477811506a609ac3bd875f0536121c52f8d751ac103f661683631f6a30d46068487143103e62e4801d0066031407e826511163f7c7a18391074229545c48eaf01fe10241e0848b252636cc07c40ff911600cc13285c9003a031407e8fdf1e860e847578b8914aa0e4429c895f1b6625ec19282130c46038c4c38c8481f335ec61680f9064903f64a3839a81f3038c5fa40ed87fa2fba04acb89059100ce2e4801d01da1bec07c817d11161c0c0198095001e1b340c58d4523b61a240cf830481f303e444580ed0df61c0c0198095001e1b342e4801d12f203f407f830503eb476c03540f9911603b437d87030066025400786cd0b92007407c897901fa040407f8f55060a1a448ed8e150916351207cc88b01da1bec3818033012a003c2e4817d01f24c3416b417d801e142a07cc0ed0df61c0c019800f0eba24dc00f4095801e00fc0218f550316142c311875d138624dc7074033806603e411c80ed0e061bec36685c9003a07d40688b0b0b92007407686cd0df61c0c11c888b03ea4c340078033012a2bc47e383cf0a1213b401182c317de367c10b83fd02fa26441ff8bda83eb003c595802901fa489a07cc03b0086008a019c0ed0e061bec36685c9003a003c0a08147066e03e4019868901fe22a207cc0430bc63e8a076c88b0b9200742f285870b1a017c07680f9007e00ec021826500460eac11c818707222b5c007814110a612fc2e0856707860f342828c7d08e228c2076c5c90bca017c2c68587111600745b68265097e03b400782c30e1e008c09f91db11f2258c69340ed8b9217942c68587030e00740a4888b097e0984132805f16da003c0a081f5007e010c1208f5515ae17042d382310b4a476c74e8be70a6e3a5c6c980ec83eb051c0a0800f0b9217942c68587030e00740a4888b097e099402f8b6d00661cdc07e81010a2e2b5c8ed85c113a214dc36b80ed07421c447d740ed875607d421388b70ace20b4283823b01d903e644585c90bca00742c684bf0b0e08e407c81490282051c0c3811707562b5c39b84270acd03e62e485e501f20b0e1d383a111fd03e6007823f0472099444585c90bca00742c684bf00be161c2ec8023027e0e9459882890586040407c8c1512c60cdc4608d3118821a4c4778d2910d200d43f18d368e6f03ec01945f78bee14fa39aca2515021fec53a47318df63f54538457184a63182181c1df060514f6490857082bf485c0af40c7818e49920d1c0c70a7905c606381a2802b00540b84193802a064a288c0c70a211cae0638cfe859f00541674293818e0a4a0f8c0c7002a07c21f6c0c707d906ce06381b280b7005402d421d802a08720b2c0c702c9114e00a8452805f031c01743f3802a0fca07cc0c701f106a606381a88357031c0d54729818e379238ec0c7106d0b1e06382c68e2f031c70b4341802a0d02388c0c71de100ce06380328e1f031c612470b802a2042383c01523b11c16063883c8def005476746ed802a3a7a373c0151c151b460638a9e8d8f005448646c5818e320235bc0c70d6d1b0e00a92b28d83031c90a46bf818e2a32359c0c71cd115c606385708223031c08846a1818e24a234fc01511d91a7600a8d668d2b031c58b4195818e0652348c0c711691a3600a8b268873005421c4689818e2afa343c0c7132d19f606387308cdf031c42e44a7818e129a332c0150d8d159e06385668cc7031c854465f818e2c6a054c0c70151196e0638b1e8cb3031c5c7404f802a013a221c0150885191600a89008c4f031c5cd4619818e4a2a300c0c71a1d17ee0638b00886f005421b45d3802a2b6a2e5c0c71129170606391c48b7f031c92245b7818e48ea2d7c015249916a606388be8957031c25545a3802a27da2cfc0151bad167606390008b0b00545c14583818e44da2b1c0c71bc5155e0638bd68a9b031c2ce4545802a268a0e5c015039514ce00a8b848a5b005452c452b802a43e2291c0c71ae1146e00a89388a33031c70e450d818e) (ReplayFast.packedGroup 6 0x122a082c13b06820ffc6aa40559a62399c02a81050aa60e8c32382931db2154c1d18647007a036c21885d1071e10b4163918b0772318436c848924922722082c3a30c8e00f41d392c11aba02ac5f79069082e01dc08290c90c02141a082c0ab074e29543588c1d11de03ec082809281b7088c27540559a620e9c32740079a6e2fac0038d2d00aa00cc1d38d5d208e2644055803d03961024534807701b61cc4311921f1502477c6f540db94d2252c9608ae1243e315c758897d0bf50156137805501b6102402584371485036e07b80bf0a3602dc56540558746422c01e83a718c202640f492bf012e264406d840907820f1453c82f115c2054402a8b2b036909be01e826f08160ef64fd808d084909be0038d2c814f3574972847e800f0e9c2cc83e5194234d42a183a3076a029c695855904de15f43ce87e1077a1c2400387d28913367c210841688ff00cc0e5442f892a22ca210c04b1e45104e171825d142d100e002866c87a30bf463043938766069c631428997de008a12bc091167507162c8912682db005c96f842f21d5053600780f718f603a4153412f801e07840a6812f025a1b02092c8ef1b66058c20940fb8c461bec0928145051203ec2fe848914a9049613290310c060494011855312fa06b42b1896304ce3ce412b41259e16075454840df81be1cfa086c335002d018e4e789b313ae009c4ea4017800a1b745058f5c800b017c00b82e9021a00140a94017838a12bc00281250c3a018c37c80170d7205b48b183b082db11d428d852b02da191200bc1c5095e1be43538393113a005c2108ffb0dce33046304393800a0ec20e2c403021a00140e28b9302a50716002861d07160e4c1d8410d895e049403186f907a2051c173842112421ae40e286850d061cbc115847f01ae043223fc06307a212bc0928421016e001437c86b90d0619fc5b98f0b1571108617484af0d8a31821e8c1250df23cf435c833100c63c2c79e86f9024a1ae40818e65191200142578f69179e0f8c63041c59e16081c3b682511c81001600281c5000a186c30e86810ccd05ee0a58096800b018c02f800517261a9c342817b01260f363d184f682f7017c0028b93029212e42108e1f06f5001652a861d0c3604946478f3d1ff600141e6817b202a040c20383d1007a3a0405b86e508fe031a1e8c1250c361874647817b08361e9c30e861b024a323c79e8ffb000a0f3420386391eb6405408183d1018e01dc23f84bf227e233c630447f825a4a921e6c4071b26443c963801309660f34740920e82f7049411f9014824b186c30e812502f508c68a48d42838b017c5e7417b8d4a1ac437c81c502f61ac425c847f1a85071602587a300be0ea41d98fa3028a28b43648c1118c105ee35887a30c3618740e2868102f5071635887a30d4a018c37c861d0d6208c427b41bb837607140e381510d923c9a25fc4dd0a2200ec79344b98972221404244b98c36187434083b709d508c630283851ad608c420344b38c6e2ad420344af8c361874092c681024a2952243c3ef1261114e132845287df0c3418c892480cf01e403340e987de03a223fc06b229500260e3800888df040c9664461801e228a0d0c1a116b1116e00788c6884b003c23743018d0a0c021dcc5290771070600786c6837b06f40e043fd801e2dfa1fcc5650d7d0c5e78f82fa853f0c5c14f42918882342a08ec29102390fbe0a48b4a87b742c481b43cf8b862faa162c47f05890ee629b871086a7003c3434305854e0b740078eaf00960eca16ec075034e003c17582dd00ee01e41d283a70d420c0c5428c6100a202f484580cf07dd0c0e01982ed2156098433242ed87c20b6216ec00f1d5e01d60f0800f05ce164404b872f01e62eac16e84af00ea1c8455c42dd8b22078404b81a7001e0e9484583e109d50b5e0078eae8593098406c42c3801e054a158c45f06061c2a13cc2b11a6108765df8c8d0c95085e90692131c9a193472242138aae141a02cc9e500b107be0358d3a837f300c69440ad84e202b20d9c70105b905f62f8912c82f70814630417783f2366a07fc39905da2d4401440fda11611d2073cc4107421092072cc3b10ce08ec1cd80e50396298432740e580820df4057845b1ced0346019853315363ce2054c0ab004501162c680450152008c1b280b2815301dc1d281451d0a41a42e581ef0da208cc28c404584c227bc132858d10ce3a240a987ef169e0e9483485cb0dae011408d88a8808b41144b18750806700cc445826501ca034407380fd008a02a401180ff16ee3abc0d3850b03161d741fc823f0b763512054c1331fbe3efa022c0fd0b1a161c07380d101ca0994445838b008a14fc02f8f7b141602a401140ff81fa03440728023034e039c1328033111603fc023850b031635e207fc23f151628c41fc8eaf0a1503f606880e50765039e06880e50766034401981530b1a222c2e4801d097e034407385370b1a099444585c90b82178c29d40e78b1a00cc7ef819481a30994019888b0b9201e4073858d182e0e947a18f2b0b7e3a2406883c3048a0bac13c85c081a300cc07383a51e863a240d3858d0b0e099444585c901a22db437d838b066a197c1c280a985d608e4054850481a3039401980e7074a3d0c74481a70b9201e42df80d1073e142c1ed40d18066039c1d28f431d1201e42e480d11e56))))) (q (q (q (ReplayFast.packedGroup 6 0x27420dec6f505b210e431684b10caa18444e389cd071106d6132807515ae00e4745824101720cdc8b482f504ea0aec17b85330a72066e12b80c680eb099401c8e8b04820b9c03a819b0d660cdc8b4850b1645066e01c8e8b048201d41f686ff2562179203ac0391d16090403a83351dea003c0f081a50096434c5b985030dfe3c3438b83d300ce0eca0cccd5b17d902e674580390482099413090870bae06f405c82b71c2206d4297851515660cdc0cc819a836b09848438e8b01720adc70882650072090454a83d9002200640488fd30d42295419b41619c862ae2072c03901c9039e2c8868c81cb039c69840b984122c0c103408d8bb20164029911b1a6d014e5b480588073023401c8053006602e437f81f30b2217946ae85c500ee20cc97286c3167e1a8c59d814b02861a54063870502d615342e983330a0e104205cc23f04ca023403b81b50b0e163407280ab0066014c2f0805f0bc608ec0b087ef166e02e44df895f23b63e6c693416182c202320dac23f01ca06d4132808d00ee02ac02992c104fe476c3118ba0836b023403b803302c300e40a2813f0dc2098433284c8825f10344fd40e580a6188c072823f15ae4b04046805300ee09940a480c1137e04bc13f826124ba3fd4844412f811a00cc59f826100cd039611f808d034e0e9c0a483e1139e0994060408d84ca070c0b080e5025e06d42c3858d0066014c1068f31043a0e4c10984110e5602348be848b0bc608fc28b87b91a89084e2068212843b06d40e1812f0066014c10e8507099a088c55c801b0bee3d2a111c1c300a604bc0da821d0a0e133411183aa843b05840da83ab01ca04bc2c885870b1a00cc208808d09c20874111c4a30a7d08760468ab91eb2118c00d910b078e1702106c1b50756070c072812f0b22161c0198ad7007e3b2c72b82e11dfa040475241c3817a0586072823f025e014c16e81610a16347c6a241b5825e16442c3858d01ca2b5c16e839b036a08fc0e0823b073e0f2c79885e10bc609842728a7101721ba44e841b5825e039416e839b0082161c2c68053081e06d424584a5041a12ea0dac40f01ca04bc0d3859107422b5c8358053036a273c4ed89dd11de388a0dac0e5025e0b740298d1f081e0394097859107422b5c8358573059a014c0da81a10e6a29aa0dac12f01ca069c11f8e0e834318348ef8a6882cf2ac4752416189c6062c0d0816702c105e60198532825f04bc893826500a60b5c0bc850b047e347c00f417982f2099416b8f3100a64b041d9837d1d5208ec11f830723b6007a0bcc0e504ca00fc76581c7033e05e417581c1015e051c6ae82610066110a097c0e500a604bc3118179807e1bfc1308f3305c104be029862301ca099402986ff05ce17949608ff11e6208ec11f8307008e476c93b88610766433c6a240e584e2014c11f823b04ca039401192c102223c9c18381f481cb008c2f185e101ca0994130823b047e15444b1812f0736139477f85650e1e0fe2072c23f00a6008c020815301ca017c6988045033e3702072c3b104c215bc9418023258234c46d982ef0066039206cc09101b104760bc8697023905b6002816c835700ac499411f821617fc90080290d022f440d540df87fe20c206dcb4d07ce30c205fc0db017d030641f8b370286052c0608ac70bfe3c5c46e810b2096414c1d1868f023e2e741408d6f1eea3e9434e84271eaa3fba060c83f166e030451980c6818306d47528b3705ce052c0328dfd052a09d40838a3b0182037c24788b9090e0ff450c83630136014c1868fb514ce1bcc50240df836a3a9406f41b5966e3acc1758e43002e037c24785bb010e22e208fd18518c1037e41f8b3701be047c06f847b166e06d41738d45002e087464c883f0096055c0e18d3a843b20fc285850716a60f0427541c382ea021c63780f104f9047e00b84e303863d9c5b082e703c2047a0e1c4e309160b9c59141b5838a037e6fe836308f632645348a5f00d607bc6a08d4b161e3e5c00f8157146e31c42f48497092a138c3c181db1a7a1ecc1d2845517da057407180de820b23bc72c81c31f16288a07bcd3706e200d4620857f0a3a16c207ac3c711b903b6048805a806b00d46104059800e34a201ec59d0775001e5f58d37007a001a02ac64f1a6100f6698805500b2102c20780ed01ee103c20583a3074e00f407a80bd020903d605e80f481ef0e8c1d380f71b9d041632380db19a210c447e81b481eb103c1d190690d9e1b5c07a848a807b191c01e8b3306fa036c09992fd00ee1292076c05500b2103c20583a3074e4b04055805301da03dc24584df0dee0d943f740f79bce33dc6e440ed8c8e37346e790c909b101661d3805500b20e8c1a083e51a59016601e83bc80ab00f41d3805500b203dc5f780ed07fe43ec10e40f78746191c02a83a700b2357483480ab258234c401e840900ee00cc668823501ee1cc4311821d042e05e42458c970da217ea07bc0ab046a00f41d38d5515c205e464b8261028a167a02cc055074634c41d38059026641ac2548ec50686041407b8133074612a41a184ad0c761b7c8358ec5074e01dc22286d107860f1c2d38e8908ea096c0da40598746191c01e83a701b6334484580590dc6041202cc3a3211601dc01e83a708120f041e183c506fa03dc0da80591fb2126473e8e89169106d65708c61257e) (ReplayFast.packedGroup 6 0x1002015c265002203946ae80a90072003c06e814d08a2138c0258501081213f4185842100560c1403283a3028641a411c801101ca0d8c0ef82cd06961dec3a68db325823574054837d15ae23bc07b8bb9059639dc5638277091e29ac0d0827a81ef0b340fb821881bb02a401c80dd01ee10840a640f78072114206ec03908a203946ae8833066a037491f9229005503760728d5d10660cd418582cd01ba273c50c8a69069a1dec3bc88030ff203dc27191a314d503de01c814c81bb03946ae883300720534008826115ae0ca419a830b059a138c27e909500560d3406e877d23be1dd453d8a0f103a29d206ec01109fa138c16680a9069a09ec3be89dd05e62a0453d8a0f0eea20bc8fc8a75088e02ca054c0dd0152039613282dc81bb0ecc00880390152105401981e100ee03a40a18a570591036e12380108027004c94740ab8cca2cea053c0430b3d013e01c804e80cf0984170404f84c2428c1204047866e316a009c699203d0046033804f014e011c0028ed912fa2b5c0098011076229548d78c1d0271011e055804f04ca00e4023809308a2347a023c04f015609940238d1f00d502ae05382610472019c027855300260044055800502062b5c09884e50ace3b6c2b78ebf076102ae01c80a700ce013c210814d04c208e42a98d9f04ca0cdc05580db01ba1c1479b845c81b7029c1328067009e367c2a98261047200e4210814d066e02ac17386ff02fa3d7a055cb4319ea188482485c11c363f64798404f802200e48cb80a704ca039401c85d9015605240a5814300ee00cc29a826101b6013c12089df0b0a031c59d8bd30a4a1c14117830f0a12352469d8cc50d261f8a027c261015600cc03b8079014e052c0a4806704ca039400880f70df6001410581030d621a9c56b89d1045e189c5e386df009d03de053826514220b3405580db05620c2c1a5877b0ebe019c3018013066e271c38292c1115209ac14e40db814e099413080ab006601dc03c8a1102f2019c009803901d20d9c19a83290e0e0c2c8ab80db05ce4b0405382cd172616e42a289e703f2434419740db8066004c0538ad719ea2f1c90740ab80260eca033c179002602ac06d806701cf2e241d840db81560994009912705ae00cc49a89c701b6039c07280130766029c8938ad706ca3a945bb40e7850e32aa06dc9c70026449c2ae81ca8157029c13280e500260b340088065029200cc05583a3224e1bb427381cb01b60cbc0ef8b2114521dec3a680e70c92087a073cd6d083e358a06dc0e50026004401c80db0c9236241ff83e518f10396072801100722a22072c0e5065e029c1328a11138e0b9c4f3897b0026029c16687ab11421acc2dc89a1148a07e418d90d081cb0cbc05382cd04ca284401981cb03be2c843bc87f90ef6200c01c80e5148a039c0a6845109c60c2c8d189c681cf039c49a40e5814e0b341328a110066072c07280131aba41a41cc8f3903be2c843bb87530df61cc47ea811503a20cac1108e2e81cb28e405382651422077c1668b2101ca479c07b8a45023224d414389c6823303941328a110022423c19687770ed628f44ff912f138d03de053826514220b348f3860b1461039e18e836d146103960728a43138e039c2ae8caa81cf0984053814912f6004c7ce83b081cb029c1308013194605246cf83af0ade35ec4bd40dd80261bfc79985390a65004e2c88013014e0504007814915ae037486d85e30bc200cc2c685870756142c1c581871e1614fc5b5909e81bb004c86d80dd0026178c2f080a7034e00cc16c84710db609147b2868b0a7e128c0a483aa81bb004c2f185e1014e069c01982d910a611c2009c0dd0bc61784053801101ca0d1c00980e701ee37c41328f3105ba21d207bc0a70b2203941d0906b15ad039e072803305b2154406e85e30bc2029c0d3801108e61b6c4b282450d163cc426f40e5814e069c05540dd814e069c1d380ab80660bb2053c26501ca357406e80ab014e00cc138868d05b234c403c806500a62ddc73d8f3881cb037405582b1006614cc03280a7142215cc2c880e70396024459040dd814e0a2205cc2391ced029e01980110072399c138868c802300cc0084075838e22a2033c03903c5016e10b8990804300e42ec80f71a69004603a801100b60084033405b80ea357402d801104ca0ac405392e50171029e13284e704c21514299806500b20dc405383a90dea00e4745824106160d2c3be87a506e2310401a83b50bb20e0c5c484231aaa34141a780dd1bf207642d8407580223a2c01c85730b2202e403a8065074e14cc0e58c41048209941858a111ede02463bd874d043d01d60088591017201d202dc01100b6164404880b984ca1a32048c0ab00eb008c2c680e517dd016e00880ab00b6019e01c87ab0bca1c0c34680231c0e2fba02dc0110156008654a92830a6500461308265007201d456b813100220b7477a800f03c206940eb809100b60fd41ec80670a520e041d6401182320f541eb8fe30a52004400c80911676008405c41b5807217645db912b1a46183c06f82ae81731e3c55c402184ca01d456b811907aa3f8c1eb80911676008401c8e8b048202e47218b5f0c8641ac6e1818b172a0bdc7238532823301d413280391d16090405c82cd036a0cac15881cb09ce2c843bd88030232132c72181bc82331a0c7638eef0232)) (q (ReplayFast.packedGroup 6 0x19241b180e317f100ce02780450df6001c56b8fd5212a357409a8023091d00ae02786fb008a004401c841b09f644e2011c007009e011437d8fd5005600cc7d18147014d001e01080450022013c13286fb14aa171c7ea8d5d0a2a229c011837f06fa0acc003896301ee054a003c045009e29540108023114e00ac01a80fb000d00d6022804f04ca1bec7ea803500c20fca01ac045009e008452a88a7250601544c84021808a019c02d8011009e019402c8ded14aa3afc34983df0072176401a83770f0e1fb401085b31a09019e022804f14aa016c4538ebf04ca165a02dc045009e295475f8265029601e403b86b30612016c027804500221bec3598ad71faa00cc01c8415075203b4438405b802201140278a551d7e09943598309183a0df40a581432582171c03c8077023e0524247804f008a099452a8ebf0d660c2460e8baf06161c9c06d826b059a00ac1588a1906961ddc3b581891405013e132802b002200e4027841b176201146ae8f39082a141c26983c900b600cc1d983a9241e01dc50485270a6233e430f80670116004402283a9070600e420a83b500560ac401988c1143229a4590877d0f4a09848b34067808a35741668eff2535016e02d81c5002200e4027841b082a01146ae802b1762141c4c2806707920ecc631807900ee3e8c73e806880cf004401c84150056106c28383c9078e01146ae80d11b65016e0088039009e106c20a8045005600cc28384d30c4622142e382710766483c09b819a809f00ac027850700b6019c898807c80cf016c033407d80d600ac8ed4067802200ac02785070812019c27c81f480cf00ac008804f0a0e0df41bf80451aba3e4c059906908ae03fc11982b280b700ac027805b2139001e676800680b700ac008804f0a0e10241be8045258232f419b8239016209dc73b8f9308c5013e008837d008a4b046ae802b006600e420b805b00ce1bfc442845d172e30742f9804f10de22a2033c62300b7098403e801106fe067c02280671aba3fb4033807d038a0114015808d028a0f6c941886100b50236008807d06fe00ac019859e80cf01f4033801080fb01146ae8833008a4b046ae802b00fa0b3404f808d07461fbc239906908c622a4262408d80fa0b340a9407d8072004420b807d012a0234019804507623d649608d5d005604c479882cb08c611cc26e806d130902561b8802b0066019402c80770666098438280d91675023603e808d074641aa046c07d027a01146ae83b1012a01f409e8f731d4a01140088039082e0df46ae808d13a203d465f408d808a039a03ec37100fa019456b805881170984055407d95ae054a022c58d00fa1a041228045034e00441ef80390bb2178c04583a502920e9c0a5853515320234188830305fe2edc6918da71991023602281a701160e9c0a483e1139d022e022802b0116004405c85070072105c0468f3101521b5c132859100662b5c15d88a9009d02e602280e5002202a436b85e30b1a01f40d385870cbe2db420480b881cb02a4045807d07562e34022858d034e00ac04580110072106c283807d048a2a6404680a90dae178c3408265059a16446318a19127e29a412f892b108606d44e7408d811601f40228265005600cc7b2808d1e160582054c08b00fa09140088045005600e4670851515bd0236008804500cf0dfc0198066811701f412280450b22161c2c68011007211041e3853f082a0dfc1d083a70116050404688c30cb1023603e808b002200e412283c706ca1052045c011007201f412283c7082a0e9c1d0837f0b1a161c220853f0c560a4402281a701b600ac13282b1059a16442b98fdf1e62022c1168239046602342eb8728811b1164085883f13b626fc47791a680fb14dc02285910b0e163403e84410bc617842918ad68117110426e84090aad01f629b804504ca16442c6803300fa0f7400c82611fa6178c2f0853b0b8101f602280110b2200ac01c84170a0e022c56b863d0a7d01160158033011a0e9c0a980e50152011429b8b3d07b901162c686810022023407280a90056040c245840904ca161c2c685e300fa1c3c8ed80451c1101f6008808d01ca02a4015848b08120c2c6bc8045811a0394054802b09160ed41d08265008a01f48358591013e0ac41d38153021e080c72c815d03061ccc3e588251f9629d2081c011011a039420485870b1a1bec02f865e81cb02341d08265008a01f4835813104c20e9c793815300220dfc2c3858d005600e420b80e50a0e022c07b82451cee145411c805f141503de0cf920681cb155c286853712e1011604683a71e4e054c1d080110b0e163401c80e5082e03dc06e84fb088201142fb86b681ef039404683a717d634c41d08591006600e4059836301c6017c6218c51188a311c20f846d14910396008808d074e2fac69881530742164401c840901520374059836301c6310c623842f1895037689993051ec902a6008808d081209841d38f271ed2054c1d0837f0b0e163439583c9078e040490084db0e5102361308011004601dc02f82650072106c20a8591006646b406c81bb0bce02347c2818f062a273a046c0390022008c02f82650066105403b80d9083606ec2f38535074a01942f085e30b220f7c08d8ef90a76027c1228595011901f62c88962805700441ef802b00fa02a41bf803908b610a40e784090472) (q (ReplayFast.packedGroup 6 0x1182031ca73039a3f02013c3890de6191c07680d9004e0f042e880d5139e018c1b8837f06fa05bc25d85b71092138c223836513ba477c54980c513aa23bc1db849100e61ef41c787bf1611018e07680d9139e0f0420a84110136138c27e84fb123a27740ed91df053e26dc0588a9309f2118c11e8e10804f009c32389cf01b24b744cc80ed0722462c1dc8133209a3a1495581a912be285c36f80dd13660ea40fc8d691961009e21d80ed01b2275c4ea806303be191c47789cf004e0d2421e8173123a13a4412881d076a202c218899920fe3e6c3964173939e0d244eb81e1001e02f40b98e3713ba13c466d91df06a1009e224862d0c8e1f3c3e887d50f821d5c3bf849f004e127407281b707063e6c84581fd049226620a6c0af15f5018e4df89d513ae03b4379864711de273c22480630c06477c4ee86fd03ca2ecc48e89b709d20da42dc85db120638fa031c9bf0132273c32388ef137e275431689d70de62474274814d13ba018c0ce881d06d21f3c2ee91be833b27544eb89cf0892191c47789bf136e0c9c5d983e91c7d018e4eb89d50c8e23bc4e7891d029a277431686f30bbe176c328850f100e26dc3e187af00c50536274862d0de6191c34986090c46141c34d8bd5064103e68ee814c80df07ec024806e81e32d6c027405b8dc216ba02cc5830821014e03280591a6e0fdc02d819d192e00dc029854b06f21e1c3f6837100be32841d480f104723aec68040f1827a34dc0328059033a325c01b805301e208ec5628c2101f2002a078cd371bf2340202dc19d1d12014c69c805b01e20e9405481a514d2422c219860d14d63b5c02740f180a634c4336864f14d1016e69c806500b2067464b803700a634dc2a583790f0a1c343c487f51a62016c69a864f0c2e147c3e6405b833a325c03280591a72181c6888d370a964a2469785ff00b603c403b803700a60de43c18709074a34ac7a5849323da1c62005c0370a96002a0cecd3700a601940d6819d00be32840aa41ad87ee01620cec19d00ca01642a5805306e61e1c3f687890fea1e0c3d98d3900ee00ec69888090b6a34b429086d10c2a067c697864f1a2242ec24a83a51a55067669c8d310d261a64693819d035a19b432789da835b014c032805906e2014411f800f1eaa02a20cecd390d2e34cc349806500b2152c02983730f121f2400783711a6218340ce83a51a5612dc69789c11761067669c86991a4e019402c854b06e61e1c3f68d35047e08e461083871a01014e032805300b234c4235819d1a5d06963368e21074a10cc05441a182aa15ec4ed89ed14da25040fc831f0bbe36620cdcce510da340207bc0f7015106562d08094823b152408e418985ba0b0a0bcc25304a23d6c31a82f8824b090c027410585ce18e40d98ad081ef02e427a80e0814f044c05c405b80ca014c64b805906ea3de41ef80511bd9015e02b80a7013e264c002816d002e1abc201866b0b1e18cc203819507720e947b44057815a029c4b982b1013e216c4c5891100ae3f140274057864a0c7409e8fbb0efa1dd439c877f06721bbc277898d030a0d447fe871524ae126c14b405580be016c20483b30312015c02d8005081a13ec35286ab0d62015407b86d30482456c87a83911c6a05e487a807910c9015602d80050a02103427d86a50d561ac4120876d04ba456c127822925ba36dc0cd884300aa23bc11a8125020a121c693419b9f0a0b3427b8d471a8608d40828db303274aa40aa418980b610241d441798e0a2cd202dc05f0d561ac40c48ee100b6433c4fd83b280b700140c484d30d62016c7a885f50c4a154c74c86ab0d4a017c0d7819303ce0ea42fa903107b205e41c88e3519063f8406341938bea18942a983b280b7001435886ab0d4a0624770805f035e090481883d909a61e0411b896b02f2092c12e8b990da606b42a983911c6a2abc1d9814b00b601520c4c00520621ac48638edd07fa1412003c00707a105ee003817a830f001c2b840fd800e03f205bc007016d025e0038096802b001c00a4183800e064a0bcc00704d90586003847882ab001c5334085800e0212028c00700a1053600384d6827b001c4c740bf800e02fa09dc007150504e600386e6826f001c34f4135800e1c7a064c0070191047e00383448233001c2af4103800e2be207fc00713f103ee003864481ef001c13140f5800e354a076c00702a9039e00385a281cb001c53e40e1800e14b206dc0070f4d0366003852a81a3001c4a740b9800e146a059c0070e3502a600384ea814f001c09d409f800e11d204ac0071509023600391a88117001c7c0407d800e164a034c00713b1019e0038a2080c3001c4d5405b9b662e045bb40559e420ae46a1404f800e3182022c3310dfa14f201ccbb30dfa0b8c44f4035965a1e1c3f6878d0e4a1e0c74984050a921c8c1df8227217e17bc070907a8067001c3a0402b8ab601244b085808047001c3974021806e490200ccf2f0c4900461c781010e39001e02786b3000e008402780450022099437d8a550b8e357428a80190e620ecc184837d240202cc8a883b08033013c008804514aa00cc37d802300420064015837d0b8e197c4be8039082e3cd4798872a8067013c0228011004213ec1d88039009e011413286fb14aa001c56b8fd5212a006401580210ade0c2460e8033130a29a46bd901f1c66) (ReplayFast.packedGroup 6 0xd542478eb3107d00ee02f8011005e00ec0a483e1134900ee01780230166017c008804f03d200ec7ef8bc5146a269201dc02f004602cc02781e905c641dc02f8011004e0d6c1aa8d7300761b641d589a517e637d46fb9172807700bc01180b3009e07a41719077004e0d5402f801117e635cc4d0809506b6026435a803b070a0eac03d9173134900ee0088119075610ac7658f54805f013c00e8027005e254c01d80150082014a01dc04f003a00bc0a980150022013c02f81571e8a254c94f8027008202cc0df8c01250a18a41bb8239047e30ac3c191c11a0100be02781e9005e00ec8588f271b2d00ee4a98027007601044a980532505010616f82d1133500ee02781e912a61c043d18c6d012e3cf411c8f5f1aaa31646828b2d0f063a4c112819a805f013c00ec13103d20544769864101322cc200ac02f003a0052017c03b0f4600bc00e805f009e005c044876d0f3e244c02b403b803a0b0a017c153003b017c2c78011074a014400e8027005e0c44054402f804e00ec03b8145027e00bc20a823f0dc22cac72f402f8da20094054401d8772422c017804e802b00441d58f690b12054c02f8e21002a08fc7b48c6701b6013c7d3841507c6279450481971cc9005602f8e2101b208fc2c4858f015a00441ca8e97002a007437c92ed08d2380c160804e803b216c01380ad0316142c3ae8fdb1c9228c200ac3c308d23d52008c551008201f4059801d00220e9c02f823f004e005419180bb01da0f3c434827906ca038c1cb8362802b0e8400880410aa2009c04a8029009e058c84580151a61010600883a7008100761d38011003a010605b8152803b1544045805f00220e841d3801d00863da4656804116560432020c3a70022154404580cb1ed202542b180b300be02c40f4835d1b3a0a14086401d9b0e00460d38551074e004400e835508ee032c7ef80dc803b004402083a1034e15441d3804f211600747988189011e08a474c8241004e02fc02580b901c2417c05440bf8116032c1f1408f803a0e84027908b0022069c2a88027011e022c0658aef07c602fc6fe408f804e0e9c0c485510b12012c05c865b0152044c2bc401d80220e9c7ef40118082007412080ef0021007605b85510116045a008c365004e010c02083a1034e1544120901301aa422c00886630f020074047804f216610248b48bb30cde122c50940d586ca0e842a880410482065425380b7017d01061d081a70aa2010411f802701aa003c571839b0d7600440cf80f7142503561d081a7004e08ec11f8551107e412c06a8023211602a4754847281ab069c1d3823f004e20fc2a8808b01963f7c099811e8177158464e858a816308ac02740a1930a29a44f5815b02ed023612e8d968027004c93b4089847e00fc0cf810c810b092c9414069a3ba427a033c02902c6009a014c0fb004e06ac046897310b628740148a25002e119c0b6832b13c627f41688089062d00a60468069004e06ac03386ef10b6117c04288990c26044c4fe8841143e02847e183c10096105406a84f90162053405d823d0c7e00a2050c06701420bea02ec05d011502360338973144605bc0d58a23011a25cc2bd80fb009e4b7450e81730cae28620b9c0fb05f610f450892dd143a3f1450f85d50ffe05cc50c418596ce013a0b9c44909621efc3e5849d104a0e0c1da842c82df0b7c013416b972234120b2c76d009d056e306861114d504ce1ad828e82571fc4694410d9cbe009a082c5270a5e15942b4856d02ca32e2076c18f004d037606e835b06b23a8401340dd966e009a06ccf3d00be40f2062c1e918da025c7aa4087878239cc57f84fb224605ac21a910e80d30c2c00b8d1f010e336a031c67702b60cec03182ad055606e43b740638cee0cec40d80630ee20aa480e4027804e01a204dc0b7076501ce0298bea80c7076c0d8402781b2026c06a85d1086201cc01389db00c60b943898aa3000a1e5c2a78fd30589018e062838901b2026c21889990186009c4ed806313aa01cc07689b3025603742c7895f0cfa3b7c48e875903b609a412c89b681bb009c4ed838901b2026c21889990b7a26cc03189d50c6204ac06e80c501da3cf45e789a9089a25d206ec2cd01ba0ad2062c073004e276c07680c505d21e8c0f480ad0806025c8b240c58712009c4ed80d90136018c4ea80730862114c4eb80c5020a26cc09586311332030c2de895f1dbe07e43aa82b50f820b34250838300be3884216409b804e276c03980d901da0e241e0809b0faa04341c480d901361f443ab92dd255626644af84651365043617489d508a61cec4eb87a3020a02b418589b3123a0cf409581db02ba13a40c2873c8137009c4ed807301b203b41e089d7076a0d2404d84f101b203b41e089d7076a009c4ed80730692026c4ee8675098203144e7409b802e05b451584e31fc901ce04d877d021a1dd4039410d81361ddc3a9838901b2009c4ed8431133216f440281f7163226cc06ec1f912bd01ce039891d004e276c04280d901da0ed41e089d709d20314261409b80e624744df802713b63f247dd89dd0616005a039c02713b603640398431013501ce01389db00e6026a062c44708921eb44ea409b804602b2039c38901b203b41e089d7004e276c08689dd0cea13c41e283b5010a26fc0ef92dd13aa112426087d50efe38ec7dc82cd0616)))) (q (q (ReplayFast.packedGroup 6 0x1ac014810f05d6050401d8a0b13a2010e27983b280770c2c11c8b5b01121dec3af829b04d6030c1d84001800a00ec000804f04863f7c798806f008e0f32000c03b0002001401382cd00520c2c044877b0ebe013c7ef83e323a6180c358829d04d6427201dc04f048600147ef8f31007601bc02384f68077009c1668029056203943bd875f05d604c47ef804f000a0c2c11c8b5b07c63ffc36f826b053a180c073832b022a0362000c00105d200041ad835505c60974030803b201a24846af83b280770014013862319ce2c8c036402ba4ee2e2c760828d01c10006000803b009e090c0148005004e01bc18d831900860f340b682fd01a200ac1fd4043809e01ac35d90151242180c4e88043013a4562037d27703de2fb4018806e80d700a418d831901a20fec49682fd005710ec49d40018076013c00280271fbe3cc4000806b0c8e05b41738047218600aa023c04f04520c1c36c81848057207c5c5857923b6011c0528bed005633aa035c6031e62013c013862300870b3401482b101ca1dec3af90151d322744135829d061a0c6449340019fbe00ec0278243000a009c35d804323a6047c0c280010f3e011c0374043808649dc7cb8990808700a44a880d119e215ec484403b809e00a40028027059a0c2c11c80890ef61d7c01d810f05460a6c301826b00d60504021406b82da474c862807504b5010e11c804f05d627447bd80ca80770b34014830b01121dec3af804f000a009c7ef8f3107c61b7c36c803b0c060a7413589d102da22a201dc6df06160b348e9905905d6274419b826b04ee0a6c1028ac90aaa0df429c8984800b001401d83b306b20b8c2898e4a807701ac002803b0086059201dc9c10382463401d4043816e013c128818705d6051c55782bf04021aa419b868900860eca002c08d00d6009c0c380bf000a03a407b883e800b02fc0b28027170e001205fc04f0496061c035823f017e03a407180f782e20eca074cefb00960eba071c04f0486009c071912a817f061c0358b8705d60afc354909c80d703a403582e5206901ae074835b017e08fc013806b011903a607480f681f7352468186d51a7d03de0278251017e08fc0138b871d96001641f8005076503761868319026900161cd8005235d02fe06e816505d203740b2835b004e03dc035c0bf1da627941d7806b2046188a035c06b0d76284c2459171203503de06e8165011b0d6479882e3011902de05b82e71c79037606e80e985ce40d206ec35501ba051c1d9804f04a2392a06ec355004e0bac15f8b87009e090c0c38239137a348c06e80e3855e348c79f8bb681c32f8c10a8c9081bb39545fe8be317ba2fa45fb848d0239036624780a8816302c402740d583de35242028c2280df351c5f6806f19d502f605e80da819f3fac06d40cb866e3ffc5e08074818b15945598e4081873ffc069909e81170bac31186ad02fa321c04540bf86b60adc2688253125d02ee8408017228d02e600a80b28163090c037400592fa001459440ad90ee348a034c0690751028e09e830b059a0d54014913d0ef61d940a482e704d63acc5b98c6312ce418c4c1405780c6015a04ec1c70309025e12686f1167501de03b820b04a22cec0748705066d001e17580c9000a19840278143029608e419b81790e0a001c7088b551676033c1ee85070832036a047c1491a3642c47ad825103aa3a82045cfe705d500ee01d840d1ba502261a5913d030501f612e802e80c7097402a404180fa08fc185825d0112018c11c819b01020d5c04b8bc91702316402083f081130074858407d8e0209749418669154604141044041847e0974029817500ee07a495f8055004e007403e82d121621c04020816b145a3cf404b8d5507fe16b490780c513cd01f6013801d00f70b7c16889f480c706446aa4061809e015602a802f00c20b8c00e406192d20c9409e89930132244421e897b018616f4013902700c20c8c12c899100c619d44c68a8716a60f0404f40638c5e04f44c986ef064a16f419f817f0e8a1d5c4078f1918ea088489891c280c3009c4b4813d13261bbc19281db12de38e4821806320ce2df44c54055813200bc37e92ed06624afc4c882cd05c6009c4b483251222076c030898d0d0622ac78d898500aa13ec5a9897b22d2028c169896e80c34bb44c88103066226140ae84bd064a076c06189690c5e213c4258027027a16f419f86112542044c827896f176605a41108f1903a61d543ac8757024e04a440187390d96194c0c086790cf615dc2ba809c80a300142b5404188ee0052017c061005e10f41b7403d87220ea41dc880d06fe00f201dc40f075100be0278953013200bc1aa8027007601040a482e31e16081c48b9277063e26b40a4802705c607a4189899d04e6071c72583b28083013c01780410d460b8c01189a100a2430c840846f064e154c11d805508290146027809903d200bc1ad82e300821a8c56c8693004640c40ea89a50076009c1aa89a112a601444be85531716410407f84ab0716107411a8363119e0dfc089840f08120b1c60683a301c64a3c4f08be480a3013c04c81e9005e0d6c17180410d462b640119031134a00ec013835512a62e2c820805100f6326c013904108fa1a4c1bd8c91194a22f410a805517c604840a18c6480f712141468d1480a308c464c4041934a013c017802705c6) (ReplayFast.packedGroup 6 0x352c6758483143619c200cc0c502c9002e002800f000a002c11f80010cba0c2c08782cd004e00a4044877b0ebe0a6c135858f003207c40808125005a0b9c1c68b3d00360144267816c80372cf409280210616043c01480890ef61d7c14d826b047e08e40008011066e45a48be841500c500662c785890cba0e742278481066d002e1858005021e0b340138001005202243bd875f053609ac092823900223c3c0a0800b009e00ec5af80371571002e185810f005202243bd875f05461d342b981f700ba086c4c3400580020b7400240099cf22ae2002c001034e002400286dd004e004441f8dfd07c2057c32382e71d6605542dd8d411a92352c0f785e91f3e16ac3e3400580020044004815f004e008c11c823f034e004400283e105ce3fa4227802101510026013800100123f7c79881a7002220fc1f08dfd006609ac15880b305d600a41668573024a011c07282831e2e059c3bd801b1b661d343af83ef06c6086c10f829d053635043ca8d3d0086047c50d40098616009c15880010052069c1668011024a08e411f80e502be00143bd826b170e1d7c02780088003002c00c80010f46010402b401980320004005801f80a6009c03e801d00f6015200cc00b000201f402a9283001601f45bc83b080170064000800b003e009a017c06b005d018e067802e80ab090c02a401d84860072030c24300c1008e121802280b703f401740598f3e00ba027cb5b005d01361218c648097477401740458486167a021d141005d00f6121820e80773ffc0174039849e00ba01bc0d3005d00b612a802e805708a401740218baa00ba00cc0670017002c00080531a6a34dc00c8d290476300c0c68d008017013c12180010016014c0888d351a6e006411d839b1a0234b40e487d88033000469a804f00a62fac00582410eda30840428ce9005a02c2005c00b0002014c0138019003f00a416d80568033009c005800100a6004e0b180288017002c11c823f004e0004014805705b6004a00bc029009e058c1218d371a0230846208d29044a1d3c2a0401397d634d469b8d01184230642a180de801708e411f8027009e0004121802902c62fac69b8d011e7e3082003d287007220fa000c0070132001c01380010292013c0a5814301e601e4121869504a2035c12680bd08a20d4c71b8335001602a41f080c91e45002e228830b00f205240a580f306a610fc01482cd074605ec2108aef02760d343bd875f001609ac0738dc680174b240568bb7189a348c1578155026e0d7a003c00b0002004c00380eb167e097411d835b06b20d54013814902860b8c17480f3018e018400b86a308de2e2c00c8087007a4b1c1bd819280330b3c054810906f5005e41f8555020e28ec22589950a76227c1d492cf00b1002e003800100262cfc12e814902c203ac207837d07460d54063800b008a1a8a009c001000e0d540098241002e0ba481886a313be031c171835b06aa09744e487050d0a2cec0558071132a042c3d68db6802f0004003835506b20d6c013801305c60ba404781490482277c063883f07c2025c3788a3b005e01540558995007224fc0d082bc8027001c1f5800113be0e8c1aa814902860ba4063800b0aa60a4c81880bb16de2722005c0010126009c0a4883f19e200ac08585df091e0552003c02700020524014804f0296050c07980790486001c59f823f00b608ec06380c10016004c68c80bb1476390c29380d7241d004e1ef802917162af48308013002e0f3401b812f003d004e31180dd0d2632646a480211a05002e049817b0aa60c3418c8019124d001e00081430296013c01480270292001c3b680cd0482002c063824d045228ec2928b8b00760dea003c001009e009c0098007008601dc078809e808704f40a4853504720f8400280a306d62e1c21d80f112fd001e00982cd000200a418580890ef61d7c3a68239004e05240a580f30286013c032821903ee010c301829d04d6001a021c2cd00520c2c044877b0e9a019410c81f701e205241f080a8800f01a40034013859a0004014830b01121dec3a68239009e090c0a1802702920e8c0bd908b05d6010c1ef837d01164b24025813d015a09ac15b80128097019410f80a9091e2b1c6918bb7055e177c1af4043809e0e8c84580da806f2af4830892d0af200dc07d400b8002050c0a5804f019a031c0a480270182090c0148241027209341278229167628ec2928bd302b22e2c01d853520c2151c3c187470f66002c00b8e2680172e2c820802906720b3417580dd054a03546898c23193233ac6a48d410112002c0ff90bb092e1df40ee804d037100ee049817b01b9000601d8099000100ee00080b507660004153804b05ad00ae14c8d8880270b3401480f901121dec3af80098536029c0544005855e33246918bb7000a2cb43498783066e3a4c8944005855e33246918bb7080a4902000c00105d2004c000835b06b2001401583b3206207541b28d5f1c9603d400483b08057097400040058002004c1aa8005004e0974030804319cd004e000835b06b20d5400280271fbe0b8c00991250056018a009c14f025a3cc47ef8027107e3a847599231250e123c1278061002629aa000c00101360004087804f048600a40028027059a0bac0a0803b00de01ac15880e50ef61d7c0368603054209ac18084f680db0b340138005009e)) (q (ReplayFast.packedGroup 4 0x11dc002400994d60c7c050400580060014013800907be000400881a702ae02cc1ac835506b601f416682e30132018483b8d7303322fcc3ed87890f92002c01f8c130246011408087ad004a0eac5348155085638d437985bd13d612d43398ac28017000400881a70012000c1aa8359000a02cc171907700fa050404c8095048201345d991690a0e106a004c005004e000404a8001034e0704001835500fa09040778359013205040268bb322d214242768a12800b009c00183550002069c41f80b306b20b8c83b40038002069c008800302920f8400282e7004e3df40a480c101e202a2002c00100060b7415883a500ca0b342b98029024a0394048805a8007001400780010016001400480270032000c11d81c1015e0494025803f034e163c2c48011028e067c2f6819917e621440168031079a113c27080fa8007006400081a70016002436e86470052049400282cd0022090416a805901de00e45f68d491a9607bc67580891846344c6a180d50346113c8b5848303d601243be85eb1a8219cc3c187751f3e173c03f86970006020c2634019800200242c4800b000a05945598eca80130004092800b000a00440a382eb0032006c11d804b1e16002200dc001000a002c0138147024a006400881a702ae0904077819917e6404c4e88a0b005e) (q (ReplayFast.packedGroup 3 0x45d461583cf0256000400882d50012009c0878005000600f402a8267253e001c108828b006a3392004c003000202e400281e9108a2adc4d880ec800b00040018015000a019c02940058006009c0a980050006000402f810d002a004401480130172049469b8d271a5245d418d8c0307ee00ac75b859b1a01001e16a815700e634c469b8d291a7231046108d010a8233a4241836103da3ca401a80810f1a01240064005804e000400180150022004c69b805f047208fc73180168007000c23b80050292002c0018001000a0e940d3801107c2009c6fe883f05c60264003841300fa046c004823480170d5400140058006) (ReplayFast.packedGroup 1 0x40018015000a007c000805f004e000c00080b9000a01f4003801d2509001e002807d0012009c0018001017200441918239047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33455 : (runProg 6 (evenMask 217) (s33455,get4 s33455 0) p33455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R (R Z5683 u48 48) u112 112),Z960,Z960⟩,⟨Z1941,Z6819,Z1941,Z1941⟩,⟨Z2961,(R Z7710 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),(R Z4486 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R (R Z5871 u48 48) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2149,(R Z7028 u108 108),Z2149,Z2149⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4898 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1494,(R (R Z6176 u18 18) u82 82),Z1494,Z1494⟩,⟨Z2394,(R (R Z7190 u18 18) u82 82),Z2394,Z2394⟩,(R u127 Z3297 127)⟩,⟨⟨Z693,(R (R (R Z5288 u48 48) u84 84) u112 112),Z693,Z693⟩,⟨(R Z1763 u106 106),(R Z6551 u108 108),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2671 u36 36),(R (R Z7287 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5747 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u40 Z1983 40),(R (R Z6905 u18 18) u82 82),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3013 u90 90),Z7755,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z260,(R (R Z4606 u48 48) u112 112),Z260,Z260⟩,⟨(R Z1312 u18 18),(R Z6012 u108 108),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2215,(R (R Z7047 u18 18) u82 82),Z2215,Z2215⟩,Z3202⟩,⟨⟨(R u76 Z496 76),(R (R Z5123 u48 48) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1526 u22 22),(R (R Z6202 u18 18) u82 82),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2518 49),(R (R Z7224 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3372⟩,⟨⟨Z717,(R (R Z5477 u48 48) u112 112),Z717,Z717⟩,⟨(R u100 Z1847 100),Z6608,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2739 113),(R Z7391 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4174 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5811 u48 48) u112 112),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6972,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u127 Z3062 127),(R Z7836 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,(R (R Z4716 u48 48) u112 112),Z300,Z300⟩,⟨Z1382,(R Z6083 u108 108),Z1382,Z1382⟩,⟨Z2316,Z7117,Z2316,Z2316⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z594 76),(R Z5176 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R Z7242 u18 18) u82 82),Z2541,Z2541⟩,Z3464⟩,⟨⟨(R u79 Z745 79),(R Z5541 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1899,Z6672,Z1899,Z1899⟩,⟨(R u63 Z2824 63),(R Z7647 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4386 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5840 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2131 u106 106),Z6993,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3110⟩,⟨⟨Z364,Z4844,Z364,Z364⟩,⟨Z1412,Z6140,Z1412,Z1412⟩,⟨Z2347,(R Z7166 u108 108),Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5234 u84 84) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6412,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5601 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 Z1925 40),(R Z6726 u108 108),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u88 Z2892 88),(R Z7678 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z965 u84 84),(R (R Z5694 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1955,Z6873,Z1955,Z1955⟩,⟨Z2976,(R Z7723 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z225 65),Z4510,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,Z5911,Z1291,Z1291⟩,⟨Z2153,(R Z7032 u118 118),Z2153,Z2153⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5059 u84 84) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R (R Z6186 u18 18) u82 82),Z1499,Z1499⟩,⟨(R Z2398 u112 112),(R (R (R Z7197 u18 18) u82 82) u108 108),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3318⟩,⟨⟨Z703,(R (R Z5297 u84 84) u106 106),Z703,Z703⟩,⟨(R Z1786 u36 36),Z6559,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2681 100),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3994 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),(R (R Z5792 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2019,(R (R Z6909 u18 18) u82 82),Z2019,Z2019⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7761 u108 108) u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z276 86),Z4637,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1344,Z6031,Z1344,Z1344⟩,⟨(R Z2237 u108 108),(R (R (R Z7051 u18 18) u82 82) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3213⟩,⟨⟨(R u15 Z529 15),Z5135,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 Z1534 86),(R (R Z6211 u18 18) u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2526 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3397⟩,⟨⟨Z721,(R (R Z5499 u48 48) u112 112),Z721,Z721⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6616,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R Z2750 u118 118),Z7440,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4234 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5819 u48 48) u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R Z6977 u108 108),Z2084,Z2084⟩,⟨Z3085,(R (R Z7846 u108 108) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z328 79),(R Z4754 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,(R Z6095 u118 118),Z1392,Z1392⟩,⟨Z2321,Z7127,Z2321,Z2321⟩,(R u63 Z3239 63)⟩,⟨⟨(R u76 Z605 76),(R (R Z5187 u48 48) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1606,Z6255,Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3505⟩,⟨⟨(R u79 Z749 79),(R Z5558 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1906,(R (R Z6683 u108 108) u118 118),Z1906,Z1906⟩,⟨(R u127 Z2840 127),Z7656,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3729⟩⟩,⟨⟨⟨Z153,(R Z4410 u90 90),Z153,Z153⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2137,(R Z6999 u118 118),Z2137,Z2137⟩,Z3119⟩,⟨⟨(R u88 Z382 88),(R (R Z4872 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u76 Z1439 76),(R Z6152 u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2355,(R (R Z7176 u18 18) u82 82),Z2355,Z2355⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6456,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5623,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1929,(R (R Z6751 u18 18) u82 82),Z1929,Z1929⟩,⟨(R u49 Z2920 49),(R Z7683 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R (R Z5721 u48 48) u112 112),Z978,Z978⟩,⟨(R (R Z1971 u104 104) u118 118),Z6891,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2981,Z7731,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4538 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R (R Z5962 u18 18) u82 82),Z1298,Z1298⟩,⟨Z2157,(R (R Z7037 u18 18) u82 82),Z2157,Z2157⟩,Z3175⟩,⟨⟨Z469,(R (R (R Z5069 u48 48) u84 84) u112 112),Z469,Z469⟩,⟨Z1504,(R (R Z6190 u18 18) u82 82),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7215 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨Z708,(R (R (R Z5308 u48 48) u84 84) u112 112),Z708,Z708⟩,⟨(R u100 Z1796 100),Z6572,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2690 100),(R Z7330 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4034 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2027 u104 104),(R (R Z6914 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7768 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1362,Z6040,Z1362,Z1362⟩,⟨Z2245,Z7067,Z2245,Z2245⟩,Z3222⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5141 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1541 86),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2531 113),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨(R u15 Z731 15),(R Z5510 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6628,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2776 u22 22),Z7637,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R (R Z5828 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,Z6981,Z2104,Z2104⟩,⟨Z3092,(R Z7852 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4777 u84 84) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1396,(R (R Z6104 u18 18) u82 82),Z1396,Z1396⟩,⟨Z2329,Z7133,Z2329,Z2329⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5192,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1630 u24 24),(R Z6276 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3524⟩,⟨⟨(R u79 Z753 79),(R (R Z5569 u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1913,(R Z6695 u118 118),Z1913,Z1913⟩,⟨(R u127 Z2849 127),Z7664,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4450,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1242,(R (R Z5857 u48 48) u112 112),Z1242,Z1242⟩,⟨Z2141,Z7010,Z2141,Z2141⟩,(R Z3123 u108 108)⟩,⟨⟨Z406,(R (R Z4879 u48 48) u112 112),Z406,Z406⟩,⟨Z1464,(R Z6163 u118 118),Z1464,Z1464⟩,⟨Z2365,(R (R Z7180 u18 18) u82 82),Z2365,Z2365⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z660 79),(R Z5259 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z6495,Z1712,Z1712⟩,⟨Z2645,(R (R Z7279 u18 18) u82 82),Z2645,Z2645⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5643 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R (R Z6755 u18 18) u82 82),Z1933,Z1933⟩,⟨(R u113 Z2943 113),Z7689,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z5734 u48 48) u106 106) u112 112),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z1975 u118 118),(R Z6899 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2990,Z7744,Z2990,Z2990⟩⟩,⟨⟨Z244,Z4544,Z244,Z244⟩,⟨Z1307,Z6000,Z1307,Z1307⟩,⟨Z2197,(R (R Z7042 u18 18) u82 82),Z2197,Z2197⟩,Z3195⟩,⟨⟨(R Z481 u12 12),(R Z5106 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1512,(R (R Z6195 u18 18) u82 82),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7219 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3352⟩,⟨⟨Z713,(R (R (R Z5427 u48 48) u90 90) u112 112),Z713,Z713⟩,⟨(R u100 Z1800 100),Z6587,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),(R Z7351 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4134 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5803 u48 48) u112 112),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2034 40),Z6959,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3051 127),(R Z7815 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z291,(R (R Z4696 u48 48) u112 112),Z291,Z291⟩,⟨Z1370,Z6068,Z1370,Z1370⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z7105 u118 118),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z555 79),(R (R Z5168 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6223 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3456⟩,⟨⟨(R u15 Z741 15),(R Z5531 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,Z6660,Z1892,Z1892⟩,⟨Z2806,(R Z7641 u118 118),Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4356 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R Z5834 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2122,(R Z6987 u108 108),Z2122,Z2122⟩,Z3099⟩,⟨⟨Z349,(R (R Z4819 u90 90) u106 106),Z349,Z349⟩,⟨Z1403,Z6132,Z1403,Z1403⟩,⟨Z2342,(R Z7158 u108 108),Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,(R (R Z5224 u84 84) u90 90),Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z6288 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),(R (R Z7256 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩,⟨⟨Z758,(R (R (R Z5581 u48 48) u90 90) u112 112),Z758,Z758⟩,⟨Z1920,(R Z6703 u118 118),Z1920,Z1920⟩,⟨Z2859,Z7674,Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4462,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1277,(R (R Z5864 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2145,Z7015,Z2145,Z2145⟩,(R u63 Z3136 63)⟩,⟨⟨(R u1 Z426 1),(R Z4887 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1483,(R (R Z6171 u18 18) u82 82),Z1483,Z1483⟩,⟨(R Z2369 u48 48),(R (R Z7185 u18 18) u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,(R u127 Z3291 127)⟩,⟨⟨Z689,(R (R Z5278 u84 84) u106 106),Z689,Z689⟩,⟨(R Z1736 u36 36),Z6539,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2662,(R (R (R Z7283 u18 18) u82 82) u108 108),Z2662,Z2662⟩,Z3615⟩,⟨⟨Z922,(R Z5656 u106 106),Z922,Z922⟩,⟨(R u40 Z1937 40),(R (R Z6761 u18 18) u82 82),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2953 113),(R Z7695 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R (R Z5689 u48 48) u106 106) u112 112),Z961,Z961⟩,⟨Z1942,(R Z6824 u108 108),Z1942,Z1942⟩,⟨Z2965,(R Z7718 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4498 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),Z5872,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2150,(R (R Z7029 u108 108) u118 118),Z2150,Z2150⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4899 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,(R (R Z6182 u18 18) u82 82),Z1495,Z1495⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7191 u18 18) u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨Z694,(R (R Z5292 u84 84) u106 106),Z694,Z694⟩,⟨Z1765,(R Z6552 u108 108),Z1765,Z1765⟩,⟨(R Z2673 u36 36),(R (R Z7289 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,(R (R Z5748 u48 48) u112 112),Z1037,Z1037⟩,⟨Z2003,(R (R Z6906 u18 18) u82 82),Z2003,Z2003⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7757 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z262,(R (R Z4608 u48 48) u112 112),Z262,Z262⟩,⟨(R Z1314 u18 18),Z6015,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2229,(R (R (R Z7048 u18 18) u82 82) u108 108),Z2229,Z2229⟩,Z3203⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5129,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u86 Z1528 86),(R (R Z6203 u18 18) u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2522 49),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3378⟩,⟨⟨Z718,(R (R Z5484 u48 48) u112 112),Z718,Z718⟩,⟨(R u100 Z1848 100),(R Z6611 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),Z7394,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4176 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z5812 u48 48) u112 112),Z1129,Z1129⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6973,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u127 Z3063 127),Z7839,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4718 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,(R Z6084 u108 108),Z1388,Z1388⟩,⟨Z2317,Z7118,Z2317,Z2317⟩,(R u63 Z3234 63)⟩,⟨⟨(R u76 Z599 76),(R Z5177 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6230 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨(R u79 Z746 79),(R (R Z5552 u90 90) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1900,(R Z6675 u108 108),Z1900,Z1900⟩,⟨(R u63 Z2826 63),Z7648,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩⟩,⟨⟨⟨Z139,(R Z4390 u90 90),Z139,Z139⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2133 u106 106),Z6995,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3112⟩,⟨⟨(R u40 Z366 40),(R Z4852 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u76 Z1426 76),Z6147,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z7169,Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z646 79),(R Z5236 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6432 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z7264 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3574⟩,⟨⟨(R u79 Z786 79),(R (R Z5604 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1926 40),(R (R Z6731 u18 18) u82 82),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u88 Z2903 88),(R (R Z7680 u108 108) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z5698 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R (R Z6876 u108 108) u118 118),Z1957,Z1957⟩,⟨Z2977,(R Z7724 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z4524,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,Z5915,Z1292,Z1292⟩,⟨Z2154,Z7033,Z2154,Z2154⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z452 65),(R Z5061 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R (R Z6187 u18 18) u82 82),Z1500,Z1500⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z7199 u18 18) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3319⟩,⟨⟨Z704,(R (R (R Z5299 u48 48) u84 84) u112 112),Z704,Z704⟩,⟨(R Z1787 u36 36),(R Z6563 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,Z7321,Z2684,Z2684⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z3998,Z35,Z35⟩,⟨(R u86 Z1052 86),Z5793,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2022,(R (R Z6911 u18 18) u82 82),Z2022,Z2022⟩,⟨Z3018,(R Z7762 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u86 Z281 86),Z4638,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1345,(R (R Z6034 u18 18) u82 82),Z1345,Z1345⟩,⟨(R Z2238 u108 108),(R (R Z7052 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3215⟩,⟨⟨(R u15 Z531 15),Z5136,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1535 86),(R (R Z6212 u18 18) u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2527 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3415⟩,⟨⟨Z722,(R (R Z5503 u48 48) u112 112),Z722,Z722⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6619,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2767,Z7485,Z2767,Z2767⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4237 u48 48) u84 84) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),(R Z5820 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2093,Z6978,Z2093,Z2093⟩,⟨Z3086,(R (R Z7848 u108 108) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4764 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R Z6096 u118 118),Z1393,Z1393⟩,⟨Z2326,Z7129,Z2326,Z2326⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z608 76),(R (R Z5188 u48 48) u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1627 u24 24),Z6264,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z7247 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3508⟩,⟨⟨(R u79 Z750 79),(R (R Z5559 u90 90) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1907,(R (R Z6684 u108 108) u118 118),Z1907,Z1907⟩,⟨(R u127 Z2841 127),(R Z7658 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4418 u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1235,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1235,Z1235⟩,⟨Z2138,Z7000,Z2138,Z2138⟩,(R Z3120 u108 108)⟩,⟨⟨(R u88 Z391 88),(R Z4876 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6155,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2356,(R (R Z7177 u18 18) u82 82),Z2356,Z2356⟩,Z3264⟩,⟨⟨(R u79 Z657 79),(R Z5245 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R (R Z6752 u18 18) u82 82),Z1930,Z1930⟩,⟨(R u49 Z2921 49),Z7684,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z5723,Z979,Z979⟩,⟨(R Z1972 u104 104),Z6893,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2984,Z7733,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4539 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1300,(R (R Z5963 u18 18) u82 82),Z1300,Z1300⟩,⟨Z2189,(R (R Z7038 u18 18) u82 82),Z2189,Z2189⟩,Z3177⟩,⟨⟨Z478,(R Z5072 u84 84),Z478,Z478⟩,⟨Z1506,(R (R Z6191 u18 18) u82 82),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7216 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3326⟩,⟨⟨Z709,(R (R (R Z5309 u48 48) u84 84) u112 112),Z709,Z709⟩,⟨(R u100 Z1797 100),Z6580,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2695 u84 84),Z7331,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4036 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1059 86),(R Z5799 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2028 u104 104),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R Z7774 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4678 u48 48) u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1364,Z6059,Z1364,Z1364⟩,⟨(R (R Z2263 u36 36) u48 48),Z7097,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5144 u48 48) u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1542,(R (R Z6218 u18 18) u82 82),Z1542,Z1542⟩,⟨(R u113 Z2532 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3451⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6655 u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2777 u22 22),(R Z7638 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4242 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),Z5829,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,Z6982,Z2107,Z2107⟩,Z3093⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,Z6108,Z1398,Z1398⟩,⟨Z2330,(R Z7135 u118 118),Z2330,Z2330⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z5218 u48 48) u84 84) u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1631 u24 24),Z6280,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3536⟩,⟨⟨(R u79 Z754 79),(R (R Z5571 u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,(R Z6696 u118 118),Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z7665 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4454 u48 48) u112 112),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1259,(R (R Z5858 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2142,(R Z7011 u108 108),Z2142,Z2142⟩,Z3124⟩,⟨⟨(R u1 Z414 1),Z4881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R Z6164 u118 118),Z1470,Z1470⟩,⟨Z2366,(R (R Z7182 u18 18) u82 82),Z2366,Z2366⟩,(R u63 Z3269 63)⟩,⟨⟨Z669,(R (R (R Z5264 u48 48) u84 84) u112 112),Z669,Z669⟩,⟨(R Z1733 u36 36),Z6523,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,(R (R Z7280 u18 18) u82 82),Z2647,Z2647⟩,Z3601⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5647 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R (R Z6758 u18 18) u82 82),Z1934,Z1934⟩,⟨(R u113 Z2946 113),Z7691,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5737 u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6900,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2992,(R Z7746 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R Z1309 u18 18),Z6007,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2205,(R (R Z7043 u18 18) u82 82),Z2205,Z2205⟩,Z3198⟩,⟨⟨(R Z483 u12 12),(R (R Z5108 u90 90) u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1513,(R (R Z6196 u18 18) u82 82),Z1513,Z1513⟩,⟨(R u49 Z2510 49),(R (R Z7221 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3355⟩,⟨⟨Z714,Z5441,Z714,Z714⟩,⟨Z1808,Z6588,Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z7352,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5804,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2040 40),Z6961,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3056 127),(R Z7817 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4710 u48 48) u112 112),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1371,Z6072,Z1371,Z1371⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z7108,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z556 79),Z5171,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6224 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z7238 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R Z5533 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,Z6663,Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z7642,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4370 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z5835,Z1181,Z1181⟩,⟨Z2125,(R Z6990 u118 118),Z2125,Z2125⟩,Z3101⟩,⟨⟨Z353,(R (R (R Z4822 u48 48) u90 90) u112 112),Z353,Z353⟩,⟨Z1405,Z6135,Z1405,Z1405⟩,⟨Z2343,Z7159,Z2343,Z2343⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5226 u84 84) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),Z6312,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),(R (R Z7257 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,(R Z6712 u118 118),Z1922,Z1922⟩,⟨(R u40 Z2862 40),Z7675,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3763⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4466,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1280,(R (R Z5865 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2146,(R Z7025 u118 118),Z2146,Z2146⟩,(R u63 Z3138 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z4890 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R (R Z6172 u18 18) u82 82),Z1490,Z1490⟩,⟨Z2382,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2382,Z2382⟩,(R u127 Z3292 127)⟩,⟨⟨Z690,(R (R (R Z5281 u48 48) u84 84) u112 112),Z690,Z690⟩,⟨Z1737,Z6540,Z1737,Z1737⟩,⟨Z2665,(R (R (R Z7284 u18 18) u82 82) u108 108),Z2665,Z2665⟩,Z3616⟩,⟨⟨Z940,Z5658,Z940,Z940⟩,⟨(R u40 Z1938 40),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2955 113),Z7696,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z962,(R Z5691 u106 106),Z962,Z962⟩,⟨Z1943,(R Z6827 u118 118),Z1943,Z1943⟩,⟨Z2966,Z7719,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4500 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,Z5883,Z1287,Z1287⟩,⟨Z2151,(R Z7030 u108 108),Z2151,Z2151⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4900 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,(R (R Z6183 u18 18) u82 82),Z1496,Z1496⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7192 u18 18) u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨Z695,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z695,Z695⟩,⟨Z1782,Z6555,Z1782,Z1782⟩,⟨Z2678,(R (R (R Z7290 u18 18) u82 82) u118 118),Z2678,Z2678⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R (R Z5749 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R (R Z6907 u18 18) u82 82),Z2015,Z2015⟩,⟨(R (R Z3015 u90 90) u106 106),Z7758,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4634 u48 48) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1341,Z6016,Z1341,Z1341⟩,⟨Z2230,(R (R Z7049 u18 18) u82 82),Z2230,Z2230⟩,Z3209⟩,⟨⟨Z512,(R Z5131 u106 106),Z512,Z512⟩,⟨Z1529,(R (R Z6204 u18 18) u82 82),Z1529,Z1529⟩,⟨(R u49 Z2524 49),(R (R Z7226 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩,⟨⟨Z719,(R (R (R Z5490 u48 48) u106 106) u112 112),Z719,Z719⟩,⟨(R u100 Z1854 100),(R Z6612 u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2744 113),Z7426,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4186,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1150 u24 24),(R (R Z5813 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),Z6974,(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨Z3068,(R Z7843 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4720 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,Z6087,Z1389,Z1389⟩,⟨Z2318,Z7122,Z2318,Z2318⟩,(R u63 Z3235 63)⟩,⟨⟨(R u76 Z602 76),(R (R Z5179 u48 48) u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6231 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z7244 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨(R u79 Z747 79),(R Z5554 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1901,(R Z6676 u108 108),Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R Z7650 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R Z4398 u90 90),Z141,Z141⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5845 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2134 u106 106),(R Z6996 u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3115⟩,⟨⟨(R u40 Z368 40),(R (R Z4855 u48 48) u112 112),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1427,Z6148,Z1427,Z1427⟩,⟨Z2353,(R (R Z7173 u18 18) u82 82),Z2353,Z2353⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z647 79),(R Z5238 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6439,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7266 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3575⟩,⟨⟨(R u79 Z787 79),Z5606,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1927 40),Z6740,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7681 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5699,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,(R (R Z6884 u18 18) u82 82),Z1959,Z1959⟩,⟨Z2978,(R Z7726 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z227 65),(R Z4526 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1294,(R Z5947 u118 118),Z1294,Z1294⟩,⟨Z2155,Z7035,Z2155,Z2155⟩,(R u127 Z3165 127)⟩,⟨⟨Z455,(R Z5062 u84 84),Z455,Z455⟩,⟨Z1501,(R (R Z6188 u18 18) u82 82),Z1501,Z1501⟩,⟨Z2401,(R (R (R Z7200 u18 18) u82 82) u118 118),Z2401,Z2401⟩,Z3320⟩,⟨⟨Z706,(R (R (R Z5303 u48 48) u84 84) u112 112),Z706,Z706⟩,⟨(R Z1788 u36 36),(R Z6564 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2685 100),Z7322,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),(R Z5796 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2024 u104 104),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7764 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z282,Z4642,Z282,Z282⟩,⟨Z1351,(R (R Z6035 u18 18) u82 82),Z1351,Z1351⟩,⟨(R Z2240 u108 108),Z7058,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3216⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5137,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1536,(R (R (R Z6214 u18 18) u82 82) u108 108),Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3417⟩,⟨⟨Z723,(R (R Z5505 u48 48) u112 112),Z723,Z723⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6623 u118 118),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2774,Z7567,Z2774,Z2774⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1158 88),(R (R Z5824 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,Z6979,Z2095,Z2095⟩,⟨Z3087,Z7850,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z335 79),Z4765,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,(R (R Z6102 u18 18) u82 82),Z1394,Z1394⟩,⟨Z2327,Z7131,Z2327,Z2327⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z612 76),(R (R Z5189 u48 48) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1628 u24 24),Z6272,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3510⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z6688 u108 108),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z7662 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4426,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1236,(R Z5852 u106 106),Z1236,Z1236⟩,⟨Z2139,Z7001,Z2139,Z2139⟩,(R Z3121 u108 108)⟩,⟨⟨(R u88 Z393 88),Z4877,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1447,Z6156,Z1447,Z1447⟩,⟨Z2357,(R (R Z7178 u18 18) u82 82),Z2357,Z2357⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z658 79),(R Z5247 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6474 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5636 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R (R Z6753 u18 18) u82 82),Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R Z7685 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z5724,Z980,Z980⟩,⟨(R (R Z1973 u104 104) u118 118),Z6895,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2986,(R Z7739 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4540 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1301,(R (R Z5964 u18 18) u82 82),Z1301,Z1301⟩,⟨Z2191,(R (R Z7040 u18 18) u82 82),Z2191,Z2191⟩,Z3182⟩,⟨⟨Z479,(R Z5095 u106 106),Z479,Z479⟩,⟨Z1507,(R (R Z6192 u18 18) u82 82),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7217 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨Z710,(R Z5312 u84 84),Z710,Z710⟩,⟨(R u100 Z1798 100),(R Z6583 u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,Z7349,Z2700,Z2700⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z5800 u106 106),Z1063,Z1063⟩,⟨Z2029,(R (R Z6916 u18 18) u82 82),Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z7806 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4680 u48 48) u112 112),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1366,Z6063,Z1366,Z1366⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z7099,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z550 79),(R (R Z5161 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1546 86),(R (R Z6219 u18 18) u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2533 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩,⟨⟨(R u15 Z734 15),(R Z5523 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,(R Z6656 u108 108),Z1871,Z1871⟩,⟨(R Z2778 u22 22),Z7639,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4250 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1165 88),(R (R Z5832 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,Z6984,Z2108,Z2108⟩,Z3094⟩,⟨⟨(R u79 Z344 79),(R (R Z4809 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1399,Z6127,Z1399,Z1399⟩,⟨Z2338,Z7136,Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5222 u84 84) u90 90),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u88 Z1643 88),Z6283,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7254 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3539⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1918,Z6697,Z1918,Z1918⟩,⟨(R u127 Z2852 127),Z7666,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4456 u48 48) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1273,(R (R Z5859 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2143,Z7012,Z2143,Z2143⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z415 1),(R Z4883 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1479,Z6168,Z1479,Z1479⟩,⟨Z2367,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2367,Z2367⟩,(R u63 Z3271 63)⟩,⟨⟨Z671,(R Z5266 u84 84),Z671,Z671⟩,⟨(R Z1734 u36 36),(R Z6527 u118 118),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2652,(R (R (R Z7281 u18 18) u82 82) u118 118),Z2652,Z2652⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5648 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1935 40),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2947 113),(R Z7692 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z995 u24 24),(R (R Z5739 u48 48) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,(R (R Z6901 u18 18) u82 82),Z1977,Z1977⟩,⟨Z3002,Z7747,Z3002,Z3002⟩⟩,⟨⟨Z249,Z4550,Z249,Z249⟩,⟨(R Z1310 u18 18),Z6008,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2210,(R (R Z7044 u18 18) u82 82),Z2210,Z2210⟩,Z3200⟩,⟨⟨Z484,(R (R (R Z5111 u48 48) u90 90) u112 112),Z484,Z484⟩,⟨Z1516,(R (R Z6199 u18 18) u82 82),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3357⟩,⟨⟨Z715,(R (R Z5450 u48 48) u112 112),Z715,Z715⟩,⟨Z1810,Z6591,Z1810,Z1810⟩,⟨(R u49 Z2719 49),(R Z7357 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1110 86),(R (R Z5807 u48 48) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u40 Z2046 40),Z6963,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3057 127),(R Z7833 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4712 u48 48) u112 112),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1375,Z6079,Z1375,Z1375⟩,⟨Z2295,Z7112,Z2295,Z2295⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z557 79),(R Z5172 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R (R Z7239 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R (R Z5535 u90 90) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,(R Z6667 u118 118),Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z7644,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4374 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5838 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2128,Z6991,Z2128,Z2128⟩,Z3106⟩,⟨⟨(R u40 Z357 40),(R Z4825 u90 90),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1407,Z6136,Z1407,Z1407⟩,⟨Z2344,Z7162,Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,(R Z6332 u108 108),Z1655,Z1655⟩,⟨(R u49 Z2610 49),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3563⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R (R Z6714 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u40 Z2865 40),(R Z7676 u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3765⟩⟩,⟨⟨⟨Z194,Z4470,Z194,Z194⟩,⟨(R Z1282 u90 90),(R (R Z5869 u48 48) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2147,Z7026,Z2147,Z2147⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z437 65),Z4891,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,(R (R Z6174 u18 18) u82 82),Z1491,Z1491⟩,⟨Z2383,(R (R Z7187 u18 18) u82 82),Z2383,Z2383⟩,(R u127 Z3294 127)⟩,⟨⟨Z691,(R Z5283 u84 84),Z691,Z691⟩,⟨(R u100 Z1750 100),Z6547,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2668 u36 36),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3618⟩,⟨⟨Z941,(R (R Z5659 u48 48) u112 112),Z941,Z941⟩,⟨(R u40 Z1939 40),(R (R Z6763 u18 18) u82 82),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2956 113),Z7701,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),(R Z5692 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1944,Z6830,Z1944,Z1944⟩,⟨Z2968,Z7722,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z221 65),Z4502,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,Z5903,Z1289,Z1289⟩,⟨Z2152,Z7031,Z2152,Z2152⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z449 65),Z4901,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R (R Z6184 u18 18) u82 82),Z1497,Z1497⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7194 u18 18) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3317⟩,⟨⟨Z702,(R (R Z5296 u84 84) u106 106),Z702,Z702⟩,⟨Z1783,Z6556,Z1783,Z1783⟩,⟨(R u100 Z2679 100),(R (R Z7291 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R Z5789 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,(R (R Z6908 u18 18) u82 82),Z2016,Z2016⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7759 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4636 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1343,Z6019,Z1343,Z1343⟩,⟨(R Z2236 u108 108),(R (R Z7050 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3210⟩,⟨⟨(R u15 Z524 15),(R (R Z5134 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1530,(R (R Z6210 u18 18) u82 82),Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3392⟩,⟨⟨Z720,(R (R Z5495 u48 48) u112 112),Z720,Z720⟩,⟨(R u100 Z1860 100),Z6615,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2745 113),(R Z7429 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3689⟩⟩,⟨⟨⟨Z88,(R Z4210 u84 84),Z88,Z88⟩,⟨(R Z1153 u24 24),Z5816,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6976,Z2083,Z2083⟩,⟨Z3071,(R Z7845 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),Z4722,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z6091,Z1390,Z1390⟩,⟨Z2319,(R Z7123 u108 108),Z2319,Z2319⟩,(R u63 Z3237 63)⟩,⟨⟨(R u76 Z603 76),(R (R Z5183 u48 48) u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6232 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z7245 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5555 u48 48) u90 90) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1905,(R Z6679 u108 108),Z1905,Z1905⟩,⟨(R u127 Z2837 127),Z7651,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3726⟩⟩,⟨⟨⟨Z147,(R (R (R Z4406 u48 48) u90 90) u112 112),Z147,Z147⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2135,Z6997,Z2135,Z2135⟩,(R Z3118 u108 108)⟩,⟨⟨(R Z374 u24 24),Z4868,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u76 Z1430 76),(R Z6151 u108 108),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2354,(R (R Z7175 u18 18) u82 82),Z2354,Z2354⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5240 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6443 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3578⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5621 u48 48) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1928 40),(R (R Z6748 u18 18) u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2912,Z7682,Z2912,Z2912⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5704 u48 48) u112 112),Z969,Z969⟩,⟨Z1968,Z6890,Z1968,Z1968⟩,⟨Z2980,Z7729,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4537 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,Z5959,Z1295,Z1295⟩,⟨Z2156,(R Z7036 u118 118),Z2156,Z2156⟩,(R u127 Z3166 127)⟩,⟨⟨Z459,(R (R Z5066 u84 84) u106 106),Z459,Z459⟩,⟨Z1503,(R (R Z6189 u18 18) u82 82),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7201 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨Z707,(R (R (R Z5307 u48 48) u84 84) u112 112),Z707,Z707⟩,⟨(R Z1789 u36 36),Z6568,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2687 100),Z7326,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),(R Z5797 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2025 u104 104),(R (R Z6913 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),Z7765,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1357,(R (R Z6036 u18 18) u82 82),Z1357,Z1357⟩,⟨Z2241,(R Z7063 u108 108),Z2241,Z2241⟩,Z3219⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5139,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1540 86),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2530 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨(R u15 Z730 15),(R Z5509 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6624 u118 118),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2775 u22 22),(R Z7595 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4239 u48 48) u84 84) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),Z5825,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,(R Z6980 u118 118),Z2096,Z2096⟩,⟨Z3091,(R Z7851 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z340 79),Z4767,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,(R (R Z6103 u18 18) u82 82),Z1395,Z1395⟩,⟨Z2328,(R Z7132 u108 108),Z2328,Z2328⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5191,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1629,(R Z6275 u108 108),Z1629,Z1629⟩,⟨(R u113 Z2569 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3517⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,Z6691,Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z7663,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4434,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1241,(R (R Z5853 u48 48) u112 112),Z1241,Z1241⟩,⟨Z2140,(R Z7007 u118 118),Z2140,Z2140⟩,(R Z3122 u108 108)⟩,⟨⟨(R Z401 u104 104),Z4878,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1452,Z6159,Z1452,Z1452⟩,⟨Z2358,(R (R Z7179 u18 18) u82 82),Z2358,Z2358⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6476 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5639 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R (R Z6754 u18 18) u82 82),Z1932,Z1932⟩,⟨(R u113 Z2940 113),(R Z7687 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R (R Z5728 u48 48) u112 112),Z990,Z990⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6896 u108 108),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2989,Z7742,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z239 65),Z4542,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5987,Z1304,Z1304⟩,⟨Z2193,(R (R Z7041 u18 18) u82 82),Z2193,Z2193⟩,Z3194⟩,⟨⟨(R Z480 u12 12),(R (R Z5098 u48 48) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1510,(R (R Z6194 u18 18) u82 82),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7218 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3351⟩,⟨⟨Z712,(R Z5419 u90 90),Z712,Z712⟩,⟨(R u100 Z1799 100),(R Z6584 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),Z7350,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4122 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R Z5801 u106 106),Z1075,Z1075⟩,⟨(R u40 Z2033 40),Z6919,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3050 127),(R (R Z7810 u108 108) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4694 u48 48) u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1369,Z6064,Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u36 36),Z7103,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3226⟩,⟨⟨(R u79 Z551 79),Z5164,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1549 u90 90),(R (R Z6220 u18 18) u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3454⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z6659,Z1885,Z1885⟩,⟨(R Z2779 u22 22),Z7640,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4354 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R (R Z5833 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2121,Z6986,Z2121,Z2121⟩,Z3096⟩,⟨⟨(R u79 Z346 79),(R Z4813 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,Z6131,Z1401,Z1401⟩,⟨Z2339,(R Z7150 u118 118),Z2339,Z2339⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5223 u84 84) u90 90),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u88 Z1646 88),Z6284,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2594,(R (R (R Z7255 u18 18) u82 82) u118 118),Z2594,Z2594⟩,Z3540⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1919,Z6700,Z1919,Z1919⟩,⟨Z2855,(R Z7673 u108 108),Z2855,Z2855⟩,Z3746⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4458,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1274,(R (R Z5863 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2144,(R Z7014 u118 118),Z2144,Z2144⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1480,(R (R Z6170 u18 18) u82 82),Z1480,Z1480⟩,⟨Z2368,(R (R Z7184 u18 18) u82 82),Z2368,Z2368⟩,(R u63 Z3273 63)⟩,⟨⟨Z688,(R Z5267 u84 84),Z688,Z688⟩,⟨(R Z1735 u36 36),Z6536,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,(R (R Z7282 u18 18) u82 82),Z2658,Z2658⟩,Z3614⟩,⟨⟨Z917,Z5654,Z917,Z917⟩,⟨(R u40 Z1936 40),(R (R Z6760 u18 18) u82 82),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2952 113),Z7693,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5743 u48 48) u112 112),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u40 Z1978 40),(R (R Z6904 u18 18) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3012 u106 106),(R Z7754 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z258,(R Z4593 u106 106),Z258,Z258⟩,⟨Z1311,(R Z6011 u108 108),Z1311,Z1311⟩,⟨Z2212,(R (R Z7045 u18 18) u82 82),Z2212,Z2212⟩,Z3201⟩,⟨⟨(R u76 Z486 76),(R Z5120 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1519,(R (R Z6200 u18 18) u82 82),Z1519,Z1519⟩,⟨(R u49 Z2515 49),(R (R Z7223 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨Z716,(R (R Z5460 u48 48) u112 112),Z716,Z716⟩,⟨Z1817,Z6600,Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z7361,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5808,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z6969 u118 118),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3061 127),(R (R Z7835 u108 108) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z295,(R (R Z4714 u48 48) u112 112),Z295,Z295⟩,⟨Z1376,Z6080,Z1376,Z1376⟩,⟨Z2300,(R Z7113 u108 108),Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3462⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,(R Z6668 u118 118),Z1896,Z1896⟩,⟨(R u63 Z2821 63),Z7646,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4378 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2130 u106 106),Z6992,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3108⟩,⟨⟨(R u40 Z360 40),(R Z4831 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1409,Z6139,Z1409,Z1409⟩,⟨Z2345,(R Z7163 u108 108),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5231 u48 48) u84 84) u90 90) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,Z6407,Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R (R Z7262 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨(R u15 Z766 15),Z5599,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,Z6719,Z1924,Z1924⟩,⟨(R u40 Z2871 40),Z7677,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4478,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1283 u90 90),(R (R Z5870 u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2148,(R Z7027 u108 108),Z2148,Z2148⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4894 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R (R Z6175 u18 18) u82 82),Z1492,Z1492⟩,⟨Z2384,(R (R Z7189 u18 18) u82 82),Z2384,Z2384⟩,(R u127 Z3295 127)⟩,⟨⟨Z692,(R (R Z5285 u84 84) u106 106),Z692,Z692⟩,⟨(R u100 Z1751 100),Z6548,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2670 u36 36),(R (R (R Z7286 u18 18) u82 82) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3619⟩,⟨⟨Z943,(R (R Z5676 u48 48) u112 112),Z943,Z943⟩,⟨(R u40 Z1940 40),Z6778,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2958 113),Z7708,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33455 ok33455)
