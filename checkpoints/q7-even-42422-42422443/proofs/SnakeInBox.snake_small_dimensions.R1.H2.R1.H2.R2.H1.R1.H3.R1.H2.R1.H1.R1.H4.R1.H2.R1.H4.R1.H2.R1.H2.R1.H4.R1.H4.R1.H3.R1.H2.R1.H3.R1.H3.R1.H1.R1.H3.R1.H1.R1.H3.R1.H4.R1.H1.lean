import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s36308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 945837293393559572) (lf 57349)) (node (lf 4362346525) (lf 1134986279256752144) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 9298122893429356281928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 1004423677678944344) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3244369) (lf 7969822193439333613606) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1117010363385823256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241755149) (lf 12818645000) (lf 6241755149) (lf 6241755149)) (node (lf 7584210991) (lf 909820588183601160) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3506559) (lf 97864320352306) (lf 1204243)) (node (lf 100617327796375) (lf 105565599039546) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158341) (lf 860290893927120932) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122665) (lf 7305577262904345001996) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 136347495596067) (lf 945864780378947654) (lf 14698111123)) (node (lf 1135012671898730652) (lf 7600923349557583544374) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 67626072694859) (lf 105015306780722) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023647) (lf 945832894541742092) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204359) (lf 3457327) (lf 765702103586127908) (lf 1204359)) (node (lf 417827) (lf 12885426200) (lf 417827) (lf 417827)) (node (lf 7047159881) (lf 9298239989218691383372) (lf 7047159881) (lf 7047159881)) (node (lf 15369543845) (lf 846753699786227720) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3318163) (lf 8117540261217354580006) (lf 11476885643)) (node (lf 16174817425) (lf 136349911810076) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998051014) (lf 882810539720867852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 925807) (lf 882806686598234120) (lf 925807) (lf 925807))) (node (node (lf 14161436819) (lf 89620667334684) (lf 8117459206319666413624) (lf 14161436819)) (node (lf 1405189058732695576) (lf 112163608428616) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1761367) (lf 122606553301028) (lf 1761367) (lf 1761367)) (node (lf 140754200232120) (lf 738667312487628812) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 85837127663781805736280084) (lf 1116971880478343184) (lf 118755041280088) (lf 85837127663781805736280084)) (node (lf 12953559225) (lf 7527136375461634375738) (lf 12953559225) (lf 12953559225)) (node (lf 1810525) (lf 945860937725395004) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 738671709728833556) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3309881) (lf 846766897684250660) (lf 4630618117)) (node (lf 56628003266567) (lf 100061195714584) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233316286277107722) (lf 1117024657037197396) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1108016365720617126) (lf 891794094777597960) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112709673787525) (lf 3260777) (lf 7453367404769078444074) (lf 112709673787525)) (node (lf 16308920467) (lf 9298023790048298139676) (lf 16308920467) (lf 16308920467)) (node (lf 630801) (lf 1004392886789505044) (lf 630801) (lf 630801)) (node (lf 16846315699) (lf 891820483057057800) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 13423370312) (lf 882808888037507132) (lf 3691192343)) (node (lf 67623924949035) (lf 136353267253326) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191327264458147414166) (lf 1004421475300212774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 7305712370893166362636) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 783705505637187600) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 8855355995265201438784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139103053766861) (lf 1004423676336767044) (lf 139103053766861) (lf 139103053766861)) (node (lf 3318163) (lf 801722105317441556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 972867686445547556) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 1135017065582231576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167996997) (lf 105014769303560) (lf 5167996997) (lf 5167996997)) (node (lf 16040943819) (lf 990882084149297160) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3309941) (lf 828760194950823986) (lf 9731956875)) (node (lf 103366442500244) (lf 9298275991627431346204) (lf 103366442500244) (lf 103366442500244)) (node (lf 102158438020455122562727954) (lf 972882532805312532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 111058459639816) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054144109948558278664) (lf 981890282822516800) (lf 891820486144081988) (lf 84628054144109948558278664)) (node (lf 68723839311931) (lf 837765193840148526) (lf 68723839311931) (lf 68723839311931)) (node (lf 48933972287513) (lf 972882534281707562) (lf 48933972287513) (lf 48933972287513)) (node (lf 140754468700348) (lf 846753702739410956) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1319055) (lf 9298059812248247402512) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 918844280784126024) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876645) (lf 1004418179181199434) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 846758100785922068) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548869) (lf 3227941) (lf 990873288862040084) (lf 548869)) (node (lf 270361) (lf 9150666003643397701648) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 9298239987019668127816) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 122610042962008) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033271307) (lf 3293523) (lf 7969840207837843128358) (lf 5033271307)) (node (lf 16040452267) (lf 1135043453861691416) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 860268902083624972) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 93466273333256) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 7969840217733447778360) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 131953878499386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672078421) (lf 1004411579561197604) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926621024313) (lf 8117234002149041668108) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8043618171440365453450) (lf 1117024657037197347) (lf 945866979402203210) (lf 8043618171440365453450)) (node (lf 516151) (lf 7527172402059630149686) (lf 516151) (lf 516151)) (node (lf 138003542139091) (lf 1004410481391730744) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 972854493111320588) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3195187) (lf 6936804524210208047140) (lf 1335435)) (node (lf 1466531) (lf 688152) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 1117005965339295822) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 945832893064773640) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3490145) (lf 91267250585638) (lf 1155085)) (node (lf 63225878470707) (lf 7379517370382741323804) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092016033906830) (lf 909832137485139980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1056881) (lf 972878680487821320) (lf 1056881) (lf 1056881))) (node (node (lf 46731190509587) (lf 1116982328255512604) (lf 909828286778523704) (lf 46731190509587)) (node (lf 12953526455) (lf 119860189937736) (lf 12953526455) (lf 12953526455)) (node (lf 12617969311018801217558) (lf 860288695038050342) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8255332411) (lf 7231871351402665394188) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 100065222246416) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 1135009369000935482) (lf 12953526433) (lf 12953526433)) (node (lf 6241869853) (lf 103361072848956) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 7231871355800711905300) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 8117450188125295378468) (lf 10000375941)) (node (lf 12282355879) (lf 900825483422728216) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 9298276025712291807322) (lf 129207314784459) (lf 129207314784459)) (node (lf 108807751488355205487820872) (lf 990873288056143880) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7526974222789667537028) (lf 3195245) (lf 8117459198623085019178) (lf 7526974222789667537028)) (node (lf 12685090995) (lf 8855337961075482624028) (lf 12685090995) (lf 12685090995)) (node (lf 7583899665) (lf 1004396185324437524) (lf 7583899665) (lf 7583899665)) (node (lf 68727329415253) (lf 990899676335603720) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 14362632278) (lf 8117477222917199183932) (lf 12282159251)) (node (lf 103916399648923) (lf 16107044948) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 105014501474342) (lf 1777753) (lf 1777753)) (node (lf 8389566557) (lf 801717707270930444) (lf 8389566557) (lf 8389566557))) (node (node (lf 8117288054694580748428) (lf 9297978747454954586128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 8855365002464456196160) (lf 125907840344261) (lf 125907840344261)) (node (lf 138553297944780) (lf 122608700784708) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 7453313349478921994260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 90167738957860) (lf 11208351879)) (node (lf 129205167022219) (lf 1117004865827602456) (lf 129205167022219) (lf 129205167022219)) (node (lf 5167996997) (lf 105015977410568) (lf 5167996997) (lf 5167996997)) (node (lf 15772246187) (lf 801731996492808200) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3424633) (lf 846774594265645106) (lf 13892706443)) (node (lf 1499191) (lf 131953073193006) (lf 1499191) (lf 1499191)) (node (lf 133605092909203) (lf 105013293416468) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 990910671452045320) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 918844286085726280) (lf 8117513256112264724548) (lf 1269787)) (node (lf 1423205656064114716) (lf 900815588623450158) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8120901657) (lf 105014769909802) (lf 8120901657) (lf 8120901657)) (node (lf 1007727) (lf 7969876222341210996748) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 8855355968876922372112) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 9298077857433082495048) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 111063493050442) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 7969876226739257507860) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7305658340891777351716) (lf 155659)) (node (lf 10805813393) (lf 864776894657298456) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 9150512914241415659596) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 122610311397468) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033385995) (lf 3408215) (lf 7969876236634862157862) (lf 5033385995)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960038027404) (lf 860278797688422412) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943823) (lf 891810587452260360) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 548888) (lf 7453367412465659838520) (lf 10134659219)) (node (lf 1515577) (lf 112163071557696) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 1004418176631062564) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 6789140486433576091660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143888187405) (lf 864770297587499024) (lf 111058459885642) (lf 18143888187405)) (node (lf 1564855) (lf 9150485880549023481910) (lf 1564855) (lf 1564855)) (node (lf 138003407855819) (lf 1004421476508172344) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 6789140490831622602772) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 828752498369429540) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 16643981336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14497161414) (lf 9298140911126400680014) (lf 14497161414) (lf 14497161414)) (node (lf 7986798663) (lf 76973598670856) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797105876965343236) (lf 3195235) (lf 7231952432688632627242) (lf 9887797105876965343236)) (node (lf 11289920815357227327522) (lf 8855274910680699322396) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 647241) (lf 1004421473555382284) (lf 647241) (lf 647241)) (node (lf 7852679219) (lf 882808885621522440) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 12215148598) (lf 8117540271112959230008) (lf 10182981046451145187346)) (node (lf 16711688377) (lf 113263388508236) (lf 16711688377) (lf 16711688377)) (node (lf 135804250415315) (lf 1004410480183771174) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 8117315066942334484492) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730843) (lf 112159850332176) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 7527172407557188288576) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 891820491177246788) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 747678909788897300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 8117459195324550135844) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1080969471201902616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 122604941836296) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196226605860044872) (lf 765702099425329160) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 918820095555379332) (lf 3342701) (lf 909820591002435626) (lf 918820095555379332)) (node (lf 12685041813) (lf 8043699236229295472668) (lf 12685041813) (lf 12685041813)) (node (lf 50033618231379) (lf 860290892853379092) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 945864778902454280) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429905047) (lf 16643981379) (lf 972880880585080892) (lf 14429905047)) (node (lf 102816351084699) (lf 136353804124246) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401673) (lf 1004406082405629994) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 7453313345080875483148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 8855301925681393827856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026932878649893058) (lf 1116998268757901376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1135028616763637916) (lf 1004418178912763974) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3293449) (lf 828743702276407316) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 7969759143044550311974) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1117005965339246616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755205) (lf 122608834625544) (lf 6241755205) (lf 6241755205)) (node (lf 8389533773) (lf 972868784883023880) (lf 8389533773) (lf 8389533773))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 891810590539431986) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 112162400469046) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089990970752647314) (lf 860278799299035172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 120954064437256) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644179) (lf 1135017068199903304) (lf 972885278631592004) (lf 3959644179)) (node (lf 139101174472891) (lf 981880382318870574) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564376776) (lf 1004411580500721714) (lf 14564376776) (lf 14564376776)) (node (lf 2105583) (lf 7969885229540465754124) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 7896134284241535614992) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 9150512912042392404040) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 1004421478253002834) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 8117459186528457113620) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 7231889378995314442276) (lf 1204357)) (node (lf 1335331) (lf 1134992876326060056) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 1135019264605585484) (lf 4899512329) (lf 4899512329)) (node (lf 827429) (lf 738667307118723080) (lf 827429) (lf 827429))) (node (node (lf 11476770955) (lf 3391835) (lf 7969885243834116915238) (lf 11476770955)) (node (lf 1974447) (lf 10469670940) (lf 1974447) (lf 1974447)) (node (lf 7449731147) (lf 1004400582834143244) (lf 7449731147) (lf 7449731147)) (node (lf 16040714415) (lf 990889780730806280) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 10940022812) (lf 882806689014251576) (lf 12013723795)) (node (lf 66524816023577) (lf 119859653066816) (lf 66524816023577) (lf 66524816023577)) (node (lf 64327135043605) (lf 1004423674189283364) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477880) (lf 7453223273088327909388) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51131384569877) (lf 79170474541072) (lf 990907374527807570) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 9150512902146787754038) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8191345281055680184474) (lf 122607895380024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 7453223277486374420500) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 7748479277853414228004) (lf 2483101701)) (node (lf 1876133) (lf 1135002771930857496) (lf 1876133) (lf 1876133)) (node (lf 50032947060747) (lf 981902372551442516) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040911015) (lf 801722100888010760) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3342691) (lf 8117396148228301717546) (lf 86321394720907)) (node (lf 12282388627) (lf 7600923335263932383260) (lf 12282388627) (lf 12282388627)) (node (lf 630857) (lf 122604942589964) (lf 630857) (lf 630857)) (node (lf 7718199347) (lf 972880879511109640) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 12885426211) (lf 990893080876646456) (lf 10537312403)) (node (lf 33539064487979) (lf 136353133035596) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164807) (lf 1004413778718703654) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 7969759128750899150860) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638221) (lf 119856431841296) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 9150485886046581620800) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 945863686705791044) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 7969759133148945661972) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 8117513238520078680100) (lf 1006706695)) (node (lf 12349391012) (lf 109956800512024) (lf 12349391012) (lf 12349391012)) (node (lf 8634004080183119200394) (lf 122606552645640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007723) (lf 891802890870751240) (lf 1007723) (lf 1007723))) (node (node (lf 5301723147) (lf 3178869) (lf 990885383489945642) (lf 5301723147)) (node (lf 12416491669) (lf 1134992876326518812) (lf 12416491669) (lf 12416491669)) (node (lf 63228026183699) (lf 1004411578487455764) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 108859436351496) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 102265520816186) (lf 103361878491196) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 138554572243056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426882073) (lf 1004411579963850794) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754468946108) (lf 828739304229896204) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 188431) (lf 900799095949033488) (lf 188431) (lf 188431)) (node (lf 1026932878448541828) (lf 9150666030031676768320) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1827023) (lf 122608834904134) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 7453331363877431509012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 801732000922091558) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 131948912214040) (lf 61026049810471) (lf 61026049810471)) (node (lf 630797) (lf 118760074313736) (lf 630797) (lf 630797)) (node (lf 1639378441600843852) (lf 828755793682972680) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 2214731785) (lf 3359103) (lf 972875383026942002) (lf 2214731785)) (node (lf 93696104730989123407757334) (lf 119858981978166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369429) (lf 860285396368900132) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 6567707499954620760076) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 1135019264605519939) (lf 107759925002308) (lf 10537361547)) (node (lf 12953559197) (lf 7084387493895012302902) (lf 12953559197) (lf 12953559197)) (node (lf 16644776136) (lf 990896933328093234) (lf 16644776136) (lf 16644776136)) (node (lf 2056431) (lf 7969903243938975268876) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 9298086833846011674640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1080973869248577608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 122609640210514) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 909808496374530068) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 8117540251321749930004) (lf 90117)) (node (lf 270365) (lf 8855401004873196158992) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 8855419050058031251528) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 118760074444888) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3293521) (lf 8117396146029278461990) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 1135026961187029016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793849541) (lf 14966128648) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927727) (lf 972870983906312200) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 3539327) (lf 7231970454783723536440) (lf 1543675923)) (node (lf 135801968418983) (lf 109963645616186) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 882810541331480612) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077785) (lf 7453151215494289850380) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 138549404860500) (lf 972886378143219782) (lf 12550627467)) (node (lf 1564735) (lf 864791189650931766) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191374874) (lf 122607492825138) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2023615) (lf 945832895347048460) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335431) (lf 3506479) (lf 6936777502612443775012) (lf 1335431)) (node (lf 1351843) (lf 13422362648) (lf 1351843) (lf 1351843)) (node (lf 5973286921) (lf 9298276018015710412876) (lf 5973286921) (lf 5973286921)) (node (lf 15369535652) (lf 882782497342062600) (lf 15369535652) (lf 15369535652))) (node (node (lf 13624369291) (lf 3375457) (lf 972868785957175334) (lf 13624369291)) (node (lf 131954281660560) (lf 138548935098396) (lf 131954281660560) (lf 131954281660560)) (node (lf 999912930287337614) (lf 1004410478438940684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211049) (lf 891813885987192840) (lf 7584211049) (lf 7584211049))) (node (node (lf 7748434236364146507923) (lf 963859940924637212) (lf 891813888269008952) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 113263120072776) (lf 12953526455) (lf 12953526455)) (node (lf 48934106587207) (lf 860280998456541222) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 6567788564747913576460) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 85771570872336) (lf 120954064535644) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 864793388674187322) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241869909) (lf 1004418178241675324) (lf 6241869909) (lf 6241869909)) (node (lf 17249050865) (lf 738671710534139924) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7453367401470543560740) (lf 2483200005)) (node (lf 56628540137479) (lf 1080963973643681816) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410416455883) (lf 1135039055815114836) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 909808493555515400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479126669) (lf 3309929) (lf 7969876238833885413418) (lf 112710479126669)) (node (lf 133602945163411) (lf 7527172387765978988572) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583932433) (lf 860278798225293332) (lf 7583932433) (lf 7583932433)) (node (lf 16309182643) (lf 909834881834975240) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 13691543628) (lf 882808888842813500) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 990896932522786854) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 7969795157547918180364) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 7084369458605781860368) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681079912863791333380) (lf 9150503900445091135552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 121510733389981) (lf 107764958167108) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326211) (lf 6936804515414115024916) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 972867687250853924) (lf 2617434119)) (node (lf 102816082649227) (lf 927853678659469336) (lf 102816082649227) (lf 102816082649227)) (node (lf 630859) (lf 105015306240008) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 90166933094408) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3342709) (lf 828760195756130354) (lf 9731956871)) (node (lf 101167016476820) (lf 100067235512366) (lf 101167016476820) (lf 101167016476820)) (node (lf 102158438020456222074355730) (lf 1004421474092253204) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896951) (lf 990907372917112840) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054252200188107210772) (lf 1116998271643877440) (lf 7969903274725300846660) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 9297996778346138517550) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426865689) (lf 1004421475568648234) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056891) (lf 846753703544717324) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 7600977371862391160848) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 8043699260418551283784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942181) (lf 972888583004946506) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 846758101591228436) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 990873289667346452) (lf 90119)) (node (lf 4362346513) (lf 9298239956233342550032) (lf 4362346513) (lf 4362346513)) (node (lf 5973286983) (lf 9298276015816687157320) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 120959097700444) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3342675) (lf 8117414160427787976742) (lf 2885804043)) (node (lf 11745419407) (lf 95667980976156) (lf 11745419407) (lf 11745419407)) (node (lf 120960038027460) (lf 1004384090159480844) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194343) (lf 828760191729549320) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422740499) (lf 927831143100301328) (lf 8117414170323392626744) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 136351925076026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133264076821) (lf 909832139095752740) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 666609717644263436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1286173) (lf 1135039058432458864) (lf 8117540281008563880010) (lf 1286173)) (node (lf 516143) (lf 7600959378354602573878) (lf 516143) (lf 516143)) (node (lf 121510733439131) (lf 1004411580903374904) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 990868890815528972) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3227955) (lf 7231952429390097743908) (lf 1597579)) (node (lf 1351717) (lf 14362001432) (lf 1351717) (lf 1351717)) (node (lf 118760746303684) (lf 1135020364117213262) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274567) (lf 972854491231649800) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3514795) (lf 6936777505910978658346) (lf 42333143965709)) (node (lf 63225610002451) (lf 9297978754052024352796) (lf 63225610002451) (lf 63225610002451)) (node (lf 647245) (lf 945860934504169484) (lf 647245) (lf 647245)) (node (lf 17181843694) (lf 990893079265738760) (lf 17181843694) (lf 17181843694))) (node (node (lf 46731190542357) (lf 1134996726765027356) (lf 7969939296925250109496) (lf 46731190542357)) (node (lf 136902151184567) (lf 131954818023496) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104419557713788950) (lf 1004403883113906214) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255266907) (lf 7305658327697637818380) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506572230805) (lf 102264245534736) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602264933595545760) (lf 9150566947541339553850) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 51133398294557) (lf 105015977771068) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952513) (lf 7748380189865518874644) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 882795693897973796) (lf 11074117765)) (node (lf 11745419399) (lf 918839882200645656) (lf 11745419399) (lf 11745419399)) (node (lf 120410282221707) (lf 9298276037806919712880) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282196226605860044900) (lf 81370839941128) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918813498284261508) (lf 3244397) (lf 891806191687614506) (lf 918813498284261508)) (node (lf 12416606373) (lf 9150485866255372320796) (lf 12416606373) (lf 12416606373)) (node (lf 925713) (lf 1004400583371014164) (lf 925713) (lf 925713)) (node (lf 68727597867093) (lf 107759119400968) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 14631067738) (lf 909830485801779260) (lf 14429642899)) (node (lf 138001394393267) (lf 16643981396) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 122606687518758) (lf 5973401685) (lf 5973401685)) (node (lf 8389566525) (lf 6936804511016068513804) (lf 8389566525) (lf 8389566525))) (node (node (lf 8117414157133615939732) (lf 7527136352371890192400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112713432342661) (lf 9150512907644345892928) (lf 112713432342661) (lf 112713432342661)) (node (lf 121510666272924) (lf 909835989198389318) (lf 121510666272924) (lf 121510666272924)) (node (lf 3211529) (lf 7748461254658811691028) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 6789167522324991524902) (lf 13355835527)) (node (lf 837765199679471754) (lf 113255335444504) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 107764957872136) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764498567338) (lf 828753594659684360) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222791) (lf 3449251) (lf 882803390479368242) (lf 11745222791)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113218) (lf 122605479460884) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 118754235842568) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 109956800512035) (lf 945863680867319876) (lf 1946378251)) (node (lf 1423205656265465884) (lf 918829987132964910) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 66526426767385) (lf 122606955954218) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093889000144529899582) (lf 8117450174931155845132) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1564827) (lf 9150503874056812068880) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 927851480038883400) (lf 127007486189767) (lf 127007486189767)) (node (lf 106994141370981130044981282) (lf 122609103339594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 8117450179329202356244) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 7969741127546529169444) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 900805692213133336) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 981896874993287244) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 12818743400) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033517067) (lf 3424599) (lf 8117450189224807006246) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 109961632350236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960037978252) (lf 1004393985764278284) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040943791) (lf 909824986230177800) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 1597464) (lf 7748515317645549535288) (lf 10403094675)) (node (lf 35737953558553) (lf 113262583201856) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327672045637) (lf 972882533879054372) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775325369) (lf 6936714439023520940044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129505521677) (lf 900799095143333904) (lf 8117540285406610391122) (lf 51129505521677)) (node (lf 1564847) (lf 9150503894947532996662) (lf 1564847) (lf 1564847)) (node (lf 120410684874907) (lf 990896933730746424) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067521) (lf 6936714443421567451156) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7231970443788607258660) (lf 1089541)) (node (lf 1315106069256880132) (lf 16912449560) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14497161412) (lf 9150666037728258162766) (lf 14497161412) (lf 14497161412)) (node (lf 7986798631) (lf 738671705165299720) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797112474236461066) (lf 3228003) (lf 7305739408983605051434) (lf 9887797112474236461066)) (node (lf 11289920813158002606098) (lf 9297996768450533867548) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 925775) (lf 1004423672578670604) (lf 925775) (lf 925775)) (node (lf 7986896947) (lf 891816085010481160) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981044251920580612) (lf 12214362166) (lf 972878681561825336) (lf 10182981044251920580612)) (node (lf 2039993) (lf 13690896460) (lf 2039993) (lf 2039993)) (node (lf 119311441748119) (lf 891817740720455718) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 747674510937079820) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 113259361976336) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 7600959383852160712768) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 1004411581708681284) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 6789167512429386874900) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 891802893152731172) (lf 13221798021)) (node (lf 1368229) (lf 1116998268757737496) (lf 1368229) (lf 1368229)) (node (lf 129207314768011) (lf 105013292728328) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196226605860028488) (lf 828752495148040200) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3154255887) (lf 3211631) (lf 945849387216158762) (lf 3154255887)) (node (lf 12013838485) (lf 9298077833243826683932) (lf 12013838485) (lf 12013838485)) (node (lf 50033483997203) (lf 1004406080929234964) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724918087124272316500) (lf 972886377069330440) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 963870385950048390) (lf 16912769148) (lf 972880881390387260) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 131956025983066) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901719) (lf 882810541734133802) (lf 8120901719) (lf 8120901719)) (node (lf 139105067049149) (lf 7748461250260765179916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 9150449830861283524624) (lf 270363) (lf 270363)) (node (lf 918844288368394372) (lf 1135012667535818816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138553297830044) (lf 1004421477447696454) (lf 138553297830044) (lf 138553297830044)) (node (lf 3326217) (lf 828743703081713684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 891803995751956615) (lf 3342663) (lf 765703203097755686) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 1135020364117164056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 630853) (lf 111063492804616) (lf 630853) (lf 630853)) (node (lf 13429788193594113032268) (lf 91266444738568) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 1187857) (lf 3219847) (lf 909824988243640370) (lf 1187857)) (node (lf 65424633258023) (lf 113261912113206) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056095482002) (lf 1004393987374891044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 7785480200) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 112155823800355) (lf 972885279436898372) (lf 6107389979)) (node (lf 12685107357) (lf 1080959575597416494) (lf 12685107357) (lf 12685107357)) (node (lf 16644776150) (lf 945860937054306354) (lf 16644776150) (lf 16644776150)) (node (lf 2105567) (lf 8117459182130410602508) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 8043708236831480463376) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 9298086864632337252424) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 990907379560972370) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 891794097059708948) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 7305676355290286866468) (lf 1335429)) (node (lf 303139) (lf 11677319192) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 8855419052257054507084) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 747674506507681800) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3440987) (lf 7969903258232626429990) (lf 13624254603)) (node (lf 1581201) (lf 117658213859356) (lf 1581201) (lf 1581201)) (node (lf 5302214671) (lf 860288693293219852) (lf 5302214671) (lf 5302214671)) (node (lf 8855513644349823500462) (lf 97863514603528) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 10469531676) (lf 882806689819557944) (lf 14161207443)) (node (lf 1405158271937331224) (lf 131954281152576) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 102762974726248130400632900) (lf 105014367158308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315055288) (lf 7748371178268217606156) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569869) (lf 963849490866044944) (lf 115456506396754) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1116992771199762486) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224371956933029675162) (lf 105015709433912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 7748371182666264117268) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 7969840206738331500580) (lf 4630585349)) (node (lf 1368103) (lf 900819985864507416) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1117010363385823316) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 828743699054886920) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3178857) (lf 828755796904312874) (lf 112709673787531)) (node (lf 16308953267) (lf 864776895999770652) (lf 16308953267) (lf 16308953267)) (node (lf 7583932489) (lf 105012756643852) (lf 7583932489) (lf 7583932489)) (node (lf 16577880275) (lf 990895278289027080) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 12886237248) (lf 101162855235640) (lf 10537312389)) (node (lf 67624059232307) (lf 138552156323916) (lf 67624059232307) (lf 67624059232307)) (node (lf 118211661586583) (lf 945860936248999974) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 765688909446594572) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 131951059927056) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 9298059838636526469184) (lf 1728707) (lf 1728707)) (node (lf 68725718556749) (lf 1004418178778546244) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260675) (lf 765693307493105684) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 945846088681275428) (lf 1543577607)) (node (lf 32438747488267) (lf 963880277192015896) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058123378647646346) (lf 91263693275144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 876619) (lf 909817289648668680) (lf 876619) (lf 876619))) (node (node (lf 3154239495) (lf 3195253) (lf 93466273841194) (lf 3154239495)) (node (lf 12684927125) (lf 9150566931048665137180) (lf 12684927125) (lf 12684927125)) (node (lf 102158438020456222141603906) (lf 1004413777510744084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 945866977925742600) (lf 8121147507) (lf 8121147507))) (node (node (lf 48929945329673) (lf 963872585778118714) (lf 7969885260326791331908) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 138555109113976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 909832139498405930) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 828739305035202572) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10551816850932691550222) (lf 8043681215233716191248) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 108864469893190) (lf 761945) (lf 761945)) (node (lf 3260685) (lf 7748479269057321205780) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205143286557491204) (lf 3293515) (lf 6936804525309719674918) (lf 9740205143286557491204)) (node (lf 61026049810447) (lf 136347495596056) (lf 61026049810447) (lf 61026049810447)) (node (lf 6241755205) (lf 122610042732552) (lf 6241755205) (lf 6241755205)) (node (lf 1639378441198141516) (lf 846770192460890120) (lf 1639378441198141516) (lf 1639378441198141516))) (node (node (lf 9731956877) (lf 3383707) (lf 972875383832248370) (lf 9731956877)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 1004400584444756004) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 6789068428839538032652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 1080977167783411747) (lf 8117477228414757322822) (lf 12550643867)) (node (lf 16980123837) (lf 9297996782744185028662) (lf 16980123837) (lf 16980123837)) (node (lf 1794139) (lf 1004423675128807474) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 909804097522712588) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 981863889644453904) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1117002666804412488) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 115461539659858) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 7969939277134040809492) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 972858890352525332) (lf 155653)) (node (lf 2214797329) (lf 8855419019271705673744) (lf 2214797329) (lf 2214797329)) (node (lf 4899528773) (lf 9298140907827865796680) (lf 4899528773) (lf 4899528773)) (node (lf 1990851) (lf 122610042863704) (lf 1990851) (lf 1990851))) (node (node (lf 1812045835) (lf 3162451) (lf 828753597881057318) (lf 1812045835)) (node (lf 11745452199) (lf 1117024657037197336) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 12818743304) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 990885382684229640) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 1335363) (lf 7305757431078695960632) (lf 1812111379)) (node (lf 135801968320663) (lf 112162668904506) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158293) (lf 1004410480049553444) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 7748299120674179547148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 1080983768276009050) (lf 990900776652734534) (lf 14698111115)) (node (lf 532543) (lf 8855301946572114755638) (lf 532543) (lf 532543)) (node (lf 12765696388745191309338) (lf 860290895269298232) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1958111) (lf 8117540246923703418892) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3522863) (lf 7969795170742057713700) (lf 1597575)) (node (lf 1368227) (lf 13690830872) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 981897974504915022) (lf 7047028745) (lf 7047028745)) (node (lf 1892455) (lf 891789696731021320) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3408225) (lf 972868786762481702) (lf 13624500363)) (node (lf 1466419) (lf 783712102706954268) (lf 1466419) (lf 1466419)) (node (lf 1071978770998050958) (lf 891817738975625228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969257) (lf 909828284765110280) (lf 8657969257) (lf 8657969257))) (node (node (lf 1220629) (lf 981874339434151964) (lf 7969903268128231079992) (lf 1220629)) (node (lf 1515703) (lf 13422461000) (lf 1515703) (lf 1515703)) (node (lf 48934106587159) (lf 860285396503117862) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615707) (lf 6789149493632830849036) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 7379400270195359711248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559201) (lf 8855301948771138011194) (lf 12953559201) (lf 12953559201)) (node (lf 6241869901) (lf 972882535489667132) (lf 6241869901) (lf 6241869901)) (node (lf 17249050817) (lf 6789149498030877360148) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 7748515306650433257508) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1135007169977434136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 1135043453861691476) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500755017) (lf 945837291111350280) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479093893) (lf 3342697) (lf 882798992432857130) (lf 112710479093893)) (node (lf 133603213598867) (lf 7600959364060951412764) (lf 133603213598867) (lf 133603213598867)) (node (lf 925769) (lf 1004393986301149204) (lf 925769) (lf 925769)) (node (lf 1126035163082014898) (lf 945863679390810120) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3691175955) (lf 13825761358) (lf 8117459208518689669180) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 14362001492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 1004423674323501094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615733) (lf 8117369110137863028748) (lf 8389615733) (lf 8389615733))) (node (node (lf 121508719730829) (lf 819734302656217104) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115941660810297348) (lf 9298077853035035983936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139103053766813) (lf 122608700686404) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 990882084955062308) (lf 4765048839)) (node (lf 129205167055019) (lf 112155823800344) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167996941) (lf 105015708942344) (lf 5167996941) (lf 5167996941)) (node (lf 16846250187) (lf 90167738400776) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3252619) (lf 8117414167024857743410) (lf 13892722831)) (node (lf 103366039732372) (lf 102266258800686) (lf 103366039732372) (lf 103366039732372)) (node (lf 133605361377491) (lf 990896931314827284) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 115455700910088) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107210760) (lf 1135012670153392192) (lf 909834883848290372) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 864786791604420654) (lf 68723839311901) (lf 68723839311901)) (node (lf 8120901705) (lf 1004423674591936554) (lf 8120901705) (lf 8120901705)) (node (lf 1056887) (lf 7453367388276404027404) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 918813494458548240) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 8855355999663247949896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 1004421477716131914) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 7305793440084505690132) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 81371645935636) (lf 155655)) (node (lf 270353) (lf 9298275985030361579536) (lf 270353) (lf 270353)) (node (lf 7047028807) (lf 927853679062138956) (lf 7047028807) (lf 7047028807)) (node (lf 860261) (lf 122610311299164) (lf 860261) (lf 860261))) (node (node (lf 5033287691) (lf 3391829) (lf 846767996390572070) (lf 5033287691)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 990904631520952460) (lf 860277698176778252) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194319) (lf 846774590507466760) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422773267) (lf 1080953530431176720) (lf 846777891995222072) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 138550948364346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 1004413778584485924) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943320) (lf 666609718449569804) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15944730714125) (lf 9663873040) (lf 972888577166475338) (lf 15944730714125)) (node (lf 1581247) (lf 900819986669961270) (lf 1581247) (lf 1581247)) (node (lf 138003542139083) (lf 945860937456959544) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 990868891620835340) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3277107) (lf 7748461263454904713252) (lf 1335443)) (node (lf 160531180961796) (lf 14630469656) (lf 160531180961796) (lf 160531180961796)) (node (lf 13490503876) (lf 8855401038958056620110) (lf 13490503876) (lf 13490503876)) (node (lf 7047274535) (lf 990868890009567240) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 801734199945347114) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 7527109337371195686940) (lf 63225878437907) (lf 63225878437907)) (node (lf 7583948877) (lf 1004418175020449804) (lf 7583948877) (lf 7583948877)) (node (lf 1990771) (lf 101162049536008) (lf 1990771) (lf 1990771))) (node (node (lf 46730922074117) (lf 11678277678) (lf 8117513249515194957880) (lf 46730922074117)) (node (lf 16711622839) (lf 136352864600136) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419557713690646) (lf 860290894061338662) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8255266875) (lf 7748380185467472363532) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186381) (lf 105562780467216) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 9298140900131284402234) (lf 565315) (lf 565315)) (node (lf 68725718605853) (lf 122608163815484) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157563659344281792) (lf 8117315071340380995604) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221601413) (lf 3277117) (lf 882795694703280164) (lf 13221601413)) (node (lf 12282290311) (lf 927847081589604376) (lf 12282290311) (lf 12282290311)) (node (lf 129207314800843) (lf 14966128703) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040712) (lf 81371645247496) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918820095555379338) (lf 3260781) (lf 7969903260431649685546) (lf 918820095555379338)) (node (lf 12416606357) (lf 9298059818845317169180) (lf 12416606357) (lf 12416606357)) (node (lf 12396716463577138528272) (lf 860288693830090772) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 112434676557187077582389332) (lf 107759924707336) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 16107462768) (lf 945859282820808764) (lf 12282159239)) (node (lf 103916399583387) (lf 16912449620) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882133) (lf 860285396771553322) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329235005) (lf 7231952416195958210572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 7600923328666862616592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907571875973) (lf 981890277923520576) (lf 125907571875973) (lf 125907571875973)) (node (lf 138553297944732) (lf 1004413780866187334) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227913) (lf 7969822183543728963604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 6936741474914936373286) (lf 11208417415)) (node (lf 1053944579064422562) (lf 963883575726948376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241755211) (lf 122608700391432) (lf 6241755211) (lf 6241755211)) (node (lf 7584178253) (lf 846767993437601800) (lf 7584178253) (lf 7584178253))) (node (node (lf 13892706439) (lf 3506553) (lf 882803391284674610) (lf 13892706439)) (node (lf 31339772796951) (lf 105565330604086) (lf 31339772796951) (lf 31339772796951)) (node (lf 981902380672499858) (lf 105013293514772) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 118755041148936) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 109962102210632) (lf 945863681672626244) (lf 3959660571)) (node (lf 12953559227) (lf 927837186387722286) (lf 12953559227) (lf 12953559227)) (node (lf 136903762043081) (lf 882810542271004722) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105595) (lf 882782499758440460) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 9298077826646756917264) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 8043708267617806041160) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 111063493148746) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 882786897804951572) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 747687705076613156) (lf 1106053)) (node (lf 12953329809) (lf 927827290380009496) (lf 12953329809) (lf 12953329809)) (node (lf 5973286981) (lf 1080976068271833164) (lf 5973286981) (lf 5973286981)) (node (lf 958565) (lf 14966227048) (lf 958565) (lf 958565))) (node (node (lf 9597722763) (lf 3490135) (lf 882796793409601574) (lf 9597722763)) (node (lf 1581231) (lf 112160655638556) (lf 1581231) (lf 1581231)) (node (lf 1695823) (lf 860280996711710732) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 945853783786012680) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 102265520603160) (lf 7969876246530466807864) (lf 12013707411)) (node (lf 66524816023607) (lf 12885590080) (lf 66524816023607) (lf 66524816023607)) (node (lf 51132995510293) (lf 1004421475165995044) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956054201) (lf 7231862344203410636812) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537050976269) (lf 918813493921251344) (lf 972892976018292818) (lf 33537050976269)) (node (lf 1581121) (lf 927841584434233398) (lf 1581121) (lf 1581121)) (node (lf 138003407855771) (lf 1004423675531460664) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034801) (lf 7231862348601457147924) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3424567) (lf 7305757420083579682852) (lf 872488965)) (node (lf 1315106069256880132) (lf 95663149137944) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 9298239990318203011150) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 747678904554258440) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474035109892) (lf 3260771) (lf 7453313361573549899818) (lf 9887797112474035109892)) (node (lf 11289920815357025861650) (lf 7379562406379015110684) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 647185) (lf 76972793782284) (lf 647185) (lf 647185)) (node (lf 8255332435) (lf 909830483788398600) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981046450943836164) (lf 12483584058) (lf 972878682367131704) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 117661435084876) (lf 16711688377) (lf 16711688377)) (node (lf 135804250415303) (lf 1004411579695415334) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 747674511742386188) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638229) (lf 9664364560) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 900825484228100160) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 909834889686761540) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 6936741465019331723284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882795696851353733) (lf 3440961) (lf 8117477209723059650596) (lf 882795696851353733)) (node (lf 1515687) (lf 918844280247222296) (lf 1515687) (lf 1515687)) (node (lf 8634058124478226456770) (lf 122605478772744) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 846766893925957640) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3285391) (lf 8117540263416377835562) (lf 5301739535)) (node (lf 12685090981) (lf 8855364982673246896156) (lf 12685090981) (lf 12685090981)) (node (lf 63228026216531) (lf 882810540257738772) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 990900775847247880) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13745439023113) (lf 837769597188259894) (lf 990895279094595644) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 138553095848026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973401625) (lf 1004410480452206634) (lf 5973401625) (lf 5973401625)) (node (lf 141304224522429) (lf 7969822179145682452492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 7527172381168909221904) (lf 270359) (lf 270359)) (node (lf 8412634141899923931268) (lf 8855419045659984740416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827035) (lf 1004423676470984774) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 7231970434992514236436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3162443) (lf 6789203551122010554406) (lf 40133852274697)) (node (lf 1433647) (lf 117653516222488) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 122609103093768) (lf 5167947789) (lf 5167947789)) (node (lf 1639378441600843876) (lf 91267250044936) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 1140973577) (lf 3391869) (lf 909824989048946738) (lf 1140973577)) (node (lf 93694038668630720082395158) (lf 12214501430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369477) (lf 860280998322323492) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 1080976071694614604) (lf 990899677141106756) (lf 85232590957988797898440714)) (node (lf 16980091067) (lf 1116988373153251374) (lf 16980091067) (lf 16980091067)) (node (lf 136354006221000) (lf 1004418177570586674) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105535) (lf 891789699013197836) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 8855364976076177129488) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 963880277192114248) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 1004423677276291154) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 891794097865015316) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 7453250307880231714852) (lf 1597573)) (node (lf 319523) (lf 12214255640) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 9298140910026889052236) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 801717702841434120) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3490139) (lf 909818391173873702) (lf 11476787339)) (node (lf 1974465) (lf 119857237147676) (lf 1974465) (lf 1974465)) (node (lf 131405532717255) (lf 1004403881369075724) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 97864319909896) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 7453376419664914595896) (lf 12013756563)) (node (lf 1405189058732695606) (lf 136352327729216) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 102762089264516544363790356) (lf 122606553202724) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708208312) (lf 7969732107153134878732) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85835946946058649289785356) (lf 981863889643962384) (lf 990910672257384536) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 1135007169977679926) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9224371956933029609626) (lf 122607895478328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 7969732111551181389844) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 8117414159328276348964) (lf 1409392645)) (node (lf 30239724199943) (lf 918834384642424856) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385855918146) (lf 1117012562409111636) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781927) (lf 846758097832804360) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3211625) (lf 8117414162626811232298) (lf 112710479093899)) (node (lf 12550824083) (lf 8043645193033766928412) (lf 12550824083) (lf 12550824083)) (node (lf 5167980561) (lf 122604942688268) (lf 5167980561) (lf 5167980561)) (node (lf 16577880243) (lf 103361072824328) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 12885450816) (lf 7969876248729490063420) (lf 85771907383428)) (node (lf 67624059232299) (lf 13825114190) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804116066455) (lf 1004418176765280294) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 6789203536828359393292) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719763613) (lf 136349106503696) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 7600977398250670227520) (lf 1613893) (lf 1613893)) (node (lf 51132995575837) (lf 1004421477313478724) (lf 51132995575837) (lf 51132995575837)) (node (lf 3285391) (lf 765693308298412052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 945846089486581796) (lf 2617319431)) (node (lf 58827831894059) (lf 1080973869248479256) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 105014500835336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 876587) (lf 945846087204503560) (lf 876587) (lf 876587))) (node (node (lf 5301723143) (lf 3228021) (lf 7305739413381651562546) (lf 5301723143)) (node (lf 846777896962130068) (lf 9298140883638609985564) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 102157552558725185994768402) (lf 945860935041040404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 972888576092618760) (lf 8121147495) (lf 8121147495))) (node (node (lf 48932092846101) (lf 1116994973108994106) (lf 8117459212916736180292) (lf 48932092846101)) (node (lf 1548349) (lf 819750795330633774) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 945860936517435434) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606779068) (lf 7231970430594467725324) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319067) (lf 8855337954478412857360) (lf 1319067) (lf 1319067)) (node (lf 47833655336967) (lf 9298276011418640646208) (lf 47833655336967) (lf 47833655336967)) (node (lf 1585337443753328672) (lf 122608835002438) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293453) (lf 7969840197942238478356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143287027277830) (lf 3342667) (lf 7231952430489609371686) (lf 9740205143287027277830)) (node (lf 61026049777679) (lf 138546787287064) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458639373) (lf 120959097602056) (lf 51132458639373) (lf 51132458639373)) (node (lf 1639378441600794700) (lf 882798990016725000) (lf 1639378441600794700) (lf 1639378441600794700))) (node (node (lf 10805715085) (lf 3408255) (lf 990889781536456754) (lf 10805715085)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045651) (lf 860288694903832612) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 6936642381429482881036) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 909835983359918150) (lf 14698127515)) (node (lf 139101174472861) (lf 7379562420672666271798) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398278219) (lf 105015306682418) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 909804098328018956) (lf 2056383) (lf 2056383))) (node (node (lf 2214830105) (lf 1080943082922999824) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 1135017065582329928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 122609640308818) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 972858891157831700) (lf 286725)) (node (lf 4362346521) (lf 9298140877041540218896) (lf 4362346521) (lf 4362346521)) (node (lf 57729259987013) (lf 9150666034429723279432) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 118760074543192) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3277139) (lf 828753598686363686) (lf 2885787659)) (node (lf 11745452175) (lf 1135039055815114776) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849485) (lf 14966226952) (lf 121509793849485) (lf 121509793849485)) (node (lf 110620845065368920025317422) (lf 93465468026888) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422724115) (lf 10939924496) (lf 7748479288848530505784) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 113262180548666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133264076869) (lf 891817740586237988) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528305946681) (lf 7969660049559096819724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 1135026963804553306) (lf 108859436630086) (lf 14698373275)) (node (lf 516155) (lf 9298023804341949300790) (lf 516155) (lf 516155)) (node (lf 121510733439179) (lf 882810542673657912) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 972854492306014220) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3162419) (lf 801730901410463780) (lf 1204363)) (node (lf 1400995) (lf 13825064984) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 1080977167783460942) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 909804095508938760) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 990883185271996454) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 6863008536317934354460) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978770998018190) (lf 1004411577950584844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 925801) (lf 945857082320945160) (lf 925801) (lf 925801))) (node (node (lf 46730922074131) (lf 1080953531236483100) (lf 8117477220718175928376) (lf 46730922074131)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419557713788998) (lf 1004400584578973734) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389615675) (lf 6936723446222775697420) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 95667175669776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248559293) (lf 9298077849736501100602) (lf 17248559293) (lf 17248559293)) (node (lf 8389369947) (lf 1004423675799896124) (lf 8389369947) (lf 8389369947)) (node (lf 17249018097) (lf 6936723450620822208532) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 7969876235535350530084) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 864793387331960856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455051) (lf 9298239996915272777818) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 972858889278226440) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 702640716170477700) (lf 3178861) (lf 7453376411968333201450) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 900805693018800156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 598033) (lf 860280997248581652) (lf 598033) (lf 598033)) (node (lf 66528306159701) (lf 972885277557686280) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838921751) (lf 1335380) (lf 891816087292264508) (lf 5838921751)) (node (lf 103916399648939) (lf 14630469716) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 105014501376038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067573) (lf 801717706465624076) (lf 8658067573) (lf 8658067573))) (node (node (lf 6936696433977169445004) (lf 9150404794865009737744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943859833552900) (lf 927847081992372288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139103053652125) (lf 107764958265412) (lf 139103053652125) (lf 139103053652125)) (node (lf 3522823) (lf 7305739396888977145876) (lf 3522823) (lf 3522823)))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 990882085760368676) (lf 79187223900077411688054791)) (node (lf 129204361715851) (lf 1080976068271767576) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688581) (lf 122607894986760) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 765703198936973320) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3375481) (lf 846774593460338738) (lf 11745222795)) (node (lf 103366442385556) (lf 105564793733166) (lf 103366442385556) (lf 103366442385556)) (node (lf 120410953375891) (lf 1004423673115541524) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 115456506216456) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 918844280247222307) (lf 7969939303522319876164) (lf 84628054252200188107194376)) (node (lf 1423172670715281436) (lf 9298023799943902789678) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 5973286937) (lf 105014769811498) (lf 5973286937) (lf 5973286937)) (node (lf 1007735) (lf 7748515293456293724172) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 8043699229632225706000) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 9150503904843137646664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 1004423676739420234) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 7748515297854340235284) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 6936723459416915230756) (lf 548871)) (node (lf 532513) (lf 10469212184) (lf 532513) (lf 532513)) (node (lf 4899528713) (lf 8855365009061525962828) (lf 4899528713) (lf 4899528713)) (node (lf 7852597349) (lf 120959097798748) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885902347) (lf 3424597) (lf 7748515307749944885286) (lf 2885902347)) (node (lf 96218744414351) (lf 102265050841116) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713499443340) (lf 1004392886252634124) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194287) (lf 882803388063301640) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 1335320) (lf 846777892800528440) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 945860936114782244) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950812216) (lf 6272631652368769122316) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025429) (lf 819734300642705424) (lf 990902975675990090) (lf 33537051025429)) (node (lf 1564859) (lf 8855337975369133785142) (lf 1564859) (lf 1564859)) (node (lf 121510733373595) (lf 972882535221231672) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 76973599424524) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3309875) (lf 7969822192339821985828) (lf 1597587)) (node (lf 160535408844834) (lf 16107044888) (lf 160535408844834) (lf 160535408844834)) (node (lf 118760746303684) (lf 8855419053356566134862) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449927719) (lf 76972793364488) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 6936804527508742930474) (lf 81000833945388945089052676)) (node (lf 11289668611578869858322) (lf 837755298235498524) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5302231057) (lf 972882532268441612) (lf 5302231057) (lf 5302231057)) (node (lf 7852679251) (lf 101162854842376) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 11677491246) (lf 945857084602859576) (lf 10182728842672787832836)) (node (lf 1581241) (lf 138551887888456) (lf 1581241) (lf 1581241)) (node (lf 119311441748167) (lf 882810541465698342) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 7969741114352389636108) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 109960827043856) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 9298239979323086733370) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 122608163913788) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 747678908983590932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 7453376408669798318116) (lf 11074183301)) (node (lf 15503646887) (lf 105558753935384) (lf 15503646887) (lf 15503646887)) (node (lf 120410416439435) (lf 105012755791880) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196222757368004680) (lf 747687700647411720) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918820095354028164) (lf 3309933) (lf 909820590197129258) (lf 918820095354028164)) (node (lf 12685041829) (lf 918820091528314908) (lf 12685041829) (lf 12685041829)) (node (lf 1728595) (lf 1004403881905946644) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 909835981346619400) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 16644333688) (lf 8117540273311982485564) (lf 14429642887)) (node (lf 138001394393259) (lf 131955757547606) (lf 138001394393259) (lf 138001394393259)) (node (lf 48934106603545) (lf 1004403883382341674) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389369917) (lf 7305739392490930634764) (lf 8389369917) (lf 8389369917))) (node (node (lf 8117414155484147122316) (lf 864770298930003984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 1080969471202066496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1135028616763637916) (lf 945864786217418822) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260681) (lf 8117396136133673811988) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 7231889380094826070054) (lf 13355901063)) (node (lf 1053937981793255562) (lf 1080977167783411736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167996941) (lf 108864469516296) (lf 5167996941) (lf 5167996941)) (node (lf 8389484621) (lf 909818389160312840) (lf 8389484621) (lf 8389484621))) (node (node (lf 13892968591) (lf 3539321) (lf 891810589734125618) (lf 13892968591)) (node (lf 65424767508531) (lf 109963377180726) (lf 65424767508531) (lf 65424767508531)) (node (lf 1089988771729391762) (lf 122605479559188) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 120953259130888) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 981894680869027912) (lf 8117540277710028996676) (lf 6107144219)) (node (lf 106115557187741) (lf 963865983540953134) (lf 106115557187741) (lf 106115557187741)) (node (lf 136354006221000) (lf 891817741525762098) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105591) (lf 882782500563746828) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 927820693713305616) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 8855365006862502707272) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 972892981051457618) (lf 1925349) (lf 1925349)) (node (lf 3162395) (lf 882786898610257940) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 6936741473815424745508) (lf 1138821)) (node (lf 105563922071696) (lf 981870486713761816) (lf 105563922071696) (lf 105563922071696)) (node (lf 7047028805) (lf 1117004865827668044) (lf 7047028805) (lf 7047028805)) (node (lf 827461) (lf 666609712007053320) (lf 827461) (lf 827461))) (node (node (lf 10403029131) (lf 3359067) (lf 882796794214907942) (lf 10403029131)) (node (lf 1433745) (lf 113260167282716) (lf 1433745) (lf 1433745)) (node (lf 5302214727) (lf 860285394758287372) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 972875381952888840) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 105564055535640) (lf 8117450199120411656248) (lf 14161191059)) (node (lf 66524279136281) (lf 117660629778496) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327672045589) (lf 990896932388569124) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477912) (lf 7305649320498383061004) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 51129237020685) (lf 927820693310210064) (lf 990907373722501202) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 8855364996966898057270) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9224371956933029675210) (lf 105015709335608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 7305649324896429572116) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 7453331372673524531236) (lf 1409359877)) (node (lf 1351813) (lf 1116988373152940056) (lf 1351813) (lf 1351813)) (node (lf 50033081294923) (lf 9298276019115222040654) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 765693303332175880) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474236461060) (lf 3309923) (lf 7969822195638356869162) (lf 9887797112474236461060)) (node (lf 12550856883) (lf 7527136358968959959068) (lf 12550856883) (lf 12550856883)) (node (lf 7583948817) (lf 105012756545548) (lf 7583948817) (lf 7583948817)) (node (lf 8255332403) (lf 945859281344233480) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046451145187332) (lf 12482797626) (lf 990893080071340088) (lf 10182981046451145187332)) (node (lf 1531963) (lf 131955086458956) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 909832139229970470) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 6789167508031340363788) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682645) (lf 117657408552976) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 8855337980866691924032) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 1004413780731969604) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 7231889370199221420052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3506497) (lf 909817291662245924) (lf 1105927)) (node (lf 1515685) (lf 927851479636181016) (lf 1515685) (lf 1515685)) (node (lf 8043708269824413548682) (lf 105014366601224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909419) (lf 882795691481792520) (lf 909419) (lf 909419))) (node (node (lf 3154239499) (lf 3482023) (lf 972870984980430890) (lf 3154239499)) (node (lf 12685090965) (lf 981870486714220572) (lf 12685090965) (lf 12685090965)) (node (lf 50033618214931) (lf 1004410478975811604) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 108858631045128) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 18143619751945) (lf 864793393975787578) (lf 990895279899902012) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 136355548954736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426882121) (lf 891817740988891178) (lf 66526426882121) (lf 66526426882121)) (node (lf 140754468946140) (lf 8117396131735627300876) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 221207) (lf 7600959357463881646096) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 9298140903429819285568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827031) (lf 108864469794886) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 7305757411287486660628) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9739988966106397196292) (lf 3195211) (lf 6936777503711955402790) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 119852807913496) (lf 25841409253391) (lf 25841409253391)) (node (lf 761933) (lf 115461539381256) (lf 761933) (lf 761933)) (node (lf 1639371844128374860) (lf 801734195516096520) (lf 1639371844128374860) (lf 1639371844128374860))) (node (node (lf 1140957193) (lf 3416479) (lf 8117540267814424346674) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610195) (lf 1004396186398179364) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1080976068271767619) (lf 990899677946413124) (lf 10537361555)) (node (lf 139100906021021) (lf 1135002771931168814) (lf 139100906021021) (lf 139100906021021)) (node (lf 136354006221000) (lf 972882534818578482) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056439) (lf 891789699818504204) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 9150512881256066826256) (lf 1826959) (lf 1826959)) (node (lf 127007486173319) (lf 981894675970031688) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925351) (lf 115461539561554) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 909808495569223700) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 7969759141945038684196) (lf 1138823)) (node (lf 352291) (lf 12482723864) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 9150666036628746534988) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 828739301008310280) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3539291) (lf 945847188998209574) (lf 13624270987)) (node (lf 1974417) (lf 131951865233436) (lf 1974417) (lf 1974417)) (node (lf 113813078204559) (lf 860290892316508172) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211049) (lf 846777889042399240) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161240211) (lf 900809546141335580) (lf 7969885253729721565240) (lf 14161240211)) (node (lf 1405189058262908952) (lf 138551351017536) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 102762974726248130400518164) (lf 105014367256612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315055288) (lf 738667311682322444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127537679366701088780) (lf 1080943082922508304) (lf 990910673062690904) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 9298239977124063477814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224371956382669815962) (lf 882810542942093372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056833) (lf 8117306064141126238228) (lf 1056833) (lf 1056833)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 846766896878944292) (lf 2483134469)) (node (lf 56628540203047) (lf 927841584031383576) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 1135026961187029076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 882786895388639240) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3228009) (lf 846770195413827626) (lf 86321394720901)) (node (lf 16308986035) (lf 8855301932278463594524) (lf 16308986035) (lf 16308986035)) (node (lf 925773) (lf 860277698713649172) (lf 925773) (lf 925773)) (node (lf 16846315731) (lf 103361878130696) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 13423108168) (lf 8117450201319434911804) (lf 1237015)) (node (lf 32439015923739) (lf 131955220676686) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571270) (lf 972882534013272102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 6936777489418304241676) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 138548129792016) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904130) (lf 918839882737614912) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68725718556701) (lf 990899682979577924) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 801722104512135188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8117540260117842952228) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 1117002666804314136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 122606686879752) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 972867685371379720) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3277173) (lf 7969822200036403380274) (lf 5301985295)) (node (lf 103366442500260) (lf 9298239962830412316700) (lf 103366442500260) (lf 103366442500260)) (node (lf 102158438002440724053245970) (lf 1004418175557320724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 111057654333448) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846089) (lf 105564055699520) (lf 891820485338775620) (lf 48932092846089)) (node (lf 35738222026781) (lf 9297978763947629002798) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973385241) (lf 1004418177033715754) (lf 5973385241) (lf 5973385241)) (node (lf 139104999932092) (lf 7969840193544191967244) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1319063) (lf 9150485859658302554128) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 7600977402648716738632) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 945866985240674378) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 8117414150532183326740) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143287027277828) (lf 3211601) (lf 7305739406784581795878) (lf 9740205143287027277828)) (node (lf 11142328850567594852390) (lf 1080981565829988376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167947789) (lf 122610311200776) (lf 5167947789) (lf 5167947789)) (node (lf 7584211023) (lf 891806189405683720) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662170764) (lf 3441023) (lf 990889782341763122) (lf 87970662170764)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995624981) (lf 1004403882979688484) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 7231790286609372577804) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627475) (lf 119857706909780) (lf 8117513257211776352326) (lf 12550627475)) (node (lf 16980091037) (lf 7527136373262611120182) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978131) (lf 122607492726834) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023663) (lf 7969939272735994298380) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 1116971880478834704) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 9150548940839411433544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 990910678095855704) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 945837292588253204) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p36308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c8e0803102ee07e24f1c4cb0966278a909c851103b23ec40e513183c607d407f50df914a1fce47b87f28e671ccc398860881a3198434d40cd819a005c0684979813611624bbc7350b8a1d72252c5d901de1292465c09b08b522f642b88a9915622a243ac20f073d21a602491db0061074639781730685073e0e781dd03a11f2e2f5924b0cf51f0628c8107026908ce30982328f7318d403283e68f6308c42f9c07908fb201c235c8f30f95119e899823904b23aa411c902f0be6182c233823110121ee446587d908fa449489a846b216e024c3d887430e921d2c89891090f823d54237924e8f8312243dac1c50ba51ec632d87218d4e19d2235cea9047240bc2f9860b08ce08c440487b911961f6440287b110ea11f4892865b076244d42fa85ef23ce0a147aa826f011211bc9299213016a110433d91310792062c2bd87430ba1119e7548239205e086c2f9860b04663aa488a841f0be611f489283b1226a182c40687c110ca0f0c1e2846b08ce14643908f5522623f3403880490382490409e47219d5208e481785f30c16486c3d88ea9223e017c88a841f0be611f489283b110d2125c8e7471d8e421dbc38e45f3807600e491a911488fb11f489a860b0be617bc3da83ad076644548958621205e489422d85870b2244c43a484770d4e25e44bb87c58f461d5a3dac47d1d5244d430585f30bde437c88a8621205e489422c92211eaa0134118880f0f8a222c3538ea9084a17cc2f7847d08b2125422d857b226a182c2fa88070f6a21fc45e864d0bce18ac316911f210201c40188101244e11dc8988587225613842828fcd0382033a913c4cd01e6032a910c4950462201c3da887f084a11e4910522588be120c89887490d4e488e11892198bc2483e91b8808a1bf11f475491350c1617cc2f7841f241e217c43087b50f7222f446590df2262486422d845f0e921a9c8f28672a433437c89a92191d52107c1de9131226a1d2421986a717fa2fe43d191fd8e6a1d5a86fd135243211f4754841f241e217c3da887f10ba1ec444283bd244615ec2c391fd22563f3435784e1021e437c1698622a44711f475485f30bde116c22e845f090e12547aa922181ee1a9c26652198a32144c2808fcd226244ac08b9218a41f182c2f985ef07860f1422f85130a02489422d447d9d5244d4305802701363d5401a9259222a0eb420f9221241e0f1423e92192261488643087b9119621743d888af24b244541d680a5216e44d491492230cba489c91090dea4b33aa404d8f55006a02043058621205e495e118925590121ee43ec9250a4a71d24240867aa4a300d423c924f81ee02c2913c60b0cf61d2c167910888fb11f42339226a43317cc2f88501243149362f5924b918e23c445752138cb6118c90952498e92145c36a4235843600fc11a52478cb619da920c101101a1f0443288050f6222141d691350c16045408b90df22561ac428084df078a148492052458cba19da921c74b0bc149062f985ed0806101c1ff911ea47f031c0d481b303f148f61a681f8a4770f0c33d923990c248de47288caa46b188481752338e961b52918c6a70c9948be4638676a45b21943e0922b901a08c2914c46908fe489e892809b1ea9485690a9114a44b44c42c3912a8f7b1ef446f86d4a4470ef431152218442182c35886230bd618b41299080a43f1be40a8830aa43b21d43d8921b900a08c290cd12b0b0e13c290bc6a70ced485620b9132a42744cc30585ed01020ec435392130cee472421f52138056007c24a849707fa447a908c87511e22012907c3ad24163f340138017077e0f0c289804122623d54906c1c10279482e30d80450a320f1a904c6050be2481e24483d8a40b14140848134a407187411a52018df205442a151ff8406076c2ee87f911f6228a8fec57b0b0e44ac1d986af021213828fdc80b0fcb23543f251f990ea23c43ea51f7809a0f528fac197090202da8f9c1430dbe05948f8c71123db1fb445588ec8cfb0264063400988c6002233cc3b923d9178633e85e10cf147be32d846d0cf547b633480a508b147ae0af870713413f8e7f182d51fa547a61678fc0a3cb17943264007800e00148f251e781320a1413751db822604440fc4811904e23c446c4761a3b62042252c69909490f4e1da83d28ebf1d7c3b68760a39701bc01840098012000c8e551e58d620aca8e3c5d90949205e40b8871914221c240cd1c71031478e4788874a3c30ed41ec51df8f6221a28eec86923b723c445d501d8cba196c80e51d991e220628ebc86b10ed475600380030cba097a860c65d0cb643028e9c83b063d221e3de8886a3a3002400091cf8c560f928e6c7b5117920b63de882c90d71ed443551cb8cb610fa1ebc3b507ad472643a91c791e2231a409c8f3102521ee3e0887aa387470c78f482b91e2204240dc82b11ca206a8e2c62d0c9d470e3108f6ca383052c0a78030a37f05340a48030a37b1cd40be859aa377175422184a4873b0e141ce428f844a0a3c13551b98abe15742a58a80a36f077c0f381cca36b07840f481cca367144c27d912ea36346c489e8421228146c620c84171d7908c610d8230a35f1dd43b6817b06ad46b626589d4a35713044ee51a980d201b40fc51a5809a46928d3d1a7235200d401c8ef4a353469c719803f1c2d469e01b803d008638628d2c48507b1) (ReplayFast.packedGroup 6 0x87c12f43e1875e0f821f3c3af07cd0be61c482f8848f08741234245843a0912141c38b050510fe1d8843e85eb0e2417a427f871609fa117c21b045d0ad611082b485630884158439b870a0e6a1ccc38507310e5e1c2839687870eb41e143bf875a0efa1e3c3ad078d137e1d984de87c70ebc1f143e5875e0f9226dc3b309b5138e1d984e289bb0ecc26e47ef90b61fba033c85b00cd216642d88589097216c425483990b620e2412c85b1049076e45581da8feb22ac3fa484f915622723f6c8ab0fd9004e4278012901f213c40747df909e1f7a3e9c84f0fa520c642788308f7f22843df48839142220a3eec8a10fb9222645088889043235c410488f91d6223a449c8eb1125234e47b88f4913323dc44c488d91ee2232422c8f7108922c647d88b08f8723ec3e1489791f6225a421c8fb108520ce47d88329173235446f484d91aa213241fc8d5107d2206472888090f3239443c47d991ca1f62343c8f30d0d21fe479887e907b23cc41e480191e220020bac8f102e91ebe47887ae910b23c4442476b92061daa45bc8fd0ed522d6480876a916723fc3b548b191f21daa343c8d30d0d17ae45a85ea915f22cc2f54803916217aa400c8af0bd51ffe45c85ea8ffb22dc2f541db9002076a3fcc7ff03b51fbe40181da8f8f1ff40ed47c38ff2076a0bac7ef02e9019e3e3806680271f0c00947bf8f7e004a3ddc7bb00251ede3db80128f671ecc00947af8f5e004a97ac21b24054bce02891e086870e1c1a14345870e0d12220c3b1088110f61d8843c89c30ecc27052d9841e4b62966c38f25994a861c692a0a40f0ed490352b1876a4ac2952c38f25494abe1dd92aea5e31e7c43a52278772489a920c6c32481232e1dc88caa4170eb490552ef8c3208d20e8c38703a125e61dc89788f730ebc3dc5209809a48228fbc3b523ed46f62e291bc85270e4c14944a98bb212a2135c22704d509be113826e84db089c13651a5877246921eac3b507a9165e2ea859687a30ed41e8445d8772117222bc3b908ad11561dc84548947176425144a18bb21282253c5d9094d0c261c88308861b0e44186430f87220c3a275c3bb09d50d6e1c7835a86ab0e3c1aa4353871e0d4a128c22504a109c61138270851f027414744f3877613ca276c3bb09d90ffe1db83fe8a8f175c2a345458bae15122a1c5d70a850c1e1c8830686170e4418542c784520b1a139c22704e510061db840087fb0edc1fe43f9876e0fe21fdc3b707f511661dc845888b70ee422d44f1877613c229fc5d70a7d15062eb854087570e341d552ed8d1a46ea2cfc5d50b3d166e2ea859a8b3317542cc459d8baa167296ec3b725b94aae1dd92aaa523089c94852018bae480290fc391243d4bae0b192e9914e1fae47587ea8ff71fec0ed52e78b624ada972c045078922564558894906b23ac41a52e380d207e2970c6d3078a21944705097820e4ae27d5cfab212d4b7e3f388e08c7b18f438c52dd80e218fc200473184521cdc39882c681d703ac0738030878b0eb41e252d98f3e17724f1c4bf13c5459e3cf855f0b6604ac96290df25b1423e84784f70a2214347f3508fa11e14142808fe8a11f3fec28c916689df0eec2774faba5ba3eac28c908ea5bb14142808fa8a5b716cc95b52d984020d7c96bc16d034145a62829168a5ab1464282916a83ab1e5c96884d1112e226447d88f71146224493981d50a554b4e3cb855d0b664b1410188ad03421fde42d87f6a56f083c95b52d182e61cbc967c4d10b054b3639b8354a5474a8c8228f9509fe4122965c5d70add4b2634586890c114b1e45388e991d623a2962c2030b661772961cebd1c5e065472552c1a5824b0c0cc819b1c2d4b0e72481951c594b0671e8e21032e3aea95fcfef22e613e48b652bda01645dc2819198a5771dbc3bb8756a5730eb4022813324ee0f12277c6c309dd4ad695a8aa0a13f175c37a83ef0a89425e7d8909f0a06425a277c12109dd4ade3cf85dd117a0e7295acb1d06be2c2a959c0490cf9481e026920686af0e3c1ab43d989060f62958c05307b14abe08b84f0a55b175c2b952ab8baa175c27552a98c7a18e43c442b384420aca953c3bb022e13ba952c73706ad4a8e9518f9b09f63e7a951c5150a064162950c7a507554a7e1dd84eea53b18ac02f864f253701ec94cc8c30fa322843e8529781a60a0a1acc38f06b14a561c7873706b14a4e0bd81cca52319a40528270a51f184432746978d2e1a4c30443c1875a0f02946c21f010e0982945d28b22e2104c8ad528b883e10248c15289a512057c0ad8efaa5133d540ac8f06a50f107c30883c4a50b197410f808724ca09848ec87d4a50739e47d9815b216d4a063bb876d0e3d49fe020927d8c2e0f1a432c8a110c949ee08480430a0a480c93cd1fb02651f9e45087e6a4ef219c3f4c84f0fd149d67718ef10a023b22939c55d0bb949c63d2875ca4df1a041c580d3050149b63c9839aa4d70eb42398617078549a630a9267807208c2932c08724a1498e30a874b0cf5498630c865d043e021c11a825f23b2201292fc6b10a22041c09982b3104e1f8292ec3b70bb2175c200525b82be056c7e2525982b61444099482791e2209a927c0e501fd492e30c86152099490609084f285ef0e2417b523588d6217a43ac38510e948a601d83c2858700c48df82c30615489e04d8456a44b)) (q (ReplayFast.packedGroup 6 0x510aa22c4730cf5510e1c08d2ca86f1ac4a1b8d24a88304240838d3b1a4a50fe1c78391287b048436182c6a8771d0c1c05439809a4782a1bc38f07221ab435782c7024234eaa1ac38d1629507632e941d1a4550ce91b8674a86308b4a17d419016150b6001800504c2206c15a4825a85233c49778809246e186433a874b1a9109fe340827f104a1daa9fac38f071a2c049fa942b871e0e4ca0a54299a92095c69487750f06351c38c870514620e441c69427963a0c4c57e5425862a0c4ca11c13325be1b4aa10d33f0169507e04380b4a83b0e3c1c986550cb609cc0528d36a8370ce4946c65d251950663ec8808a7f34fe411854178d4e194aa0ac09904d5504e09991fb046550462f2864aa81f104c315805f07cd5036021940b826650268fd8230a80f101c315928ea80b1aaca01c393071a0a8aa00c52f254d4ffe1158258a7fb00e462e53fb8eea1e0c38c53f98da64fde45c880aa7eb0ce469153f38d621b4a9edc55927b54fc61c3872711612776419885093af277426584b313ad27764ee84b517dd1b06023922d077d1af636086bca7df010c11653ed8f5e1f8409953eb813e025424753e9818608440e653e7807218749f2c07b08fb11f411851cb83f24f048e553e3830e1d042cd52738f2249ca9f0c0e101c600c29efc16d0e4e0d0a9eec5b903454f6e0a186df0a554f6615282e4a7af12cc51353d58c3e0f129e9c74922a94f469e08030907320e445653a5a37e00c415c830a90d30264113886897e34e9426284b317e12b5626284b115a94f3e2598ac8a79b080c0b785a9252f4a5c2ee53b7862e050437082f88ab74edc53d855b14bd296e9e28a5aa7974f245aa85a915454f262d385b915394f162b393c4a78f05442a34a198b4e28625ffc20902c9296e9e38bff0ad2296a9e3c5530aaa297a9e2c5650aa22a029e1c6df0e1d2bde0a0814315ed4f0608f811b03f14efe3388b5aa77b16d42db85a515b94eee5198671145d4ee62b3855f17f54ede2b2855d14b14ed62da85b70b5e2b624fbc4c1095627da9d9c38f02f607e29acc0ed0d1a4d629d8c17b06b14ebe10880c301c603fa9d6c17d089216729d5c07526894ea661484b513fd4e9e2d8855f256d4e9660384b118654e8e1248292a74312fc59c536184de1a449b04a09a742282425a8c32a743132c25989f6a73f1a6407784a682f305e4981c0e926054e260a39388a73b0d149cdc84510a54c6e109837d065e4a8294ec20f25391cbe397931aa65f170499753998b8e1aac3bc939786fe1d724efd39713ee12c44ef5397898e12d45f8526f841649bc3ce881d272b21441cf5393906e0bda9c8c05d048d4e069c081a0a71f0524183538b8b6208249c5538d82a215129c5c55f24e717749398750a7131b9c17b5387889606142ce538588861db43b893838b3a07a48e34bab8e4e1c945d553818fea21229bfc845103d4df63f587c6a6f701743169258a6f30124063537782de160a9bac1e90b394dce8e68802a6e302c49b7c7df10cd4db643c87b6a6d7473442f53698422493a9b3c55f25b14d96052826ea6c71fac42a839ea6c319a48e3535f8c760ffa9abc7a326ad4c2e39a930aa6bb1e8c91d4525909e05bc39281db0a4a160a9adc3ed0945059e101855f0256059c962535987da129a9abc75d26ab1de435553538256067a9a8c89911494d3e1ce81a3269b1fd442b534ba64a0f129a4c0bf24491eee41687baa66305b4998534782ee05e4018533186c64cc29a2c14102c94d0e0be81cc82cf4ba40b353418cf64cfe3ef88d0a67b1bc43c446bd8d7a1e22949c21325254cee3279339a39a201a99bc73f06b14cd60b6835f03454c561b293148d070d8c341533382da4cc63938344a65f1cd4996c17d26154cae10880c3249d4ca68e688c8a64f01341e95325901e219a991d1bf06194c863a0859e8dcb1b9c0a3852c8d071c9c0b683870b721e4410188a3114a210c3f988d3068a0d0c0d081a30ea2480c043865d0d62041c0558677118e4764413880104be0acc372868311614c7e02480c8858b1cec0bf82c506b54c760c3859c8ed32074421876905014c6e0b98584a63309ac94880bd09214c5e34786aaa62b1e4c1ce531382fa1672988c63f07fd4c3e0f480fea61b05bc2d687250b094c2e221859ca6131864983d2ef260b483c33d5303888e029a980c44309494bfe0c387410b394bf61f484a2a5f704ac0d052f987d2129c3bf8544a5ef080495fc79d07391da63b48344a53b1e7c1ce5297a1be068a943c09b019d49fe39a859ca4fb1fb442b527b82de1c94967527391a62292936c8650ff9497e249848f0886173292cc7bf0ff9494e0ed88b4a4931a34253523f8c364b8291dc68d0d5548a61f48544a4371e442dc85dc9ccb38cc2828e64a40718543a851f58c36486a8f9c049247d0b0e1c882c2a3d30eb491d41d58dbe07528f3c4132539473e110925e8f6300e43d849038ab247ca480d08f257d23fe01b925891fb1e5c93948fb807a47d247cc615249123de30e923291eb185492948f388fe49fa478c03b250d0f661dc83d891d70e2c94b48e5870a49b246fc21b24f5235e1d6927c91ab0eb491448ab875e473a450c043240508ce10d82328f8301143e0489d85b647a242dc22723cd0abe11082ae845b086c116439f870a0e7a140c38b0501098610f826084bf) (q (ReplayFast.packedGroup 6 0x517ea2f9482a9134d2c118545fa87e101c31583ad071e0e441c991f51a1e1abc280945f04a217dc2fc82c7004e04541398cbf19ea011410f865d24da0f12a2fc3ad071e0e441c9801f00420b1c62b85ff11e209cc42e8cf5043e517a8fac0470436101c31583ad046247d4406880710ca47341e283c3280e193436394698cda20026edcd2f1c26371c6ed8c851a3e00eca348230a90f017c0ac807aa90b056462b54839a5e35b46b78cf9008e08cca348c62a903101c20f8c6ea8ff08c44068865080a0f12a3dcdd71a36011c640840928f632dc23f947ea8f734bc6eb8409008e51ec6f4846928ff48b446a547d813209caa3dcd2f1bae102402f804707220e4ca3e8231002a201412891df28f551f604d8d2f1bae102402f804704aa08c46cb880d0fa2219403c807b11aa03cc0ac847b019233a40e08e0aa8f717dc3128979092a0f92a3cc087016151de8e6864ca8eb011c1d69471044251ce69f87fea8e334bc3158c6ea8df11a40238d2f0462203443283c3080e31baa36c86728d7203c1195467883e011ca3382308cff00ec315841300be0ebc11084690cb60f0c42e886710be477c40087d30cfd51a601d841328cf2034432926aa8b308cc402880d100e477c3e891cd28ab22ac03c84b70c99507603c864d01e61a741514d5b871e0e4c6a6c669014a09ca33fd1cd11560f9c35c86b70d6601ec326864f0cfe4f6c3ca8895912a22d269dc27f1a5e0e3c1c88393283a17b430585ef0be218841288057003e008413982c728aa51642018d3b1bb6384c6c08d1f1ad20ebc315822100721974118880523be20041f386b90a424a7c6fd4d3b88060e3c1c882c7072609cc6ad8d6f19f235f46a683af0c56086c01c865d046220148ef880107ce1abc69d545d8462350c26f4d5b871e0e4c139878703ea51746ad8d1b1ace00e432e84a7046211644028de923c6125c049946588c610fa6adc3af0d620884201838f072609cc315946523be2004a2f88ab092a196c22c8d5aa8cb100ca31c8bb2461518601c8232a8bf18ac1d79450a8bb0e3c1c982730f0e07d46eb8d071aae1a9c01c865d094e08cc22c88091b9648dca2dc4630ced516613f941d07260e442f68251002a0f4aa2bd3f711f151566428c6f1902315c6308c630cba0ebc315821b0d622004402822ea6e74dcc3275453a6721932a28c65d1001513e32f843ea87729a4a09d413172550a601c8037197d4e564199394a83b09fc1c7839107264ac48f080150032014412885f9058e0954171541386260c5c5e14d73820e221c96f88fe910f183c6b9486f910e21ba99dc613267608ca435c7bd1015037e06f81da8f6721ac3d9498f931e0c544c853fd820e504a6b9c6b1148d352630e8e129a8722244064d3b8a424a7c6b94d378f7e2032697c391072633c631f807104a1330e0218159282532462fb801f04a109fe69d8d4308ee09fc661943b1a5e513ca148cf127fa50ec6978d3b1a8650a4678941d1922121469b8d4928831864118920f23dd352669d8d430e923522a0ed41d285233c469d8d4325de202491b88f51a9150ee69d8d4308e250eaa1ac0470c3e351e91683c69a7f203c1184d3ba85233c469d8d2f0c3e011c118880d10ca50d469d8d2f288209fc661847508c2324469b804903824a1a69dd44104fe330c3c381f50eea1e0c02892f31a9217bc1e98d470d561a9ca28847908c6324469b89791196129c2c384291a7634fc38b84f70e063102a28c27f19865104a27cd470d4e5074979860b285233c4a26c67728932344a23c80f045d5106a148cf108be51046978483091234dc6488619283a00fc977808928872014406880923c61f7491b843f016212dc33b544188be50eea148cf10c3e011c118880d10ca50d6a1a83c2a86f1bf42bc4d338e86174a692c15f00f531760448825901a1f7405a427f84fe352462e941d0bde145c6a188251a8e202491b85051a7650a4678861d0d4e19dc22f847908c6324469b85871195317613f8d490a2e350c28c8d2f104a20343e885111a7e50a46788043240e324462e8d2507a2100c2148d3300be34b607b80789a4b09fc6a485191a5e317428b8d43240e3244412880d0fba3492694c0930cbe1102692c4831a6e348e044925084ff5104a148cf100862094402880d1016209c3f388b9026a04cc6918d4904fe0804a1b86d50da60d943c983191a5a0e6c6948855059220d469293b7056550d620b8d46a7eb07141c04825a85233c402188251a4750a467886131a8d2096a14823119e109fe6a488251a8650a46788d470c2609fc0218231101622e440687e7288250dc28b81350daa1d0ca214825904a50a46788d470c2609fc0218231101622e4402821b1a9250dc5238d231a7e34bc026848907a610a4a0e8d33075e18ac4004d239a9209fc28c9434904b32446a387870eea0e3441286ab0d4e11e45e04a478e0614443694825a83a50a46788d470c2609fc0218231101248dc22f921686cf062ca1d433b86c62c0213fd42919e2351c309838f07060e4c1c68cc3288e0c4416b82cd1a5a3524692822f10162134a2487030dfe1c041b3833b0672348c9fa8ae704da324432a827f10490d9e1c78391071a2de45238367276e05040fe88370fda058aa24d44706665122a25c80b11721b3aa24c38d1639511ea148258a887062c1c7838d0332) (ReplayFast.packedGroup 6 0x337613f80f31206315a5b3d42b19e923b6046943f0cda343c35788ed191a340c2808b6723ea32fc1c78391058e0064080802719ba1b543a1838d295e23e46b34cdd808a140447087e710ca04d4905818b08be033a5b3c5ff28fa33d4a1f8d0f0a0219745b38005290632fc1688d010e963374668c86508e60f1a5b3c5ff28fa33d432e943f1a1e14043578cd1197e0b44680874b0daa337446e8889246e1384931857b08be2d9a668c5ff287e343c28086af19a2238436a87431b0933463578cd09b0b0e3c1c6874b0e92359e6808d0ba7ea345a668c86519a2117c9054cdd919e5112668c50311122194270920b0af62d9e23488cb1a1519b616988ed287e0b3c1658dfb0cda361c6668d8d16ce3612336cdfb05960b3c16988ed287e09fc10e866d194236e466a8d9f28560ecc35794af1aa6236432e880116bf18b46e1466d84fe08741d6866d19ba322466886af0a0250ac3a58cc70daa197446c88010c5a33a2336c3ad0eea1df43ac83910f06011428c866d1bee1abc0848da128561c646b38dab0e9652bc5af88d916b652b418a8afe9b43327c5b3d4af11c22194239920a96bf0e441c9838d16ce50945af466d8eea1df43ac827f043a1e0c31687050e3219b43578da111b71d2c5ad466d8a320eb436988d911c2236c4008865239a482c336864a9bf70b2c16988ed287e371c6768dfb1b36522c2818e13190a105c0ac92b8a43b20ac1224cab8e0a4ad2476c8ed0c1e186c6e148ed9b8e1844709408d845651bc4768cab243a50fc6748df71c26140c08480470462023440687e70266056464054bb8032009c06554b9803e032aa5bc3c7247219daa5ac019004e033aa59c31706322e0a481c05d083251ea476d21d1b85023611886af0a0a04241d9827f043a0e0c402880d101622143f388b909be138490281330da61b542ac86df02861c942d6816f03fa1e34388890311da017442781db0f5e02342c254b180ba056403b54af8a0a1abc9194caba43a32ac6e154ad84fe08741c78391071a2bb458094ab847e09744004cab808e32ac6f9cd3f11c532ae16891f50d5a50fc6f98cab1976327c28088f69be70b448fa8115287e37cc7098dab0d5a23daa3ec38f072651f26f9c049295601242808513241a37caa55cdfb09f6483470754a980ba01eaa0ec5011b19487613f821d0c5a48741d68047283a47d43568233100a2034403880110ca473413f862d082e0f0c336864ca8ab1c14369541da43a50fca0e8cdd28aa1404676546d84fe08ec12c5455808e0eb4629946d11e149560238233101a219492a541da43a011c119880d10ca507428c9254a83b011c119943f1bf62034432850324ab105c1e2521d845e31ac40391cd101a1f4413f862d07260e3402e8039084a50726ebc65d11e9372e20b83c29b631094a2a4d2fa41e19da654c05f243931be2098d5684ff32a46eb861324aa09fc337c231100e4734652427f9b6219bc637848524aa32a46eb861308be09fc6978dcb0d4e196ca50c677293334fc4684c6fa4aa32a46eb86130462201c8e68c6f194b18ac353949898df32a492a8dd70c2609fc118880d0fba1f446978c6f194a109492880f7001601e2a4cc40d0c995206315841300be1a9ca2cc07924cf4a643264db1a4aa499c6358dd704fe34bc6d8862b1952184c209805f28b1499e92a8ca91bae184c1188ca91bae184c337845f04fe34bc406886529020f0a92acca9007200fc0238dd70cde09fc6978c6b189e31bc2068485001231ca90ec49707c9375e64094a91bae370ca4c8867101e499c6544dd7a80a4954a54827f1a5e375c6408ca9007219bc22f84851bd2125ca508d67012610fc90e8ca8a95318646545499995200e4337845f2931495665b8c81295237a4044925529555266a4c83c2a95732a430c9266a95332a465b8619190200e46ad8d670462529e0439254a85b1f7492854058cba196c6b38d5b1bd1475e19c942c8013125c00491d723a1341e3c38775280932a613f82531a0d325664a8d5b19515296315864c9a0f19bc22f8d1b04fe34bc68394a119ea528e32e949ea94334ec13f549f8c1a18ac20686a70c9a52769948676a937475c21f545580be18aca2a549984fe34bc20f84091bad525e021942918a552563a491e8a9270c4c4d4532584624c941e15491837e033aa47cb7d062e2ee2a46c5ff04e5522e084943f1bf5520e083810919f250fc687547f810e02246a98d5b1b6951ee01d83c5246a01e2337c27f04a619baa3ac03b10ce217c3e991cd00f60c5c9475471862e0c645764d3b871e0e441c98c9184da3244135466f9a7619bca37d46f0c261844681546f9b86187c68d466f9a7619bc13f47c7906a1f1aa33c41f251d517e8e6864aa3eb0e3c1c891ed822a0b1a84bd1ed02c5376e45c86d29b9f161c2754d6f8a32425a6abc05f00f519fe021815927c919be6ed8d2f0cde36c46e18d030c5631ac20980390462201c8e6864f0e0a09546c3466f9bb634bc33786b11ade19fc68394671a5e51bca3a8c730cba356c6ab467f9ade1ac48fa8c570076101c3158221075a0e0c33f8d0b1ab633d432e880110ba49aa6b7cd2f28f519be6ed8d2f0cde375c68d8d7d008e50fc6fb850128fd19be1d68d2f28be341c6b7821b008e50fc6e786af0a0208c4402880d1016219445c88f111ae1b54a38866f1001)))) (q (q (ReplayFast.packedGroup 6 0x25cc1ee92588bd71abc08483b3043631bc65484df09c214842bd83ff08b63894713862b0cb615f42f58e2d11721f9436a92051a871d0c0c585d0995351ac4454c6f8d5e04246b492ef100a203440588850fce22e427092050daa291c47c857b03161d0c2e88ee882ab182c2f68bf502a92e36315841300be0f92437c62b082632a2380d4af032a23843f392048dff138443788aa82ab1abc08481550dfe08c4402880d101622143f388b909be138447f92050daa1b4c290857b03161d0c2d686fd0ba215d47c246ff8dfe1abc47186d3295e1c1478982c91e211bfe35781090fd223fc0998f1d02b23c441648f13295e236444284df0a4215c20abc62d27210556357810902aa04cc3f087e30fca2214235880b09be08cc29083ff18de3c5a0aac6af02b6055478e8f431a7e08c467c880d101615ec3f388b9240a1b5447c818b0e8617447c2415582ae05640aa84250d5e042417182e506660cbc192835d0aea2fec5da8b8d0a421c0437f839b09be215442b888b110a20d43fa87e91062236417b9205056a1b543a4933499a3182c0198cd11c6204247908cc31eb608c4402880d100e22143f391cd0266056c7c483330aea148426f8ced8bce3396212923099a311e45994bf588f210945f0454188de10fa21cc5ef0bda00cc00b801517ea150421c90691f1e3bcc9778d43021200cc00a92ef101a1f9c099813502b2065489d915919a2148426f86b905924402668c3ff19ca461a21cc1090c1600cc357843920c2086c69f88a109c22034405857b0fce22e490286d511f2062c3a185d1233910e60198017002a1abc08485ef0c1617b46d091c31c5e37dc6768d3f09be1384290857b07fe116c7ba8f7b087233426fbc10900be3dd41ff852128b934fe69f888a99db086c357810907661ebc00988d9111633b26d0cd691cc61abc0848da109be222c44287e911b2481436a88f903161d0c2e990649b4335a429083ff19ca414a6b4c6af0212086c45088051016221445c8ced89be1b4c29086fd0ae92fd68068fa11c963c2c5fa852107fe3fcc672c47919a3103c5f04bf58d5e4bbc402880d110a1f7426f8871802249422a0c54107fe14844388f8f1c5e056c5fa4871821233440ad887099a304245fa906924f24bba5fac1090d5e137c445896b8fd204ca2a0c54120a6461c76b815b11bd150608485230a821044438cef31cc61abc10d84df1a8622822a0c5230a92133c4b58be117ea29640ad8ef31cc638bc2378541101a22822a0c5230a7e15043bf81ef10e2116452c8ff702b63b7a438c88910e2125425483e307c2116c00685e70af6138a663c47f07852ea63bb876f0eb12a2e05180a506b1286e37c93c68e4300fc01c8e2286cf043c15a83670461096e25e808d17521c846b68cd50086041c12d8a1b100a51bc1184a1b84fe20ac41382b30bce091c02e8c6a92371874358823105660d9e413880484b712f41b38ca104b6371c28b8dbf038a0e4c545812b1435096e0468d6d04fe3284a158d53020e12f4021835d043a0e3c1c6823d1b8e18743588517046236fc4028809038a209c91b8381056a1d0c19f825b04ba1ebc33a891b1ad224f21b3c08d1ada041c1b38c898d62371a1b3cdc7008618741b34721975212f43908c89198e146465d4cc79976023464b81070c3e011c358836786ce08c2390ccd1198e1c8467485191c251c866d08ced19ca07143904ced8a2633b26d0c5150a321c840e28e0e8e43187c0238231101248dc3904d8584024d3a390c38d071e0e043a1865d0e4135a6100879d269d331ea158cc70a3235a21b3c38f071a203440587e7117204d41b386d49acf35f430f92549a1f187c023922c9a17502409a4cf9821e33e2680c61f008e08c2668c61f008e08c4668880c99f31ae42704bad88d2196c33d427384fe08741c78393047e08f43ff87af0caa02041394ba9811a0b925d1c15b00f52d9e00882b4954f216447744bd811a340c64684bd154d2ace5d685a915652a9e67c8d0b197e2a9c5b34aaf91722332553cd1f154e186c0248d010efa0e3c3ba83391a1e0404557813d03821d6c5d44aaf871e0e343a68d1703822abc1b28ba29a1f0ce435882b5104e23649194aa780922a9a685c12505c933f63cc870f11de21641cf4b798f320e7a476c365161912f60468d03097a33f467c8c8d11da0e3c1c682d7197e347c08380450d62342c47087e7026a062c5bc83809a17186c022838f071a1b543a183810316071409a8d170fca218c23883c696f3347c358861b008a041c1ae83ad191a09fc1c187430daa50ac46c88e111c633d441387e710ca0acc15a813502660f1c0a0833f03fa01843e187f108e2068a030c21d0116018400948ed85ae23b225ecc8d097a343c5bc838f071a359c65f85151a15359e1c7838d037e0e02687ccf904fe0bac1c783911a0250ac67a833915d52de618882df16f2343c1bf831105c633760248b7b822e04f25bcc5011a3d2a9e28085131a1e345c08b920c938b0e3c1c8838d16f22dec1b28aa691db32fc28c8d1e897b185c67c827f05d632341c8838d097a32fc4768b83063233e413f82eb00920c4468f82df0d621b4c0df88d9027a209c08082b291db09fc1758391148112f667c827f05d6041c0228cdd290a04cc95c87e510c60f1c1c884bd138919b62f382b2811b023433688ed1a3d) (ReplayFast.packedGroup 6 0x175c2ea83bb248235fc91085cd19d6062c3e04c399c2a175c2ea83bb248235fc35886cd0dfa30e42b9934e89b7385430d83c710ba221435784e1021233ac26d8cf91afe1dcc3c0934f255a0b3438c53358a32140499a8cea950f1dec3b985d50912172454385caa79f196c236857d08794f1e3de8862a69f17543b987811c0a1c5c2a98c3c987f4884675496b92d6219a56cc5d515b216a461f52578baa17646d6c0a50cd2117253ec483150526763a185cc9337007c06340dd933607dc0f285d524ae37e406e8cb901fe320c07b899d09a22662536c0f7092e265a06ed2571bf2175453680dd0e8617346d68489038229f46e2850319d5495e6d68a6d244233ac9a78cb9091229f492b8dc4a69f175495585ff0bb2175c276802708ba37ac1d885f9004249746ec922119d613bc6bf8221020229b406e87430b9a062c01e8089025e1f843d7805f190529f63c287730d5629f299ad2211bf1496620e8c8281bb03746d6ca6d0ef61dcc2ea85cb0b920dfc3ac4a87838a1d62541c5d50bb2115c22a80170bde478253bd25908d237aa533c4ab0966299a50aca63097e29ba06eca6d0b42266c3c287730bb229dc67580dd0b8e1aac53e92571b8a12242418cb91bd62a0c50a81950a9636b495b837b14992a0e24b8dd91336152c25984b11c0a10a452e4a7d8bb229ac2598a7881bb176453987850ee612cc3558a8681b3036406e87ae94ef266c2ea92211bf229dc54184d114f929de9108df90ef61dcc2eb87811c2a1d6416b8d990e3215cc70284f70e0e29ea536ca6d1c1a17542d38a7694db38342ea92e114da2a0a988c5d70baa3df2987c5d70baa17641fc83fb0bee007c22e4d47808e351a96fd2df0da94b863bd87730ead29fe185830d0576093c3044a17942e16a42dc8a8294ef16c453b4a6d8b4629f24cdc5d70bb229b453f84b5053e266a53fc5d70bb229b42598a7ea58f1dec3b981c30eb14936023924ca4b317542ec922708fe32e292bc5191c2949563ec87cca49b095c68e523388fa01fa916ce05084a31ea915c8b9118148862eb85d52419485e38c92aca41b045c27651c38bae4b8437e85729efb0eec9204f038dfa4ab2780cca725ba324a732c6df02861e6418c839f10aa1fac44988e902ca14b420987109c87169c56b4e278e82061c1ac4dfb8c2e52da35bc6b70e4e0ad26fbc071262136862d886cb11fa4b1c3874ad586ea4a9250ccad5279e2b1250bca19142d35a63d3871e9a5b4dac3264ced83ba4c3a523c60f148d22263f388890266156426f481b856a206c9464cd18112196ca214ca98fba48aa637c74924452fd63d3871710e31dfc35546dba49a1b72337c74d15b1138e2b48a64887319a422d418d8c1a19ba0aac04d00a601440198017002a0ef42f6860b0bde0f3c1e68155087213fc27c8505031a1b6c7328e3125de202491b84e30bd21b7623c921689c74bbc40391cd101248dc402888502120f74770845b0af6138c29083ff194a3b6236dc015002e00cc21c84ff09f214140c686db0a0a182c79085ef0462201c8e685ed19da1b72386c3330af11b76118880523be20343e88807239a36c47bb83ff0a42202491b88850212138c2bd845b07ba3df236dc015002e00cc21c84ff09f214140c68479084a2c822c2c47901ee02da0c6c5ef0c1617b48348f8f031a3bca269c08908de02c20c6c01525de2014442882b04360424019801707660634854805d0f5e021c04490db2322116c2bd84d304ea09142f3863509c6461c29083fe89a7005c137418d802a4bbc405883f101a1f9c40288850436042401983b309a6094417482552276056418d812f063e08043cc8195031a0e7442a885711d2213c38687670dbe1b6c36e84e31002196c2c244d384ea0a1493090da887317bc21c900d1f42392c78592ef100a20343e887dd1a463fdc22d857b1e16221435785ed09a51ece2bc85eb0f4e1e22269c0f724a2002c008807909c6103c29083ff1fe510e621c8e331c9a385c9778809100e48dc8e686a70c1611e42f086770d96504221cc5ef0c1617b421c84d30f663e8c7fc922108b11ece2f7860b0f663e6422d84590af6125435785ed18de2fd44638871119d31be24a88bb118621c68ef88850fba2e347cb83ff0a4221c42714bf58c1611e421286a70bc21b2c32949738b9205f42e949678b92174c47bc17d0b3d1ece118880d0fba1ecc00592508f6708c440687d1084a34b22f5c5790dda15c2269c5eb09a6478c46383dc89a711bc32d808907661504220849509a2134c1fe8f970c56104c02f83e712ce1eca2f5c08924ad10e63058ef51e1a13dc1198f07100e473421286a7286e194a1eec65b0d4e516a0aac5ef0c1617b40198017002a0ecc21c815507ba2fd477a8f0d04361abc119880523be478c44285eb1e06196c400862b1e020ff41ff84950a42137c00894648bd7116c22c857b092a136c5c6852107fe3c022e8c62d00ba09122a0c0890cb615021eec5ef0c1638cc7268e170d5e4bbc402880d101622143ee88b90daa1b4c47b87430e921c1471e8e491c760b2471c8cf90af6116c2e88e430316022423780b482ab17bc30585ed0066005c00a810919a21abc0aa85eb1c320f7444588850fd2236435792050daa23e40c587430ba639821eec3b309be1384290857b07fe116c72c8e5b0c56022432d846f17c2)) (q (ReplayFast.packedGroup 6 0x2a0c20d83c310c248dc43387df10ba47641d68c390a9216843b987810baa087c043865d0c864a3405891e9283e19dc4008717070e0cdc5d5816d06c607fc34f86a50c5206843fb876a98732a0c2f48c4308363472541d22124ae2a0c6218d4f1872357a6a7d2570d5e30e46b54c43a44236ec3578dc895074884306925715061b6e6aa8cb91b76087c32e83b30db52a0e92b8c391ac63c0c5414c3988fe01043068dcb10371974043847f0082206a541c60d150635aa559d36b251d2a0e9108d5f075a175428088f310c622e436687430e9617340e18d508f9700cc030860d24ae2a0c3e58d651aaa0eb49108d5f09f623cc431885f1172473455986af18712ace92b806115664a3ca038403261e356261cc7490d9929de9b583c28f9700cc030922114ee37240308033244229dc559860d1c221f2c6fe86b905a6360a559c0610c5a18ac61f47cb88fe01041d6865d043e22bc40087cb0fb22174a0f85bf11e529de32e821f0c1a2acc1d68c4314ee37d428086af24da23ca559c65d043e18346dd8cb918723702541c03300c2183492b8a8324422acc6aa8dbb197237046e4821f0cba30e61d984810e921abc3e54ab38dfa495c61c8d4f1ad61c145594d4f8cba347623f80410c1a0f0c6bf88609507495c0308a830e06358c6de8e0118870eb42898dd7247223ca541ce0900c21c2c54182571b292a0e030925715052ace12b8d4e8c87197410f860d075a0f0c42e8861100248dc3218676950712043068dc91ad6010420d83c30cba219c8f487df283e062c68e4033a442495c05480610f0a1dec3b981e503da175453e8a830eae117c35582db05a60d640e680331b3a087c32e8c431b4637d46ba874b06722aca621c60d07661abc62192630e9623343e588b914ee13f436a4c439886369a019cd6b1bfa36bc6c186b9021e00ca6cecd5f1aca310e3a484fd0d4e310a6ccc05d0f6135fe91b86dc8d831b04030865d0c261b7401f8613293134762ea93c88d83002492b8cc924ae00fc0308d1d1b321b046b28d7f0c261a9c2dc92228d83018430992572442357c6b58d9d0906355428084170d8136762ea85ca9b33175422f84810b9635926bfc03f0c2617542ec8d7e9a3b00fc30992570baa17640c58d1d038635942408d7f8462203440487dd246e02d4040845d0caa1b7268ec18b007e184c05481e503da073468e880d25dd347692b87dd10ca347422f84831b96355268ed2570baa176422b8455010217bc05a92f308fe355266cc2a304aa0a4a502c49701b9206e2ea881a94071834672499d883e235240dc86710c21f7c91b80b50cf613560c5899c8013002426a40338672206a004c009244202a4030878503ee1dcc2eb81e50baa1aac07f803319b2378435380f713fa28142688a0299e70b6c3ac4cd9811218341ee933f24a100ce3068c7507ba231c46791e30fba150425a84d2801300d463a803f006a01040548c5918da00cc030878503ee1dcc0f287810bb2188412b83d70d56319c07f800918e210a463d871f0e162822662c41f28e900262068008985b18b4326497b880615c243dc62d0c561b1e67992dd1a111366107879f073e22f496c44d599b613641d8806119f21e143b985d70baa176424b840d0d56183432d86a70a8225ec6178c2d10ee21ec8e687fd184e192435684d50d8e4aac80044d999b6018466c8d1d0bb2175c96e8cc518aa017401a84db19be087404483b119f2183432d84d91176339226cc7af09b220026a5c6a70ce5350620f8c549a3b315405480610f0a07dc3b981e50baa03fc35580f70d4e281267cc5d70bb218b43158cc525ba3362675c5d70ae1135e26b87050e06364226bce090e1636721efc4d707be1eba65cc5d70bb218b43158c839a624b746d94c4d8bae17646a092dd1ba530fe2eb85d91a964b746ee4c398bae100c2bb4a778bae1764316862b13e7351496e8dd493e3184c11a489f91d222ca3dbc5690bae155461d412d890e489a06ec0650c6a0f92030c06108be037453b8dc481bb018406e8479197101860308dc5025a03765438e0d01ba38543c2877b0ee617643ab86ab0e9230ac2598c42825b04b46418cb900c2371406e81f703ca03fc07b87850ee612cc35589fc89b7175c2ea84ed255600842fc925c825b320c65c80611b8a03740fb81e50bb203fc07b89ee81bb0ed470a80dd0bae175426d8ceb025a14142888517024e37e47028e0d24824aac27685711afe17c49048019085208841ec8cb91bb2320c6f583af00be022424b87b710f2150226dce1503ee175c0f292211bf213f427b8e0d1c0a15c45438429197203fc6ec8c8301ee136c24b8a7d1bd5136e2eb85d50bb227c426889f280c3385499a806109b649346cc44db89b6381444dc7730f020c4490b44db80c2011c68e804519d6385430d9259077e218c45c924d1b321c1c36986b105a635fa030c0dd00c21bf495685691c09018670a80610d5e186c1e38ddb10c5018626d8e150c360f1c43188b910ba209c43380dd189a175c2ea8df9077649046bf8c3f0d621fa430d83ad0f82041c36a86d303fa05bc35b82b5056616b42c183630282226c44f883510961fbc9db80612665136e70a861b078e218c45c88670fd2175c2ea84db1bf20eec9208d7f0d6230e4706922119d61f042dc86d49873385443188b910ce1fa430d8c390e86) (q (ReplayFast.packedGroup 6 0x9341864ce58422038c0fc4cdf8a2614648044cd799ae337c669840d1d95337e66f8cd78832335a66fccd31d81336e207905299af1094207915e99a7105c2028ed6999f0b3416481ca88fb11f403b4ccb8bb203940fc4cc9840e058a661c5a90bb930f62a98c3c95732afc2598ab8997b1a443044cb98146163c22d4c99813209c2649c7710ef21d5a645c7a10e2d320e39b82b706ea0d5c0f38306987f084c1d54c3d8f2e4f0a61cc621256130de35882b2980f117c23492271bc92a0e0218d0a93fb06fc95949818bee09b24bdc79727991ede61384b513f91b1e01b948688771aac07b84970d4e27d221bc60d087634d421b82530d8d10ee61f84db187210dc363804f0a0a136c61c83b308761bf43818c8a88770edc64c85d90bae4b7421b86c7186e19143b9878108761c5c3db864f118621944788c830db7188402986da8f6f175c4bd443b986e191421d864f0806109c9658c4c8877176461485d5187a260461b86451176230c460880110ca22e421d88f10d9a34e464185a714fa3512363c5d70bb21b1a21bc7b7086e2a0c9108c3895071edc0048c07186e00e4309821b0c8a0ecc61f86af197234d4a3986551506324c6e64cb98bae176496e8c3f0d5e0ecc3db8009180e184c10d8645197a200445d8cb8997b195432d8a831a7132e661b86130c8a3392641c5d70bb2320a653c42919d51ede61b803919721edc61c8505187d1ede65385d70baa0eec92084ed25561edc61f80210bf2145c48d851924ba37541748db31a6a48241288c0704ea0a149308d589973329c65c8c4d186e330c65e82551845329e0848107194e30e436187b6997b34d41db8c370072184c1188807239a202c45c880d10ca175c65e84030aee1bf461f8c990da532f632285d7078a193c69886fd085215da65ccc370072184c0ad8cb927fa1edc9888c390212502a65cc511187d32b6a298230994f175c2ea8101021213cc61c4ca3837e4de264cc5d70baa1abc3588c3924821eda649c65f10b63562622c0430461310e20183d69503141436947b78bae176462146458c5618b431287b7189a191465c8c451a6a09545404c458bae176421483f88c8b18ac3168645188a146461f4c458c5618b46228c3e99174ab46264c458c5618b4622841f186d311632280450c5618b43db8c4d0bbe179c8e1487b808a0f1442e8827020e0acc9db92b88c8b18ac31685df009e10dc43d9221008e30e461f85012912177c2f3864527f11ede3db862b0c5a30fc38185490f021dcc38b8c4514f51ede3c085490ee61c5c62287b68fc711ac3f14c7190c2315691b8672988b18ac3168c3f0c5618b427b8511188a30e2540c62b0c5a30c46268a811872315427b8c3e98ab18b43158c231862313438587810ee61c7c62a4c5f8382172a62ac7b714f52a065408c45a44210da621cd7125ba349a540cc310c5618b46268c2302ba1e043b9871f0e16175c540854b14f530e62eb85d91a7a4b746e84c378bae176463892dd18bd30c63b985d70f021c642b94c238bae17646c592dd1a55301e2eb85d91e0121ee2eb85d910f52eae04c826e90e71f4c4394989984a16c461848af88c2379a321c03900ba4f9221bc061009e33043098009191617542ec898919de10dc66d92270dba117c2438cd719ce105c0239494886f33bc21b898900c2013c6608613043633e40048c8b076222bc91b86431a82335c5438ce70e9211b46a54643809e330410d80610c260024645898919f233bc21b83b1115e48dc40191cd08c61a9c32486730c861d2466b8a8719cd2a0e2ea85d9013611724c4c65b0cba336c92b8cc8903701341eb46dd8baa17642429226809f095c0274643915e1ff491b88650ce61b2c1df44378bae175435786b119be3df4665404f80c2148c677860f19f2013c32187730f021c6421b845f0912335c20b86dd18a910de6778ccf0e0a17542ec922719b610dc0e285ca886f33bc3bd87730baa176466987590e9630dc624843718451f2e369922b0c95148e321804f038217542e58061009e190c12b8523082e1e143b986ab0f021c6495687730f021c6402786430912018426b84330d4e301a36ec8d526d63392291c7850ee61aac244848700c2183491087810bb232e46c48dbb1b6e1a9c1d9865b0e32372438286af131230cc40084b111761922027c0091916095c03081f30ee61e0464e8253061a324c38c8cbd0a461c146538cbd244232b402786dd17360bac1698c988dbb140427b8ca31962188436dc42907ad148e64e8061244232b43b987810e3232f438286dd0a461b6a36ed221195a175c61d84f70db74ab4658421f843e1834a2846438ef61dcc3ab86430db60b6c36e8e110e9e36ba36ec7490e960b6c6d346db80c21e143b986ab0d831a9c5ac464399ce33bc3a4877b0ee61d5c03087810c86168c12b8ccf0e321c14622464384ae33bc03087730f02175466787190e0a3122314c027002e04f2019c4b5168500260048061006618a492b8cc90c1a29f466b804108fe350440d83c28c5300cc00492571992339c6778dd7119e1f749328c5480671b04004803300c2495c67b865d0c1a1b7446787dd24ca3162019c0610c1a002492b80330f96488461c86db00c2002401987cb150618a492b8d6b0c1a010423f841b0786217c8e68703282d18a6030860d008211fc00480330f96) (ReplayFast.packedGroup 6 0x5412691bf00e52afe5ed8abf06c62e92a60c07119f15266234932492f7339c1614963a98252624b0c917123a258c4bd8960a5634ac425984bf17794f462f7869aa69b185c70a4601a69a06721ddc7870f0a1dfc039854707764f422fdc5fb0c0153ee3c387790f0a1dc4a7d55078cc211628c2d185081245d2a82c097012a07e2a81c04d018d48f63c3878526ca521c91e550180d60ff2a7fc66304dd53f605081f8a9f74aa412854f9859e0d6aa7bc1a9019d29d62a98a74a9eb0adc56a94f383ce0c2aa78c015003e033aa77c7051dd553b620f8e2aa9d70124a74c0cf004e04f2702c3171c09539e3c685690b6a1772a71c3190ac6538aa72c13f061d437e2d4816f23fd37162dc90df1b894d96331826ca5a7198c9b24e058f1a07f42b1812b0d96425a417c82f0569295e2598a5691cf012c33e483386e620ca41bd2eb03ae1fb2419c2bf1c091fb609592d285ef0bdc41b883311521fb447388fd02c6145c38754d1898e5222553c4e50d892396100836511ca2a9ca68534f8bf217fc34d439b83fa4d3c1cd54e38256081c1b285bf11ca4d3e42a88570fd61fd49a7509782821b8484b4dd586aa37541ab54e1a88a2a62a5bc18304dd2d2ea5b8b4b14611806300869aa9bf082468e482f80f21f4441754dd82f60dcc15b8356a9b708941148308a9b3198c5d5534fa69e058a9c0cda306c605b49c054d7807217cca304cbd8d2a32f2a6ac2bf06ad534e54f836516b153463c686cb0e1d533e1898afea99b1e1c3c291db0279532e0c38380a993445423f8f54a98b0c9412494c4a98f012409e54c585760c2229fc5430a7e053c1fe54c3961e0c4c57754c187760edc29f46b78d6e1b52a13d471284d52fe11483bb0d861822a5ec05900f152de2ae8b4b1451244e48789130c1152be0d780cea95b0aec18540b7862a02da975c55f041204ac97592c4a93347042a2549781e207e2a4ac5c10b39522e2d785b1167552264d984b1135d50de2a294370a7d521e04e826e8a37146c2678a1aa907520ca42c4b909622cc2a41cb2309562c82a3ec2091a3a1b2c3b38dbaa8f30ccc8e154758b8a4c4a84bd0970e1d0d1e1a3826ca8e7009c01080f0a8d70adc90f546582a20c3a0a3c1470a555176265945c86570cac38c545d896626ca86fd0df0bb9516e02f940f10e601e2a2ac7710efe514e19a8718a8a31e442d885dca89b13442954ccb8422332a296c6e70a5951162dc83651179510e19282e6a86f052c2785433856e2b52a12c14105ed505e2ce859703024a7a619cc330956307aa08c6df0a59502e0a08162a8134b742165407808e0f1a9fec05f1e0652929fcd1db02a54fd61a881f8a7cb1b8418b8710a7bf2d342da8b329697157c2b48b4aa46700e491953dd87d21a6a9bed37d02c54f3608e81f8a7931d3c3a59138a7871f4403c53b982a20c329d6d21d10094c960239324a75750cc40451d5918e23448ec880f23aa08c29c6cf8708fe45c29c5d3c109e14dae01f8ca928f1484601f8ca90165074e9088440834f0d1c17141a5834a074c0d353678ef21dc43ac534f83ae068299ac51928694cce52a8bb106322f9a996c34707014c561b980cea61f12241e9522b812e48aa985c5c10ead4b2e9368c41950a157c62052b1978212ac5e44a5394a6157c5e85235830e0d6a8f8d23500fd36ce37091f11b654aae02e8e14a51f18b42e8928b8ec2193290bc799040e485a4fac9f5095627a293dc8bd179d49b62b4855d14f13b6676c8ef3080e3b326d7c06f0a6e0ffa2adcdaf0ab549763e4807892f715a44bd52599fda337c806524d89e2151a920c6e10282494a4cdc015133548ae0d680c6a447025c0d680cea4432cb418c8b0ea42f4edc4ee839aa3d30c5450e51c38ee21dfc38c51bd806e395a8c0c34d04e135d60e280cc917b4b6445e8d749e074a6403c4f0180be3852768c027018d02de3708710816702dc00180b29c2b00ec70a4e65896a2cfa70ac0791c1b48d446a4e0582f60d5a44fc89f0e21380604c80ca9bfb0d845884df98422071a6f5c41724d537863588ddd820e0ad2696cd2d0785376609a80110169375e0838c369bab02841374dd1934626ac1b189be88fb00e423e4cd18c3251321b3c6b906cd18162318cd0858718141614dcd8c2e47a26e5c60f28a9372601f818c8aaf155c7324d1d8f1a3472380c6150e01161601a85849b8b080c9ee4dbb8f224e2a6d9c205275507562a981d49aab14346aa4cd38832334a661c203198532963068ca4975b185c5d643dd8c1a0f7206fc38b01bd36be2b493b89b4f16ac93d4d6b8c3e35aa673c14d19cd1c8602387209b470d8c9ef4da18456525a6cec5c32759362e10093149b0717049854d7f8b864cb2479c3ad11e523c61d688f09143086c4504d758f3e0e62291c1250a4535c62ea91bc9ad7011c1e1499d8c2226726b1c04d090a4a1a6a3c61f0a2a351a6afc0871ab3197412f4d558c3610741e24d518b0e116a6a7c5a326cd351622380e90945350637c938c9a3b15746d042f78dc20bda4ebcd1d13ad34f60be859a9a731dfc3bc86c5259134d669a8425081a3b4269ad181081e3b92695c7391a5534c603783fa880b4a2c76984051d8d34ae0be84e50b86166a693c66108b9347626384c5096227d2685c5c309e133e631b83fc99ef01ac0fc4cef898e131425c89e899cf))))) (q (q (q (ReplayFast.packedGroup 6 0x33ce24e848e974f010c71f4b83890a0f5c25193d095ab1de43b88cf28b27388c9928e18877754941dd909d20de366480c43bb9e52366478a418d8fda15e41dd953d052e0a7c1dc85730a42100c14d845f0e8603cc3bf859307960f24214854715aa038407180e529fe2e9c9f084e7022e0484693818d2a2653ec7128d4a831b095412b91a703192b566768297053e0a6c3f6845f0e8603cc3bf80ff04222dec5c18f9709461244767934f0b82271c278953915aa00849b294fb1c4b18347cc8e25294639dc7338e811cf20bac3538497172d38967128e7f1c82404601e909c9f3340447cc940ea023183480e8035213a4044859509d8cba021c9a080b0a03b3d3c808c6a714872c6c5218b569f2f1de43b883d90ead3b3e14f8297053603cc3bf84a309224d3c2e084f1138e0084a9c94fb1a97352c7568e9b1ce60bac5188aec9a973b3c02f8d4b006a01e43e491df0f720f8c24b909c9a973c2c7a38f591e66352c7bd4ecfa2463fcc6e4c159146228826a5c15905d6125c51f4b8388be1d0c12a82571926469c2e0848309464d3c278802729fe06365c1860d1a963b3c0c68dc9203a527a0c6c18d1c313b3e7128f971cb1352e306945b1d9e3e5c80e901100ba352a7cbd36b25de18148634ecf9e2e36647954b839d9e2e0c7438e632aca38ba767d053219655947ba4b8380be4f322c9d5410cc2123a1ddc297053e1fb42bc83b90ae60a6c07980c3017603ec07e80c12a961e1c3c28573174e47040fc934f299a536429085790806117c3a187790efe2e0c1dd8547085a095431c82532716139c2c984892a261a6c2bd931d058e00c432a8057223e3e5c767862b07ce3e668ef88bb19493b3e76a8e411cb23b3c02194409f2f3e5ca2d940f000600e401b886d1f3221e42204f979a9600e401b8f969a97183403c87cd246e352a88fd11f1dae3a1c74d8e4b1dbe398c1d7936ca23f447c9e68039006e3e829e6c0790f9211ac8ef880707ce0f8c2ef8231092e415a88fd0532246447c7f9536d8126110410d810700864db25c1c573174e53342bc84030a92117c3a1877f0c6e0fc4214852f27ba0344018865509164f342d0936706ba4adc58d95692a2653ec3538b832ad645e47f6956d22312e0e7568e9b1c9639cc1758b8325aa3bcaab5d34d00ba3ebc8428fab2ad555b696a956b82b2293aab4c25504ae492c3539568a497185c9255569aad23b2c8258d99212955a6ab493251cc555a601d8dccaa971fb407d8297053e1a441f484a3090a5502a92c617007623549a6886700be0174407823120212a165218a84a56b08e43114c4198822c3a936d42714411fb6a3c87eca3d316a46094c4195260d7c5814bd9844608dc0184b81862e2e02518d42723d228c25dfc5791da5299618b90968fdb4d9c1bf837506ba0a7c14d8a650fda2f0c25f8bd88fdb552c58d84bf177e2adc5d0816d0fd929963b887790eae168414f829b0efe284495a8857115255745328c41097e55a2532d26d11fa15a425f8a6494a7294c2b49524aad3305c2af8a68aacf0d7c58255658c324daaab1c7870f0a55869e084ecaa87550c54f4a43862a0c64521555f803600a4067550b8efe18dc29f950aaa1f543c549555d8b424ada95aca11256a1e641ce538b8f0e1e149c55221a442288aaadcffd0a023faaaacc61f255525be95b9559098a2a4c2d4896eaab3249c2d48984aaaf1de43bf86c4aaab1e741cf55538c3e4c925efc4b317bd28f618a831914792e2e5c784b31715554608a813caa9f08941118258976f10648624bb3976e13142598bb2976f2edc2588bc8a54b0dd415f92a4aa4b15745274bc197821314a92554d8b8e33b49f4554b94a212fc5254bc1978212e45db535383fa4d4aaa4c7790ee20dd43ad554782b63f0a61dcc3b0aaa29eaaa2c4430945550e1af8b08aa8310b421993dd0ae554fea6d8a7f03be07bc07f94b7817603048df4a7f864a536c53f4bed97da12cc60152a5a59a52dc952552f9f0e1094715411f8f0e1e143bf91c1077607e42a18637023e1a6ca978030aa7b077ca9dc1ef01fd4ad6508953b062254f4a7a92b5253954f6a138a30aa770e7c3ce8b56aa730c2c0ef80fe94ab15a452a55378bf610caa9ac6df0a4d546e1db83b5085530cea8d8c32a5c7152497153dd8c6e4f72a99c6cb0aba16c493953c5a78a1012032c065048d4bee2df92faa9e7427c30452e392c6296a4e8d4f313a1460e3c3878523064b8c12855318372085aa79c4bf1395271e09084f093870adca7983569343132c2608bc0931f26844c78319062e270a4d0c9d313420c4c4e3552f81da47041fac3f500e554b61f68072aa57077c18655298cba3342a93c2bb0d89295e2628a56aa4b12fc5d853cd8f0e1e1408c93ccaa4715e42334ba78bfa180c34d43b9876e0ee2556cba715a60d845564ba7a88a0d7c5d342f582820bd2a90c52f0859547e31b84008bf70fa42b943b9877217eca8ec0e50945546e25f84b3182154660718072aa2f00d401b8f06a23f186433f45f3807217cc1164f01a24a445488f8ea90c2e11a478055159cbe3b7476394998c3252628c1c06d29f5426602f805d21313b4e8c18425081a3b4a8c1ceeb081e460a508c20f04060824508551399ce4e92a88c5b717c1543e2d485b317ed54366a08a5aaa1718dc1fc53d18bda4f42a84c023003e) (ReplayFast.packedGroup 6 0x364631f83fc9097212c1a24d8f8d7e1aec3c4486189fa4112388c50120b11bfe44088608d6b04e409d80ea8d4736446c781f88aff1e7c107839f10aa23a436f871127ba050c8ee864706321b7c3cf820f070a12cc35184d9073e215442887eb112622c466493d127b61ad42bf810900be1bfa8eec31924f922ae42a889327a212d4a5291dd11551bae37586e90c1150de9b18162a84b17ac38c51358f520cc49e6512ba25644d42809114a8231b7c2ac8710a81f0fa491481ef094d47e626991f90a8149f65ff927d25e14f760a186df0f320e7c42a87eb112623a466493db0a0a1c3a9e8c1430ab250428fdc2a301de1a648fd53cd86f230fa9e2d27d2aa94ee63d29452a7171e843ab536d87d24e7a03fc31925e101f629d806f07fd000603f800100f914fe2f685f10a7e50dc278802107f94d3631d8788a69718841eb534189f6144c8cd5325844a0a4a8fdc4a525220a4a7cdc20b073904be021823123f604ba4a0cf9b22f124fe49f894100614c7602883d288ab199422a52e384aa0c3a09bc6ab054504c609b800502614b4e10d805d1a6f34dc116497392e637e42e94adf86c22b7a952c79b0f222f6a55ec5b30b462af2943c03729611c0601e870083ab168c0ea4cdd8382337291fc6f3295947c637994c4a3970c5ca124d5580763552419c73b106546e639a9474a3331be49dc4d9d8e7a36728c3c3b723950f7e1d783de911304244444f6588e611e42318f64a30711cc23c8f4ca2231e5c2ee43bfa4720efa61dc463222129d68dc8c3b0ad229d28adca290aaa2d1288fc54b0abe28aa86bc487250d433659884b3166d432e58895671529431e26284b90962303a861c4b3185215a45354d4187d235025e6c901211e143c27a900095772aec2d48bcc82cb059493e8396a16b14147b34f9ba336140c8064ad59f362b547d14f9b8a0214647cd50b38aba29c284ec65b0cba42d284ccb2b09662c8a837c6130826017c3d8439b82560e6a80fcea9084a44ca80ec513078d406652b8a5ca023107c20491868aaf081c2ab4bdf97be2f927fec4d916293f2e049944e9f2f13e428591989ee3144428484f71ff93b3eaa18b1a9d2b144c27d8ee69c8b08541bd92a09c4b2d242598b3c9b93340430f8047269533e67e28fd30a023f2a679c1090a064ae25fcc2e72aa20b7a5f7c03b247d2f9e5f385190a0644ba5f3d11b0a0a444a5dbc6af0d623a525c1cb831c7e39142808e4c97072e0c28c85031dcd2e0e76685051d892b56281905c950b1ac436a4a5588e64d3251fc5470ae5271e35786d492eb41147ca850520991fb65fc84b317d511f602e847c8d3712e426289748c731a44465951c8b2712ac5f743bb94aa2f9a1dccfed0832392a0c6c18d1cfa105c743418d884a2eda08fc11f1d7a105c758411f884a10648a040d18ef21dc43ab829f052e047c3f6818d0efe0ee4a8d8ced01a20f2c1e484830776089412a86390862164c03894fb274a038405343bb8776063434d4961862a28fa34dc96116950eee3f6818d023e0a5c14f83b901a20f24a9e951b0536258422f80f30efe0eec111825715aa10c418686370b261d0c34d860d200a3bac6e491328d373e5ca8b89c7213a42dc7dc90d702b21a6a4e3cf871eaa4a2434dc6a7150a2c6a2c9c66304da4a9430440d18856034424743b9831a25842ad8cf904a618e412a87ed0b820a7c14b811f031a117c3a180f30772120ca9e8b830b26271ca8e869b0caa198c80c8e250be64c1c02f8f70938f1dfc0388df729f6150ca5689c6877333e408f87ed031a1d0c95a8cf3080a094c2c98255053e0a5c22f80f30efe0ee4247866125a654fc80c94fb00ae17cc70a904699e733cca604cf98fda0a7c14b811f031a25843a18ecf047208dc56a83d70ab6117c079848f01a24b4c66b8cf90c1a185c8b84cf999f23e5e7158e4720223a0a67cd51719f23da484e90c29d9f06344b0855b07770a7c14b811f0fda063422f874301e60eec2418b830b263b3c80c8f971c4b3c74712901e9f2f3e647cb50199c5638947414f9980ba17ca7cbd07126d63cba5c1c7432a5e164c7128b831d9f198c136837526cd38969b5909d006a397a5c1d01f1cfe43321ddc45f01e6123c06892d319ae164c1dd87211c4a3c722c9c6190c1a41821ddc3bb0b26427474140d18c6e33cc06849618ee21dfc199871a823f1fb406080bb0186063422f80f30efe0a6c14b829f01f603f41dc89611f2e047c112863904a6544c8c194fb299a015c01080710862258c9718b83278a3b3c24380d1088655240c44f978ee21dfc38d411f81e61fb40c680c30176030414d8297053e03ec07e83b912c2047a794cf9d02b240ba767d5151d9e4d34780cfe902b24452767cecf0c32185c8234ecfaa2a25bc919904692df235401d91f0823f096411c8c930b82122424384330ab6047c9a7896f1da648847804cf9a1324d3208fc223023e0b3c9b34961a9b2117c199825504ae324c2e08489090e4ad4219855b19f225849a7896e92c3324c24484330b8202a43bc87710eb2156c1ae82c912c2047a67cced32a2a54948ad91712182527a4b7ccf92a160084278496192de258208fc691023e32f4ab195569cff196c98349c7a55e271c1714e77808a146491f418da8f20632712ce25008200d472b4e25a13a406c728901908120eea6a5c6c3138d)) (q (ReplayFast.packedGroup 6 0x54f421584852a39299e32d84630cf51fbe1c481410fdd28565338a149b6b36d428b850b20c536d6833851120bd367e0f383568a3f177428f888d1149361e3c9816f0b5a36126b6c35f25ee05b49ce4d538e765352681c05d0c22107ca3d4a7994f20a6c4cc4a79853a132c53c4cf984d60274a7e4cd586464662158c6b106720ac2650c58909d51d3630c874c99132f9c67c4c6b9a96286a61ec20726c52d7e08794a295cf184c117483190622312571c7051eed28c69fc81f892a31ddc2a3493388ea01041e1936f015d24be6a582de922328c493647ff89ea14347c140ad807e08c4a0c80ac8f8711e42398f688e9b00fca9246b3a77e2d5a319cb1116720c6451243d5844e4c9219fc7a7065a1c7a156c6ef06150aa615c830682174d1c0e3406380a618841ea400f807e08b440291d91abe09dc32e8619101248dc413882b101e08749b5924503fe1e3c0858247001e018c35987fe8217179c31982b3116a042c0ed42738e9a0ab4681827f07060e441c9838d191235b41398ae315da0aa4650825b285604946a98339067e09dc6cf81bf1b8e2a3430e86b1040208bc0ce88050fe2209c3e1810b05650aa61568d03007e08b4402882b055200341398b5f04fd0aa61568d03007e51fc1c8827312662b9a139cc891ada1d341568d0304fe0e0c1c982a705d6361c1398d9f05ae335412d8dc7008651fc4508805055230f41d8892f1b6a356c6a98333067e0d0413c8277122225441038799248130f61568d0315cf31ac13f42a984fe08741c9838d127a2b9c11e87ae84e71d3415482a7055a340c1c78393071a0ce46a99291285609b46da8ca10caa0ec461e861925de00fc9838805101e0d841398ae699131d341568d0304fe08741c7839107260e34a1e808d1b7200fc1d98c8919aa0b3416891f51b0e367c35685ff1b8e09b430e822d1aa6201440588b91b7e3704a558ae69b830d8418a86ce9b7f0e441c68aed06c21b3ca388a1c99130e441c7943d1b720ecc1568d03011a00fca3f827f021231ae9698c6a8e9b0ab4681827f043a0e3c1c8839319121d3466a825b008651fc5728937047a08b440287af020e04246b6943d1b711d36644838f071a2c043a68313143d1d36644827f07260e3c572823d0e9a51fc10e82ad1a0600fc49b822d100a1ebc0a2838d160204946c383331b86287c5858dc7040e1e6438194368e9b0e3c644827f055a340c3be8775194202346b682eb1b0e51bc635803905ae367c1b38db919ba371c6df875b0e9a2c32644c38f07222baa5afcb5f048d0ab613f8dc11ada095c6e18c6b1b0e18b402e82eb048e205441682ad19120ac2156c27f1b8618b46e08d6d04ae361c1758c6b00ba091c40a882d055a30dc6e342ad84fe370c6e08d6d04ae361c63582ad1b8e1c14307842513e51ace35992529b83370412b8d869b8309fc1c78391287a02341698db928fe371c66a83b30212141401e8c6b043a01740ac93ec9b2b00f40ca80b49a5f186469792ee987b0e3c948942b1b6a11bc6504bff862628ba518c395146122ae2b484c710aa23a444987eb0632132c3cb93d10286504461e8bff0c1e017c4554d198cba19ea63fcacf0b7230624f9c62d05d6193c45d882b104e091c00682b2809f013c63f46dda67e507a027c6dd1a32013c01b89f300c219149d682571b2a05646bdc07b1acb1f4c659c8c5140522be029934a8dbb01844578dc118fe5184404923719661b741ee8de6915f32cc6fa85d50bb2117c91388ae996731fc6598e110c3a35ec6f3803f046220343ee925724ca3592abbc0f726d54dc69b888d49af7384430e8cb301120ec44f9803f043608c440287af1af600224f9c5d70bb2017402f89f2a75b01842128c7e9beb554c20c8c7e9be718746f989c69af704240838d7b262237d29bbc1090a0a1abc2705273890a01340644899a75a08c23b2c5b9040649ca3b1c5ab26ed14ae3b2876309a214ac2c1889191322242ab6c3312ad94a5e1019296830b0614abb558980a204f29aac76d26a9561e2978572aae315e42b983e92ae1561690f8d4b240155d62509575238d55c6ab884a6ab070fa42165279a7de010c083927891cb0c54472557d830e4c84277957cab031cd43ae557f830e55f63a08356aaf7105caa95579885a15e2a07c7710ede503aabbc181006155d60f4849f0b3d15ae18b856aaae71284251877f2ae307bc2a353758942128c3bc9374a643061c990556f901e08b2ab6c37b07551ce639c873d0c1155ae34691c6aad3187427e874d138d559e07284a6aac701441eb5557803600b409e554b8096031aaa4c27519e1550e0e28d6290ff203ca30487790fe21daaa0c6730bca280aa9fc68d2a731e9c355552f804204f2a80c49f2a01549630292eeaa37026c065551783824de2a8ac6b10561542e010929ea9e703dca2954d98c1a3112a66c0950136471aa62c62d140553060288c42a9630ed41e494f29103220445f54ad8092070486b4171a3b2023c13081710f5d528e35c82b2a8eb1c2c2138652a8b7196c2205453806a01e2662c62d00ba2174662882b272119d63a586150ce9513e41e846b239a18b4307870502b24a1c325832101e61a741ca82a2a4fb4d946a691c69b670e4437787888ad715ac6d94439814a10e26c8c0711b2147761bf875ea3531bb438c5045a3520942435c86b0461) (q (ReplayFast.packedGroup 6 0x1eac9e6512f86c64b5a6afc3b5076e335a292c3651b0d13d66af850d09ea44ba1c2c3850a4a215c6c547518e4a1e4c3a8526da736368a92bc1ed0f11489e6928f68a3eb1bbc184516385d62d7c414881300c945760bd8352a12f11cc88a4a4f949e458c2378f689b8b00e46cfc619294100be3c88dc480570adc18483070eee367a012ccc513390076015802f004a007449f433f8dde0cfa706c6170cee48e446a46359c1a01ea032c63500c9410e803850323292f362a48bcc9b4f16e410187910a96369c9a885dc9fd707741d54f7984260df49504f77856e0b7a73fc1e703be072a732c41322b9384634684a09c0f0adc1564e03853209ba0bbc1770272072a6ffc6cb0ac6425a6fad327263a07220d3c1a705cd37ce5ad9445154137be1b095329bcf0c9ca3545918f12164426f46ff8dfe13326f1c47f196d2b5e2d285b70b5e2b5a6dad505292d2ebe18093f495bf1db43624abf9b6a3e72558cabf15be2ac41b28bae95bf0d7c56f4dcd9cca26ea6e3c47308c6410a6d2c1212401114607484509aef1dbc2a14d618ad222f26afd11309ee446a6adcfef0a123faa692c7ff1efe14047c44d1384de09ac333835699c347346164caf88ea01041e14c798016097a5b1c47316c52d9e23c84731ed92d8e2319164961702240584ab381ca038422c414b876e0fbc0a58ab295cb1ac415a4ab38a8613a43044a83808229e6308862d1a59293e23084751ef1291653c8a4e911313e444449f386722d9c130445188a2471a4e2c4b514dd24de346951e82ab0f4c0aa83d0912b1ac44f9486b8df2519240cc41f156626723e3c5871a951cae1f495668e03057c6ab466f80ba3492334c58f031118be31f8255243e09422c6c6650b1a116a2c0c0a50cd209ba26fcd8f09e10f7e2c781ab0b950f1e05581308707477c5c642d58b0e13c2165c1410f8e472a120c35f25ed078e13580e924f905d61899344811f18b49b9400f811e35dca1f8def001e37fc0ba8da503c633841698d131c0e55a430e823da88e238a0f1c1751b4a003c6ff808f1aee50fc6f7877d0eea078c0f58125033213fc0e58e070eb619ba0bac08f1aee50fc0078dff1bde0b3c1688d131c0e338430e804309fa04246f985b91505003e0478d77287e37bc0f881f503c607ac70386af001e369416782d10592344c67086a30c3a010c2828231101622e46e58e02801f381c0478d77287e37bc007827303e207d43ba81e303d60e443c1838d047a1d2c1208ce102ea344c16582d4848347d42f8810c82eb1abc2828174847b32bc703808f1aee50fc6f7800f04e61d2c30a870119c2014416991f51a2617c497983d908be39fc6f141758c3a010c435408f84fe07c43be81f50eea078c0f58391048236940478d1302ea0b6470386a305d61d640c7c74b15fd05d60478d1304820a940b8c25705c1043624492f2811f0e3c1c9810d0482369413f821d03e20e3c0fa838303c607ac1c88393071a0ce449b8b0115ca2bac13b827905e20bcc175823d0d460ccc63c8a1f1c062c2c01c820704661e64402839f10aa215c42887eb03b622c40b1808f02e2063c082872b02e909060f881f503c607ac12082d70d461e0c3ba871b07220e344884241878e32bc1208d1319c2010c13f838f07264bbc30c880507be35846a6826d04d6378c32a80810762090c70343df8482344c1e38caf18f2529c97743c799c2090468980431c0e228430e8805101622e4358942b1ac2003c139804d04fe23e432e8dff038a122486b80cf1bc602041d8824285ab1a8c38f8910848309fc0f881f503c607ac16d82d51c0e3384351810705d630dc414827f072631e4a278e02801f003c703423fa836476440292ee801f0e3c1c983c71a26003c086cd611a9a50ac6f1874d195d003e11f8da5078e344c02382410a3233842898dff0a0237bca1f8d770d62185c1d6827f043a0e0c32e8231100a2034404882710021f7491b862f07be30dca8a810d06823374657847f283e003c33d43df84fe07c40fa81e303d60bac16b86a2847f0f1c6898047048214046f7943f1aee1ac430b83ad04fe08743be838f0eea0e4c1ae874b25ea1d644028809104e48dc5d68de31ab6358432e83390562200411f8b62878f09042808def287e35dc28c8ce10a2637fc13f81f10efa07d43ba81e303d60b6c3ac8da5078e32bca1581c11ac20b6419c86a305d627121e3c2410a3233842808def05b636943a5943f1aee185c23f83c71bc6356c6b08d191032506a1e3c2410a3233842808def05b63694020847f0e961df43ba8759287e35dc13f81f103ea078c0f583910cb602245d68dcd119e0b643ee86a301620bac63c80751489090630b83ad071e0e4c1208d611a9a378c32d8469285632bc02088f301122174433886323c61fa445c84410a820f1c67088850cb609fc10e8383048635dca1f8def0d5e042426f89c70b020f7c40086d302661b7c9e887470c5e2252121c827043a1ac408388010f5e090c61b43c7901e09fc10e92ef1a260b4c6bb86b11abd090623994351a2609046bb86b10c2e371c1e3803b18f1371e32e8617075a09fc10e885d1abf20043168e028483197430b83bd075a09fc10e82d3287e02346708def0082021c47981090d5e21743d791d9100209046af4dc38bae4cf26e0c6bd058d36fe3578109284536e607292f907d2) (ReplayFast.packedGroup 6 0x243e00e92248e670074399490b803a46fa484c01d238100c600e80308c13007430447db91f61d243ed87df1172234436a85e911e9241666d8e6282cb081c0b2427984f2123a459c6ed0ada35a2435c1eb24ad213e2b98430805f080c017483784160e7a317c0710c5d0e6614483988683181c1a042c38c0e0b0a3fec3271c0d1efe35f8ca08ed31cd4a4a4763807e4bd2396c7a92ad90aa604d92728293052415447298f3e4a92228c69108a103ae00e827507aa03aa31cc389248117f631c956689f307f497d43998cc648f21a0c6f312f50cf620194d086531e5c41b42cb8c324752161c6f305850a862888f9684f703b4a9640b78f3202da13cc4930b86117213bc6170ce507669f480c319d9035e0ec80d704ee250c06181d901ae0e6413b954d128509de0ec84bf04bb0a7c4a6424181ca471a0ecc25d120e09dc120817304160f54069838b045208940ec890f129e1e6418c839f10ae076c0a08143126221ac4a4424184820e643d180d712ee252a13bc27712750976114822707324b3412e81d912b90976114822707324b3412e891484ef0a74120425d848208a41138399259a09743cc829d12ad097613c8229044e0e6496689090482097413b895484f3035c114822707324b3418883191ef2255a13bc229044e0e64966822510d6256c2b482050f46035c9fc895727ba256212ec5690452089c1cc92cd121208141208223062e0a744ab839f27b22152120c39901ae4c6c15341d98452088c19982de83430c5c9ec88a681b74a74909828281af035c06d8919040608a41138399259a24d40b683d50716088ca0d8339067a24ec485890f129e1e5c2b481a106220c8c49886e127b20b2c13d88b283430e64114822328320b7206dc919040608a41138399259a24d40b680d707aa0e2c111822501b6403c811827904ee06844a6879b1b0a24c4194825c834308a41138399259a24d4111902306820f54112900f04ee09e40d089310ffa0f541c58229044a1e7c94e885710a2076c9a188b083430f5413b82790716241206dc919040608a41138399259a24d40b680d707aa0894120872920ee0d0406d82a1042a253495086810f360c444c581a110460a0c0ec86070bea180c2fe894725d6244a0d0c84f0fea22a43cd82030452089c1cc92cd126a05b411284bf211606842ee89430b82251c4a584f90ec5036e49d83d5253a214440e80f3044a0a7c4a686810506036c26285f31cd91ca61ea838b0c0e17d430185fd04ee1cb4498829b12764a7442b872903b51cb61ea827705360976114822510d625241ea838b0c0e17d430185fd12764a7442b81db0286244a120c919040608a41138399259a24d40b680d707aa0974014801b120e031c120869d0ed21efc3968f3e8f7f0f5413c890701a60e2c1a087bf126224166c2879f0ffb0a7449d47bf87aa0e2c114822510d6252414e893b0f3e4a74196885123ae253a3b4c69d003600a4063890712320894793872d815634ba394c1411225035e06b829b053a090648382198996253206bc2190452089c1cc92cd07aa1ca414f893b120a24644a6941b1ada1a0406b82408e5308a41138399259a0f5449d8919120e506c0b680d3253a1da442842a787aa09d415142198452089c1cc92cd1269035e428872d0e52207414080db01ae089c1119017045242ac112906d043242fc73d862d0c2600e43fe88030f7e204c15393908733494c4a9892b12761e4c1118d8706220e6442a8325066624c4487894f040e4f642b18946a42f0c441ea838b064a0ccc498890f129e1b8490b8279116124ae49d8229044e24ac1b2835302f62462196c229044a0cb48fa492b925624ea9a1c6d929c9475e36f88b08d731ae48eb8366a4a70cbc6c3c22304520b7a194c229044a0ca44bec309060e1dbc496c1df075524361099342921744d411482230662555c16e43d5925a0a5c48583d5096a0a6448642f18452089409f82f112620c9418343d587aa0a644be4d8586820bc41799252931716cc4a349878aba51424c2c7a30d55242e49683d5099612cc4854925930a24942d18920930b16a42d9897e92570d8449a49279256249c4c58d87130924ae3ce94231256261c0b78d84a84724646c3894aa83724641af8934a5a3082caaa43d581de1a641ea489191224b42a0ccf792aad4fb60c393eca823110c9c153f986464f329c0c1fd1b4616e44249381115205749a54feb8eee1dbc1b68feb06ad4f660a087eb106a058c8e5812527b14fd62978df6a5af0d5c1a986671755423e2aa92d6a087026c98f4ec18bca31c25e6c4cb097e26c2480d08f12022f34821440b880a10542054bb7976e3a7435c8ee68817108c2058ec0a7db08a4113874106b54f162cf85990e6a174a9dfd40f2475357e67681c6876b081c9e28cc8803b0ed400e43c58c360f1200ecd5f00390ede37383b6a75b1e9c38c539d8ae21c729cdc7a10e314dbe8f18fca907b20f440353638f521e9c15153518dde0c329a5c7910bb94d161b78c3e85ef08243cb86e102820bda31ac03b0c694c9637093248e1f1b8418a870ea67b08145325325862e537a6f7c727041e37ba2b5c7950c8e15aa1cdc79906320e6a4a8c9510ae50ede2688146876b0ed41db842c9dab3b2476a84071ddd4c1e2049164a5ef1e5c66152e9a5d2444296bc14319914b4e10494e6a4fb)))) (q (q (ReplayFast.packedGroup 6 0x4bbc01f942e801301840f28009025a31440278ad918d9013e03080090d0a301c02741e5880633ac201806103da0c443b985d70f02256c63d406183da226c0048685009e079422f81f7245a554c6de8a87090601820fbc78103da0c443b9895c83cb1e040f683110ee61c6c0048685009e175c2ea8a750b92172c704922d031618740f2852319c64f9c006812e83cb1a14963804e80c337943a68cb0801307b418884d70ee6175c3c0800918323452004c4d718b207b4342804f03ee07942ec800902b201846538a8714fa342464780ff14da3432030c43700c1002626b8cc100c2135c62c81ed0c8a1a1402781250012323c54389891a0a117c40c87051a4107b626b8685009e1e140fb877303ca17640f6812d159e316464789fb1a0a329c53e80611a12343407f843a93f704b426b8acf191e316456886fd00c20024690841f13f614645f74ad1a55a07b2567cad1007207b40308645255a2b3c6754ad1825a1a140278c5115a231b4603ca7d0e9a31d2568cad1025a314460388f39a1e23ca568c12d15a1301e28c8c86959f100c37e933a93131a1402785d518bd10de6828611083e33cc68893111a42305467d412d825a1a140278a8709ae262463a8db71a1a106430f80610c8a10dca3095530f62201c2619476825b1a1402785d50bb204b24c4c685009e2a1c03084d713123164682803b0832118430883c310be473426b8c590c8a280a4c4c98908c255ea4c4c64518da1a8ea30880703e7473450141ed83da07cc3518dbd18f6135c68a80390d0a013c2ea85d913122b3c65880f70e9a37942418457010250c2567c1f30d4636f43428a87009d2626342804f08f22a1c65846a3a45a31ec26b8d15077a187c21583db189a3664aa980f70d4632c23bdc807239a52920f9c4d71a2a31ec91681f300c11a8e2ea85d9180d07ce2ec8645086e518430987b1100e03cc8e6864d0d3a275a0f6c1ed066626220f6c1f703e61dcc2eb81e503da1e043bd840319d61a8c4adc71f14b51dee0f281f31836319c26b8cff03ee07b43bd895b18621a8a3bdcacf08d6201c3bd4acf80722b3c6ab8c229837135c67f8c6703ee07cc2eb81e503da306c35185730dfa00e4342804f00c200243228c9d26762a1c20f8d8898371dcc2eb87810a92306638f8a74982b186c6b746b98c364ae2291c15f0d71136e35882eb1bae20446e544d784ae175c60a85230ae629d467186b91c1231ec01b80610c1e135c8f38a7b1ba6141426d8df0982b1e0412b87730e31304e6a9860896ab1abc10f4b47810209ba56cc47f2aa52b460048c50959f00e4a54496b998a23c24aec71b1311218e905885d104e041c3588dd70c36482c4b58863062e376a35cc1f703e607940f6895c86730ce435c43c18212011409a927707812a1630e8a8493f71abc35889fb1a2128de117880b101222e491b8a078daa17a493149fba62233ea4b5d20b008a25aa4c4c5d714e925763518c7b02b2338a4adc15b02ba319a342c6850b424b82342c68512ba256c56c495d8b4617542d985b115b9256e34285d50b72390a4a4c4b5178d1deea3080608d0b1a143bd85d506fe24ea342c5d512922d1a06dc68501b525262d389491699254e5a685a7168d24ee2d885a316a91dee3bd85a103da24ec9f485d912a6168c2d38c2b096a28024a9c5d50bb2252c25a8988929f16c4612494b93f616c4503477b8b421dec3b9875c927724ec4a484770baa250a4a4c5a10ef61dcc9cb49459836168c60a4943928616c42d18c1c927f24fc56985a715a1250e60c85a7182524fe2d485b9183924ee23b85d5125b24b42d991e8925b2b442d18ace92531f4439c443780ba017c21b49238d8a182248fc015297124762ae92c48dcf0f4c1e880150bda0ff20a3c6e7028d241e1918feb13860c2c3b6892c8ea31e848fe438586623912178c2f1146a15a45ba42f18aba157c51b42a78d6218543a5865d0daa23648ec882713e508660ac8dbe83a3121c6ba401b81ae006c1bd83d5128a09d49ae82a28037006c4a94173888605ca00dc01b120d05ce2e184908037006c14e82188037006c2d8894680370a9c4a18945070a006c2e193852476251200dc93b1296082c3c980d706ba0e7442988d310a2210c42b868d07aa034c1c582250e4a1d441b984c7003654e448e817303a2253c1a281db05e24adc3838703242e421248ec0d706ba257495b85530a924efc4ad401b805a008c014801b127d0e164a2868d01ae0d741c2891d256e131c2a4891f2a724efc494855312450e1606b874307024fb410683d501a60d7401680230052006c49d894b256e131c2a48385127e4efc4a449438982250a7cbc7352615381e1d082a2928b251425a89069b0f34648e48d289b0b447c8ad4cf780de33da6b6c7a506fa25da69cc0ed006134de1069532847b187411e8dca997b12144bcc9790bde4692650c7350eb12e8e04b94f691631c942d388b111464d2a448c21b1a6d194e05d80fe8ca3194c2ef86508e7300dc5d146378c6e4d321dbc891076d007600e8738830b00740c2410b803a042a5ecc01d269129fe00e93468dd7007437546b5803a1ad24c5c01d264525ee00e94b692b3007453f4957803a2f624aac01d2a11253600e9512926b007465e4931803a34e2495c01d27c1245600e93a490d300744344697803a1a5a489c01d2591) (q (ReplayFast.packedGroup 6 0x6b41a48380a78300e49fe528985a24a229decc59070121de23c8876a76711742c78492a74b028c0c2845c9cb3109472c5397881a103c7314219806e08629c2c4192ab1499e20c9266a6df0304018535fa6ba17329a6c65f26994d761c082c924694d36049849729362812933c05d14a921de24b854110ee13325c8c2cf246928ee5c88a5f14760c5452446bd8d7a0b925c8d48f06260c645c851c1a4ce000251ed43b172628f45254b939726504a71bc15d02be38da8add1c122b54d26a7c8380a30302848c0534782b214649a1c5171d914cb60ac8ef10a2a3b32991c66b0c114b369668380a62b41148054ba380922e8a988c2b707014c2e04c931528294bee16482d702454b9637c894c9b4b369490f52e1a8d633c2964c77725914b7e08386b111f2204457244dd9c763aac5db8ea71d4a3abc47c857d09ba23621a6c34d13114b36164835a8c7b18f438c86ef04a12f6605c8bd8a53b199c94e52c98cd61bda91ac74124694b1e2478493089217320c1c2cf06b6060c0bf8956a573190430452ad927e033a954c67d254b02641b9826a9f6f007c7db529d869e09b2944c35b070149de22391c6a4e714d42b94c5198a2127c0fc5257866a1baa929cf870e0a3e22195c7a90655490600483fea47b08440e448e58dc223923aac7530ea90d2e3bb834b06150c9e1938718a45b03441c052259ba607e290bd217085948762fc929ea42f10cc2b6951ea4271bbc193939aa4171524a8651fd8a2a2eba8f9cbaf0a324af26e1cdc30dea18228f4c5191f11476ea128578a3af0fbc32051d589822ef625a8bbc97af012c7004a018b4616c45eb494b9296168c2d38a00932308244c851cf89ae22f28e4cdcf0cd50b16162835b0e7e18228e2c4b313dd47069448e1702ba38aa553c01d154d46fe28185191f05461e44d91778e364a7a782ceff1e1a140478247558eaa175a8add2891c3d454e7aa87031eb12e4e5c9831716fd450e0de8216a23f071433e5109a73e36b2855d0ab0a2a145c88d50aba22e146489c50778a263f3a836c5190a2e45ba822c50f0a22142c8bb4fe58c6e0ff2720ce411fda392c2048ff29c833f9420f84071c813f9671f84131fc91bde37b86f30c11408e00e9001830a16727f5c53525b927d64f189f49fcf19942eb49f5898227d27dcc6fb0bad3ede01381529ed3411c7ce851520bd0d361a681f88e271c4c38a85d690671a4c34b883304e136ce6d98d8f82be363a628c06f18a137666ec8f6922b21c1c8a84f698e0a1c2c8a94f298e0a450a09ad2df02693a0e62a88be9c873a0c7218ebc9d07390c20791469c8710342128eb29c131e9c375c6eb0e3137c67c394ed1ed137968e38d9119ad376e09c892a9bb3443c886870322112256382860f1129374e21685370865372e2169587086537061ac873f182536fe7db8159216136f66908777273536de04c92d704d536d604b80c687833bec7a68f5319120f02671cce31ec136ce71e815d1d71363e0ac8fdc9b133a7caa391089adf3a0c0ac8fb89aaf025ca574d2d847609fc0fc890b10d134863d087589a2b0994609c0d70472304a37fc61708e61bfc46a4d1183d207840e54d0f8eee1db438c4d0d9a1a395c212904a9a1b105c20c8e629a1306ec0d781f899ff00ec02e8cfe99f7026467d93789a0b104c9fe4cff80f238543e485df243933ee04c8685036601b43b94cf9a06e125c81a4cf78a421ee2675c6111a59339602e862d28b1338e3828f62998300ec03c87c908c24dba2c1c93f019514a608a80308a4f03f407d81f883af229c4518893112e149c294876703ae160a658c6190c1a3c7a654c7330ead2c8e5919488994f4cb41714b97898a2e5a64ec03d0fce1f746ec4c7582ba31d25e5c11902a52096412822c97332f2c1898b98972f12c45cb4b23867a12d45914c8f8692062226ed1e3110a516c00884dc961700fc654803f1615321e05d803090d7196c69741d38cb6074a2cac59510d531ee3a785e098eb0bac8e74c6d803a1672633cf970311317e044804e98b3060c0bf803098a314f49af4b9386260c645c947b38f6653c2626c92b01fd30c67138d4a920f0adc1b68906985710a49fa4c258c3e501a611c0eb052530761428580983701b403481f89823017c2098c109833183c8e24c1182b200dc03d4c078c364b923e0c5190f8249dc1e24bef835207e25d7cbaf17de40042898fe697df13ec27e8fee975f556c8054ad18e6e0dc43ad4acf8d1a471c2529486950f135c26c4a7d814207e2195c6ef06551d9639383630ec929b65958b210ce22cba4a6c3251299115e22c84570cca166a38fc6ed0ada1c7a518ca3114da057c0ad8f9094db394c0ae8e3294633ca472f49fb8c3208ba004c00919ed18de004863693ef00246da45918012164226fc00909bd27c60048bae93d700245184989801233e24aec0091b81256e0049560927f0024a82489b8012363a434c00920891eee0048db28f670024672478980121eca35ec0090d791e1600491868f0300249d94773801221a238dc00927811a1600491f28c8b002495445d98012476a2ebc0090f1107e600481f88bab12949b0457f801233dc1fe45238022001405844d7a77a24fa21dc5e5087d10de2f485e7087e002c1f241f78d4e49120f6c3190afd079604487ba825b27dc60884b513d50186a1789f0809f) (ReplayFast.packedGroup 6 0x27345de55af93b212d45f54c6f8c3231baad6c65d1b89462e231847723154eae9d58230a9df425ca774c3b88e630eaad5c1df021553be88a9553205d20f6a778eec86430c8441e8230ab5307040664d319b2234c29c5c65d1a5d4a06940938a84cf099c14953d7a7ae28baad3c45f01955656aca89bc8b2b16540fc4c878182321a2ebc5d71f8a144488d55a5a39a568e3538650ab4306fc066559fa8d64b72698d19907f234c431d830cab3b1a64ace54c9a9923bac20b8ec6a993109420c917095073aa48999115083e532484091331eaa2a0c88a559d81de0a4aacdc049060a04e405e8030ab33150c53a552f802a54ba94ec6f70611324601d80451c75175e286850f1fa50c16a638629022604442939378851f0e9c1d2929d19224d9414785d7060a0d32acbc099019d1f8e16783088daf0f2c06080548da3026c24545e38dae178c36841318fc604c2acac4b51681454e8a98f5aab270fa453a5591888a122aac7c0992b1b0a24a7f558b926a0902ac3c7491d5555ee3d58c3ea8ff1ea461f52c7842a1ea41d54add926a128255dcabb0b6616c456e45078a0e356a8b6d2c727653dae26c8bb4958f2ed45fe8365158d2b562398ad4939b130425589cc95ab11dc23c8f6a92eb2b544ba4cad8c2618b46564dfd8d2e0a4a4a4c949139d27e68b684b3099627e2225c44b00612c165828b3b1bfa51faab6d1df01b95586353904a9ecf13dc7b3555b969a2c541b28a98aaab0fac2228608aa9b12d45894d3b83ce34ea0dec4a525b906c60de81b103f1551e2588b3e938b265c26589c4aa67035c0df9556858b05fc162552d8f061dd438b54fd837206b40fc52c98efe4b2292ccc6b0ae545b650584b5186945a62558b3e82330464a7e5019a3ae1cca7f3c68b0c8137fe2248188975f45a45d7851722d90b566a885ff05a916562ca8c7e99bf496466f8dfe94df29342598a508cc319847f34a57a032295c2588a6e981f24d4ab347db8a2e1f6a4f4c58709d9278e4f189e9096a303a5efd0c717bd265e4cf84b3132d544ea8989b4aa4b4e7c22c5507aa4a160277fc0471dfd337e92c8cdf0a2a468aa46c7a10dd528ae5158b0e8b1b541c2c685d690c71464431435186a252341635525a73e19e2988c2e726220b8a566c5b30b622b32a17c041285d3bfe01f80431dfd547e3bc80d125995386a708b4caa2b0dcc10b4bcd979a2cdaa89c4cb1691536e21c957f1a99059e3cb8166a4331d2c90c54b7926a129a9f5c779094d37fe8bc851722e92cf64da84b5167934ee0ef81c699f734ec67d41f78c1a07da380c4110e010866282821885ef0c5c17b478d8f1a37fa706c47f1c19042e06b810a8a9b081c2a653c188264f02836c51120d91f0602287c09a33186468c470f8f321c3a329c0e10ca52ade39d8ab6a61f0134987521b8406486a568c7a515a124763cb891ca7ab011c9ea53dd853e006a9b8c587090617bc22d80270be213c2322c23b0c894c5601d93709bff0c5c6ff4e0d8cba38322a6c54d27b90e6e2b1839a93e30e444f841ed8ab207b248ad4db1229298e25a8a62977b2ef44e5516fa96e2c72822d3eb01e13fa607881f88a0f141c98a4c0d981a12d44f24d5b9fd241146ad4fe9a2de45cc28b8fe8aa0b11dca8252bd853e006c95e53158a1a4c52a86c47722dd4ece9d9848eaa130c2ca6d890aa2db13fc8fe916c9317536c4c5550588e6445aa7ec11d03f12ade15f835489a7134c99f92469257035c4954aad955a2ada9dac2bd06a532863af8ca10b954c8e4848542a57b244c9914c5f88de317a5e2cad311792ade5d08ab706c62f120a5c02d029545a695e91f322d22eba569d3b515a553e6484852f00e531fe38d84de95a731fc2d885b315a553de18c8b409b87370c2eb4df39be62c7250fca1f144153b65108a33288a283a3aec7a30eb952460249490a9cf4f2ca6f54e5817202fc01854df917a51daa53d4a7144153565888b3b288a2a52a68c14f17b1516606b945905cd52e64848526a96f2a841b28b5a91db0d7c47654af8ef21d7250fca3306c2287aa55c139027600c2a54c7990f262d6aa53ca3306ca283a593c211018603fa515cb2f06ca2a4a2a8cb270aa2159c51554a39d7210948a854a1809a12246ab549b88e611e47ae4b27944615545935497879210b2a4ac97b0619523e86b866a877f185c1df8676a9174ef42934061807e01829deca7f2779191613f8644a91306b4293547f944a2cec58893a71665349e355923b1a4d51f6676849128f716041ad5477963a288458f947d16294f7ea4593dea8e3183c67254659d62440c0ac8fd4a8b304ec6ed545187de0fc48114185830a1662053c1e7014e242aa27ca7f13d5511e8828e9f205241bc886543f8b722b1aa1dc0c3247b33b491e4a778c2229dc32441658282059256bc5d9027924b656b892ca4171524218920a92f725eca9e54379ba615caa18c573086550be0228ef48deb1bd432051d78dea475aa12c5cd0925506e306941aa8471e8c35587790eb1506e31691c0a51306fc94454198eea1e1c3554add8b462b72945c62d2516055aa09c61319c9305e60b842508324462a03c03719c921c63b788708dff106437f4c179d42105c75644e389c6305a844cf9921114ff62fb8400a7db0e0415b835a90e721cc50253e988c63dea9e0c61327814f862ec94c6a7b3))) (q (ReplayFast.packedGroup 6 0x46fa8d6ccef235a2f928f6c11912b947a63b88640a37f0fcc37a4415884610542108ecaa0bb06dc0d581f8a033105c20c8ede9c0b03dc62b4b7d832a3e2a55aca49156a2ee47028b7c90c31de480c47118e224174430506781ee3c4a826d34120cd2186430904ca0cf45ac27e91788e23419c3889048a27f468c8ba8501232d3b1681e9553227d116e314845a9d2b3a5476284fd1d99311e2658c46a30305f42cc505d8a2613ec82e46bda69e1af240bc81700c9370e3bb877f0f06370a618cc31287945b65a18b1306c22c1a8b0c23b04fe06ec0d78c1b2169450e066813b0366160a85ac1bb035e27da1dfc3bf0ced404623d84811c4525064a092d51ffe14047f64ed99db240448b0841322f11d7605e875c9e0b3c148df90b51edd2b1625a8ac4a2570174316912aa23f1c1c3858f8e9a5736746958608831f0bac0c750b1808a00ec71e47338e661d62857c00903f2027401850ab85322eaa83bc38105a248d2835c5b309b129f604e8a7ca08b1784768d20f13f5315662a88089be700647684df1a46a36b62c093209a4f1c14307821899e72c445128a9516762ccca718b38997337c465c8e2f0836388a65cc41d084e3db2630c8d718c12f462778c8897372e6c1898bd0966306c42e94ab79466533c58f498193022632541cb1106262bc2051c0a314c7470ca9c4981a92626b249ed4c3144524e64d184b5152d0fd60a783f4926f08349a548d78cba367a3f1c47f1d911a1672385191dd918de8f48f0684ef09dc46b45fb83824c7a1fac0ed07e9163e8558fc520ee3f4a051c0a30af217ec051858f053a48822fdd1ed2991163e05191ed0d3a163c2bc8a828b1f028c8f6858f0af248522c7c0a323da09640258579053e1a747549081222a44cc342803b0c5a026cad38cea89bb19746fd445188e654321dfd2390785029e0f780a687330fb42288956857726b44de8319131907ee0ac8cf2814707ec14e80a308660a7c49e41fb814607ec8c140a3885a10cc05185fb0575060e0c1838085770a7c34140a3885a10cc2fd829908660a7415d829f03f6124c8a18399085a4d54a0c898104b21e8c05185731ba60fc482281b08147123c9a480a322d90e66438829d057607ec1cc83bf091e0f0614c8580877f28f43f18258873310b421985fb28320a7415d81fb23da0a7c1df8679053209641cc87a30c6e062c33c842d0866100c1b982cf05b609ac136801f013a17dc20085211ba614bc0d88c8909ba163c1e046378ba624e41c04399a8320a7c35583992a2a4d922c7c0f713c90efe2198493091e450c2c08dad0b1e0a1c49b43998d561a248c083991ba642ba15dc1fb053e10cc438842d053a0a6412c863705760efc2fd8a631a4e24f665c893c94c7460c341cb31096a26c21dfc2bb085a10cc201829f08be124c2b985c72332374c1f883e9208a24442d0935527620964a0c91ed053e006c34e8a63143e08dc53f81f9036e0efc34184d92a991a0e4d489bd264a26fa15dc42d086617ec21991ed05761e8c3418ab71be6174c56a4df3947a32e68cc8572956f460ca6a4683853e085c2168871283210cc8f684930b421a0c55b8009208a24da55bc1e7150f0c344884683853e13642c6cb13096a26b215dc29f042e0964438941923da1aac344868313020aec56a8f6519721634857809f24490aee14f801b147a08e418482bb122526063558689091e260405193b2930310b4a0c829f215e00246e9904503f11a0e3558a1123064d9c14f801b0d3a53546f9823909261e5c48985a1156e1a0a31bc25905320a742168871086607ec2c08f65091e260431b8d270bf62a1a693ca3d19ce0c24186823705a656aa543c7a30b02123c7b28b05235e0b4c8f6829f039e168426c89cc930310b421985fb03f60a642c0848f1eca0a74216887123da2a1c51e919919ce00ac4c08400950f0a642c08259053e18dc3d18b050ba624e697f8a87139918de14c935528321aac31b86892b1a4d940508c12926f50dc0fc41fb853e096402581fb24560a74a98829928324d5421689371272002449f81f913ee032c24f848a927350dc2194937853e54c4025922b085a00240e2911f2a964a6c0138dd302a624dc4c293ec83f707ec14e8433127215cc14f9199172b28f449ec4c1131d24e621981fb0ae610b4a0c843304b2012c14e8299053e006c8cc8dd307e214bc1f4898f2b364a6c53f89f703762ebc4a484b527520c545ca41fb83f650c2487c7770c811d760048030877f1d7432e83bf22323a8483e860d0c5a19dc9948a028ebb42ec858875d20d51a0e26c85dd15222c7c4d68939160224f4341475d992229e20fdc259053a0a640fd4685a2663aa48409115224a00ec316846919d507ee8cc804b23da0a7c00d843328324d542168dd307e214bc1f4929b14fe07ec4fb8bd72b6206ec9d8875d160907ee14f801b0096506494d8a7f26aa411405e8031121e1a1409181fb03760a949ab848b1a7a2ebc69389490f160e7c42a883514524ea426c91cb129612d45ca529b842e4a6a857c6ab085a002449b4ec187863b046754a639d3e440c7a58e0d215d2656531899484ef48e413b4c718c2e31c493551ed8a9247b42ad8d690dda1542ad8d1831876012ca8d529b927e552a8f6c5490865138e271855f0aba29a2895d29b0c9913d627a912a977b0b7c8f682e6939b) (q (ReplayFast.packedGroup 6 0x15a45e255cf84ae0b9419795cf247a0a7c1ae833306222f042ad8bc4ab9f0a7c993870d2a3f10545364455853e11548e7c0d12ace43324bcc6a719c9166e14f835088ab095c172835d065e0ccc18895cf085a10c42a4859b19da48f41c089792a0e1154a8f956692f30a7ca8e92ff239e4ac22cdc43105ca013491185272ba625e4ab385fd0ef2166c2998572aba75474ae8c29f2199573e172829f2b9e33b491e83512ace5474a83951eab9f4c9c14f8cd714d9531ea638e2498bf317c7c355cd953e16f45a455cb8dda322aa69d4d3163557262598b00ab8f02e45ec93fd92125462559c0e301ca4ff455955c5806e51c2a90c5732a4215e2ae1c29f27ad49ce29991768ea71d4c3aa871324e50cee19d8b1eab8318b4123517f88f2387237dc5390c761aec37d4f039e06193a495c1c31256417282cd17f1dc6465c8379058ab7f136458d4ffd94ea3ff2adec29f14d956ee3539060a6d7418480986a728e13d9e13f8c851b32347a692cd251ecd317e8308c5f231941a6353936b0c3241a2adcc619185d56de26c92b0a6d73e3c86d936b20d156d6044945aab67139c9e24c798cba31e2ad8c4ef05c531ae635921eab5716cc2d88aa2aa9b2c4486588bca52f18343538e831949455e0388258a1cb22bc16f48e5964a2bbc5878b2d152623945974ff18a0a13f47cf90091c9241bc7f8508ba21643948459157112a4552625cc4b256e4a5c55c5107a20e443c2809102a9ff08940388030a9f30a5c9d95145a28a4554aa6903ca98f2a7c96d8b1aa83b358c89f460197662864100860107394dbe492936f12592f3e5e384b3179d505ea0e8d9aa7c7386c70e88951c612c065898a9706be2c1a55ecabd1601370e39a94169593370c2a34ac3959212fc56153c78c2e183430a9178a7434a64000535d88f650d25a8cb511d36105c7474b51884a10648754afd95fa1b945a8532d853e4cb29adc26b04da007c9fe53478c364f1a996d24f06a143de87b8f6d08f63e2a87bc48108fe45d286ac2970b0142266fb82588d9b183c3664c2f8c1a1854834473da1aa453c87b905f23260ce632e83388b2f3ae481d94a3211109c69f1929104e21cf42cb4beda5ee2fb426284b1185d1f6e30a87daa5274e845ab4455a59a4d7422a46cd8e061b328b4c4631f95433686684bf22d102860fc8119014116668a5903f18be3d82187c20f0b310bfe00d890b05fe0c3a92bc4d91395303658c8b1f261a2a42487c4d915d91d663ac890f0e6500ce01989be97872d2ca6f46258c4a10025bfc0cd0376160a580cb1715da2c641db8b00929f169c4a749ef95da288458e878d163d26464f78c0c834313645258bc3041206822ccc20d1321068626c911116fe0684525445788ae1662578ca2516762bc459c9325166547f64d589ad137e37bc4de51f3812a03c28f4cdf3298d173e9ae85ce949b0054010959c92c3258452646458c8a094289fc429094544863b791e893df12ac26089eea09b413489f4fb98ef21672623c7d1001a01ea5ccc5a30b62311a5c0c05117f120ce11388328f671ecc48f4a3797022e622c9c74b146d141e2a4850686a3431c2c940a181420d42162cfb9224100b601682c49f7316847dc41f788f207da17bc55d05ed153618c854ca37f03b49ad4179817a05e2331c36f2525099e34a91be81cf039c13342918cc60a42294c2290a51097612e801aa38b0054a7c4de588063792660c41919811f2e30787caa24f4d1c9964dc18f52495a193c6ef064d20ce41994fe9a5b08946964d159a2a370251bc615146d1d462e0875094ab106452a416586260592890c3bd23e531463c18c509f730ef48fe4c6d8f5a3ee23dbc7b709964712624d59d24ed2b8663685f1254d2b6e6248ae10b4e2b6a841d127224242e49a69082ab4f3eac4ba8d9917052e0618c8b80ab3b0fb45344dcda8ba3732acdc92f0a8d55368378eba904b00fc4125531931e132c5214ce399c63d2aa8aca7f039954361248c22a9ab0954ace82a2a99f560c2b94c498b7216a4624511ba366446aa64d21f0ae53ca626589a2979b3ca48a049d1979a130425f89ba934326844e854c384920a8a148c291290d524e1249198a89f1c1460c4dc38ede370a93ac24d029a09ea74ace9524e9512e7578ea10a023a9a4acc6f712b14ece2168cf104b13dfe7838f890a0a3dfa8a4d14929451af635e82c6a29310842118ebca17b45148a490bd269a422a9d4c3eb0d2a12829d2d1c709461a541ff40c99a2203229abcd39269f24d48e3534188ca4d328d5ccef23554ca6801919f0a0a464a636d20d02fa31b27f4cd91094a3fa22cac5330a62165298fc1e9094e4e92505c4bf0982282a534cd39094d15962b2856714d12ad655a8bb4a5ab18a45bd9322a4ef00c469c9276a15f02848574e91a89608ba1d1c3a30f59101e2038e90a47348e420b84191de54a6e04e806b80d603c28d6c13b12124172098c13100f5042e109810aa35746b425f91aa9c6704eca274bdf859a55fa0dec1bd08592ac601d80451c65164e5ef84bf0b252ab65588aac9fd337dc9008cf098db4a9c90685f918d90bfe60d82ff1fd127d629792dc93c727d44f141c783d207840e34415882a532291ccecd084a45e2912cc0909662fca45ac68111692ac625f8ab098971e5c3c8879b189534e60748d38a42b01a4253520f926a) (ReplayFast.packedGroup 6 0xc9412b829f0a7a0a5c3d681a10422135c07d811929ca01bc218800907da05ec35e406f80de164226bc2111abd01be108822901f647dc08c85f129ca0b1c3c0814f00de296c67e41a18622095c1928333065e00b4164853d053e180421884330342135c301c4e3097e4b2a26bc5d306660c945698f8508f22bc20d0c5d301fa52d40268d63255a079c5e2853b278a135c5a5918b0341180612b802d059214f419982550ab60a7c19780f30b2e166c51545cf845203ec05f80b91a1204649918bc48b6f45bc2b194a68b231054ade453d805a0b2419982550a7a08446af8211045203ec05f811929ca15e42b983f12b8d14f612b832506660cbc016854905920c4429e859112e62b4c2bc842915aa06822cdc4b92b9d164614f854905920a941978333064a0c44079897315a645140d084d92ab612fc3598a5105ee2e1229ec333065e1524188829f01f614f456985790ae60fa4adb453d853e152419783110a7a56f4216941d15a656da29ec29f19ae358ca8e90c682a70a7c2db8b568297423475e8d99207d00b61978333064a095c18882e506ba09540a9802d06fe0dd4068859b029614f45a58433079610c41ed840319da54f48d3837f142203441ba845f06ba0c44079859109060d3422a822d092a360c1f6872b101a220c266879b0b9e133c3008397157a2c52300c85510ae224c4548afd2a6a2d149628a9a8b9f4bec30092768b2303441ba837f0482164229ecced05ca0dd41bf835d0ab60a7c22a8d830a7a131458d8a9f25b62d2229ed50f0b9d052e0a58433090a2d2c29e4601924a4ca44a3414b88be03cc2ad814b0a7f492c20a8226829702a414f84850912206c95d8241029614fc7cb87690f1605a450c8a570c0204ac3f684c50962309a0a5c81b0be209042ad8a11053e370c0a5459b805a095c19783330af215cc068872b0a920b941ba837f0b230d7422a414b94322ecc5f8814b072d14f61208455853e570c71294c704f312cc5838b1322ce2a5a0a5c85711522fb2016c15304aa0a5c12b82e506ba0cbc1998325062209e4016859b08be03cc0a5924b086610542ad8227844e554c8488d991d8d089e82390132556397a0a5c2e5070254f414f87ad08aa29d40a5855b26be17341e5843107e2089c6f884e709ca00c413494b0829729d4a9e849128fa19943bb87790a8a150c2ad85910792052a22ac38106ba0c4429e947d0e82539a1a7c51114f50d36831936b1cbd0186030800b0112535c76e402d818600b421984150ab62392016c2e501860e0406080bb01fa03ec1ae848509124bfc1a7855b14ea294c21883c907de0fc41a680a9053e00b49b7892700610d3e172848901860e0424292ff06ba0c44a73427982a6095414b825705ca0cbc19984552a7a33b41a780552a4215e42b992fb085a0fa43348211189a194c30182788cd30e046f894248b9f22f4587434f85ca0d74188834f0b3748f42d08bc2869f33b42a482e506ba0c441c0834f246a1d042c0859d0a7b1684a6f44df900e4734918434f85ca0e04a9e829f0f5a17342bc8573079210a4a3e87770ef20d3c2a391d7005a137a22ac15304aa0a5c12b82e5065e0ccc06183810a7a1154a908df088ab095c199832f04aa054c29e80c3018202a417285cd2a4215e42b98baf085a374c22a83f1291514f617280c30702030405d80fb015215241ae829f090a122497f85790ae610a4a0e853d0a4e54640b4817f26de312a29ec29f01e6079c4848533044e249422a835b20b21c8c4938ff1122e36ec4b2434d844e24241a64455930625fc490852512bd054e12b82e506ba0cbc1998325062211540a985cf082a10ccade837f06ea03443aa859b0ab614f22cdc415086656f43aa80fd296a166cab394cd048219a4628459b8866166a2e7c25702a6115417285cf01a21d542f587530859173e2a4825708aa1684172835d065e0c4414f87b50ba64da445e92b082a7115414b825705ca0d741978333064a0c443c285cf06fe0dd4068875502a614f437d95672b26156a37dc5a1053e2b0a29ec5a1053e4334aa695670df614f41f48ffd08f23dfa29ec8bd1781054e14f80fb2a8653c4a5a892d238e054c29e843106a1173e2d082e506ba0c4414f85cf0ba64da45614cfd853e3b4c53645cf809a071498585ce8f0b115412b829f0e1a10a48e78784925b01346ab85268f0b0b9414f85d3038a4da486645b7853e2d2458d8afb145e2d6437082070d9633f222ac257065e0ccc18884550f0a16dc4968433053e49ea496c2e506fe03441ba835d125a3da42149511053e29d41f48ac29ed30a7c94990cd07d211dc6b0c29f166e289458881ed166924b61ae829f01f601346b1922324fe471c4968ac39ac228522dbcf690f0a095c172837506fe0cbc1998311053e1c342ad9511097712ec2db8ac28977573c25d95ccab9f131459b55119f0a11e4aa645b78b6e2c827b4c25705ca1e141bf832f06ba0ccc188829f264e1c3420a855b17822b0c45e95111ab63da42de95528f0b115412b82e5065e0ccc19295cf0f0a48f41ae831115a62f0a6b0cc331ac24ac23c2c29f0f0a10cc93dc57307d243325e2c06f02a51e1607e80fb05ca0c4402692230a4e01341728429244600248f085f506ba0a7c5e280b917b21e1453a8af108ee12fc994927a978b0a7ca5a8d6302a64bf450a92b11866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43fc3a7897306be2c7a524c65d0d3a43b430b91010cee233c432899d1d390cfe6c0802508e20cfc87f4a2b81ee263a50cc403115d284e30b847308320efa507ccaf21d9268e9778d2f100e1794a2f4983890a47da3acc29f0eb125fe32e865b21a125ce3a7875f161925962a4958514e9257e7c8902b0a0640b24a3c90b177924e62398c709257156ca9149278c324eaa125c24b05452496151828b85160962490c2230546094c6fe4919a4e607e248bcd0f0ead243e06b94d1236d240601f8c5d04692396746874b1d39173e2e79226910736fc73e47ff8f0607c4007952d2b311c963538417077d1b961d98b548b131094947454b82de4b3a246cc41252a28aa19fc1c127c1089e2c48c7e83af075c54f854b1e51075e14f822712320cfc472890f12722a541e581d726b249dc6f9848c826b1ac408381348a970cfc54c829f153e089c47284b3152a2a5c0eb80e50b4646ec54e4227941e152c1138a9e8a970a7c3468938844f132c4d1829f153e089c25988e5152e2a54072829b152213445508569063207b426c8a9b07d2551448044d18f0e00b48e1433f9526089c26387fe83af239454a833f08862a742a5890f153e1e6c26589a32ace1cac50783db153608242aa85dd03ae134454c454b91ca2a542218a9d088a24641e58483090a2a6462480210a9610a42539567273e4c7ca4389a309962a7ca9c898524762a8455187ab0e4a2a4469b8def06ba4ed4547454b9532283c2af8f851dd2467407b86a711050cfe12084a113460f6c10684c709962a4c54f83e9121e2a6c2148a99130a152c551934b114e224c3728a8d141e4f4419f8aa0921f0a7c4d184c7141e2a4c14f8939085a0fa454d829f12721a3414e8a91134654e455088ab915601fa246c5a10d1a24644808443091a4e0c9d483c90039240654e85a31531239625f84c111072a7c3ffc29f13451fb62b4820925d2058a3dac65d04c11eb67b7874b1eb91e1677f942e8f0349b46c547598eb22c6a3b4c61d1d211d6614f875397fe2bea398c29f14ae2ecc1898b9717151c8e3b894ae8df714549ae46bd84a6028a359c537178919a616b8bde8ccb33c490a82508c072cac26589ae826300dc09845cf8ffe34947b7456b8ad62bfa0ffd4ff0a6e42ba0cfc1ff0156067a2dbcb1309662c6a2cbc5c70ebd00b6199802c88ab1dbc56f43518f2e16da0b3c0c3060900b614d802d0b9e54f467686030b9e09bc01682d719da0b341928297024a0c4431481671a260d4c5a5859701a21d7c1a880e5238e559c1f4848328610d4614f8e252b860d4422a459794222d2c17b955b2b5613644f7416784de173c016825705ae09542bc859701a2059c3af460385ae07322e7c26f01860c14016459781e6156c2cb853d14551716ae48ece86a309e4767426f8b9e00b416b953d19da07342e7802d05ae0cbc188826f0b42174c9b383510b8a15e2137c629052e33b419782cd05ae0c4414f875f19e62b5497985ef04de0d4c5a58aad05ed073610881cd027204ec49545998b36166459045cf805a173c06b8049174603ec07e85270bb2180c05c94e503822424004875f0ae629d42188cfc8c0753ac016460194260d9452445cf85ae00b22e2c29f219a1cac53a86008b6f1e6c5ab453f8a922d2cae58d84844f089c549434d8d4e3f82113c4c5153d052e0aa8d34823b36dc0bd941480df12243af406181324d82016c311064a0ccc197802d059201bc03084d70ebe047426b875f0b8a352c2d082270b8a352c0618211264e10c45d485ce823b02e405f8229066606bca5c857280c301bc0168257023a54f406882c904520ccc3af814b06a2117c2e08d4b02ce100c21983c909060904030866514e9018612a91a7053e03cc62f8e25069a01847bf416788be0954199831101e6156c0b384830a7d059e2ad829f01e6317c1208a5721322fc450c8e25084a059a1a8c32f06660c441a885b7053e180a332d09f1aee1cca2dbc75f0b4254f4ae880e525f218021a8c29f0b3616dc590414b85921d7c12a953d01a208a4199829f01e6052c2e085790ae6352c201872b06a2492cad38e2486a310a41e485470ede1d620a5c54905921d7c2d080d1065e0ccc188870d029610b41a883e90c010d4614f95b6829715242d0829f0852559cadb411d80de00b4164832f06660c440a580c101761d7c2d085c10912352c08e822788661054480855b1ed5047611485790ae610b46e9811c82970cbc037814b01a200b41648333064a0c443af94b50e62089c2198d632942013412080cf01320d6437d90cb09562c02113c06f04ae052c068833304aa156c0798351249610542db822686a30a7c6b1824106a1180614f8601097e56fa300cd61167116de14f8599897e2caa0a5c06f01a20ccc2bc85730e565742037c02d059201bc0a581538186135a0a5c02d05920a941978333064a095c188814b04aa16640a9955a8b3303cc5a5859682a716dc0a9411d87e200c408e852685ef537ca3b95ab29c1052e12b86010e1a0a5c12a854900de00b416482a5065e0ccc19283110296556c0a9d4ed22de56ac17b890e8297100c2a4845f01e6054c0a586a70b021662300c70d04aa01bc0168229066603ec07e80bb0182046401885730b230fc49fe453d853e1314a69414ba0d21a9c30a814a83431d245fe406f805a0b24114832f0666) (ReplayFast.packedGroup 6 0x4b5c6db81c104720a8c05191dd115e46947089355080616742a2898f0d1e287c25a8a368d1f422c25a861f946e253c53945458d0642742a2910d252e44122a2cb4d23fa12d48b6414d829a0c1a29ec00f035206cc024801b027211840188c1b05b2028c0f882a308e3002489a957888c306cc00780bd127e30e42309135286e15e2230c2d903e20a8c05e8a4883e306a416982db05b201240f8801b0366003c35a81f9121211841ab81390062306c004829908e2470c149929109523732280c501223644e2280c53d225a140488b453da36613f48894533973a0c4c5e944718036003c0d481b3009207c435a81f9121215ca230cd0f0ae507c600d86b5013207c43bc846083e3026400d86b503e21186129829283e3026400f81b3001e06a400d86b503f20b4c16c877f0ee20a3434793cd061238cc11c85330d8a24820f5c1c10ebd003e0f581c1001e0b5c16d81f1249602a425e827319ba340440688651a0e53ac023878707220e3422f8487184a0f0c120941708061cc2007c0a903e2118425e941903d60704238853d04e614340078501011a09fc16f94030e1a03cc66e94eb080631dc22f95588a7b09cc05484bd0c3e500c07992391ecd11860f581c103e209cc13f80490a7a095c6cd8e13190a435c01284611bd914f6a15847103d607040f88273283209fc1c8838d0092140412b93fb2806435c0798cdd1b1a31dc6ef8d5d148601742598cc088e307ac05481f108e212f429e81f104e6186c0e09419071e0e3412b93fb280603cc2a28c8118d232ac632453d83e209cc13f82571b36384c4b58c8488e307c413984711b9210646424471815207c404682731ace07c4139943508be07c4139804703d6070497a880b117234cc54241eb815207c40468273283209fc0f58257280603cc2388c7d1c1e35e46c98e0b08322252238c27f0a7a1e0c6428e1308e200923c1c27f0c36144c2a28c631902105c44a4545920609fa29ec27f1b3631946cb85131a0507aea0c81eb280507d616b825883d71df43ba8757015207c425e8273008e187c0f5942b0efa0e349448231101a2194079838f03ea14f40618473160914f629e926a83eb09fc9338c6883e31ffc2a29533283209fc11d81f103ea1e0c02485790ae610a40398547022e2a6c5bd45459366003c3ff941903e21e0c024953314ea150c96a8545022e0fc454dd4e5280526ce007855b0fff0ccca0c827f04760964aa782d328561884a0182db04fe08ec3be87870f06012487292f3234a19ac0618b7b0ffe1b1421492b88d074f248878749221512ae34184c1095626ca54cd24701125082148c4a10522128a54bc28504b12a565e69102942b0a7c50a92b1063230ca549c21507552a463539030951f1a9c88c4a8d98b24a52537c29f14dd2a06304869701cd294e3578a8094571e846504a0f86664e6a4bfc1c106091356977880d0fba20148f1803f0cb602242209309016a15ec26a489d93b22f842578bea814f029c964830c91031464603487f8c5e37da3bdc87f10cd193ea728628882706540eb42e185460e8412c4087a2023a741709027010e41e431684250c26104c32684cd90fe2312209c6a72201097e44084cc825f11d407b9384815b002c44c4087a20202b414290ad04ea0b8481386131d3a09548718295052e09240978f49010e08d4402880723b2473412f85e5084a193c37e8a2a825f02b41428e9d04aa438c14b812f1f820b8444e82de825f0b84813803902b25364097880d03162194066845f133a43b4154897f0d4e367a1a1c61328c2104c3bd40ad86860b8412a82df21c6294c7a48087204e4404309818b06f202b474e80f3151a0a8a1a1ce9d14a63d2488082e1204e518440687d110ca095487182df151a0d0c079906f21e218bc6fb8a0f080643ec0af800086870d0c1514a0f85c2409c88086130c5e37dc2018429141d2a3688082e1204e518440391cd101a21945298f490c261a74a3a90fb01ee41bc8788425195e18bc6fb842921d90d0e1ae910105c2409ca308809246e20148ec8a531e92021c01f823b1b020db40eb828f215a11e432e8d191b3e1ed402792610d3e05b4393834326fe23aa529c2e114a6095416f412f85c2409c021861328c204bc406800d0fa2109403d4a5384aa0b84171889d837e360418240878112021c87a8c1d21591b0607b926524aa514a1afca1900f50b86880825721c63a741708f4908f2094c83c802521da00d430688af08060cfe07b897885c3094c1708a8d11390b8683c835f04ae0b8411c90e9053e03cc12b90e301fa03ec14d91011d3a1834316833f0d4e109450190ed238222ec086882b21fe1d7c0ab874f06262f6a1afc25706be294c7e0435f951e0d7c16d81c10ebe43fc11c8e9d0d824f7a547c0cd06be08e474e8a8d1f822274360d0e908be095c8718253220241e401290ed021a01bc87f874f0d810d7e1af8fc1151b095c529d0e31d3a00dc0ac8a528d7b095c35e4a5384a6440483c84250c5a01746bd4a5184ae292612989739872028a1afc04b04ae0b6c1af80cb019a56a45eb809b2af6477487f915d21ea11b4582435f85b643a402582570446360422f835f035206cc0e08139017a43fc018874f0012306c87880a3090a43d432d929722010d7e14e82db256642b40eb804b1b6a0d4c16d90e908be08e4524810d00de)) (q (ReplayFast.packedGroup 6 0x17d411584ad08be0454540853f014a00c41f695068a7f117c25684771f1617bc2fa82d1059a2a0408a8a0b2aa217d42f88cb720ba251c2e4853f26ce2ea49cd95711f0d251e713844f128d2a06866829f0955282e04f8d3908b1001600282309243010c450940d188e2032256c463095919d627b89c6895b117c5b18a81264e117c5b18a8108ee463c49091910c2a2a8c5538ff71542062c8a5874b009a30e482b80430462202c404884d246e0dac1b48395066e2ab48c68429095a282c34e86751c0219748674abd837649cc68444ad853e54748b684ad16b12ab654089210a222d32553c1c10ba52a8e5408477231e0714550ca8108ee463c4908aa091174ddc445880f11412a8622f85d29113202c45c880d00861abc4448a52951b0a7c9dd49219242117c06882412ba124862318b6308ee463c22f89211aea4d9a490c04d08be26144904a8188f24fa2532c01f14c927e619689f892ff035c546402980522a020e9c61903a516ae007897e8a9716ac2a54a5f801e450a379c6f32a4d008e0118a5e88c3181c23049d78b62275a3c2c3bd0f091a4e0bf93b481cf1a4c0734a9f8092031c0d9800f17dd2a763068ec09537555c96a43bf8c2e0efa539c21117b1299601191c491631e444584a5f802a567240bc0d72a2911862fc84608e67035c3994305801e0c1206ec81701b9297678895531e99295e22182409493182422492bc93f31bbc4a649d78412157c9a54905920a4e5c72c440d881a448c2078eac881b10342128ea293672fc45d9831914ad265e8eb857293270a6c8d54819898a551a258d2250962131461a47ff83ae56ac2dc8b4c8ef7392c20b8e3e8ebb1a9c6e2470b9326132c52e46a581ee3e1a264c65b08c615048fc91e3099248ba351c42308423ab22d6c2a12651106e726900d08361a9480386a31fa61c74385815f14be1a942d6843288371a9480385ad1fde106c80646a5a01a16b47f784730a9239343528fb10eba16b47f7900d1c9a1ffc40c877b24d520662d68fef00763932352c05d0076185c4ce841f0c5a217453c8e150c6a206441586a5040a29940ab497d807208c46cc8805096e55b230fc57d08da361a2d6c61f1c99074e237808925de074c32d846f120216b4984496b811200d407b829324b9253e21287b48c3f187c353900c9243032c3b0d4cd13c5069e0d394148d47095c12a86a31f45187e806861f0ec210945954761a01a187c3b08ff50852401c4908fa304ae3f4c0af8a2e924351843518613100e4734a3a82551fa51d86201900d0c3e0d0c7d1825704a63f4c7d88921053628bc3ac8b1b06320ba4328876102ad248680684030c3e1834a5288bb23be2e3424a8dcc923f11bc26948339c2a002c98a4643a67e491230fc61f201a393435e8fa31fde107c14c86431f7a1604a4c8ff88c87187c7268fef00761a7432e8a128c3f393430f8f0d10663ef434e82990b023fe4237865b1a5e3e8c12986432019187e4198fbd053e006c02680991c02031c24284892b1a402c48f8fa326aa21c44c286ab05320a7412b894d26261e9c9528fd3131e344425a85d50c3d247e14f88331f7a013470084851ff2196c22f8e4d12071a746e248338cba393414f801b0d3a20cc1298fa3201a37141a1845f08c611e47fa8ff91e1a01c404d804d297600c2419ce4d1f6220cc7d186a3201920ce726805d10663c3434e8621201a18342128c2d117e48dc1ee91a51ff120ce72686c1084a40323ffc41720191ed630986a708f247946974783a3b21ed23b9c2eb010d190e04486430fbe4942321cfb10c5a32ca123c0390466201c8e686130c5a107c6e49467048e158c32142478c5a017401c8233100a20ac1238807239a20343e88613083e519c03c8c2d0c861e5499e44c3884a184c01c805d29ae130c11946a39f6218b435144c3900e130c670475d84a63e8a378c0f708461ec2347c68d0f11199e23c8e168b3b03dc95545459fa200f47ac453d81ee51c2238d1a31f1e065c80644618de22a9a22ac9b1098e2c8221dc1e903c2072216cc1cf03ad0a4e8f191df00be125c21d83e484c7242456441f1a5ba0c220a7d1e905a60b6416d801b001e01240d481b3027207c411c814f1b6e094c13180a3054630fc4be876d0ee20a4c04a809b127e3edc33584610a76115430491d7241e275a230c42f0952275a149c01b00620024217801b14d2275a131c8af18721d74218414f84720a6412982d903e206cc00781a900361ad40fc813905a6012414a826305261dfc3bc86990d2e0c24362814f006238cc05e853b187211820a7c1f1038206cc0d4801b001e247c004814f15c21214230c42f13ad0a4e16c81f10e3a06cc00781a900361ad40fc81c123ba012414980991932242c48485f70bfe199c6364263836606a416982db001e457468a826306ae20cc3b98777001219020f8c549027206cc0d481c105a60b6416d801b001e01240928461019600c40048c1b03e255ec89a8c3f1ef211c42bc85730ede1dc489083bd0c42100c624814f1a56151c26789f90a7a422c4a58b990f6d14f63a787b70a3a223c4538937269608244cb41f18352012423082d90a8a470c68780cb05b60b4c0f88db703821674242853c8b3b006c245866b0c423824151454585b20b4c024801b02721184018800f035206cc60d814d0012032c22f82db03e2) (q (ReplayFast.packedGroup 6 0x27ca16ac34d08be118c23984771fb23f547ef82d51c7a3f6c20d86150eae3e9c7f086a7084a18b42c4864d04ea22ec2c086e51f691d5e007834d08e63f542318fd908be11dc7ef84791dfa035c04d804d125a242c484825300da2f2c172439384ae3f0a1c8c41f1fc10d361c88f93069a38f420183931faa35ac433880f28c23f821c9c34d072238f47c98039080603cc7f086a728264f047d38fd70852186407992331b1e09547e1439187223f5471e83931fc10e461a68e3d01e6095c7e1840304a63f847d3860d0d4e3394a0d8c2d0722363c45d8efd0852477c7eb91d110de125465e8fd8869b38f41a6829f165610947f0467b8c0613144dd439384ae094c7e180251f4d0e4602e82571f8600d421280f700f21f4c462944f083500b6007802c871f44f456c903a871b0e2c45a4315871a52cc520831514890e365cd8a7a811b3694a7f400f811a003a13fd4d9101622e438285170e92178a119c7050835023611988af011909ce044865b26f5003e1c6800f190a384ca308807239a531413f400f871a0e44139800f190200e4a028231072208cc04683d3101248dc40687dd011a117c33d87491c1612242418cb71a4637a2007c38d001e1d5c627803f071e0e4c35384790e9a31846a68c728eaf10943ab4773aac617c4a0044df987a3322007c38d0722137c007875784fe01741c6839128c21ec440380f3239a30b434e9402801f003c13f8c531142201c8e685538d4e30b226fc38d04e608cc046930f09be109463e44df89be003c6d0842518e61d24a2044df8466023424283d2871b346c62b838d084a08cc046800f197e347c3be8775261e1d5c68b87490a2e2ff21c6cc8d1a3e346c13f8c57006a0e321c8c6131a9109cea0c8272871b1a9c29e4273811a013489894028467341c139838d04ae08cc62b827f1a3618b4007942900ba100c0798d6500f10e36139808d0f0e0e441c693fb09be50646838a430aa612cc24282410eb328dc4b08a708aa70e441c68a3d172a12fc14f8a4289bf3194139800f199a00dc6cb840304fe341c07984bd8c1a25e2119c273001e100c13f8d0701e6368425e827f0c5a184c26f8232897b3e646404273a262341a12dc05d0d8104be24182d4811b0234640812f04b61d64046827318ae314c23f9335190904be09782d70979096e3ac808d04b6003c627412f8eb251b2046c12f0d7a0234a0180a92261023625e812f0d7a500c12b8273011a1dcc65b8d7d1b2e003c6748e1302b2154a3b9c0f304ae09fc02e803b083e200403c87c90fa620ac433815704fe0b6c42e87731b3521764408705199904be13984bd04fe04bc046825b001e32dc65d8c97083e225416b8c9a825f51bc13f805d04e600ec25e823b025e107c42e80f300f21f4c433825905ae1ec465f88811a3d2176139946f097a04bc42e827f04760e4c170485d84fe107c316803b0d3a339432688c5101e5184702412f825e09fa400c05d00761844316841f1e0512f640084bd0eb3095c35e9403071a0e4442e8c650d4e1d6242ec0f304fe09cc308805d083e11cc70a44bd84fe20043168273075a217404684bd04b6011c119800f100a202465d8c9f192e48dc3a586b1175a087c64a485d900209cc1c7839310ba195432e826d19ea105c56c485d84e611fc02088010e4b1844392480184e636aca02861710ba346c0238231101248dc40092631c2520061398de308fe200242ec27304fe1af46409403108f01740798a54825f04bc68d4801801e096a35cc1590d711fa669c84a28d3f01743e087030d3d1f0621387388d3f4a6460c468787121b8444f463988de2b822a9c41918290f163a484771841016630a86b1006e0f144408e770e8e1d1442e886710be1fa402c44ff8aa6444213ec04b2b2d022e2c3843880b31f0460a81fd104e37840b68dd70d62041c1108519008a0eb447f827d068a1974400805909fe189c31c405980b2022c3d7427d8dc20e240a08107044201141d688471092211441a88e903b622dc43d93e501b2189c34f865704fa1a1a269c6a701ee134a570c65b0112498c99f8d9495bf3bc42418ee0959314bc2ba4ac3a46e4734aa04aad883e29e2477d1550e96468a3f7c749026916b62d68199032e3d822d6cb7d22a913fe3f788ef27c90a862d682a10a2e13fc8ca4aa39ab641b42838515233d281e3a58615140d01ce0398956878b4d1c1e2453d884a14f23bdcd570a4e2dfa1dcc3b9084a1dea550d2910b0255fc8844a0b887255fc94849c7a3b2209c4e349f3883223524e3c6b113e525ae30a85130e921b524a3c0b90352242c293488b8d020a0a366c3330e3919e602f896a8a7f1c0c36685e70c95116e3818c1e87db12246ba433988f2043e22f810f18723c7a087c4ad08be11dc7c5810f1f020b569b891e1002e006416a410f9f1e043c785804308ee3e2c30c845f111614142bd88a1101a202c3f388b9240a350c4e3410f88ee3e2c256845f00a24c749798f8f0bda17bc9b88f8107da3d1c08783390386116c7ba82d71c5e3d6401c891b22c60ba479986292a5e5494128445b88ee3e2c22f84ad263a3e3c02892f326e23e041f6833903863d1c08786af0bde10a47178f87007213dc29f84e10af6116a29fc6191a7d0ce67a386191ec21d2c19c8f3b29b619e49cf84291f0e38bc33a93f724d10ce630c833887db) (ReplayFast.packedGroup 6 0xc441bf88e384a60b7a3d9c31103b247741bf87b30602094ca21945914891ece0ec837f01ae0c448ee82b90f66238c108953b0619238e1bf8ba88f6706bc05f80b929ca242c3d9414d849a05320ecc3111ef2238c1bf89210b8e29ec0ec82a294f70c447bc88e3052e54c2490c3111ef2238c52184bf1479238e1888f79053e2e543d1939881b7034c06d4885a29a06547c047bb8e3a29ea389c60f12411876381804311424cec40585e71172291a270c6150e92192c46088bf117248dc33985e90d9d001630e86af2ad215f446c88e3110a203c00284e08c8b1eec389864504b125ce4b9825880d301a48f944db963e136a5b5c61911421d2462a49a9853e006c93b4163937a058c4d44b6982b649e25b2c47b1bf51ef640585e90f792d8e01c8ba6958b1a3422195750a5e3842551c0f71ead19e6207867884c305b40b5826080db01a403641d39c563b7472f81d31dd1186e30d901c939b3aac7ab92852171269656289a4932b0a1c13549178a9235042ad491381f627da34bc29f0036244a19ad56706690f5613a83d50d2d2176144936489eb244427a46e18a52542233dc7a1122d180e33d84c70c051b561998dbc83d706fc0f545078d4e44da1c6c5071ab62a8c3ab900285f3152438e855a825b273409683191329058e3cb898d0ad208240a0831705f2058c4539111071a26fc36a81d725d626d236ac7a506fa25dc4dc85a313690e363708b6282c70be4370831702821e5c2b482090fd620d40b191cb024a0a940b8837b06f20db414e8295137e075c4d589bb134e486c39388a907190be6370831702821e5c2b48209135a2d9442e8b690fd620d4474817502c6472c17c870f27ca017401b86b10a2e183c36a88e1084a4f0a5b4c9ad10aa01fa42ec317028215a445e92d90fda0d744538125106a21725b2c6e1062e08245b1cd1d13692d86591829f21312b36566943f17f92d764c4838096ab06fc182477388521dca2c5c58b1169222630e8888969b010430b8cc6954b03944fb93688143170c552406d80da09340504a858e9214245424b4588f2387a57acea12aa6394a51ac08908ca0a4a3e2d3550f8927060bd836f03950cd69cf82a28297052c66b42f1866a51fa0f6c2f103da270426584b516e654fc5b642f1969a2bd45a68b4505e228d45aa8b7503da270426084b516d62db43468985115613645bb8b6f0b4e0fa45b884431c212d565a68b75146a0c6457a4b4d96e607b426589c0968b2da40f684c713812bd614e8b64954b31ac2b841ed852e07b21cfcaf5062628a20f6c1ed053e2dcc1cf84bf16d50e7e5a68b69053e2dcc51a8b4507aa0e7c188831316ba1bbc909897b06162ddc3fe82a516c24e042598aa526562db21cfcb45053e2dcc3ce8a35040e0e7c42a88570fd622a45aa8b6f0aaa423c26c81250b4250ec552944519862ddc3a88b7096ab0a7c5b9856d1b7212cc5b641ed968a0a7c5b9879d146a081c5ba831916aa2d8c1cf885711520bc40f684b316de2db4072932b07d2551455292f716e12d8e5b5829f097e2dca5aacb69169b0a7c2628b72968b0a6c14b8b64960f18649828230851b0a3415142a1960e0a847b8841a966348dc1ee44db9c3638c470b8e2f1c3a136c70f4b1f9e7a3bec7ac8d731eb507d616d81f4961b4aec5074b0785424ca420d84fd1ff52c06346941095ff14d42ba49479f420114825400f801e251a3bdc00f0ef52af60078abc95fb003c665468f801e1a3a56bc00f15ad29f60078a7c844f003c113428f801e0a3a0b3c00f02cd243e007890e84df003c13741cd801e0732578c00f27c107fe00781fe95c3003c93942ff801e0bfa050c00f01411656007859494e7003c8d64a71801e38ca525c00f16612916007905c9483003c8f64a37801e42d22c1c00f0b05046600781188363003c0d849f7801e29ca4f5c00f22ed262600794fc8cc3003c3304979801e52223aac00f0ea92586007924092bb003c956495b801e3f92389c00f0e25253e0078c1a8f67003c3d94527801e149a2bfc00f0afd00260078008927f003c4fb492d801e27aa48cc00f131123fe007895c91db003c4ad48c5801e24fa44dc00f113521a600788688f13003c3c4471b801e1c6a2ecc00f0bb107e600781f8916f003c8c348b5801e246244fc00f035252ac0d98008910310a424547578a2a1d5a0bac20702e90cee0eb88ed067521ee0fe940a90bb472c400c2a502e11f4e1008a4a8acb4e7c4f143bb8aca0eea287d555269d1436286850f08351e1e19b8ddc85cb33c490092dc82e305c41724291a73e160414842d585aa3f821c9c4852a350b561c98f931c7a51841c98e3d1f260b547ef84770d4e18644048807246e473450185e50efb19cc372c74908350b561c98e3d1f260b5477e8391929e4ce497742d58d4e1b943be8fd907223f5416a804d2a351df635383931c7a3e4c3bac65b08c63712372c3931f260e447ea845f090612247ec886b1df914fe284853e87270e447ea862100a647847f083911faa38f41c984030dca10a47eb805f194a22ec46191df0fa221bc7ec848529e63bf2372c6a707223f5412b8fc31c7a18341c984031fba363ca3a88c30fa2000407b8efd0912176c7ef4393872222bc7ea43919c7a0e4401d926b0dca3e4c7f082531f4e33141c947578a26106a372c6171a022034432834d88e6)))) (q (q (ReplayFast.packedGroup 6 0x41628a827681bf44cc353901f01be4204129902f07223d5408287752249041608294ee81bf037c892862d140603e44618f5510ca041488a90971339041623383930872260a06fc65b01bd03e601a860d084a0cfa06fc62d00ba407c50188c30fa2037ca798f5481bf08ec12c84630c5a280c4618865133a445430686a7117e48dc339846701be00dc1a1810d05b61a0a06fc23b04b2118c31681f31406230c432899d222a014c30686a7117e48dc33987d10b1209d445d901f2516017410e8ce500f603cc07c8141029e0d0c06f80810126032caa590b709124a9434140dfa3c61b8c1d887af087e0aac08280df272507ce1d8860d0c5a08740f98802887344cc7548431086610e412c902f052e01c467883911eaa03f407d8913224a197c85b809900c209ac4f881f0887310e47aa843322663aa42018467053e03cc12990810c1a1a9c67280370686043416d86830ebe2d6221cd1331d52100c079803504a612f484043a3808e2ac2022c045008646f217eca2f09962632163d45711410726a5581c88377100ca42843919dd06be05c890b1311032638a83a2812f0a240dd849f035e025c0c280c91cfe4bcc2f788cb03de115a064c1af093e0bf40dd804d0512025c0c294390bde17c4199832511960324438857329764932064ce01019213c41638a5f02e10b1e16389512761032609c80c90946278a24fc2fd005a01340dd849f03de0a241c98457894612aa17ec1bb05fa115c105ca630415115e17e80d7009a50e42f7809711960a2461c81bb05ce04e43f489e3037602e407e82fd01ae30e417381a92956253c12c42fd987206ec02681bf0372127c0f794390be20dcc1718119058e0b8c1808258837703340d7c097051217f4ae840c981f602540644185812e172c04b92070bde232c2fa9209009a30e414481c1037607142e4942326ce1dec25081ef13c602e448485731a421cdc17e4097809a0a2404b8c39240e48242f785f5030a07040dd81af038a115c07d80b90a4e2af44848573099202e422c84d1094d132699082fc88af025c026845703de1dea22bc393012e06149048abd264e44fc22b88f685fb0b9c0b8811905fa0b1a0c2c0cd009a025c6ab8097009a481ca5a80fd01f617d490488b5030a253c018809b2789061661c83fe812f025c14494390be206141c993752626115e9aa89e2830b05f407d80fd017222d469e93eb08ad025e026955f019a033ca788d6301f603f404b9001030a1afc45a449f92f206e42c144398d1a4d543c44271814a09c421c43ff805a0962144c42900c64c9c1e883d302aa4c748d385ed002a0ffc2978289093e3c6c72e905b08f203dc3538be5053e275224fc49f099238a429ad2ef26721ed2264c6a707223e0ca308807195a473479686510e0a09547a9449f9f020944772428988520f4c00a83d10bda0ffc2978063263a4c9c8d3815512761f6c214806302aa0f4c00a83d10bda0ffc297893b0a6a36bc37384950c164c7499391a7093e0ce47c08fff1dca03dcabb84c92422434c8c4818b110a160414487550ba5127e24a84250d4e38a477384790992411476d87430e96127c5258eb692773974212905a8fb724ec7c08fff232e3b948cd80f70fb524ee21286a71c523b8c773847918dd01ce129807289b7136c7aa4929a5ba14e417248499276254a39ed19f0c2a1cf22b1c7b70ac6282240dd2c906110e4e02683928efb37cc33e8c228cdb1f241a2c82b104e19b49c841db82da076c42483448ebb1db469e46dd8dba4912372c619120114fea06880d001a24a21a1c77d1df61b947e2834308be11dc3ae8fce86872ab47c88fd10c1a1a9c3be8efb0dca3f1429f85ef08360d0c24284891f923f3c32d87490ce623248e6881b10b63ecc32f8e3a90373f4430686a7163e3e9229fc77d1df61b947e294390dca3f147e8877d1df61214244853f10352c7e5a08c2c955b3f4430686a70efa3bec3728fc504a638ec7d28425185a22fc91b834308be12142448fc91f9e196c33987490e9e3f8a1a1c6e506863f123bece3b1fa2109407b80350d4e0e443068f9119ca1df2372c3bd0dca3f423bec2531f491b963728fc508e61a9c1298fa51c76324455646e59f8a11cc20b8b1e8a7f3f3c353845f0c1a3f242458b6d1f8e10a47e6877d119a232445c91cd0dca14fc20d477d8cb61a9c306877c96db1a9c306849710f221b44378e3a90f3196c43c9237087a169c3394b419fa2109471d4343987238ec7e886a71f220e4477d83431f8e096448987751f912c7e7c895531f89270610989c08ebb30e417384632a863f2232fc65f08c61d72589c0410076011c70c4ab390322d8253dd3ed04a6329a513c0490bb253fa489c485009a026c038863f044a358c065891314fe03f455982971a59094607b8619046a1ec4406800b2859082e61c82e725e617b42f785f126aa0a6412c820b177a09449d8801f1c05082e17388710af210a402882df053e006c12c894d0602297c1058a4501d212aa31dcb41144e0c64589420b853e46d492484aa840b082c1028a2083e3487c200863b03e1248625a87588f67050ca264597a56e4ac20ecc1d90622343c1bf8d2083b307641bf859683b30dfc3d981d928460c447bc94c3190647ec4f147b386fe035c0ec831123ba1ecc53d89212a7a0c1a53dc1af017e02e448585269243) (ReplayFast.packedGroup 6 0x41c358882e8e2b1c54843478b88a230b474581070d6220c415a47898d7a095c37282530532298c61c869d08be062c39186db068600f43c490851cd6421c83f860f01ee34123c4c343007a1e2438ac7151d5d1e2630a86dd15321e242c090bb08a239e23c4d12908a23a923c2c343018e0d740ca817103ae30e40e78d3b0b86352c3c2959901bd1e1636d8a3e8eb341ec88680f91d3d1c8e5a580de8e2b03e489d46e5818e0a6412b86e51eb218341298f250d7a1a744578c390806117ca4e8c2c8dcb196c32e8f510b023cda139c239046e095c35e8253053a1d0c3d1897308be298c91d898526ce324c34b837507b21ab442e8b4b059e0b6c4578403018e1b941a180df0db6427438a8723223a4374751907f22460ec4110810704e51c8e84e9297210a44a49a090ba8e2b3d6494b8f4e8dcb21c4167830914c61c5234dcae31ee9031e528825714c6031a078cce71229031e07880c7017a095c93e804b053e053c00d86bd0726122443893551a2239fc989956b0dca152453a869b26451b9600d894d04ae1c4c06f86db0af2213c2a3869b9a9605c2078c0c7017a095c93e804b053e006c0dc837306fe1af4310829910e24eb44a6869b01e229d448880de81e348ac00d890912c62d7400480f124520f5a34dc0c7038a0a7c35e839326aa4c4c00d80bd009621c44a68257275a49f414c92a504a60dfc0dc922b08be152434d80310012384445784030e26384414f86c5210628044a446c59092136234dc6bd018e0a64952829f04a60e4c31082cf03721b6c9aa8871053e38447f39473257a1c6c36240c7853a012c14f8db50cfa031c34d935526911a6e14f80cd0d361af2063d42300960a7c063809b1be603344cd860708be36d433e86bd04a612244389355270e0d6419d86e50e46100c21493cb21791c8e310804b07ad1b9612b829f1ad24f2c885914f12ca1c4a34dc4890f8916260548588830b12240c2469588de1b9231bc54f0f65181e34689a8881f103c51a45b58c324912113c76d044d0a3e142828e8b2b005c3ac426f8f0a09ba2c8cfeb1251027604e89948acb011c5b1453d83fa1f4a011c021004511862f8846089c70b6c20d42f796960bda17fc2ff2a1113569ee8a488977103c4be422588de135200ac0150b2107fe11281fe83030604ad94451806a14f2149c40f0525089e3bc8226885700ec50941cd839a37e2202c595116d0f4e286863683a30adc183417d8ef24c4a03ec42b053e0f4ca4185a1097605f42b2807d2ace074434d897112da16ec4b441d1842200242d08df5053e2a942b8951e80fb16842ed83d3085612ec2b2817d042237d4a418afd0ef21a5469e931300fa0744272857108a2101427141d18422520c0728afd0b422b844f5890f02a2520c0e893688acb05f4a418afd042203946b8871b0aca46e4ab387710d2a1c8c2da8ae113d605440e8932c8b6b17c43038ca88acb14ec90e807c897710ac14f84ba8857520c8d5868d130a10ac26384c109c72fa42d88be0885710ac2da84b913c110ae4f685b113c90f4e215829f07a612e4262894488570f4c25c84c713ce168c4f243d387a62f8c2d18be087a7130425f85a513b60a7c60143d181ca0fa497e92f90856358ca9e43bba4ea2a92105c14f05a9018e00c84e30416037c14e8063003210c4769933284170a74105835d16662a045128b1124764e9c3d18b3a841730e41dd805104162fe21ddcc3905cd052e0288ad680c70a74144829f0032018c1dd80df2666131c4d84063853a0a2414f801909c6037c09693bf0ef5006638e801918720a248e1953900c6553c12c814b13c64d8c526863c8297559c5404063852e159200cc71d2386018c98e828907a20f4c2f880190f16052c3d387892905052e8d4929f02951e2e5f0854905ce0d748ed87a10f522fa49738bb08f13559c8d5477b96222ce459a8b330a9a28923bac0992a051d66013809918451c5614f87139242263a373cb31101115ae4df8a33165e2d642b58b5a8baf175c06f46e380e2100235fc5090341102ea8e801b0fd10ff658987211cae00d478a426f9dfe3c5401e8f94841b13645dd41d1838a06e40d681d1132637d40e281b9035a06fc0e8826f2a0200244b083fd1312127429d827108161054106440b881600b466c440ba502547a137c1c5037e0744205820d06664a04536420d9476083412a837304de0e348fd889c841b54141dd80de83a30a7c0e883930136328c1ae838d0d7e1e2c3d587a30f4e10545fe89d917f62ed41068f9b0982215c5f088a9096a2fac2218bf70b4e156c88846bf853e0e4c04d8ca303a20e3420a923b2b5d1a7e04c89fd02ce5242200c3fd0ada1002046d199011a258a337c7590966290a305cb1b053e26b22fec88d10a517d606280548bd7283c2f5871c8bdb1e643ca8b1a8b1304942d0819705b1160e30c89a2850f035c9598099035206cc29480311b6e0a1c2ec44d1888a2b72264d3d322b10036413882b05d630dc00695c0897b056c28884270e25119e213869e88af109c60c4273806a1834139400782be1c1c175831f1076210441387d1000e19ba21fc18b12010a063fc8821050110e60e792c103ad07be0ef81ef236e2b5a055c0ab03ad06f621681bd19e10cfe76784c518810be62ad80de85570be406f4277971212fc5c741f390f221b206fc0df1d51)) (q (ReplayFast.packedGroup 6 0xc8e2d78b4882eb08045ab92cb01e601fc42a87eb106a23a41918403016e2bec18c84510b4202ac108825d07762a0459380c30ca64ebc0f481c8816f0c640a080b70e1e05d49db95c519910c8e19180aa840302ac100835106470c8c59544e18b462d22255cb2b098e26ea1a8c2010c050c8e40c932b0b3108062b680ab169208043d087a9281e2d6458d8dcd15024e9c59380c32a7a0d740f481cc840315b4376871682c344d458d40ab83ae02ac5ac81611636080457d83130b721142100c32316ae02ac5ac81d702c22c6c6c588511086215c3fa8b491bce0802191c0ab16b2075c0b08b1b29c62d220b0c1611691067e14d89ba82c3075c0558b590b7207f44eb855f0256229c45287eb0fe644bc58481d7025602ac5ac81fd120e0db457d814110f61e340b0831116ae4b1c3d489bb00ea1c7c59540ab83ae0d44055819f27722c6a0cfcb490abe41ac8b3831106262c24a358afa81572d5c0eb8569169216cc095891d114e228c45288ad0fd6225c3f9885900fe2c6c1bd84ab15f60c8c4838e45161226ec0b6819f26a62cdc0558b530e6a170493844ab862e21ea055c0a90af60c8c4838c6b1c8a487c58489bb1a961cbc0559201086a123c214857886a31be457d86ed03ae2d5c18b814106a24bac5a4420183ae2d642df8b1b04022c241c0912f1b4611b6092880088a313645a4855f145d0e3e9c4883909fd0bfe58d8ecf29a60bfca19875285ff079c517831906262d5c3fe8afa855f03cc4e840ab81562cda139c54b0ece18da110c097085907d62678d7083d740440fa417d8e061da209bc02d02fa04dc0df80d70c0607ac44f843083d705f419780bd01325354255417d82fa0a7c09b887103d6025405e809b2ad612aa0f5c1bf01ae012444f896282fb04dc1998a75064a04e40df829d053e0b340d481b328464d541ab817d03f22f144278ed316062cb45928b0f1bde2cba0bec139037e035c02480951a72227c4278b22826f04dc1998572826f01240df813701ae242405e80971ba61c3209bc70d0352149c52f8049026e06cc0fc811701d607ac2b681bf01ae34e403488c50a620b3417f81c1024a548411083930bf2475c0be92ae844315b4267854901ae54841de83c91a560cbc1888b3d061e21244f7851d295217f443a41378352149c0d981f9037e035c11085470ede1dfc35a832f026d08860d988c503ef06fc06b889e83eb1f8c716419588da516a0c7c4cb1811055e1c78f5e81b3105c2398a7880cf304494c94a4801b031c34e829d04a61af412b827303ea003403380d905b60b3c457840327c618340ab81f70e0a225477b8159006e35cc8f38f2f0db63caa06cc067047208dc1eb80c70d3a298c06c8e21031e38c206cc403032a1834110928b01b2056418b831308360b543a58bdc81b3183489580370836036416a42219e6a3c9c77b87050e96056454441f79e463be40ac803722550656169860d02ae063c79388951e7d063e38288da82af3cd404382eb25150366382874b1511019e11c8237018e1a747178f33021e01740338f61115e100c531887101b20b4c7858f8f02b200dc3a5807b0f9a48dc2f040798b023dea033c05d05b60b3c7858f4702b200dc08382eb068a1f24621807a801b07d41398239046e095c14c86bd04a60a7414f887114c6019c0c7800d006a017407b842500f21f24415815705d2263a006c221018e1a7400681f71d7e1a74306847900c6106c01e81950b122a6456f41f785a60362006c62d0e0a183c32588bb117e003491b81f705a63a348bf924283ef183c32588bf246e230445c8171055e294c307864b117e48dc45d91e308f2490c0fb8eb71cf61b0c090858109e23ad42bd95b4855f0b543339242844318b434e82db059e0c2411082af09c638e4382860f062b003445d864a855f031c34e8315010e041c175860d08f2018c1578c4318590abe04388bb117e209c91b82b3055e07dc3568bb7066e3a241c0826b2632009c68543158c5a087434e87050c1e192c45d88bf001a48dc8bf84e11d320f644578e9308060ec432d93730ce61b2418a4221806a017407b8451084a106c0438079020e0bac336418f853a094c35e829904ae09cc0fa806714c621c406382210dca3af40c792c303ae34ec543418f85a63bcc184818f1d351b9616d82cf1c963bcc74d803d020e1ac463a82eb1dd60acc414881300ca1b6c76b422184ae0a740fa80f704410bb608382eb06890886531829f0575019e531829f00ce0884739406794c608e411b8067053e39d4110c0f705750366184891080cf21c49d68c4308f2183c382869d0ca222ec46188c1117e209c8f187d1117248dc0fb92430dca39b47338c5b05b60b3c2c08e351cd239bc01e8221020e1ac461b83b10112150436782ef05da1ebc06c8499092e1d1c3a280670ed51b9614f80f7141a274c000874902be4ada0fac27304ae1af4129829f0d3a1b944578c390806117c3c281f50eb21e643c48e6b0f16421a3ccd13b1d5a1e2e3a580f7137d1e263c480f91d5d1e263078c2d117e48dc92147858d3a094c12b86e50d7a0d0c01e8a630e2a185443887850eb20b3c3c490851cd641d407b8d731a0a037c36d907e8f131a7412982570dca1af414e8273115e0d0c53187150c2a21c43c28759059e100c3c583370f120e023c5c03d0f163ab4870805d01ee) (q (ReplayFast.packedGroup 6 0x6c42e6450b8a163b3471f85111d8d143e91c85190771142e28686848a134664277938f253d07d60fa8b2089ff01f495b44f9969a235470f44e78db24fc2270cb11274e2cea150c4f10541133e2858509083512c62c584f08613094c18444af8f3a17b458e44ab8c1a4794493446d8536544a232c489154d115e32e89c688a33644252887e887b14445994437808632b2204c3330bd505b606f938d0e0a05b2203ca8d14490fee1898aaa81ab10a406a4383a94a341445d84af07050a1e14b8cf080db0a1c036825887f320449f988e50bc50f8e23c915a8777013406543b7815612cc2db94f72b8509a671b8d6e81bb0bac8b180dd092e3b6a00fc01f04d225fa058c00b016101160228f94875315c406f439f9f0e3c746568f2e81ab14bc06a438f8e06115a1c2c419033d0df666f8ed91c82146428b8e651db24d0c72043718752085a110c22108610d8e35087450ed50d463d5923a868b2e441c043318662101c74d43318812107c877432785d60d148e943238c32056c29f822c862f121425042ff82824df2159c13725650ac62d38936855f38b4730938b1d09083618c8bc6831f27fc4cc8319139d05ce5dc8365159501fe0b989e105362eec18c856900fd05ce2b4817317760c6403fc6fd00fe08320b9c29d031d01fe5fe8acd02e627846058a61177601fc2b4885510ae224c45482af1a9e30120b9cc0b17fa29840b988ad10b201fc14d8bba82e70a7c10487970aba177403e84b10b46030c0b98c04855f1e5c10485dd0b4201f44b884cb096a30245f992ed088603b40749375230205cc1ed80c527a200c42738c0084e70e7c58a425d95ce34049f78fec83eb0a7c2cd41d588ca19e20cfc4750b3905d626384c5133d05b67c4847f22e505866d98d88828715b438e413194ea037a06ac3f907f617e4a8540d394761314521407b8c42014c12b8f5900f63c2c16982db1f1e3d1c7b080d31f0e0f5c36d84031eea094c79982eb00ca037440a8497105a3dec1588aa11e7501ee12b807b1f0e034c7c7407b9c5e03547a38f8f04ae3d640ac88af080610a403d805f1ee901ee01b8549020e1884029807b0f9e1f94099851723c21b6c7c5845f1eea0f647bd865b092e041c3e487cf23be209c8f187e507c610dc21e8133056a0edc15940d584ae3d6431080531f1e034c7c382531c5e3ccc01b815900ba035445783d9080610a47bd807b10e63dd206ac257059e3e3c71782531e6601747ac81591f1616b428b8a190261034e7ac87070a92034c785851102ba1eea069c2d31e8e3d6431082531c5e3ccca608006816f11cc71140ab81a62cdc0558b490b7a062c17f829b01a62742055c1d7016e2d5c0b081d701a62cdc0a181d916b203545a481d7028607645ac80b716ae28bc1898afb02da2c241b080ab169e153c95b416d86e60adc8d783268287034c59b832308a102de05b81d681ab16ec5a440b781aa2d6405b8afb02862c6c3d293f8828703545ac81d901a62cdc51780ab169e01fc22888550b4a224c5a981f527b502de0558b4f145e15640a18b1b1156155c03f88550fd620d447480b6828703545ac81d9145e08240698b3701562d3c0a18d6d06fa2d4c2d287ed08da0e3a06aca2f01a62cdc96988ad10b201fc58d82af033d034e51780ab169e08242aa80d30dbe03545ac8b4913ae153436593251a3a229c58d8afb0622224c48393db0c6e2c242678b530eca075c9e685c30eb903565a480d501a628bc0558b4f0a9a2c6c3d2837b2b0228bc06980ab169e153458d80d516a607545688b0881ab02ac5a780d30dbe28bc2aa82090b4217048888b4916a6229c449863681a702ac5a78a2f0aaa050c5ab81750f520c5c0eb80d316b20354584837102da16842e08b4916a605bc29592c5114e228c449889704e505b639b875a81ab034c5ac8b57062e075c0ba87a901562d3c5178555028605b406a837b06622d242958b530b82560206acb57062e075c0b6838701a62d640ba87a901562d3c51785550412050c1c2872d06f626ec0ee83310bba47fc45388a301aa224c44b8b3f1b0609745a943318b4216a43ad873516a5034e5ab831703ae05d40558b4f145e155422f8791243616e445188a510861fcc46980d302da0d8c3938da30eca4cc427c92030d621b4c557924481a702ac5a78a2f0aaa486c45388930f221ea4584833106da241c5498afb13760e240a384cf052a02ac5a78a2f0aaa050c57480d321be2d4c6d68e26862f44d40bac317163628bc1a8835d02ea114418881d906262d6457d83610dde2c2468789c282eb0d441ae831709c22d4c0ba87a112ed0d4658d879f145e08241ce885711520d445a98d4f16910d4658d80ab169e28bc2aa92b70b420c5c3cf814306a205d60ba8b5886a3076499784df1b9a0494a1d431783ae0bfc2d98b4885ff2c6c0558b4f145e155495b82ff08a109761398b488403143ca5b40ab815628ba0bac5b1169102ae12e80ab041208045ab817506a227446e683e91a8a2d2427f88fd115a2164255807f03b20c5c58d8b5915f633541dd927525ca094c1de94ab0be912ae1a8817513a237341f48b49015613fc255842c89ff16c42d18b59265e2d4a255c3bd0156114458d83bb26362d621ddc20116ae08241a881751b9a0fa45a488fd114e223c96593250d96146c57d4351895605d60ba829b1635) (ReplayFast.packedGroup 6 0x121481e816b085204cc003416b800e04a47898097091240f40b582d52082145c3a4806f1caa10945fe416b82523c4c04b8489207a121422f8e55000e10940998773085240e4820806f09fa0682099c6a70c1a40dc81a8cf903e621ba094c0071caa1834099845f006a04a424184d3206d04a60038e55084a40f40b58129206a10a43af8acc825302a40038e550d4e1834833812882d702a40998491000e395407c900f0d4e183422f80350316307436e901682670a240548e5520ce001c81a80350c1a5202094c0351a09043609b904282131884ab14007800e40fc75e803900b6186409481091ec20ce40ba816b01ee4bbc9088605229204340dd41098212001c12c8ebd211a0174094903f0c3200e402d8231101a1f4409984850552025c09b915122921ce416a4133800e40fc30c8ebd007208c440492370252452c5338133030a1322099c4ad000e40fc30c81091d7a00e41188809246e452c923880d0fa220148f1908d00ba016c8a891491b321ce425b82d51f9606cc85f41098212100c7218d91092a45249fa914d00b604a40dd8007207e186475e8039046220148f18133030a12148aa93cf229504ce22f8007207e186401c8f6102d603dc90891f9021b0b5409985ac821304a475e8175009a0424003805b0322026412a8e01050a19f40868489054627041354191800e40fc30c8ebd007208c44049237101a1f444028175025242fc8f18ebd04aa44340c8914b095a024c7e59247052612dc3079147000210a40af91508323016c1c94175800e40fc1288f608253001c0944109800e0424094d141023e11cc31b41099d7a0a64084865b0cba452c2c090be8213016c0578007120640fa057c339072612b2003c00d02523af431081091ec2094c846805d015e0b4c0039563080610a4360854f154242fa003c0af22b20b4c8738ebd04a6423412b910d22a2452400340af80b63af4129908d02123d8407b8257221a0b5494387c923be0bb48739159015e45340ba91510e3a47aa0bac1290db613bc8a38e4319ed04ce241914a821304a402d8393029e0b5408482a3094a278c24487b722aa145c8ac410982523af412b910d00b6053c16a815900a6035c0848c3f04261dc409983bb091227140ba8177189104ce05e8760821304a475e805b04a6423402e821d0726452c12b910d029e0b540ac803711ce552c040835f072a0ec475e8257221a056401b87c90f9e1ebc41f8109020e0c6c8a690e705d230c2094d14104ae443408f82531d7a11cc30b805b211a01740cf86351ec2056410540af8c2a3af42828109015e450412b811f0d724432057cc39015e095c0c840af8bf200dc28281090d5e056409987e10fce238447c9155090622bc244914b08523d84207914680b717f475e805b08be02bc256847722aa025c097914d22b2185409482d5005a06468868dd9043104a602d845f0bfa02bc04b9151009a11dc8aa846503822ea46458a9b14e902be02d83390bf9016e2fe80af00b604a4457405b815e016c7b085fd1d7a025c512915102be17e2094c4030bfa02bc02d8f611d7a03cc24284892296455412b910d04a6059c84682d5250e1f248ef8a05228e10a42ed9150815f40fc02d8f6101fa03ec09482d50bb218642fe8ebd0072016c7b0804d01e6035c1188809246e02bc3d880570c9e00c2094d03f0c323af401c80f30462202491b80af246636640ac908d04aa4432057c5fd08061474987848522aa45648a5874914cd016e2fe8ebd01e602a402d903f0c3209440b58b0b2422100c16a914b0b5a120c0fa405b84ae443475e803501e618ec16a864b217e094c8468297043a017494385810f921f348a591e30fb20ec432d854101121104057805b0f5e126424d816f032204a414081ec8c9718ec16a8257221a3af40798253211a4a1c3e687d924c918ee31d80a904ae4434a9e825305a64234873830705d6287231dc5fd0152095c88686211d7a05640af82d522a2558c2148403228e017c360854f217e0b4c55045fd9d7a450420c84730bfa18deaa9903e8bfb450420c861708e603cc12985fc8c1f125424b8d91228d17f6955908c82d740fc30c8f6108f205ac85f95771d7905ae7b0903f0bfa423412c831108f24bbc40687dd0c3200fc0928da91d7a03dc2c2925100ba11f4291816b01061bc40fe82cd26fa45648738141123517f681f86191ec200fc9778605183a452a086d03f04b2216c60e84ad0bde195430c8ebd007208c4583880d10ca27cc8a0810d099117e612b910c832b15ec0ca45f5853e0aec2608632896b0aec25a863a8bdb1634aca8b3d00662de42f1c8571152261a2e1c7a728f21aaa081c35d0676529c4e1942680b7016c08187ae8b7f0a7c65186d12b4106366808809246e554c2da818c8b7b006c8009313133506ce959813704b101b60d9806c8b7704dc18245b38b0206322d7c5e519d516a656a849316650a061c582808b4f094c18345a592ae0b4c0a645a384720b4c94e459d92ae0b3c0a6459b86fe508a18ac62d0629162e76a8589a30a107c73245719a0208b4573803f1ed9156607b8a5c8aaf1a8c06f45558af20aaa2a7cf6122963af40ea91468a9b285c18c8ada8a7f14fc751417582ea1c2a2a5c62f25b9151e2b981308a7f125c75245318862164412c452ba0a640849a690148a3b025c8a4451b8eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4578403044d033e3d086eb0cf6343c8d4889b2391016614d825704a6016407d8223009606bc07e82cf0266565c067809b0472206a02cd53d059e169a017c29b04ae00bca9e8ced05b60b3c0f280ff04220e0402c834b14f60c1a02cc297005e0a6c0f280ff042233b402c825706ba067c8e18d0f26921604120816e83cb016412b829b06ba038c07080e504f607940b7cab703ae05bcae141e5853600bc02c819f0d9a152416d80e506ba48f42d081e484174adc53741e5853e05a2017c2cf053600bc19b83810186061c02580fb044606bc02c819d950628920c3c29f029b12fc055402f81f6012c02c829b044600bc1b981af01860534105831315d5053614f8ba5097e2e82017c0a9053600bc0a6834503c90536054829b04fa563c0f28a572b8500be0a6818700b20a6c0178ab6830f079c02582570536088c4bd959726921ddc184402f80b2095c14d835d005e0d1413e958f14ae075c0b7c29f284e1c742a485b902d34adc2db402f805e0a6c02c81d702de2c641898af8805f0a6c16d80a900b2095c1ae802f033a138a0a6c29b07020b6c02580a900b2095c1ae82230a4e05a40c393bd03ca053401784e304b606760eb81fd033a1fcc4298d8b15da07f40ce87f1112e1fdc3f9829f071205043fd82eb14862f548e1930d086a126c1208bc885d71e3c1c483630d4e0bbc7df425b853e094c1fd81fd033a1fcc429825b17b62e1c3538fbf05d63eba12dc313257e2e7a017c02f04b60fee1fd8ac084b704ac299402f82ba00bc0eb41e583ae28b451085251465016612b805903ca0b6c1a180f304a6101c12d8eaf2276421c30686a7084a501a203c621018650e212dc1e500b2188416782db05360e0419b92070686060c12d435f853e02aa12dd0e125be44da0f2c059053654f412982db059e0a5c12d858106be0e0419b839903060d0c03d8ead21c215148429129043a01740838ae5076207921ccc7151eb50d7e10883731231096e02c88af0806094c113c18300f63ab4842825b2175060e14f80f98d4e02aa02cc29b06ba0164005cc1704a6002c7a68ea120fa03e488c4059859e03ec14d80fd052e0b6c12980590686163c5f385d7038a1c6c11384b10bfe2eac1a2818314ca13b202cc2db06860a7c60b835d00b10d6e644805981561a9c75690e12276016488c430d89662bca149d4790481067e0cf891083a31a9c003419f862254f414f819f04a60c1c8cc81d124420b4c1678a5b0aee135c19f94a284f7094c0a48956833f0c44a9e8223053e094c11c8959076e052434883992acd00961888ced2a7a088c14f83bd04a60a6c0128239039a067c488830d03a205244ac8ba9052648841db83990859067e676953d039a075c14f80ab077a0c449a8819f062210cc216856d1b7a15241ed8ab72436229c456889310b2362c5108b1715da2bdc296426ba6d236f492f40258536094c0128419082e38bc23a83bd05b60b3c135402584ae0ef4a9e835f004a4d44a189220804b0ef412b835f004a4e740694025877a095c1af8433004a15cca9e827b26d20a5c1de842d04ae0d7c67682232386343c1208581030619ec16d835b04720b3ca468123073100961de84330a920d74012829f219a2f3caae849286bf0a7c8cc835f086610b41f4856d0cdd0d7e676873101a64da414b86ed28f20b3c9cd82411a1e51ec1c04143853e28ecac1866e804b0ef49e38257004a0b6c203835f2332050c6e58a3a8287050c8e1871d0e6214bcab34025877a124c56a8a25224e0b6c1de875719be3eb40128e48880f0ef49e3829706ba095ca9e829f0b420b6c286835f09de0c1c1ad8f65091e28945c991c30482165a1adc4ef0f7e33b4a9e85811b9e161c4f4835b0bfe1aec0138d5108ba4cac072922d0a350d7e1de8f051f562e0c4a08cc5195d0ca63538f5880170ef430b918309f2217c8e6800b1d5a154c735400b877a460c30b84f910be473414f80f300762954955896f0016421479289330d4e1bfc54e8651065215a424a9445179d010602080d8864f184446a95a510bd0bb63ac8f4a8553487c156857285270e0419d811e850b0844061932b19da15fa135cb510772218c91c4219888a562a105c1d90186101a0fac107064d003e024800f121625720f9d4ab29d507068ba84251d91068616385e916d5036635380d8833f131449e40d3853e034a0c8d44924c505d61748cf082d7035c0a98ddb164d0556038863f080104ce0a480c3017603044bd898b03f20c1c0e8876f18ce4f62094c12920763954211816b207204cc003817502aa1a9c0b581330252395424484831e26419c81b80f910ee403c7f4903482d704cc094903b1caa05ac0cf82d500a24c74ab181170be24a7c0038539084e06446858a9a832341040c8903c833f04a481d81332082144472a815b084629620b5d035000e05ac81e8129207639542088133208206463af86be82d704a481d8e55082204bc81b816b09123c4c83386a710ed05ae0979037026604a481d931d264e0b54789904108de10f2099c16b000e183420181292076395483386a7026640a40af93a128e904ce003816b1e26395407c813282d7001c094903b0d4e05d4244816b03821194a118a2b259505d6094903b0bb640f20b5d041000e04a481d8e5505aa0b9c233813384aa403a094ce5502523c4c04b845f0912) (ReplayFast.packedGroup 6 0x6413e805907960a5c07d80c30176048e0b3834304fe5074091427f84b210c44fc8cf084fb07c413c8059261e0a7c33d8683015613145974279840215e417c820183e21c8c08f80fb01fa025c0618af1283a048c1a1411f8806047a0f8c29f182e09e40558a912aa62a3a08cd54f018202ec0188341023207c495a820084f30a7c055813504a61a9c88c88472109048e09181d684d7194c36b803084b70a7c11ec0ab09662d0a11ac36f235e4d1210ac84f0aed08369e5850683eb12cc861855f216505862a883a8823f0a7c0558a910d4e3d641288eac823b30a41068a6a81f339248048f0907223e7a047c1e516b9015e28a8b64808f011c72a82571d3e001c0e880571d1a011c72a860d1d7e1c1412983151cd901b603f80aa80af011c72a82d3008e395475f82571d3e001c382806d1432011c72a8ebf04ae3a7c003870500da014c353860d05aa035c0478649117623048ef88b914a63adc361812101f230e436d8eb3253e13c429083e107ce125c02b844b1d6903e674f80071d7e1c1416a8eb902c21c741a7408f9d3e001c382860d0bce18ac3168eb31cda568c46088b914a6291c75b8c2b1d7101b600386a705aa3ac408f90b108e639dc2f38a76808f011c710803f011e03e40038613042a181414c85811d69011e047804700da08d400386a7009a38041c982b308be122475a82d51d76196c5b58ebe80db001c35380ab1d3e08ac11a8007011e011c3538259152e307475a865b08c634bc0318e21091201343ba8ebb023a01b40fa4235853e03e607c8006808f3ac402380071bd655bc433408f800e39ec0478eb1023e011c353865d08e60efa047c0071cf619743538cd11cf6197400386130436117c23b847908c63aec7108eb5025e025c75b8ebf1d7245241d986af09ee1c0c11e8e9f046a023c73642359d7e001c309823505d20bec74683f916bd08d675f80071cf6197411a8eb10d4e096c22f847708c6025c75d8eb51d72452404d861d05aa0d7c2fd425b8cba1a9c3098677293e0b2caa48eb2846b011c113c4730e4902c601c80f701621bc210ac61328c208d4710420b8d4e2024561880683eb001c16a827f1d7d07960f287c50f460a7c066899b091207d491d935512b6335c03f41f58f8a0a7c0f280cd0912266c3d1923b130a485c0f287c5053e03342e09423091226143d1931724764d54219829f133647cc06380cd0912188c6f9801b0ae607d41d083712a42374c49881af191e07e20fac29f019a122406386230d2e548437993b283cb1f140e2942283ab482c5df41af817a085c462407f835e01fc2e18b2d144607540eb94e3164907560d7829f135e1e4c2e18395244220dc42b88a926aa288c59689af0ab62d8496982b108aa35fc594407f8b86075403f87a30b8606bc1ca9221053e4bc442b88a92476277c4d2891d2b5d07562cd85c300ff302c03f8a60835f0a745874183801a09620b7c3770ebd050e2218fb914ad016602c83fe826b1a9c7564133853e0eda091c29f2b8604ac71240dd87120bfa038c33b05ed016602c8287064a0164143953d19da073414f829b00e20a5c06e887f1b2237dc15b8917067e15e4a51922101bd0376038953d00b20a1c676829b039a0094a9e8ced039a0a7c21982a90ae60adc1f480ab2b8609e47124071aa7a33b40e680590c7e0a1c91f829f01ae01c46c894790482037430480250c450376222859880e354f467681cd00b218fc14d82870ffa484c19d80710d9a100ca9e8ced039a10a4200826b2936174c5698ec480b333b412a80592a7a037207fc29f01560c34ae183130b6d02761b285b680b3016412a829f013a2acc071d4792acd0276a9e8ced039a03cc071924f05220854069809c81c70a7c559405984aa0164a9e829f01ae48fc6078ab304aa54f467680dd839a0094216409da88e103424640598c4654f467681cd005a0092017c1152b1100965c082e6802b10b41e68bf880170a5c14d800b05b6095c0258059005e0a7c1ae8223059e03441ba837f0472505406e80251ac60904337854700160b6c111802f009603441bf8239052e0dd4a0a805901fa0d7407d82cf004a358c129809d0176122495d88af23ae005443080310cd61c6c491409d86ba00bc02c800b05b60b3c1ba837f047250e4012c2230096095c0688239052e505406e8025086602742b940dd9a1e19eca47948c813b10b4219840305360a7c2b681430a5e0d6c1a140258536095c20480d30aa9002e1298257005e0b3c16d809d042a0d7411b82390016067c01286fd0d9a1e849cd867b23521ba406e81831d963fb4875909502b207d206ec5a10a9208540f0822318720f64457875104021b6c20184eb04160d7c35380e302b23a6c73980dd1dad038e7d78fbf1ffe458c7f940cf8d4e19443068e82801708e411b809d042a00bc14f835d0016033c36680e30cf5033e16d835d013a08540058399068608e411b82cf005e1d0c14f80cf01be144426d80ff259600f430a85070d4e065c09a90e081ff037c068829f07b24b2c12090c2819f0d7404e8215001608e411b829f019e038e1ec86db01f23ab4894807b03aa448a067c35d013a08540058c39052e00bc1ba80cf1a9a1242067c35d013a0854099409d99da54f4017835d044603fc07180e10536095c16d82cf01a20dd44ab8239013a048c067819f0267)) (q (ReplayFast.packedGroup 6 0x53e005814e8557002ca814263801e098a154c00b05c10a8e0058924814f003c053424b8016092a14fc00b29a90a6e005830e852f002c4c8429380163742148c00b16790a1e0078c48850b003c94e427f801e256213ec00b13a109e6005951284ef002c4d0426b8016517212fc00f14e5096e0078a688483003c9ab422980164582111c00f1a7108860078a708433002c6f94217801e34aa10ac00f2aa9084600582ba841b002c51b42018016263a0fac00b130107ce0078adc83e3002c4cd41e7801625220eec00f28a10766007902283ab002c65141cd8016552a0e4c00b11cd067e0058bd6833b003c37b4187801e37020bfc00b19f505ae0058b2282cf002c6da4161801638020a9c00b127d050e0058dcc8267003ca58401d801e0072091c00b2a2d047e0078a7e8233002ca5d40ff801e1ad207ec00b23f503ee007894c81e7003c49a40e5801648aa071c00b1ae90386005937881af003c48440cb8016032a066c00b0199034e00582a281a3002c10b4031801e00c2061c00b1369030600589be817f002c4c640bb801626b205cc00b1379028600589aa80e7003c304406f8016269a030c00b13c1016e00589ae80b3002c4dc4053801626da016c00b1391007e0058a0c8037002c4e54015801626c2007c01b001700b40c3954f00a6007c005829b1221002e14d8053002a007c02c877f001e016cab38241090a002c9108aff0829002e02d800b03ba005400780590efe0904242956701ca49d408c400f99da016c005c0590efe1ddc00a82970536003c005932b018209042c093ed2576120c311405b80b2007c029829b00b61be414b800f001615cc298405b853e26ca02cc01512f60a6c029800f003e339c18582b9056e0164108922d00b649dc099405b802a339c4bd830b0572321c00782b7053601641088381245a1d5424982d100160a7c1e786d701822aca02cc01519ce25ec18582b9190e003c168829b00a6002c00f826b249e488469881d480a7014c14d800f0016007c14b806101fd014e00a800f00161bbc1968ce7292a25ec12782ad00a608440618b2719da038415c82d1039209ac38e82850141014e00a832d12f6003c14d87fd24260e0200aca2500a62ccc007801505360d7490984e080a7007c14d8632802b0a6c512800f00160d7400f8a3d003253e414f8bc109fe0c4c2b38276801f0054029801f001e0a6c0ce400f803e00540ec829b01ae014c00784d7017e02e44a6877729ba2c12007c211027604e462680b9001d014e0b5813b02a5005614d805300de016c6de80bb29ea016400a814300e50166029806f017653d46738dbd01a20a6c06b801f142a2894865804702b2016416a94cd03e502ee5d4805280b701bc14d829f00b60cfc01582b711c5016e00f829b00a601bc9099221008e109402d406f80a60a6c00f806f1b7a034a037c0530536007c14f8dbd01a219bc02c82410e56358ca18406184b233c4071405381760184029801f05360a7c0e88a4280b3067c02c406180de039402980470536035c00f82970176001c212922124ea0054512815905aa03ec079819f05a601840f9809b04a6206a07dc23901e753ac02c401581ae030411c83c92a6e0052060c97b247e08644ac40bb8dfa014c0378495008e001c21286a701e6097c328406f80a601bc039c047003e001c212807301f6093c129805901fa030405d89f881fb0064a4182210dc610ca07dc6ef0dfa011c003842501ae52548fa8259064e006451282d328c901ce14b829b01ae2854910897b00e600aca4a919902920964427935b033e08e496480bb0a4e37fc4ac4073852e035c1298059018202ec4a692e50b22213a037c01f053603fa029c29b003e0cec029806f01fe567c015406f85360cec00f806f00e6040c3bf824112220a5c15b858106a901ce14d94a722de15a418c829f0e520cec50887790e82090455d84350bba228c44b8c0c80df343c14d833b003e014ca3c824101ca2a2c037823900b20b9c12c80fd144d01be14d833b00de007c029947904822a2ca5380d721aa0a5c3498355056e33c40398445150501ce304825907ee255a037c5ff057e0a5c6ea40538536014cab3877f0ef251e4081405395020a6c19d8053056e03fa029c29b067655fc2e6805301760a5c07d830525ae0b740f3817f00e5014e676849121aa0d4a00fc1f10536047c111800b0c42014c0918549187205ac457842900de54f4676825305da546400f955b0676529c6a98c0f02c20d5c3bb87790e7e1904609416184a60a7c14d82d306860e64095851709b22ae200fc00b02d6088c6de80d1042a1cac37a88610286304c1ab82bd003e255a0a1c29f0b8901be09181f1023e22bc2148c39090a5474244800b00de1a0c12d412381be07c408f800b053e22bc38e8a75024654f467681cd07a207d2091c1f101be047c457871d14ea014c310800b04460a7c21883f107d203ec4fb8cbd1502122403792cb28a2083208fc1f104fa047c091827900320a5c14d829f055615240a185a109060a4c26c8bb2828733b414d829f092216045599369028619ec1c093cb066e2732091c11f03e20134091892b07ad048e0f8811f04fa006409182290176013414d8161121217ac9ec85268247059c171411f852e07c408f804d01fa03ec10080190ca62c9c09141f583ea4b2a13ec1f104f2) (q (ReplayFast.packedGroup 6 0x307a0edc243029e076c16d804683b7387c0208ea103b63ab2121ceaf00823a841a182711c3e090c50c825a84e308cc0208ea10912025c071827101be011c72985110b25090e1a180411d423abc70f803d04b609c42418ea50762196c0448639008e0b3c745861504a639ac75682430c5a518a138c04118723a8212dc3431d5e08cc0208ea11ca61d347528483025e3a9c2828b32846701047508463168a0bec752404180820ef412d823284d34a44752425b84e23aac12d814f1ca64d741de826884e3096c14f82771d4a11a4149814f04e109de1de825b295a09da14fc3bd04d20a4e1de827784ee0ef4119c2331ca5010612983bd008109de129804084b70ef402082531ca60d0c75082771c3e096c47942779d4211cc0208ea104d2094c138d4351ca509a67508eaf28961464289834319ba3aaa020ce6b1d5a3a8412c8041029e324406c40419cd63ab470f80411d41096e75085191d5d08ce70f8ea1182e2b620edc60d0c4211e43538c3909063a9404483dd119e23243ee91cd1b2a0d0c12995631cd6100c61641cf839e104a00dc01b03b6006c2638bb083b7475400b8276837b005c5404169883a1f0a0a5c4090b860ccc2b68b0d0daa0dec1bf80d10f42484c38c86e901a605a416d952f02964ad412c828b085a06f4a04892d042a0f7a0a5c28b029505a636a87a106f6470c9098b0d0b420dfc06883750a920d740b482e3054629020b4c25301fa05a20e0c29d08d906d6134928283631a7425741178bde045a0b7c47909a505861c381da803b007426a41318d3e4a22002c4fd000904a60ac940c8233005c347408d8df2023208bc5ff060d044e30c92ef0f7a4c22088c8bd098e182a07cc49d050d03c6265829281d30cac15840cb89de25d2064c3a5036a034205bd153223e494a051c2cb038d01c60949032804f08cc1a14023804610cc14e88b3002e1524019831505220be4a7694e303ad008e00b8403014610cc2168dd30a9227d4051829d26aa0a6401181e900d601a404f859f004d008e006924b0532028c9aa8022804f30ec24789430b920ab45518eaa8047062c011918314ba2a041488af501ee48442498a4512bd008e1148d3d0d8a0be200bc0710866003400b8071277e0d44438868d2a7e008c218825907d60a643328a7501be084426080630796181c01380f0802f01c49df953f14ea01c4219953f04ae1a3400b80230806095414c868d092a1a7419280b7299a013418782fb0556117c24491c70316047c0f08d11199e0bac0648e471cbe3bac21b8e70819303247ce9063185e417c8128abf006e1fba064c69d007208b440291e3019232b48d0919d03424012064d0711f96426a05bd1a7073e02dc07b8162816f397c29a8eea80e302dc03888712a7e1a342148e11025e55c205bd53f299d01c6a9f8071299e005c21492491c220bec21d4071a6aa1a344c2953f00e24f2c2b98ac515a501c60068017080601c422f80cd15aa10a405b4071801a1a3434e840300e23bbc73085351c5a533406682ab2b223b24701818c80e31a34a9f8071299a0aaca674071aa7e1524346898526aa0d4403881d7001a005c07c812b02b2556c17b4071944a529ca768a21160201c205bc0b708f238b205bd1a70d3a56e423c833907063dca038c54d256d005e91d953f002e02dc3d587a30eda1dbc34680230192014430380270222044c08a83570196244408b807081974b8c37040c9819210ca00bd23b0ede54fc3468017019655c45bd80512a41032e00b923b0f46174c56980cb0f5654fca078a751f0a11e43bd4017816e48ec3d587a32a7e1a3408b8017004e03a412d956b07d202942278a750ae6483408c85f501bd04662e482cd04ae4f7c39e41178d1a008c16540cb8d1a533402480ca816f02dc346802324761eac16b876f2a7e0a64006825901924efc2188cf10dc2009c14385f50261032605b923b0ede54fc34694cf0852096c08b9570816f48eca9f868d0046014402480170f561e8c165925f0ba62b546794095836207e4a6585cc80ff11e405b404587461594022407d80fa095406681c500fe05bc1d080fd219901fe03f807d019201f418483a1019a07140dc90cd0d320a7c07784a5080a09c203fc07f086601f41d0804d02c20a7c866407f8b3201f61999355019a071409b807d093e0c3c17d80952ad6013417d8313023250e414b85f1054101f603e80cd038a04dc219807f08e62ccca9082c480ff095c06681c5038201fc82441c180fa100c34e8255019a071409b856500fe424c656917480ff01f421980cd038a04dc23b8b332a422eba03ec0cd038a095c09b807f29061a34a66830f077234341a2807d03810d1620b84190df63bba0d7c4b90659002e00581ae821b002c08642b380160aca057c00b015d0cfe00584b4867b002c2f6432d80161152096c00b02590c9e005894a801f003c2d1431580165652189c00b0b7900ce00580328367002c0d941638016058a187c00b077501ae005806a831f002c0c7430d80160cf2185c00b0e250c260058e06811b003c0464307801e134217fc00b0ad50bf600582fc85f7002c1c942f9801616320ddc00b03750bbe005856285db002c3be42eb80164aa2034c00b00d10a36005828c85c3002c94d42d38016180a165c00f29550afe0058a9e8577002c1f642b18016530a156c00b24ad) (ReplayFast.packedGroup 6 0x15c00b801303064b7409a82990a9600dc0069031053a0c2c12780630866418417283cb07922594a5f808d08a60772031c037026a015c0069065002640c414e80170616060c14c854b060208ec731845f0d3a10a444089f52096124c1e0809b00c6416c01d9021057e13ec32e8fa103da079c08e818f020a036a02bc0370d3a01b402b868d2a72003473184230af2418202bc0130306364434e806d006e0034482404fa60e45f201bc089026a117c34e8037000e013c822874b2321013e1e08037000e04d422f869d19a2411432e874f00ee120c86c4037826a117c34e8037009e015c03c80770b6a19744688d2f101e34047b64079890e16fa03bc3c1039e431202bc3c1026a117c34e8483090a015c32e90d91e7600fc63790da80af0a64115813508be1a746978078809f0f0430c813508be1a740278483090a54a409a845f21b23eec79d8197242203dc743404f84560f0430c813508be1a74027848704de08c44049237248a0634862404f826a117c34e8619009e16d4468880f1a02076a027d0d91f76351c86240378c3204d422f869d006e3fdc0218c4519a2235c40285e90caa433c4138299068e09b43c390f2806f00dc8c7813508be1a740e19355053a013c7bd8d2f0caa197486786291c05013e0f2804902ce04c201bc1350b42122c01b8ff7053a168409a805126aa12440f280e5026100de30c813508be1a740218c4519a2235c4068655219e1f7409a845f21563dec0cb80b50102380a009c13508be1a7402b8077009e121414c82570026415c8c78edf006e001c03d95ad219d00de3a790448027015c09a804f053a095403b82570532022473185bb04ae419424281e51f4200dc00980070e9e02ec0f480c68177095c83280070e9e4d54242804d0626079405d81e1018f55ac01940bb83ca072c9e5401384ae405402e821d07624d5402681e508be039403d9021259a024c05e81b9017600240188101002621f48b4945b092a15f40a9811b20b502ee66d852a8113196c09a845f0d3a334203dc04d05d5013e03b81350922022403d8077026a117c34e82990b0209540de80f700de18649778d2f009e55dc90888050bca195c042808321b241cc0c9882b050211f40a09390811301ec115813508be065203dc057011201ec78f4089811200347314089801a01dc09a845f0d3a0a642488581204249943ef88d12b72491203bc057062204d422f869d0912120c0068255053a031c78f9057202a398c02e821d01120ec407b80351a46247c05d87d50fae1f7c2ef882b0f5e11ac468939128a601dc2f081450186108c3c9812709bd031e02b8135090612240638e2f01ab1d3476f40c78c32015c09a800d0532120c244845f0d3a06546e2874d01ee55dc32a804f168e433a02bc23301aa031c9258057000e08f4468880f1a02233c432813508be27cc731423d826a117c34e9245248e19dc63d8655047a121c85590ce847b42ac86c405784660354063924b026a117c34e82d700ae554c6809435101248dc9238cdf090e406202bc0d505ae08cc06381350d3a3e844a3805720ca121c82b865b0856398a02bc0c7026a117c34e851500ae137432a90ab204104163a7810484670354063904b1da2031c925813508be1a749229247218a0f048b241db988a3fb206ac13501aa123a0dec13508be1a749c58e8681ab04d422f825504ae0a649258581032a06f40ed84032aa610cc2168e6301aa40520edc2570532160409a845f032a06f434e806d1a1a073e34e813508be06320dec13508be1a74862938b2095065614c8078826b06f409a40798d3a38bc78f8dc50cba196c03c8f3a826b1a740368135032a28940e785611665073e77580750029065609a869d00da02bc20a41358d3a06ec03640d588520e14825409f86220a6c19e406ba19a02f455981f70861018e04f806a80831d24031401988de56d2002c0190082001201ec60d0dce08c2002c0051ca63ab435382332089001675686a70c1a00f400280191d5608cc16d82cf06863a2c75786b1020e561c47c88d911ba209c91b8ae50ce60cdc32d826880c7145c089403d807a394c73c865d04663ab43538cd0807b39e4002803d05b60d0a01ec019007a0106ac38eae807b0064755823300823a840318ea501aa233c3ee803d05f6387a01ec197007a507a031c06301ab3abc32e82330c2a04d43394063886a001400c8eab0466010475088c7119a478c45c91691a52125429f857d1d4e035406f82cf1d5e3ab44438e8a800b00647558233008e1d3c0ed8ea51d5e18540028063039e0d0c73c8517054e361c30f8e8b0af6352c75340059d5e076c752865b00323aac023874f0466394c93180052882231c753800323c6065449741cf80321d7c0ed8eab008e1d3c0318343039e02640e48d11018e175411e406383b60064031814f0921076e02380411d42076c1a18063090a387c7568eaf00823a8400c8eab04661a9c63d88c9239a2344407860d0ec6394c2ed80df021210a420194a51d45018e00c8eab00823a8411980631d5e1d7c09a83c4839f011c00c8125039d076e00c81250082076c75041cf839e387a0edc2fb0871006611980411d423abc0ed8489012e018c00c80df1d5a1a9c22d41db83b6394c70f803f00823a84757861504661d3411881351d4a2024241923700c6006459985e10d96)))) (q (q (ReplayFast.packedGroup 6 0x5aa090c5432796173453a854723264674801919f1a4e3ba208ec99723b5046e05181198996058a088c32f05cd03ce22183e92ae61284272949701e5041626080be820704dc0a781bf05bd040619588fe804f0d0c20d80270e0e401207ed39f006503d6353894081db486497a40e9911623aca5e40978e92010c16385e9160d01de477874f000d013603d8097085201dc026803281570cbc011404d890a12240268d450816128c15581e102ed01de0748429012e0f24242804d00660c5c6a2939f03e646fc0558077058653ea074c0e9012e10a46a2803281d307340a78097090a12240748d11227e00ca074c1cd04a60de41b9802f0065039635882c681b709d4011406180c2132c036406f8146132c037403b88e600ec2d7842a819f3d942018b33144a075c00d90cb000e0e6c06740d98d4e01b2069c5351d9501ae3538e628003000403540c7800203a205dc00102990276000809c8157000418440a3800202aa04fc00105fd025600082fc811f0004177408d80020cd2044c001051901ee00082d280f30004158407780020aa2038c0010545019e000824a80c7000413e403d800209e201bc0010b3100d600093d6806700040a1402f800203f2011c00101a5007602e87c0802f1a9c21284aa8027052c38e400d98d6213a001c0cd00fa262429b908880030a7400680370002000c188829b002e00745fa833c800700340008037086600742188299002e0964172854b0d864b7429d8cf100062a046a58d9d0265000e0179310800300d4031800d006e005c201801d26aa21c414c80130d3a000c0c1823b00d200f4925842d28124ecc2a591571ba6008c019829b056e0ae4047806728c2203440387d1239a194432687090632189c0008a1f01ea3e6c42b88511152207414181ed130e28e2033c15513ea019c182810300e20b540fd903880cf01a41068067013602f46e3812c80cf53fc15f80c525460a5a01ec0350532003401b8063000600f400e935508520bec0268185062601dc033884920a101de00b818300d200340bf81a680cf004c424917b0cbe432201ec035001a00dc201801d26aa004c34e83db000610b417d804d030a0c4c01e861300cd00f60c282fb002618ac006803d1176477c437884920a900f6009869d0c1a193201ac00d0006003401b840300261a7401a8613007a019e26694a4807b019c01a800d006e00f403184031e9e004c34e9461100e473434d865080cf00d400680370806094201ac00d006e00f403184030532004c34e8067006a01dc3068079203616040b7904e80f311e4321926480ef0a6400680370806018c01e806701ee00d4009869d0c1a3412033c0130d3a32c47888f17075e5294315805f00ce22ec77a91df10de0f9c78c85210b023c3c10f86ad254e3c6c3578f20807b003401b84290079018e2e1800d003a00dc00b809e807b00dc219803d0b8615ca01ec03d006e10cc2b68017003a027a01ec037086615b400b801d067e008a019c037002e0be2001c037002e0be400e80370006170c01e835d002e00cc107831529520e742f18290807b0ef400b803305f2083c18a94a905221b2c2ae85b109b2147c188812505cd000e01e8037085a005c20182990026015c001858105c2396c32d822716260e8c0bf81b2800711cc9258037002e100c00e829900261a74728865d00ee018c023803305f219dc1df8361118e000c3c1407787fa089a031c473085a018c1828381008a0364727825525c25022031c42d080606b40df81b9008a00240a98ceb1ba6189202bc4732aa500f601b80170d3a395c02b8e7d15020a642c08ec31cae004c01b84030a6a388c04c842d086600f444040578cba2a0422f8cd0806f0a64009869d00da105c2128057006e01fc7118d0d10d634bc761865d0b6500de02b80370d1a54e4009869d00da1094210801d26aa0a640d7845f00c601e403b8e2b1cbe21ac76e407988be1a74241858108864f2c157407789221734562856e80c7015c01b80130d3a01b42128421003a4d5414c806300ee1604567956b0bde558c0e340779afe05e44248077090655ac07680a280ef04647744063806e4d546bf868d2a72004c34e806d084200741ae8063098e0c9c0884063898e084202bc0370d1a54e4a66805708be018c2428489009a0aacab5822303c205dc0ea80130d3a01b421284210af23ba47768e5f0342391a031c03700ae117c34e806d0d1a53340098425082e0a6468680630b02122c761803d8246011401e4063aa5239f202bc69d035e01b201bc69d061a01b200ec5c3130a1e8c91d93670f8a0d742d082f916964ada009c013030604d402b8299002e0074345868900f2152c96e80370a5e52fc1e48432806f01e402b8013002e060c96e88b300c604d414c8cf10a960c0400e8689001a00dc731829d26aa21c4201869d05ca10a4825807720420f0442d848e80ef00ec818865d1c1a24e478f874300ed01e600e813500ae003401b801320620a7400b842d07921a5c2e1830b109e286c2728c6a803b004c0c18037026a015c0069031053a005ca9c830b049e093403c842d109e0f2c1e48a1b243e31ac0a881210d86085c018801d01a229f203cc0370026015c0069031053a005ca9c830b130a398c0c1935510e20a642a5830100c601dc78f80f7042101de034822901a2040c04a800680c7) (q (ReplayFast.packedGroup 6 0x219409f80570a0200dc00585cd1c4e0cea055c6cd09e902a626280a280eb028c02d8aef161e288c49e92d113ba0bd202ac011052a015411582591b920924139806922310156008822b04b2092414a82731452001403a80c2802302ac008800300460bc408d80550006008c00087210456492c118880b107e004461f876f04260bc41ca813b03160ba467380fb102e020401b8b4b01be0c7405b816d1049015600880030456096401182f10146018c08c80030572093405e822b00aa042a016c68700590046008822b04b233c4054842f00f502a60518011023208ac01180191a1e51543d4952f0c8901869508ba92a55004600c800300c2008c1158259049e188c05480011eee0044115871d23622d2c0ab40618456492c12c824f05d200640018f77045e20344058865107e008c1ca80010656028c31180a90022548403040a98f4a1cca030c00700ae0c746718a950c8e2b6202bc047000e441c47891028033000c11582e6802303c405140098d4e12aa001c2d10592002400184328013002400180190456492c0228231101a219400883c327aa117c071838c8023288c02b80051d8e057471f4009882a000e1648003001200641158dc92aa6117c07180cd058a06b40dc86c306f201c445a40098456492c0228231101a1f4440291d90032000c054835d054a188c12c823b0146026400883a700120a541bc837b051e01bc06681d70d0203a4411881f0fea211403093b3012a0c0c180827f110607f432a86610916168413081a280c32c0c6d180608023028c011807b085a09ac03183e926023df407a803c80070064008850f286a117c0668379045601c4201822b0a1e334ca1a845f0005004600c840327fe00441bc83a7052a07c431e857880234ffc115808900e2004406980e3090e3792069c403175e4fd41be40118456008c54b82750146026412e880523b2492c0699119218a356400881291fd9034e051842501331a9c76540198592018c00c80990032100c249848f0f8e250429a8f04813308ac3118055085a123c14880f905820852027c0d31c45006600c822b2496013c04c80d902d2050c6e440d984560114118812310190266285807f2869013e00c82a501b2013c02b8098809f08ac022924b046220343f380051c4638fc2858ec7009e05741e380be81b30064152845f009e015c20a8a2280af496c780404f845601149258231100a476440680051c4638fc766850b1d8e05743838113193a0c843a1818b072a1e04653928d1cf9006600c8057003208ac2b8880d0fa2492c02791791d9644647f6867f02b21b1c02e88df22be42549fa916a809f036400cc019082e143c5b39434803308ac2b8880523c605148bc8f6d1d9644647f6804102b245d446f916b1a9656c42bd85870a5e00640274145982e48e435384250e0a388c03f858282872b641e9413f814604f626581f482730ef466b9552826f0db406b413182623db2084c00501ee0ca2047c4cf064500d62188a7507d2023c01a40ff852a01ba067c4cb0145029e1e58483014d029605f81b522b60f8cab28a30806f00dc0db813b0272027c052931b05e20eac2b9877100660fa41118287026e12a2052c139013e008c07f8a45019e096403c80a4819f008c07f8a450272027c129800f014b1acc07e40378272027c2a48125006e094c0848101004603fc0078a45027e02943598cd6814b028c587893d076a288a01bc09f04b205ac0d581b7129e0b2c09d81390b5602949818036814b088c052840b03fe4e9204fc70d066615cc197829b013e095418880cf00c600c419e40cf8b8e018a04fc70d04aa0ccc2b9809f006200ca04fc09f0e1a0954199857326ce475c31482cd065e172c3348461019e04f42f7802f08b104f6039844d0065033e2d0832f013e172c33482cd066615cc230870d04aa4d9c8eb874304ae16ac0c0813d00a2188c0398655019d027e2e98333064a04940a2809f06660c941978143142201b455a81d106ca2b1c30081730f1a2aa20a2c257028a120c3118333059a10b42b985cd07de11842248072828b0cbc50883330622008c252833c8287100c38641378ba61724227825e826b028c26580c0826701e44884131a4c24312096c013004615cc9b68032824f028c26582108017002c068c42901fa008a005c00b0806096403c801302c6244400291830ab1002e06683050432034412c8071085a01e401186b3001607e417382e3069206249808032824721944f940ef81de1a642ec828682432ebc2d4411d9c4e1604abe403187d2351408b83f504ce10b41e483cb00e6098c274803082230674320400f8292003c07385a480831204020410582921674073828482030bc42bc40c580460db414740bd818a02f401840d78f5251540804099820a2892034c6a7014500061828049029e084c09b837928fe30fc09c8771052a0004111806904b100060d4804903f2026406b81f70ae6129c0004099817a018a004c36d0011012e079857280130cbc088817b04264d1411a82950eda0d642c08bab013217bc2ff811d033e053c02589c1057a12240188241001210b40b5411d920e04440bd93450eda0d6414a8bab0bee084c43481b305cd0446182832f03e2086408881c90096389c0b3897f06b24cdc3bb876d0ef21cec68783ab04a6077c6098641023a048427983f307de) (ReplayFast.packedGroup 6 0xcbc01180a304ea22642f382b5066e00bc1354025801208ac7f68045045a201c8e68255298a3ea200ec0031dc23a4c22b8e80801300242dd80248023117ca744009802209541888009008e01a47398e2f0c3227ec40588b9005a0144779874b003a027c77586751dca04bc5bd8339087e3b7a00ecef30e9627ec40492371016213440687dd007e18640018e9b047e3bbc240819b11ea007405980b506d6179493780ac805b00240348011008e38bc0018e9b047e3a1c96186951dbe015496182d8803b03b463d8ef08013002419c825500120044003801d005a010c30c8039045a202491b880b117220343ee88051056010202ac4831415010e01c822d101248dc40588b91f0e043c7c79263140e13dc32d8f81025e3dea016c01d00720024116880b117200b423c80090022001c01c822d101a202c45c801d005a186440492370fba2014415825500830c440588027a146009c8d0402d80063e1c7c58f47150a3e3a00ec0110006007404f8170803b002419c85490022002412a801f0039009e30c803924c603b43a585e50bd2195c32c9391004e1b3a00fc75f007208b44049237064a0ccc18880770bc24c2432b8659003d009e3ca8686803f03dc354802d003d007630c8039045a202491b880b109a2014415800700063e2c7a38f3318f61d3c8f7805d1a322c1c7bd8f3b0bca091413a8d4d066e0da41b384bb03323e047ba87731e150026012801d0032117ca308807239a004412a931d08f2100c00d80390012130c3a58f34804b000c0088170803b00640088255000605c404f8391098611dc798401b9e4e3d7c1c78f628033518440391cd00b5004612a832f00060b5c008804d057601f4011845f04ea006400d8e4b1d363bcc0728eee8037006c73a841b1dda010c35384211959006e00d801d0842187200ec0031d2e0394774401b800638e471a8e471c921ac431686a70e06133c3e54019807208b4406880b0fa222e400c801b2152468420d805d08461ce200dc0390036007428884230645007600190f901ca467200dc0031f7e40145429008803300e41168619100a20ac2e880390032106c01290a7084e023a00cc8051056174400d84bd0032428200dcfad00331d2410540118032004416b822b234e08b40348e4b1c5e3bac779804111123bbc772812f01a9006600882d70456469c1168805104e18641ae832f000615240348e4b1d3638bc77980411bae3bbc23c86050032120c76f401980360594512401180220ce4013801105ae08ac8d3822d100e473440687d1100a20ac23c82d704aa007416b805504aa0cbc00c405580060194043402780220ce412a8011065e117c14482d70456469c1168807239a20343e8880523be186401384791b623caa013c82b00a900460088026803b106c7c4801d1e69006600c8d7300aa3cba032c0031df212f47a1402785ae08ac8d3822d100e473440687dd0c320d74197831100b6009c03280b101ee55dc92885852342020429180bf010a020c29e807480cb3e1c7858f8f0a222da2013c00321f202c47a34011865e0b5c1ae82550622009c00d8a25040e0e5c42a88930512152411591a7045a201c8e688051056477c0dd805700b62ccc0088f751e663e3c28287b9028e0192013c0270a9201cc040c2d70456469c116880d0fba18641ae83110722181407b957724a2161429180bf010a020c10180752322120c2384075901622e440288270d622b9461b814101ba058409586b680e7009c16b822b234e08b440391cd101248dc40288270c320d7412a822b234e016c7998f0b1f1e32d402e8dd71bc2025c08382f31f16120c7bd83b1248e299c448878f0e8a0d8c04980911095016e3538a030bca334202ac0db0ba1009e16b822b234e08b440391cd101a1f4440291df0c320954013828900aa015e0dd825080ab000c7a38db11e81009e16b822b234e08b440391cd101a1f7430c802700aa120c00183910c0a43ca02ac003072203dc7df88fb21f9009e0018f47298a3c8a012d0a50ba23bb200ccef7071e3c1a008c2511e15000e010822b0006004400c8025009a09643668026804b0cbc00082e680330064010c333064a046a00cc22b0006096400882e700a2006401086cd004a0a54013c1330e450096366818b04560b9c12c80a300460e5461f8b4b0c321dbc06f822f0236202c174824d0dc220fc426831d0102376405b836b0ce22092010c011003208ac173800300a20964010802300ce2a5c294811f00c64c0c0194021800608ac1738051006e07bc08a8101187e243433180d70ae610a43b7959a8033004411580250005004616482d10c3208bc405883f00220064002834301be056c04a40198e3a08ac12c8133072a0064174811a80330c6c18e802702b2057441e401184560b2412c801900420e9c14a811b0592004409b40218046000c03d842901f9006611582c904b2031c00c8003085215cc92c806301e600ca00cc22b04b2031c2bc4011804218f2001c22b0032492c12a831100220a5413a8003054a0b3419283330c4601141188805105602a401e80570d8613bc618943d07aa099403991d700a9015e7d589410ba22e0a02ac0a30362016c5778b0f165a288c102939523950066008822b04b2092454b829500060a9402a8c31003202a4115825904922a5c055823b00ea08ac925822f101a))) (q (ReplayFast.packedGroup 6 0x11489780a0800700143d4836d0e32139c05040018012001400585790806000405180cf02c612fc01980630006012c214800c8017025405186a7002e00440ac800a8013001407f8259012a002400291350f520092004c005226a075c05181c102561a9c00540078012028a002c021000a036c003811b006a151a003c127000b1c74003801d046e01ec0028dbd0ada04d400280db001e1b6c00c8032801f1a0c01e800f029e00dc5bd81d70ba6497c04e9106801f2f440b840078e3a028c00e807b000a036c09e823704a636f4a3c801b0292003c0038509005600bc4fc84292522343c01f8121091e259a00ec0a30082036c01c9479003a00b409f4007846e094c0a480230472006c01d895504f6009c08880288007492c0038003008603dc4194025aa5e0092007c00f00dd011613a811c8007000cab04043800601aa020c003152100fe2ca806e80770f540374029805201ba01cc28b00dd00d6a49806e805f5434037402da74601ba013c0e700dd009613a863c804703ac037401f84ea078a00dd1f100dd00669cf806e802f000c81840118006398a005c0031f4100160108005025a008438e800b04a6008c11c82cf020a2444010871d006a037a005c017004200141bf800a800b0084008825305b60b3c11b82390046041400d80a30032470c01e8005009a0bb40e2813d0b1d001600880230042028c13a8253059e08e40828403003e04f400291830d4e04248428cff2231007e068801a8033004401180210031006e00880210e3a008c00cc253059e08e4082811a8023000c01082590022005c2b6802300f2019c0388089152e006c01e80190192088483b85cd11da1c4200cc03d0ada006200dc429011a00ca00cc00301960b8a00bc6cd0021001e0018e191e3e001c78a40118006008412c8079014624445484009800656ea003c6a70075000e11580070012000c16f8b5505c5002600b8403002215c44068865001201fc6b5804e802f005c008800900fe0cb200bc0110012117c03d84032aa6013a008c0630456001c12c8009000a004414a8249027d004601283c9002e014400880190456001c12c8009000618bc678854b1b0a006c00f81d2804b004400c822b000e09640048005000621fc38e82950265007e0048e2b044a3b7200dc215088e0d0200bc0110032001c115800305ba005c06780a4803310a403d4011802210c403d4017800e08ac12c8a9701890046008800900fe00440048cd70272013a008c0630456001c00182e300a20b7c03d83c9019200cc07781170046061ca64811a8013005c05d800916aa08ac0038011007208b440391cd003209d454b801b2aa6016c098401b801200641158007152e09d45aa8011007208b440688650c3227cc0038145026100660048b55002200641289553007208b440391cd00b63db200cc4030022001c001822b04b221fc66b40118022005e001800704560b7a008c069002e006400480af16aa0944003871d0456096401c822d100a476400d8f8f002209d41248a97052a509c9f38c791e75006e405883f101a1f447ac8f87016e1c040af8f7502ea0c7a00bc019084a001c201871d0456096400184231da6155c43f845104920a5417d80170401006605480190456001c004800300360b7a00eca9700dd006e0268039045a20148ef812506ba0ce41288f8f196a01ec2148f7500be17cc05186a9096e0f942f28631160e0d8c3a487f71f1606940e181d68033013401c822d100e473400480070032117c98e82890806015c65295a30d363d3a00bc4230d49004601c822d100e4734003825100b63d62004c0070456000c17140078012004401282d7000e011c4fd8805045609540d9801708be11a4086801c8013001c004807f002f004401282d7000e27ec40588b9101a21940048333286a35ac20a84030006027c2ba8e950a5e0cc42c58ed90d6225aa008c02505ae001c02389fb100a00240018e8f1d9a115c73e82b3004a0b5c003804700123b340018e8f0d621d2c0088ecb03d605f404f8ec680230024003802505ae011c7668721013203b2003c0250006001c02481030022009400b8039045a203443282d700120ccca1a8d6b003e1052003c255002e00e41168807239a20344328805004a0b5c0928009004e11fc016809f197237242e7800700363e3c1238f34803711fc22f80031aaa293c7a1808b08ae3ce2003c01b000d00b623d847f075a00e430c8003043643dc7a28f311f1a107c31686b128d232b2013c017007208b44049237101622e44068865100a20ac01282d700120ccc188899d286a35ac003841d004e007e201899d013e413456485890c363b6200bc0250006005c081804929d2005c0048039045a201c8e6802505ae1864115845f003e52b404f8433082a01b402d81d104aa06cc8bc90c10321007e0128003002e040c004848b0136038200bc02505ae002401c822d100e473400f847916ce1eb400b401f804a0b5c0048039045a201c8e6880d0fba186402d802d1eda02c400f402d9eda027c0589170804b00b4239822b00120114116880d10ca00940168333286a35ac20183b919ae105428185750a5e37ac772402d804a00240348eca804b00941158009008a08b440688650c320d32012c009004a0954034909500ba002400190eb020e095484a822b008a08b440288270c32) (q (ReplayFast.packedGroup 2 0x1c060837b00c1001e04a820901461a041c588b1097e016400a8033088610cc00f92752752076424480a6800715a40034001800a000412980ff000615e4001803300c600c42b94003800a44d40eb82030026028c340854900f615b404a81c10ffe04ac06780c100a61e6c9628da71146229402c80030fe6) (ReplayFast.packedGroup 1 0x141978005000203fc03d8095019e1b3405c81630ad2241c0018253047208dc66a80530dbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36308 : (runProg 6 (evenMask 217) (s36308,get4 s36308 0) p36308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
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
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7162 u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z4888 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5778,Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z6676,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z194,Z3691,Z7338,Z194⟩,⟨(R Z1153 u24 24),(R Z5045 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u54 Z1944 54),(R (R Z6018 u68 68) u116 116),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u63 Z2815 63),(R Z6785 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3885,(R (R Z7631 u116 116) u122 122),Z406⟩,⟨Z1381,(R (R Z5352 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2144,Z6190,Z2144,Z2144⟩,⟨Z3082,Z6892,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),(R Z4665 u106 106),(R Z7784 u116 116),(R u79 Z657 79)⟩,⟨(R Z1550 u86 86),Z5600,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2312,(R Z6446 u122 122),Z2312,Z2312⟩,⟨(R u127 Z3258 127),(R Z7024 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7199 u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1835 40),Z5815,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2577 113),(R Z6720 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7388,(R u65 Z237 65)⟩,⟨(R u88 Z1228 88),(R (R Z5086 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2024 u104 104),Z6062,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z6819 u68 68),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4162 u106 106),Z7656,(R u65 Z452 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5373 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2189,(R Z6232 u122 122),Z2189,Z2189⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6916 u122 122),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z694,(R Z4749 u76 76),(R (R Z7847 u116 116) u122 122),Z694⟩,⟨(R u88 Z1643 88),Z5654,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2348,Z6510,Z2348,Z2348⟩,⟨(R u127 Z3291 127),(R Z7050 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,(R Z7247 u122 122),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4984 u76 76) u106 106),Z936,Z936⟩,⟨Z1896,(R Z5850 u106 106),Z1896,Z1896⟩,⟨(R Z2645 u116 116),(R Z6739 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z286,Z3797,Z7445,Z286⟩,⟨(R u90 Z1271 90),Z5147,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6104,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2956 113),(R Z6839 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4276 u22 22) u86 86),(R Z7694 u116 116),(R u15 Z518 15)⟩,⟨Z1465,(R (R Z5395 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2237,Z6276,Z2237,Z2237⟩,⟨(R u127 Z3166 127),Z6962,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,(R Z4806 u106 106),Z715,Z715⟩,⟨Z1734,Z5722,Z1734,Z1734⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,⟨Z3326,(R Z7106 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R Z7284 u116 116),(R u1 Z100 1)⟩,⟨(R Z1048 u22 22),(R Z5020 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z1925 40),(R Z5970 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2738 113),(R Z6760 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3848,(R Z7575 u116 116),(R u79 Z328 79)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5192,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2108,Z6150,Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R (R Z6862 u68 68) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z587,Z4534,(R Z7740 u122 122),Z587⟩,⟨Z1504,(R Z5447 u106 106),Z1504,Z1504⟩,⟨Z2257,Z6330,Z2257,Z2257⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6989 u116 116),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4867,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,(R Z5754 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2510 49),Z6608,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,(R Z7125 u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7167 u116 116),(R u1 Z7 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4901,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1822,Z5787,Z1822,Z1822⟩,⟨(R u113 Z2540 113),(R Z6688 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,Z7348,(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z5056 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨(R u127 Z2834 127),(R (R Z6792 u68 68) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,Z7638,(R u1 Z415 1)⟩,⟨Z1389,(R (R Z5360 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2148,Z6200,Z2148,Z2148⟩,⟨Z3089,Z6897,Z3089,Z3089⟩⟩,⟨⟨Z669,Z4721,(R Z7805 u116 116),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5608,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2327,Z6456,Z2327,Z2327⟩,⟨(R u127 Z3263 127),(R Z7030 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z7227,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1846,(R Z5821 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2596 49),(R Z6725 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z247,Z3762,(R (R Z7396 u116 116) u122 122),Z247⟩,⟨Z1248,Z5117,Z1248,Z1248⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R u54 (R u40 Z2873 40) 54),(R Z6824 u68 68),(R u54 (R u40 Z2873 40) 54),(R u54 (R u40 Z2873 40) 54)⟩⟩,⟨⟨Z466,Z4182,(R Z7664 u116 116),Z466⟩,⟨(R u84 Z1425 84),(R (R Z5377 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2211 u47 47),Z6246,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3137 63),Z6922,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R Z4786 u22 22) u86 86),Z702,Z702⟩,⟨(R u88 Z1649 88),(R Z5692 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 Z2352 48),(R Z6521 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3297 127),Z7058,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,Z7253,(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z5002 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,Z5868,Z1905,Z1905⟩,⟨Z2668,(R Z6744 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z295,Z3811,Z7457,Z295⟩,⟨(R u90 Z1315 90),Z5154,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u40 Z2049 40),Z6112,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2971,(R Z6844 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4290 u22 22) u86 86),Z7708,(R u79 Z550 79)⟩,⟨Z1479,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1479,Z1479⟩,⟨Z2242,(R Z6290 u122 122),Z2242,Z2242⟩,⟨(R u54 Z3194 54),(R Z6970 u122 122),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z719,Z4837,Z719,Z719⟩,⟨Z1750,Z5729,Z1750,Z1750⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6568 u122 122),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3351,Z7110,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7291 u116 116) u122 122),(R u65 Z126 65)⟩,⟨Z1069,(R Z5027 u76 76),Z1069,Z1069⟩,⟨(R u54 Z1930 54),(R Z5986 u68 68),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2745 113),(R Z6766 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,(R Z7587 u122 122),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5324 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2125,(R Z6158 u116 116),Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6874 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4554,Z7755,Z618⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5466 u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u48 Z2261 48),(R Z6346 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3238 63),Z6996,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4873,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,Z5760,Z1796,Z1796⟩,⟨(R u49 Z2518 49),(R Z6618 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,Z7132,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7179,(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z4910 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1827,Z5794,Z1827,Z1827⟩,⟨(R u49 Z2544 49),(R Z6700 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3718,Z7357,(R u1 Z212 1)⟩,⟨Z1171,(R (R Z5077 u22 22) u86 86),Z1171,Z1171⟩,⟨(R (R Z1974 u104 104) u118 118),Z6038,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R Z6809 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4059 u22 22) u76 76) u86 86),Z7644,(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5364 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2152,Z6212,Z2152,Z2152⟩,⟨Z3096,Z6905,Z3096,Z3096⟩⟩,⟨⟨Z682,(R Z4740 u76 76),(R (R Z7816 u116 116) u122 122),Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5615,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2338,Z6476,Z2338,Z2338⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7041,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R Z7235 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5831,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2608 49),(R (R Z6730 u68 68) u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3767,Z7424,(R Z270 u22 22)⟩,⟨(R Z1257 u26 26),Z5135,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6084,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2921 49),(R Z6829 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4262 u22 22) u86 86),Z7678,(R Z482 u26 26)⟩,⟨(R u90 Z1433 90),(R (R Z5382 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2218,Z6256,Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z6928,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z707,(R (R Z4790 u22 22) u86 86),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5708,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2360 48),Z6534,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3318,(R Z7067 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7261,(R u65 Z70 65)⟩,⟨Z969,(R Z5009 u76 76),Z969,Z969⟩,⟨Z1913,(R Z5956 u68 68),Z1913,Z1913⟩,⟨(R Z2672 u20 20),(R Z6749 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R Z299 u86 86),Z3817,(R Z7467 u122 122),(R Z299 u86 86)⟩,⟨(R u90 Z1320 90),Z5160,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2084,Z6126,Z2084,Z2084⟩,⟨(R Z2988 u26 26),(R Z6850 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4307 u22 22) u86 86),(R Z7724 u116 116),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5406 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u48 Z2247 48),Z6308,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3200,Z6974,Z3200,Z3200⟩⟩,⟨⟨Z723,Z4856,Z723,Z723⟩,⟨(R Z1759 u106 106),(R Z5736 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2399 u106 106),Z6580,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3357,(R Z7115 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7302,(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z5034 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1935 40),(R Z5996 u68 68),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u54 Z2767 54),(R Z6774 u68 68),(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨Z349,Z3866,(R Z7604 u122 122),Z349⟩,⟨Z1355,(R (R Z5343 u22 22) u86 86),Z1355,Z1355⟩,⟨(R Z2134 u106 106),Z6170,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6880 u68 68) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4586,(R Z7760 u116 116),(R u15 Z630 15)⟩,⟨Z1530,(R Z5489 u106 106),Z1530,Z1530⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6416,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),Z7004,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4877,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,Z5766,Z1800,Z1800⟩,⟨(R u113 Z2527 113),Z6656,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7141,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7192,(R u65 Z21 65)⟩,⟨Z811,(R Z4920 u76 76),Z811,Z811⟩,⟨(R u40 Z1831 40),(R Z5801 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z6714 u68 68),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7365,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z1980 40),Z6052,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2852 127),(R Z6814 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4126 u22 22) u86 86),(R Z7649 u116 116),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z5368 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨(R (R Z3119 u116 116) u122 122),Z6909,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z690,(R (R Z4744 u76 76) u106 106),(R Z7839 u122 122),Z690⟩,⟨(R Z1628 u24 24),Z5630,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2343,(R Z6484 u116 116),Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z7045,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z7242,(R u1 Z38 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4965 u76 76),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1880,(R Z5838 u106 106),Z1880,Z1880⟩,⟨(R u113 Z2633 113),(R Z6735 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3774,Z7430,Z275⟩,⟨(R u90 Z1264 90),Z5140,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6092 u116 116),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2932 49),(R Z6834 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4269 u22 22) u86 86),(R Z7684 u122 122),(R u90 Z491 90)⟩,⟨Z1452,(R (R Z5388 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2229,Z6264,Z2229,Z2229⟩,⟨(R u127 Z3162 127),Z6941,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z711,(R (R Z4794 u22 22) u86 86),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5715,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2364 48),Z6546,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,Z7077,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7279,(R u1 Z89 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z5014 u76 76) u106 106),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1920,(R Z5964 u68 68),Z1920,Z1920⟩,⟨(R u54 (R u49 Z2705 49) 54),(R Z6755 u68 68),(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩⟩,⟨⟨(R u15 Z315 15),Z3842,(R Z7483 u116 116),(R u15 Z315 15)⟩,⟨(R u90 Z1328 90),(R Z5177 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2102,Z6136,Z2102,Z2102⟩,⟨Z3018,(R (R Z6855 u68 68) u122 122),Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4486 u106 106),(R (R Z7731 u116 116) u122 122),Z579⟩,⟨Z1497,(R (R Z5416 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2252,Z6316,Z2252,Z2252⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6979 u116 116),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4861 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1763 u106 106),Z5750,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6592 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,Z7120,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,(R Z7331 u122 122),(R Z164 u20 20)⟩,⟨Z1142,(R (R Z5039 u76 76) u106 106),Z1142,Z1142⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z6010 u68 68),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u54 (R Z2777 u22 22) 54),(R Z6781 u68 68),(R u54 (R Z2777 u22 22) 54),(R u54 (R Z2777 u22 22) 54)⟩⟩,⟨⟨(R u40 Z371 40),Z3880,(R Z7624 u116 116),(R u40 Z371 40)⟩,⟨Z1366,(R (R Z5347 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2140,Z6182,Z2140,Z2140⟩,⟨(R u127 Z3063 127),Z6888,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4619,(R (R Z7767 u116 116) u122 122),(R u79 Z646 79)⟩,⟨(R u90 Z1538 90),Z5587,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6434,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7011,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4882,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z5771 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2531 113),(R Z6664 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7151 u122 122),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z7163,(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4891,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1818,Z5780,Z1818,Z1818⟩,⟨(R u113 Z2536 113),(R Z6678 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3694,Z7339,(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R Z5050 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1955,(R (R Z6020 u68 68) u116 116),Z1955,Z1955⟩,⟨(R u63 Z2824 63),(R Z6788 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,Z7633,(R u1 Z408 1)⟩,⟨Z1382,(R (R Z5353 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2145,Z6194,Z2145,Z2145⟩,⟨Z3085,Z6893,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),(R Z4670 u106 106),(R Z7788 u116 116),(R u79 Z658 79)⟩,⟨Z1553,(R Z5601 u106 106),Z1553,Z1553⟩,⟨(R Z2318 u47 47),(R Z6448 u122 122),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3259 127),(R Z7026 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3542,Z7216,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1836 40),Z5816,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R Z6721 u68 68),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,(R Z7389 u116 116),(R u65 Z238 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5087 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2025 u104 104),Z6064,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2865 40),(R Z6820 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z455,Z4166,(R Z7657 u116 116),Z455⟩,⟨(R u90 Z1421 90),(R (R Z5374 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2191,Z6234,Z2191,Z2191⟩,⟨Z3124,Z6919,Z3124,Z3124⟩⟩,⟨⟨Z695,(R (R Z4752 u22 22) u86 86),(R (R Z7850 u116 116) u122 122),Z695⟩,⟨Z1645,(R Z5656 u106 106),Z1645,Z1645⟩,⟨(R u48 Z2349 48),Z6512,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3292 127),(R Z7052 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7249,(R u1 Z43 1)⟩,⟨Z937,(R Z4988 u76 76),Z937,Z937⟩,⟨Z1899,(R Z5851 u106 106),Z1899,Z1899⟩,⟨Z2652,(R Z6740 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z288,Z3799,Z7448,Z288⟩,⟨Z1277,Z5148,Z1277,Z1277⟩,⟨(R u40 Z2046 40),Z6106,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2958 113),(R Z6840 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4278 u22 22) u86 86),(R Z7696 u122 122),(R u15 Z519 15)⟩,⟨Z1470,(R (R Z5396 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2238,Z6278,Z2238,Z2238⟩,⟨Z3177,Z6966,Z3177,Z3177⟩⟩,⟨⟨Z716,Z4827,Z716,Z716⟩,⟨Z1735,Z5723,Z1735,Z1735⟩,⟨Z2383,(R Z6558 u116 116),Z2383,Z2383⟩,⟨Z3327,Z7107,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,(R Z7286 u122 122),(R u1 Z102 1)⟩,⟨Z1063,(R Z5021 u76 76),Z1063,Z1063⟩,⟨(R u54 (R u40 Z1927 40) 54),(R Z5978 u68 68),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u113 Z2739 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3849,(R Z7577 u122 122),(R u79 Z331 79)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5314 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2109,Z6152,Z2109,Z2109⟩,⟨(R u63 Z3031 63),(R Z6870 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z588,Z4546,Z7743,Z588⟩,⟨Z1510,Z5453,Z1510,Z1510⟩,⟨Z2258,Z6332,Z2258,Z2258⟩,⟨(R u63 Z3232 63),(R Z6991 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4868,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,Z5756,Z1787,Z1787⟩,⟨(R u49 Z2511 49),Z6610,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,(R Z7127 u122 122),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7169 u122 122),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4902,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1823 40),Z5788,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2541,(R Z6690 u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z206 1),Z3706,Z7349,(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),(R (R Z5073 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6032,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R Z6806 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4018,Z7639,(R u1 Z420 1)⟩,⟨Z1390,(R (R Z5361 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2149,Z6202,Z2149,Z2149⟩,⟨Z3091,(R Z6898 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z671,Z4726,Z7808,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5609,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2328,Z6460,Z2328,Z2328⟩,⟨Z3264,(R Z7031 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,Z7228,(R u65 Z30 65)⟩,⟨Z864,(R (R (R Z4946 u22 22) u76 76) u86 86),Z864,Z864⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5822 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2597 49),(R Z6726 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z262,Z3763,Z7412,Z262⟩,⟨Z1251,Z5126,Z1251,Z1251⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6078,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6825 u68 68),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z472,Z4186,Z7673,Z472⟩,⟨Z1427,(R (R Z5379 u22 22) u86 86),Z1427,Z1427⟩,⟨(R Z2212 u47 47),Z6248,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3138 63),Z6923,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z704,(R (R Z4787 u22 22) u86 86),Z704,Z704⟩,⟨Z1655,Z5700,Z1655,Z1655⟩,⟨Z2355,(R Z6522 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3299 127),Z7062,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R Z7254 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z949 84),(R Z5003 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1906,Z5872,Z1906,Z1906⟩,⟨(R Z2669 u20 20),(R (R Z6745 u68 68) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z296 u86 86),Z3813,(R Z7458 u116 116),(R Z296 u86 86)⟩,⟨(R u90 Z1316 90),Z5155,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6120,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2977,(R (R Z6845 u68 68) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4294 u22 22) u86 86),(R Z7709 u116 116),(R u79 Z551 79)⟩,⟨Z1480,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1480,Z1480⟩,⟨(R u48 Z2243 48),(R Z6292 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u54 Z3195 54),Z6971,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z720,Z4850,Z720,Z720⟩,⟨Z1751,Z5730,Z1751,Z1751⟩,⟨(R (R Z2396 u106 106) u112 112),Z6570,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,Z7295,(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R (R Z5029 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,(R Z5990 u68 68),Z1931,Z1931⟩,⟨(R Z2750 u118 118),(R Z6767 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R Z7594 u116 116),(R u79 Z343 79)⟩,⟨Z1343,(R (R Z5340 u22 22) u86 86),Z1343,Z1343⟩,⟨(R Z2130 u106 106),(R Z6160 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4561 u106 106),(R Z7756 u116 116),(R u15 Z620 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5474 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2262,(R Z6348 u122 122),Z2262,Z2262⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6997,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4874,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,(R Z5761 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2524 49),(R Z6620 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7133,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7183,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R Z4911 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1828,(R Z5797 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2545 49),(R (R Z6706 u116 116) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7358,(R u1 Z213 1)⟩,⟨Z1181,(R (R Z5078 u22 22) u86 86),Z1181,Z1181⟩,⟨(R (R Z1976 u104 104) u118 118),Z6040,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R Z6810 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7646,(R u65 Z437 65)⟩,⟨Z1400,(R (R Z5365 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2153,Z6214,Z2153,Z2153⟩,⟨Z3107,Z6906,Z3107,Z3107⟩⟩,⟨⟨Z686,(R Z4741 u76 76),Z7833,Z686⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5623,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2339,Z6478,Z2339,Z2339⟩,⟨(R u63 Z3268 63),Z7042,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7238,Z35⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4951 u22 22) u76 76) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5835,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2609 49),(R Z6731 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3769,Z7425,(R Z271 u22 22)⟩,⟨(R Z1259 u26 26),Z5137,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6088,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2927 49),(R Z6830 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4263 u22 22) u86 86),(R Z7679 u116 116),(R Z483 u26 26)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2219,Z6258,Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R Z6929 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,(R (R Z4791 u22 22) u86 86),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5709,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2361 48),Z6536,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R Z7262 u116 116),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5010 u76 76),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1917,(R Z5958 u68 68),Z1917,Z1917⟩,⟨(R Z2673 u20 20),(R Z6752 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3820,(R Z7476 u116 116),(R u15 Z308 15)⟩,⟨(R u90 Z1322 90),Z5164,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2090,Z6128,Z2090,Z2090⟩,⟨(R Z2989 u26 26),(R Z6851 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4310 u22 22) u86 86),(R Z7726 u122 122),(R Z562 u76 76)⟩,⟨Z1494,(R (R Z5409 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u48 Z2248 48),Z6310,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3213,Z6976,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),Z4857,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1760 u106 106),(R Z5737 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6584,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3359,(R Z7117 u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3651,(R Z7304 u116 116),(R Z139 u68 68)⟩,⟨Z1075,(R Z5035 u76 76),Z1075,Z1075⟩,⟨(R u54 (R u40 Z1936 40) 54),(R Z5998 u68 68),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u54 Z2774 54),(R (R Z6776 u68 68) u116 116),(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨Z353,Z3868,(R Z7609 u116 116),Z353⟩,⟨Z1356,(R (R Z5344 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2135,Z6172,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4593 u106 106),(R Z7762 u122 122),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),(R Z5491 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6426,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z7005,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4878,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z5767,Z1808,Z1808⟩,⟨(R u113 Z2528 113),Z6658,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z7142 u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7193,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1832,Z5808,Z1832,Z1832⟩,⟨(R u49 Z2549 49),(R Z6715 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,Z7372,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z1981 40),Z6054,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2855,(R (R Z6815 u68 68) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4127 u22 22) u86 86),(R Z7651 u122 122),(R u65 Z447 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5370 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2157,(R Z6222 u116 116),Z2157,Z2157⟩,⟨(R Z3120 u122 122),Z6911,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z691,(R Z4745 u76 76),(R (R Z7841 u116 116) u122 122),Z691⟩,⟨Z1629,(R Z5636 u106 106),Z1629,Z1629⟩,⟨Z2344,(R Z6490 u122 122),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7047,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,Z7243,(R u1 Z39 1)⟩,⟨Z917,(R Z4981 u76 76),Z917,Z917⟩,⟨Z1885,(R Z5841 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2634 113),(R Z6736 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z277,Z3793,(R Z7431 u116 116),Z277⟩,⟨(R u90 Z1265 90),(R Z5141 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u40 Z2042 40),(R Z6098 u122 122),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2952 113),(R Z6835 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4270 u22 22) u86 86),(R (R Z7686 u116 116) u122 122),(R u90 Z502 90)⟩,⟨Z1454,(R (R Z5389 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2230,Z6270,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z6943 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,(R (R Z4796 u22 22) u86 86),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5716,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2365,Z6548,Z2365,Z2365⟩,⟨Z3323,(R Z7079 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7280 u116 116),(R u1 Z90 1)⟩,⟨Z1037,(R Z5015 u76 76),Z1037,Z1037⟩,⟨Z1922,(R Z5965 u68 68),Z1922,Z1922⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6756 u68 68),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R u15 Z317 15),Z3843,(R (R Z7487 u116 116) u122 122),(R u15 Z317 15)⟩,⟨(R u90 Z1331 90),Z5185,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2104,Z6140,Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R Z6857 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z580,Z4490,Z7736,Z580⟩,⟨Z1499,(R (R Z5417 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u48 Z2253 48),Z6318,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3226 u122 122),(R Z6981 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4863,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,Z5751,Z1765,Z1765⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6598 u122 122),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3668,Z7332,(R Z165 u20 20)⟩,⟨Z1145,(R (R Z5040 u76 76) u106 106),Z1145,Z1145⟩,⟨(R u54 Z1941 54),(R Z6012 u68 68),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 (R Z2778 u22 22) 54),(R Z6782 u68 68),(R u54 (R Z2778 u22 22) 54),(R u54 (R Z2778 u22 22) 54)⟩⟩,⟨⟨(R u88 Z382 88),Z3881,(R Z7626 u122 122),(R u88 Z382 88)⟩,⟨Z1369,(R (R Z5349 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2141,Z6184,Z2141,Z2141⟩,⟨Z3068,Z6889,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4637,Z7772,(R u79 Z647 79)⟩,⟨(R u90 Z1539 90),Z5597,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2295,Z6436,Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R Z7013 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,(R Z4884 u106 106),Z758,Z758⟩,⟨Z1813,(R Z5772 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2532 113),(R Z6670 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,Z7158,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7164 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4895,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1819 40),Z5782,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2537 113),(R Z6680 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3697,(R Z7340 u116 116),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),(R Z5054 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1957,(R (R Z6026 u68 68) u122 122),Z1957,Z1957⟩,⟨(R u63 Z2826 63),(R Z6789 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3911 u22 22) u86 86),Z7634,(R u1 Z411 1)⟩,⟨Z1387,(R (R Z5354 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2146,Z6196,Z2146,Z2146⟩,⟨Z3086,Z6895,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),Z4698,(R Z7791 u116 116),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5605,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2319 u47 47),Z6450,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3260 127),Z7027,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,Z7222,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1837 40),(R Z5818 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2594,(R Z6722 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R Z7391 u122 122),(R u65 Z239 65)⟩,⟨Z1235,(R Z5095 u106 106),Z1235,Z1235⟩,⟨(R Z2027 u104 104),Z6066,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u54 Z2870 54),(R Z6821 u68 68),(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨Z459,Z4170,Z7662,Z459⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2193,Z6242,Z2193,Z2193⟩,⟨(R u63 Z3127 63),Z6920,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,Z4758,Z696,Z696⟩,⟨(R u88 Z1646 88),Z5660,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u48 Z2350 48),Z6514,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3294 127),Z7056,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7251,(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4990 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,(R Z5852 u106 106),Z1900,Z1900⟩,⟨Z2655,(R Z6742 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z291,Z3800,(R Z7450 u116 116),Z291⟩,⟨Z1280,Z5149,Z1280,Z1280⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6108,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R Z2961 u122 122),(R Z6842 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4282 u22 22) u86 86),Z7701,(R u15 Z524 15)⟩,⟨Z1471,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1471,Z1471⟩,⟨Z2240,Z6280,Z2240,Z2240⟩,⟨(R u54 Z3182 54),Z6967,(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨Z717,(R Z4831 u106 106),Z717,Z717⟩,⟨Z1736,Z5724,Z1736,Z1736⟩,⟨Z2384,(R Z6560 u116 116),Z2384,Z2384⟩,⟨Z3328,Z7108,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R Z7287 u116 116),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z5022 u76 76) u106 106),Z1064,Z1064⟩,⟨(R u40 Z1928 40),(R Z5982 u68 68),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2743 113),(R (R Z6763 u68 68) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,Z7584,(R u79 Z335 79)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5315 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2121,Z6154,Z2121,Z2121⟩,⟨(R u63 Z3036 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z590,Z4550,(R Z7745 u116 116),Z590⟩,⟨Z1516,(R Z5457 u106 106),Z1516,Z1516⟩,⟨(R u48 Z2259 48),Z6336,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3233 63),Z6993,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4869 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,Z5758,Z1788,Z1788⟩,⟨(R u49 Z2514 49),Z6612,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z7128,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R (R Z7171 u116 116) u122 122),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4903,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1824 40),(R Z5789 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z6692 u116 116),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩⟩,⟨⟨(R u1 Z207 1),Z3708,(R Z7350 u116 116),(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1972 u104 104),Z6034,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6807 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4038,(R Z7640 u116 116),(R u1 Z423 1)⟩,⟨Z1392,(R (R Z5362 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2150,Z6204,Z2150,Z2150⟩,⟨Z3092,(R Z6900 u122 122),Z3092,Z3092⟩⟩,⟨⟨Z676,(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7809 u116 116),Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5610 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2329,Z6470,Z2329,Z2329⟩,⟨(R u63 Z3265 63),(R Z7033 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,Z7232,(R u65 Z31 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z4947 u22 22) u76 76) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5825,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2598 49),(R Z6727 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3764,(R Z7422 u122 122),(R Z268 u22 22)⟩,⟨Z1254,Z5129,Z1254,Z1254⟩,⟨(R u40 Z2033 40),Z6080,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2912,(R (R Z6826 u68 68) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z474,(R (R Z4254 u22 22) u86 86),Z7674,Z474⟩,⟨(R u84 Z1429 84),(R (R Z5380 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2214 u47 47),Z6250,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3139 63),Z6926,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z705,(R (R Z4788 u22 22) u86 86),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5701,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2358,(R Z6524 u116 116),Z2358,Z2358⟩,⟨(R Z3316 u112 112),Z7064,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R Z7256 u122 122),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),(R Z5004 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1911,(R Z5942 u116 116),Z1911,Z1911⟩,⟨(R Z2670 u20 20),(R (R Z6747 u68 68) u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z297 u86 86),Z3814,Z7463,(R Z297 u86 86)⟩,⟨(R u90 Z1317 90),Z5156,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u40 Z2053 40),Z6122,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2986,(R (R Z6847 u68 68) u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4302 u22 22) u86 86),(R Z7720 u116 116),(R u79 Z555 79)⟩,⟨Z1481,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1481,Z1481⟩,⟨Z2245,Z6298,Z2245,Z2245⟩,⟨Z3196,Z6972,Z3196,Z3196⟩⟩,⟨⟨Z721,Z4851,Z721,Z721⟩,⟨Z1754,(R Z5733 u106 106),Z1754,Z1754⟩,⟨(R (R Z2397 u106 106) u112 112),Z6572,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3353,Z7113,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,Z7296,(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z5030 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u54 Z1932 54),(R Z5992 u68 68),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2756 54),(R Z6768 u68 68),(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,(R Z7596 u122 122),(R u79 Z344 79)⟩,⟨Z1344,(R (R Z5341 u22 22) u86 86),Z1344,Z1344⟩,⟨(R Z2131 u106 106),(R Z6166 u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z6877 u68 68) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4562 u106 106),(R Z7758 u122 122),(R u15 Z621 15)⟩,⟨(R u90 Z1527 90),(R Z5481 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2276,Z6410,Z2276,Z2276⟩,⟨(R u127 Z3248 127),(R Z6998 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4875,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,Z5763,Z1798,Z1798⟩,⟨(R u113 Z2525 113),(R Z6626 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R Z7134 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7185 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4913 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1829 40),(R Z5799 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R (R Z6708 u116 116) u122 122),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R Z7359 u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5079 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6812 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4074 u76 76),Z7647,(R u65 Z440 65)⟩,⟨Z1401,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1401,Z1401⟩,⟨Z2154,Z6216,Z2154,Z2154⟩,⟨Z3116,Z6907,Z3116,Z3116⟩⟩,⟨⟨Z688,(R Z4742 u76 76),(R Z7836 u122 122),Z688⟩,⟨Z1606,(R Z5625 u106 106),Z1606,Z1606⟩,⟨Z2340,Z6480,Z2340,Z2340⟩,⟨(R u63 Z3269 63),Z7043,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z7239,(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4959 u76 76) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1871,Z5836,Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R Z6732 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3771,Z7426,(R Z272 u22 22)⟩,⟨(R Z1260 u26 26),Z5138,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6089 u116 116),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2929 49),(R Z6831 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4266 u22 22) u86 86),(R Z7681 u122 122),(R Z484 u26 26)⟩,⟨(R u84 Z1438 84),(R (R Z5384 u22 22) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2223,Z6260,Z2223,Z2223⟩,⟨(R u127 Z3153 127),(R Z6931 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z709,(R (R (R Z4792 u22 22) u86 86) u106 106),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5710 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),Z6538,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3320,Z7071,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3616,Z7268,(R Z87 u68 68)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5012 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1918,(R Z5960 u68 68),Z1918,Z1918⟩,⟨Z2700,(R Z6753 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3823,Z7479,(R u15 Z309 15)⟩,⟨(R u90 Z1325 90),Z5169,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2095,Z6130,Z2095,Z2095⟩,⟨(R Z2990 u26 26),(R Z6852 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z567,Z4422,(R Z7727 u116 116),Z567⟩,⟨Z1495,(R (R Z5411 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u48 Z2249 48),Z6312,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3219,Z6977,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),Z4859,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1761,Z5744,Z1761,Z1761⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z7118,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3661,Z7320,Z159⟩,⟨Z1129,(R (R Z5036 u76 76) u106 106),Z1129,Z1129⟩,⟨(R u40 Z1937 40),(R Z6000 u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u54 (R Z2775 u22 22) 54),(R (R Z6778 u68 68) u122 122),(R u54 (R Z2775 u22 22) 54),(R u54 (R Z2775 u22 22) 54)⟩⟩,⟨⟨(R u40 Z360 40),Z3874,(R Z7611 u122 122),(R u40 Z360 40)⟩,⟨Z1362,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1362,Z1362⟩,⟨Z2138,Z6174,Z2138,Z2138⟩,⟨(R u127 Z3061 127),Z6884,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z643,Z4610,(R Z7763 u116 116),Z643⟩,⟨(R u90 Z1533 90),(R Z5492 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6428,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3252 127),(R Z7006 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4880,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R Z5768 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2529 113),Z6660,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z7144 u122 122),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7194,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1833,Z5810,Z1833,Z1833⟩,⟨(R u49 Z2550 49),(R Z6718 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7374 u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5083 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2015,Z6056,Z2015,Z2015⟩,⟨Z2859,(R (R Z6817 u68 68) u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),Z4146,Z7652,(R u65 Z449 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5371 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2158,(R Z6224 u116 116),Z2158,Z2158⟩,⟨(R (R Z3121 u116 116) u122 122),Z6912,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z692,(R Z4746 u76 76),(R Z7843 u116 116),Z692⟩,⟨(R Z1630 u24 24),(R Z5637 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2345,(R Z6492 u122 122),Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z7048,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,Z7244,(R u1 Z40 1)⟩,⟨Z934,(R Z4982 u76 76),Z934,Z934⟩,⟨Z1892,(R Z5845 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2635 113),(R Z6737 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z282,Z3794,Z7440,Z282⟩,⟨(R u90 Z1267 90),Z5143,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u40 Z2043 40),(R Z6100 u122 122),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2953 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4271 u22 22) u86 86),Z7692,(R (R Z507 u76 76) u106 106)⟩,⟨Z1456,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1456,Z1456⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z6959,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z713,(R (R Z4797 u22 22) u86 86),Z713,Z713⟩,⟨Z1712,Z5717,Z1712,Z1712⟩,⟨Z2366,Z6552,Z2366,Z2366⟩,⟨Z3324,(R Z7081 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7282 u122 122),(R u1 Z91 1)⟩,⟨Z1038,(R Z5018 u76 76),Z1038,Z1038⟩,⟨Z1923,(R Z5966 u68 68),Z1923,Z1923⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6758 u68 68),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u15 Z318 15),Z3845,Z7569,(R u15 Z318 15)⟩,⟨(R u90 Z1335 90),Z5186,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2105,Z6146,Z2105,Z2105⟩,⟨(R u63 Z3023 63),(R Z6858 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z581,Z4506,Z7737,Z581⟩,⟨Z1500,(R Z5436 u106 106),Z1500,Z1500⟩,⟨(R u48 Z2254 48),Z6326,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3227 u118 118),Z6982,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4865,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1774,Z5752,Z1774,Z1774⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6600 u122 122),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3670,Z7333,(R Z166 u20 20)⟩,⟨Z1148,(R (R Z5041 u76 76) u106 106),Z1148,Z1148⟩,⟨Z1942,(R Z6014 u68 68),Z1942,Z1942⟩,⟨(R u54 (R Z2779 u22 22) 54),(R Z6783 u68 68),(R u54 (R Z2779 u22 22) 54),(R u54 (R Z2779 u22 22) 54)⟩⟩,⟨⟨(R u88 Z393 88),Z3882,(R Z7627 u116 116),(R u88 Z393 88)⟩,⟨Z1370,(R (R Z5350 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2142,Z6186,Z2142,Z2142⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R Z7773 u116 116),(R u79 Z648 79)⟩,⟨Z1542,Z5598,Z1542,Z1542⟩,⟨Z2300,(R Z6438 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z7015 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4886 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R Z5773 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2533 113),(R Z6672 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z7166 u122 122),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4897,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1821,Z5786,Z1821,Z1821⟩,⟨(R u113 Z2538 113),(R Z6686 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R Z7342 u122 122),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z5055 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1959,(R (R Z6028 u68 68) u122 122),Z1959,Z1959⟩,⟨Z2829,(R (R Z6790 u68 68) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3986 u22 22) u86 86),Z7637,(R u1 Z414 1)⟩,⟨Z1388,(R (R Z5355 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2147,Z6198,Z2147,Z2147⟩,⟨Z3087,Z6896,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),Z4706,(R (R Z7795 u116 116) u122 122),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5607,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2326,Z6454,Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R Z7028 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R Z7226 u122 122),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1838,(R Z5820 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2595 49),(R Z6723 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z244,Z3760,(R Z7394 u122 122),Z244⟩,⟨Z1247,Z5115,Z1247,Z1247⟩,⟨(R Z2028 u104 104),Z6068,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z6823 u68 68),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩⟩,⟨⟨Z463,Z4178,Z7663,Z463⟩,⟨(R u90 Z1424 90),(R (R Z5376 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2210 u47 47),Z6244,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3128 63),Z6921,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z4784 u22 22) u86 86),Z697,Z697⟩,⟨(R u88 Z1647 88),Z5679,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u48 Z2351 48),Z6520,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3295 127),Z7057,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z7252,(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z4991 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1901,Z5867,Z1901,Z1901⟩,⟨Z2664,(R Z6743 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R Z294 u86 86),Z3810,Z7453,(R Z294 u86 86)⟩,⟨Z1287,(R Z5150 u106 106),Z1287,Z1287⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6110,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2968,(R Z6843 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7702 u116 116),(R u15 Z531 15)⟩,⟨Z1478,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1478,Z1478⟩,⟨Z2241,(R Z6282 u116 116),Z2241,Z2241⟩,⟨(R u54 Z3188 54),(R Z6968 u116 116),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨Z718,Z4836,Z718,Z718⟩,⟨Z1737,(R Z5725 u106 106),Z1737,Z1737⟩,⟨Z2394,(R Z6566 u122 122),Z2394,Z2394⟩,⟨Z3349,Z7109,Z3349,Z3349⟩⟩⟩,⟨⟨⟨Z113,Z3641,(R Z7289 u122 122),Z113⟩,⟨Z1065,(R Z5026 u76 76),Z1065,Z1065⟩,⟨Z1929,(R Z5984 u68 68),Z1929,Z1929⟩,⟨(R u113 Z2744 113),(R Z6764 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7585 u116 116),(R u79 Z340 79)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5316 u22 22) u86 86),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2122,Z6156,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R (R Z6873 u68 68) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z591,Z4553,Z7754,Z591⟩,⟨(R (R Z1521 u22 22) u26 26),Z5463,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u48 Z2260 48),(R Z6338 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3237 63),Z6995,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4871,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5759,Z1789,Z1789⟩,⟨(R u49 Z2515 49),Z6616,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z7131,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z7177,(R u1 Z11 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1825 40),Z5793,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2543 49),(R Z6698 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3710,Z7356,(R u1 Z211 1)⟩,⟨Z1167,(R (R Z5076 u22 22) u86 86),Z1167,Z1167⟩,⟨(R (R Z1973 u104 104) u118 118),Z6036,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6808 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7642 u122 122),(R u1 Z426 1)⟩,⟨Z1393,(R (R Z5363 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2151,Z6210,Z2151,Z2151⟩,⟨Z3094,Z6902,Z3094,Z3094⟩⟩,⟨⟨Z677,(R Z4738 u76 76),(R Z7812 u116 116),Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5614,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2330,Z6474,Z2330,Z2330⟩,⟨(R u63 Z3266 63),(R (R Z7035 u116 116) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,Z7233,(R u65 Z32 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5829,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2607 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z269,Z3765,Z7423,Z269⟩,⟨(R Z1256 u26 26),(R Z5131 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u40 Z2034 40),Z6082,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u49 Z2920 49),(R (R Z6828 u68 68) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4255 u22 22) u86 86),(R Z7677 u122 122),(R Z480 u26 26)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5381 u22 22) u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2217,Z6254,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z6927,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,(R (R Z4789 u22 22) u86 86),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5706,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2359 48),(R Z6532 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3317,(R Z7065 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7257,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R Z5005 u76 76) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1912,(R Z5954 u68 68),Z1912,Z1912⟩,⟨(R Z2671 u20 20),(R Z6748 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z298 u86 86),Z3816,(R Z7465 u116 116),(R Z298 u86 86)⟩,⟨(R u90 Z1319 90),(R Z5158 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6848 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4306 u22 22) u86 86),Z7723,(R u79 Z556 79)⟩,⟨Z1482,(R (R Z5405 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2246,Z6304,Z2246,Z2246⟩,⟨(R u54 Z3197 54),Z6973,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z722,(R Z4852 u106 106),Z722,Z722⟩,⟨Z1757,(R Z5735 u106 106),Z1757,Z1757⟩,⟨(R Z2398 u112 112),Z6578,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3355,Z7114,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,Z7297,(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z5033 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u54 Z1934 54),(R Z5994 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2761 54),(R Z6771 u68 68),(R u54 Z2761 54),(R u54 Z2761 54)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R Z7602 u116 116),(R u79 Z346 79)⟩,⟨Z1345,(R (R Z5342 u22 22) u86 86),Z1345,Z1345⟩,⟨(R Z2133 u106 106),(R Z6168 u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4570,Z7759,(R u15 Z622 15)⟩,⟨Z1529,(R Z5488 u106 106),Z1529,Z1529⟩,⟨(R (R Z2289 u106 106) u112 112),Z6414,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7000 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4876 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,Z5765,Z1799,Z1799⟩,⟨(R u113 Z2526 113),Z6654,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3441,(R Z7136 u122 122),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7191,(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4916 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1830 40),(R Z5800 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z6713 u68 68),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z7361 u122 122),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z1978 40),Z6050,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2850 127),(R Z6813 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4078 u76 76),Z7648,(R u65 Z441 65)⟩,⟨Z1404,(R (R Z5367 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2155,Z6218,Z2155,Z2155⟩,⟨(R (R Z3118 u116 116) u122 122),Z6908,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z689,(R Z4743 u76 76),(R Z7837 u116 116),Z689⟩,⟨(R Z1627 u24 24),Z5629,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2342,(R Z6482 u116 116),Z2342,Z2342⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7044,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7240,(R u1 Z37 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4964 u76 76),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1873,Z5837,Z1873,Z1873⟩,⟨(R u113 Z2632 113),(R Z6733 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3773,Z7429,(R Z273 u22 22)⟩,⟨(R u90 Z1262 90),Z5139,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u40 Z2040 40),(R Z6090 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2930 49),(R Z6833 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4267 u22 22) u86 86),(R Z7682 u116 116),(R Z485 u26 26)⟩,⟨Z1447,(R (R Z5387 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2224,Z6262,Z2224,Z2224⟩,⟨(R u127 Z3154 127),Z6934,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z710,(R (R Z4793 u22 22) u86 86),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5714,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),Z6540,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3321,Z7072,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7269 u116 116),Z88⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5013 u76 76),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1919,(R Z5962 u68 68),Z1919,Z1919⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z6754 u68 68),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨(R u15 Z314 15),Z3830,(R Z7480 u116 116),(R u15 Z314 15)⟩,⟨(R u90 Z1326 90),(R Z5173 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2096,Z6132,Z2096,Z2096⟩,⟨(R Z2991 u26 26),(R (R Z6853 u68 68) u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z576,Z4470,(R Z7729 u122 122),Z576⟩,⟨Z1496,(R (R Z5415 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2250,Z6314,Z2250,Z2250⟩,⟨(R (R Z3224 u118 118) u122 122),Z6978,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z731 15),Z4860,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),Z5746,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,Z7119,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3663,Z7321,(R Z162 u20 20)⟩,⟨Z1141,(R (R Z5037 u76 76) u106 106),Z1141,Z1141⟩,⟨(R u54 (R u40 Z1938 40) 54),(R Z6006 u68 68),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u54 (R Z2776 u22 22) 54),(R Z6780 u68 68),(R u54 (R Z2776 u22 22) 54),(R u54 (R Z2776 u22 22) 54)⟩⟩,⟨⟨(R u40 Z366 40),Z3875,Z7623,(R u40 Z366 40)⟩,⟨Z1364,(R (R Z5346 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2139,Z6176,Z2139,Z2139⟩,⟨(R u127 Z3062 127),Z6885,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4611,(R Z7765 u122 122),(R u79 Z645 79)⟩,⟨Z1536,(R Z5493 u106 106),Z1536,Z1536⟩,⟨(R (R Z2293 u76 76) u112 112),Z6430,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7008 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4881,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1810,(R Z5769 u106 106),Z1810,Z1810⟩,⟨(R u113 Z2530 113),(R Z6662 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7149 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z7197,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1834,Z5814,Z1834,Z1834⟩,⟨(R u49 Z2551 49),(R Z6719 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R Z7387 u122 122),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5085 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2016,Z6058,Z2016,Z2016⟩,⟨(R u54 Z2860 54),(R Z6818 u68 68),(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4150,Z7655,(R u65 Z450 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5372 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2162,(R Z6230 u122 122),Z2162,Z2162⟩,⟨(R Z3122 u116 116),(R Z6914 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z693,(R Z4748 u76 76),(R Z7845 u122 122),Z693⟩,⟨(R Z1631 u24 24),Z5651,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7049,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R Z7245 u116 116),(R u1 Z41 1)⟩,⟨Z935,(R Z4983 u76 76),Z935,Z935⟩,⟨Z1894,(R Z5846 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2636 113),(R Z6738 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3795,(R Z7441 u116 116),Z284⟩,⟨(R u90 Z1268 90),Z5145,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6102,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2955 113),(R (R Z6838 u68 68) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R (R Z4274 u22 22) u86 86),Z7693,Z512⟩,⟨Z1464,(R (R Z5394 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2236,Z6274,Z2236,Z2236⟩,⟨(R u127 Z3165 127),Z6960,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,(R (R Z4798 u22 22) u86 86),Z714,Z714⟩,⟨Z1733,(R Z5718 u106 106),Z1733,Z1733⟩,⟨Z2367,Z6554,Z2367,Z2367⟩,⟨Z3325,(R Z7104 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7283,(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R Z5019 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1924,(R Z5968 u68 68),Z1924,Z1924⟩,⟨(R u49 Z2719 49),(R Z6759 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,Z7573,(R u15 Z320 15)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5191,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2107,Z6148,Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z585,(R Z4526 u106 106),(R Z7738 u116 116),Z585⟩,⟨Z1503,Z5442,Z1503,Z1503⟩,⟨(R u48 Z2255 48),Z6328,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3228 u118 118) u122 122),Z6987,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4866,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,Z5753,Z1783,Z1783⟩,⟨(R u49 Z2509 49),Z6606,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,Z7124,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3690,Z7334,(R Z167 u20 20)⟩,⟨(R Z1151 u24 24),(R Z5044 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u54 Z1943 54),(R Z6016 u68 68),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u63 Z2814 63),(R Z6784 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3883,(R Z7629 u122 122),(R (R Z401 u68 68) u104 104)⟩,⟨Z1375,(R (R Z5351 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2143,Z6188,Z2143,Z2143⟩,⟨Z3073,Z6891,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z656 79),(R Z4654 u106 106),Z7783,(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),Z5599,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2301,(R Z6440 u116 116),Z2301,Z2301⟩,⟨(R u127 Z3257 127),Z7022,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4887 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5777,Z1815,Z1815⟩,⟨(R u113 Z2534 113),Z6674,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R Z7160 u116 116),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36308 ok36308)
