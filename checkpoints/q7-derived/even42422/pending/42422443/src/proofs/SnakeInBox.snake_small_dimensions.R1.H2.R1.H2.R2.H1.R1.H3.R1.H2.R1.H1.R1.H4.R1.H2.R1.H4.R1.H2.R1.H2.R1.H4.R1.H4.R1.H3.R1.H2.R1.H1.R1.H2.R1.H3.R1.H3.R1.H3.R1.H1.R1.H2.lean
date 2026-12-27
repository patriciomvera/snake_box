import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s28276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 105564391079976) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 1004400584578973734) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117020816129425576) (lf 115455969345556) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 756683911430455428) (lf 3342701) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282388627) (lf 954863182198439990) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 1099000917779185732) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 120959433146436) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 1008911880586788928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 131956428636256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 846751500763037704) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 9002947957855609290808) (lf 8255332411) (lf 8255332411))) (node (node (lf 51131384569869) (lf 8855401004873196158992) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115943859833552900) (lf 1004393985495842824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13060808272824844976194) (lf 8117396131735627300876) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 8657969249))) (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 954855485617045544) (lf 7046766631) (lf 7046766631)) (node (lf 44535523155985) (lf 13154902084) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930637) (lf 7231952430489609371686) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 113262583201856) (lf 31339772796967) (lf 31339772796967)) (node (lf 120960574963908) (lf 1004417079669555274) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104933028069) (lf 134153975529546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 945853788618670227) (lf 16644333688) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723839311901) (lf 981902372551442508) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 107761266884616) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 8117504248913009967172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 8264925057125391384604) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 990866691188293640) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876069) (lf 7674755338759085572108) (lf 1876069) (lf 1876069)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 3293523) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966160039946) (lf 8855274920576303972398) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 131955422773392) (lf 16376127604) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040911023) (lf 7674692304856976687146) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 864780748316999696) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1099000918584492112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 7748524321546269409330) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 8264843985735028801552) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 8043744299713359953998) (lf 532543) (lf 532543)) (node (lf 1008927827197329564) (lf 9002920909869565952008) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056891) (lf 9002956974950468698186) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 138548935098396) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 936825694683004940) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449944167) (lf 11945787412) (lf 7449944167) (lf 7449944167)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 8855446057362144362542) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 990895278490615868) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731804368) (lf 114361557975096) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1187857) (lf 1080956280485314600) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 138552290541646) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 127550597431391) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 8560280139982768406578) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 9664299024) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 9150593984532266614870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657838173) (lf 91268860657676) (lf 8657838173) (lf 8657838173)) (lf 2056415)) (node (node (lf 1581217) (lf 9298167905236374257692) (lf 1581217) (lf 1581217)) (node (lf 51132727140421) (lf 107758515421204) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642281) (lf 1044938474622779412) (lf 66528037642281) (lf 66528037642281)) (lf 3326245)))) (node (node (node (node (lf 90119) (lf 3473729) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 8855301938875533361192) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 1004413778718703654) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742795) (lf 134148204101652) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (node (lf 16308920467) (lf 8265105215404137693238) (lf 16308920467) (lf 16308920467)) (node (lf 7852433477) (lf 945864786217418822) (lf 7852433477) (lf 7852433477)) (node (lf 66528306159701) (lf 111063962566726) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936836693155217544) (lf 1597516) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393259) (lf 138554572243056) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 936823494652624904) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 990893080339775544) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 9150666003643397701648) (lf 103914386186381) (lf 103914386186381)) (node (lf 125357547602052) (lf 860285394489851912) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876163) (lf 7453331359479384997900) (lf 1876163) (lf 1876163)) (lf 17249050865))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 8043708250025619996712) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192781) (lf 14966898758) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 8560136018197622521894) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633258023) (lf 123158187999296) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1044957722653294666) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 13959528528) (lf 16712114389) (lf 16712114389))) (node (node (lf 1243039678521843730) (lf 123156241842252) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1548475) (lf 1135024762163740748) (lf 1548475) (lf 1548475)) (node (lf 105181121531399715726983196) (lf 115457848393736) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245789) (lf 8560280149878373056580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 188431) (lf 102265050841116) (lf 188431) (lf 188431)) (node (lf 1035941177349128326) (lf 105012488142856) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860261) (lf 9002920912068589207564) (lf 860261) (lf 860261)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 9150449847353957941294) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 891817741525762098) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 103366038880306) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723143) (lf 1134996725959720976) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 14362001484) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 1044950569250971730) (lf 8120967253) (lf 8120967253)) (node (lf 16577880247) (lf 7674755359649806499890) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416458889) (lf 7600815242275805528080) (lf 12416458889) (lf 12416458889)) (node (lf 1581247) (lf 9298122896727891165262) (lf 1581247) (lf 1581247)) (node (lf 1135030266232471708) (lf 9003056017858387312648) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007711) (lf 8560235120479169036368) (lf 1007711) (lf 1007711))) (node (node (lf 8191210140627507527822) (lf 1008892084881031196) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 1044912086343999500) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 6912794663) (lf 13288128532) (lf 6912794663) (lf 6912794663)) (lf 3473693))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943849737030778894) (lf 105565330604086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929188018558074372242) (lf 1004413780731969604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255348851) (lf 134152767569976) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035172900632860393480) (lf 12215148598) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515689) (lf 131955623329876) (lf 1515689) (lf 1515689)) (node (lf 121510733373595) (lf 134155384815724) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 7674728341350577111096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 119856431841296) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 9298276023513268551766) (lf 581699) (lf 581699)) (node (lf 123709890896033) (lf 111060070252556) (lf 123709890896033) (lf 123709890896033)) (lf 2023615)) (node (node (lf 15101075617) (lf 6863008542915004121128) (lf 15101075617) (lf 15101075617)) (node (lf 51132727140365) (lf 111057050353684) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282196226605860044840) (lf 107759387836436) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359023)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 116559507521576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 1044957720237375526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 107763280150566) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 16443220147) (lf 131953878499386) (lf 16443220147) (lf 16443220147)) (node (lf 51132995510293) (lf 1044943972181000255) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 127556637229126) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 981897974504865868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767885) (lf 1098953083653881864) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846250203) (lf 909830486070214716) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 92369446043676) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 1004411577682149384) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 7674728317161321299980) (lf 1892547) (lf 1892547)) (lf 17249018081))) (node (node (node (lf 73733) (lf 3211601) (lf 73733) (lf 73733)) (node (lf 128105521160329) (lf 9298167911833444024360) (lf 128105521160329) (lf 128105521160329)) (node (lf 12396716473473078771788) (lf 13959422032) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7449731119) (lf 9003056034351061729318) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 3383707) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730988573316399126) (lf 927847081589702720) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839052823) (lf 1099000918181838922) (lf 5839052823) (lf 5839052823)) (node (lf 16443547861) (lf 134154512400466) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 1135020366734786638) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 1117015860944044108) (lf 1581245) (lf 1581245)) (node (lf 139103053766869) (lf 134149546344456) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224522429) (lf 1098986069003436100) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319063) (lf 10469605404) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 76972189450252) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852564549) (lf 945832894810177548) (lf 7852564549) (lf 7852564549)) (lf 3293453))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 117659421818926) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222141603906) (lf 1044940128856637490) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209296) (lf 115460666966066) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745239183) (lf 819747502097350696) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023593) (lf 16643981388) (lf 66524816023593) (lf 66524816023593)) (node (lf 189124053827670) (lf 1098993770618060882) (lf 189124053827670) (lf 189124053827670)) (node (lf 9150697582724241866934) (lf 9002920932959310135346) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12349259912) (lf 6862972500923845558288) (lf 12349259912) (lf 12349259912)) (node (lf 1581121) (lf 8855401042256591503444) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 801717702841499660) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 9003056057440805912656) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 8265096193911231774748) (lf 4362346513) (lf 4362346513)) (node (lf 59928820162635) (lf 1564692) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257831) (lf 14764703764) (lf 15638257831) (lf 15638257831)) (lf 3408159))) (node (node (node (lf 1188972292462395396) (lf 3178857) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071961176664260750) (lf 12214435894) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820755) (lf 1004418178778546244) (lf 6241820755) (lf 6241820755)) (node (lf 7718199347) (lf 120958896275516) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512712200) (lf 13087752250) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16711688377) (lf 123159664394326) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 7453115184498247565320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 7453376419664914595896) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 138548129792016) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 122606687084582) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 127552744914956) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105473)) (node (node (lf 19596115972) (lf 8855256902879259574312) (lf 19596115972) (lf 19596115972)) (node (lf 59928551661581) (lf 120952655151124) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 945866977925742612) (lf 136904835915945) (lf 136904835915945)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 131952670539816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 882798991828877354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126030764498567338) (lf 120957419880486) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476885643) (lf 3342709) (lf 11476885643) (lf 11476885643)) (node (lf 16376070322) (lf 1116994970222952506) (lf 16376070322) (lf 16376070322)) (node (lf 134705007206611) (lf 108858899685446) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 115462277578826) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 15033720928) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 981901273039798348) (lf 1548349) (lf 1548349)) (node (lf 53332555702301) (lf 8560054936911655288840) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072701) (lf 7748542345840383574084) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 9150341751067296202780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 945860934235734024) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925283) (lf 882782500026875916) (lf 1925283) (lf 1925283)) (lf 17248821441))) (node (node (node (lf 4630618117) (lf 3162451) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468488) (lf 8264961095818015064110) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132505178595473) (lf 14967079004) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 120957688315946) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246853) (lf 734172510832263184) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669479) (lf 1116998268757835840) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1044949469739343952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 15570141288) (lf 8121147447) (lf 8121147447))) (node (node (lf 1499287) (lf 1080987066810892384) (lf 1499287) (lf 1499287)) (node (lf 1548445) (lf 7896161339924160348238) (lf 1548445) (lf 1548445)) (node (lf 123709890928797) (lf 8560136001704948105224) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345000124) (lf 9003056051943247773766) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 119857237147676) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 1004410478438940684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 9003056020057410568204) (lf 15638241477) (lf 15638241477)) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3342685) (lf 10134560903) (lf 10134560903)) (node (lf 1540266) (lf 138550143057966) (lf 1540266) (lf 1540266)) (node (lf 102158438020456222074355730) (lf 1004410481391730744) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731804368) (lf 103366441533496) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222791) (lf 92369916100648) (lf 11745222791) (lf 11745222791)) (node (lf 1515703) (lf 119860592590926) (lf 1515703) (lf 1515703)) (node (lf 51133398212635) (lf 1044957723861254236) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077753) (lf 9002947954557074407474) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946378259) (lf 102264245534736) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 8265123247394833252438) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827031) (lf 909804095509004300) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 1099005860212736104) (lf 2105567) (lf 2105567))) (node (node (lf 10805813393) (lf 8265105201110486532124) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 97862910623764) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 1044932977064558612) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 11342520455) (lf 3309929) (lf 11342520455) (lf 11342520455)) (node (lf 1378133375436873746) (lf 123157516910646) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 51132995625029) (lf 1044957722250641476) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 12886237248) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439015923739) (lf 123159932829786) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 9002641686692668473352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 8560199078488010473528) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 1116971880478769168) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940565911115702338) (lf 12818677855) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942181) (lf 7231952416195958210572) (lf 942181) (lf 942181)) (lf 8658067521)) (node (node (lf 19596607492) (lf 837761894768394280) (lf 19596607492) (lf 19596607492)) (node (lf 44535523139655) (lf 12818677780) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803241) (lf 1044949469739221012) (lf 136905372803241) (lf 136905372803241)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 864783492532666408) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967755) (lf 882796792805621798) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117024664621465768) (lf 1044956066809085972) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 1116992771199696950) (lf 16308953267) (lf 16308953267)) (node (lf 6241820741) (lf 909835982755938374) (lf 6241820741) (lf 6241820741)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 1080969474624847936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916399648939) (lf 136354475212896) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 882780298318872584) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 8560235107285029503032) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127537679366701088780) (lf 9150548910053085855760) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125908377182341) (lf 860280996443275272) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 8560117989505461846028) (lf 1892581) (lf 1892581)) (lf 8657969217))) (node (node (node (lf 1335435) (lf 3260743) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 1008898681950797864) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192783) (lf 13154115652) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408036) (lf 8560118003799113007142) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796951) (lf 116561118134336) (lf 31339772796951) (lf 31339772796951)) (node (lf 134155184283858) (lf 945866978798223434) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104933028053) (lf 115462680232016) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (node (lf 1423205656265465914) (lf 1008923970718318668) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725718491165) (lf 108860778528776) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419804) (lf 936856481880997956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 7084369465202851627036) (lf 778273) (lf 778273)) (node (lf 127007486173319) (lf 1044909887320481800) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315726437) (lf 7748542315054057996300) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3342675) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965346314) (lf 9297996778346138517550) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1080987069898670224) (lf 16375513183) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040714415) (lf 8560181056392919564330) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 8855446067257749012544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 990907373118521426) (lf 6510272597) (lf 6510272597)) (node (lf 16712130775) (lf 8117459203021131530290) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 8855139796094808195088) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 8265105228598277226574) (lf 516155) (lf 516155)) (node (lf 9298167940976811344028) (lf 8117504215927661133832) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056879) (lf 990902975944425546) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 954848888547278876) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 945832893937762316) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986815079) (lf 12348489748) (lf 7986815079) (lf 7986815079)) (lf 3293461))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 9150593962542034059310) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 891820484734795844) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663492304) (lf 120958627840056) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 9346855575561) (lf 1134999476013858856) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526441) (lf 117661971955796) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139091) (lf 127558314983528) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 9003001997752602951730) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 113259361976336) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 9298167937122211463254) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6510321697) (lf 101164465455116) (lf 6510321697) (lf 6510321697)) (lf 2056383)) (node (node (lf 1843361) (lf 783718699239850024) (lf 1843361) (lf 1843361)) (node (lf 59928820162629) (lf 122608700391444) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044900) (lf 945863679390810132) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559)))) (node (node (node (node (lf 155655) (lf 3506497) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 9298023796645367906344) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 1004418176765280294) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 97867675353126) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3482023) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 105565599039546) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704818709) (lf 945864779774967878) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867093) (lf 114362497499206) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 138555109113976) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 990866690986377224) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598971) (lf 9003056044246666379320) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 6715371533333206204444) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 882780300131205128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 846753703007846412) (lf 1876131) (lf 1876131)) (lf 17249050849))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 8265069178910537269288) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750395921) (lf 13557555274) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211023) (lf 8560172046994641551398) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93694038668630720082395158) (lf 131954281152576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151175) (lf 111063493083210) (lf 5839151175) (lf 5839151175)) (node (lf 139104664461525) (lf 134154378182736) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243039678052057092) (lf 981897979403911246) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685107357) (lf 1008926169741606988) (lf 12685107357) (lf 12685107357)) (node (lf 123709890978005) (lf 120955406614536) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245757) (lf 990899677409542212) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778255) (lf 105563585773596) (lf 778255) (lf 778255)) (node (lf 1035945575395639430) (lf 74774039224328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 8117504218126684389388) (lf 7852630117) (lf 7852630117)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3293529) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 11677564974) (lf 15772016811) (lf 15772016811)) (node (lf 50033618231379) (lf 1004411580500721714) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 107764085456946) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558569) (lf 14630469708) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272724) (lf 1044957723190165586) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577781975) (lf 7748542335944778924082) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165808402568) (lf 8264898028930557345808) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564859) (lf 9150593980134220103758) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1098953083654602760) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 8560280156475442823248) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 1134992876326453276) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 1044957718492545036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040927463) (lf 13556596756) (lf 16040927463) (lf 16040927463)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 864791189114060854) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 936856481008582724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 107764756545596) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389073414974177288) (lf 927841589735833654) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16711622825) (lf 136353669906516) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855819) (lf 630578715964833800) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 7748515317645549535288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 123154966773776) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 9150593986731289870426) (lf 614467) (lf 614467)) (node (lf 141302345474209) (lf 114358605185036) (lf 141302345474209) (lf 141302345474209)) (lf 1958111)) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 114355585286164) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196226605860028456) (lf 1044943972181000212) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522863)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 117659019165736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 91266713640998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250187) (lf 111061815083046) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 16443220153) (lf 136351925076026) (lf 16443220153) (lf 16443220153)) (node (lf 64327672045589) (lf 1044943972181205062) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 13288439878) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 14362632278) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 1080977167783411788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 91268592222216) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 7453376426261984362564) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 756690504405811228) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630687883271) (lf 909832137216704520) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892515) (lf 7748515293456293724172) (lf 1892515) (lf 1892515)) (lf 17249018049))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513416) (lf 9150666016837537234984) (lf 101166412513416) (lf 101166412513416)) (node (lf 12396716465226540220432) (lf 14094426194) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194347) (lf 107763548586026) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957927) (lf 954868679756578880) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 945870277333106768) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 127558113624156) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 1117009268907638868) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 1135030259721961548) (lf 12953559197) (lf 12953559197)) (node (lf 121510733455517) (lf 7453286321284087955464) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664395965) (lf 909835983628353606) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319055) (lf 113260167282716) (lf 1319055) (lf 1319055)) (node (lf 58829174317131) (lf 1004393985764278284) (lf 58829174317131) (lf 58829174317131)) (node (lf 958565) (lf 8560280119092047478796) (lf 958565) (lf 958565)) (lf 3326221))) (node (node (node (lf 4764917767) (lf 3178845) (lf 4764917767) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 123156980039726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 1044957721042681906) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132188991568) (lf 120958225186866) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892722831) (lf 864783498371137576) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058262908968) (lf 16912449612) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1794139) (lf 1099000918718709842) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 7748569357542543196210) (lf 2039929) (lf 2039929))) (node (node (lf 101165808402568) (lf 95667175669776) (lf 101165808402568) (lf 101165808402568)) (node (lf 11806208975238779568160) (lf 9150548947436481200212) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778319) (lf 846753699786293260) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 9003056058540317540434) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 9150539909450900865052) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921869) (lf 778260) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 15570108436) (lf 16040911047) (lf 16040911047)) (lf 3473695))) (node (node (node (lf 1188972292932182022) (lf 3211625) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1071961176664227982) (lf 113261912113206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933445) (lf 990899676537126980) (lf 5704933445) (lf 5704933445)) (node (lf 16577896691) (lf 127555966140476) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 927843788759089210) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 131955757547606) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 8117197971152999383048) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1121531563521933496) (lf 7748524324844804292664) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 954842291477512208) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 122608700391487) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 9396125708) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 8658067577)) (node (node (lf 19596607528) (lf 9297978760649094119464) (lf 19596607528) (lf 19596607528)) (node (lf 59929625468941) (lf 127556167467028) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803301) (lf 111057922768916) (lf 136905372803301) (lf 136905372803301)) (lf 3211577)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 12819251250) (lf 1712209) (lf 1712209)) (node (lf 68727060930667) (lf 127554489745446) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 16376103090) (lf 9150539925943575281722) (lf 16376103090) (lf 16376103090)) (node (lf 134704470319301) (lf 1098987173548294214) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 120959835799626) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 1008922871206674508) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 97865662087176) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 8117477227315245695044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224602) (lf 9297915703657241051164) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12027736550504384708614) (lf 945830694914506760) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 9002893890470824935436) (lf 1990851) (lf 1990851)) (lf 3162371))) (node (node (node (lf 172037) (lf 3195219) (lf 172037) (lf 172037)) (node (lf 1044936279962468488) (lf 7084387489496965791790) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132506252353681) (lf 15570821224) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 127554758180906) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 756694357259911184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 7896134310629814681664) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 1044957723055947856) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 134155988795496) (lf 7986798647) (lf 7986798647))) (node (node (lf 1761431) (lf 7084252365015470014480) (lf 1761431) (lf 1761431)) (node (lf 2072765) (lf 8043735292514105196622) (lf 2072765) (lf 2072765)) (node (lf 139103322218653) (lf 891787500258377736) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606779068) (lf 8117504252211544850506) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269903) (lf 123155772080156) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 891789698409218060) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547845) (lf 1098955282677858316) (lf 16443547845) (lf 16443547845)) (lf 3490065))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 1392780) (lf 954858784151928878) (lf 1392780) (lf 1392780)) (node (lf 120410953392339) (lf 1004418177973239864) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541480) (lf 107764488110136) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706439) (lf 92364077555752) (lf 13892706439) (lf 13892706439)) (node (lf 16711622839) (lf 123159127523406) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 120959097733212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131065) (lf 8117513246216660074546) (lf 8121131065) (lf 8121131065))) (node (node (lf 3959660571) (lf 105562780467216) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 8855419057754612645974) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827023) (lf 1044912086343385100) (lf 1827023) (lf 1827023)) (lf 2105535)) (node (node (lf 12953329821) (lf 8855401011470265925660) (lf 12953329821) (lf 12953329821)) (node (lf 59929625469003) (lf 101161445556244) (lf 59929625469003) (lf 59929625469003)) (node (lf 15503777959) (lf 882806686598234132) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 9731907717) (lf 3178861) (lf 9731907717) (lf 9731907717)) (node (lf 1378164161762451474) (lf 131953610063926) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 51132995624981) (lf 107759388057668) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 111063828348996) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 12885450816) (lf 114908697043081) (lf 114908697043081)) (node (lf 67623924949035) (lf 131956025983066) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 9126969352) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 909828287046959160) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 7896161305839299887120) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953868503918561476612) (lf 860264503768612872) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 876647) (lf 7453313345080875483148) (lf 876647) (lf 876647)) (lf 8658034801)) (node (node (lf 1368103) (lf 8264979106917989695528) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 7248535572) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621465828) (lf 114356457701396) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 7600923341861002149928) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 1004410480183771174) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621449384) (lf 127550597431316) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 12550824083) (lf 7896134305132256542774) (lf 12550824083) (lf 12550824083)) (node (lf 7852499029) (lf 936857580520210502) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056519836713138) (lf 13154222148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233932) (lf 1116998271643877440) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648923) (lf 138553498501216) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 891787497707831304) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599027) (lf 945857084065988664) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 9298122862643030704144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358554259650) (lf 12818907144) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925349) (lf 828739304498331660) (lf 1925349) (lf 1925349)) (lf 8657838145))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 1116985074618302504) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412305) (lf 14966882372) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148749317144652) (lf 7305757421183091310630) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 42333143932939) (lf 3375485) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154714497220) (lf 990902975072010314) (lf 134154714497220) (lf 134154714497220)) (node (lf 16980582645) (lf 120960238452816) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243008891726479364) (lf 16913031292) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953559227) (lf 1080981565829988428) (lf 12953559227) (lf 12953559227)) (node (lf 105181121531399715726983244) (lf 111059801817096) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658288700) (lf 8117513256112264724548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 100066027552796) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 1044940126038065160) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852597349) (lf 8117477196528920117260) (lf 7852597349) (lf 7852597349)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3178841) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380318601226) (lf 105564793733166) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1080987069898670224) (lf 882803389875388466) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 8560235099588448108586) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 13825065036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885333) (lf 1004423677276291154) (lf 8120885333) (lf 8120885333)) (node (lf 16712130743) (lf 8560181060790966075442) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 92368640737296) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 8855401038958056620110) (lf 516151) (lf 516151)) (node (lf 1135030266232520860) (lf 9002947931467330224136) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 1044946171472969802) (lf 1056863) (lf 1056863))) (node (node (lf 1826967) (lf 963856087936237596) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 990868890211549196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047274567) (lf 12616957972) (lf 7047274567) (lf 7047274567)) (lf 3326229))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 9298167915131978907694) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056162730178) (lf 1004411581708681284) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 127555697705016) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898509) (lf 11678277678) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581241) (lf 119860995244116) (lf 1581241) (lf 1581241)) (node (lf 121510733439131) (lf 1099005865245966440) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 9003056040948131495986) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 116557896908816) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 9150666042126304673878) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106390194929471084095471648) (lf 107761535320076) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2023663)) (node (node (lf 12953329809) (lf 8264925063722461151272) (lf 12953329809) (lf 12953329809)) (node (lf 44535388872717) (lf 108864469516308) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040680) (lf 990899676335603732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424553)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 11274911784) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 990883183862710310) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 101166210285606) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 12685090995) (lf 12482871354) (lf 12685090995) (lf 12685090995)) (node (lf 7852433429) (lf 1004418178912763974) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389332) (lf 115462009143366) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1543675923) (lf 13826023502) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109995) (lf 954876376337989708) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 1044909887320129544) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315739) (lf 7453367414664683094076) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 6862945485923151052828) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026937276495052932) (lf 891817738707189768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 7305793435686459179020) (lf 1925351) (lf 1925351)) (lf 17249050817))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 9298086847040151207976) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843418129) (lf 13556768842) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 8117504232420335550502) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855654) (lf 136352327729216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151127) (lf 111057922941002) (lf 5839151127) (lf 5839151127)) (node (lf 16980549861) (lf 127557442535506) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981046450943836164) (lf 1008919577168183374) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 1117012562409111628) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218715) (lf 127552476479496) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 1044942872938086468) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614215221262) (lf 8265006121918684200988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1098983321566609416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 936825695555420172) (lf 7315693637) (lf 7315693637)) (lf 3178765))) (node (node (node (lf 1543577607) (lf 3342681) (lf 1543577607) (lf 1543577607)) (node (lf 12550758539) (lf 113261375242286) (lf 12550758539) (lf 12550758539)) (node (lf 63227757764691) (lf 1004418177570586674) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577312605488510992464) (lf 111062620389426) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956875) (lf 13087506460) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 15033172044) (lf 66524816023607) (lf 66524816023607)) (node (lf 189122443133012) (lf 115461539594322) (lf 189122443133012) (lf 189122443133012)) (node (lf 16577781943) (lf 8117477217419641045042) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738647176) (lf 8855193839290336739344) (lf 10738647176) (lf 10738647176)) (node (lf 1564855) (lf 9150666037728258162766) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 765688905285664780) (lf 794719) (lf 794719)) (node (lf 974943) (lf 990906274479308880) (lf 974943) (lf 974943))) (node (node (lf 4362346525) (lf 7896134290838605381660) (lf 4362346525) (lf 4362346525)) (node (lf 44535388921925) (lf 76973062479884) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 13959299092) (lf 16577798375) (lf 16577798375)) (lf 3522845))) (node (node (node (lf 1188959098322862084) (lf 3260771) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 855780147877691534) (lf 7822284278442500816950) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 945863686705791044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 111063291478076) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728588) (lf 1008906383028650038) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2039993) (lf 138552693194836) (lf 2039993) (lf 2039993)) (node (lf 120410684874907) (lf 76974940848136) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 8560172056890246201400) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 131951059927056) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 9298167939321234718810) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 115458116829196) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1958079)) (node (node (lf 1400995) (lf 819747496258879528) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 115455096930324) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803303) (lf 108858899480596) (lf 136905372803303) (lf 136905372803303)) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 1099000915765919782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 114360350015526) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 12617973938) (lf 138550948364346) (lf 12617973938) (lf 12617973938)) (node (lf 64327135043605) (lf 1044957722384859206) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 134153707094086) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 1117005965339246668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 6936723444023752441864) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 891820485607211076) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 7600815248872875294748) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504854511682) (lf 909801897895477256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990891) (lf 8117450174931155845132) (lf 1990891) (lf 1990891)) (lf 17248952545))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 127555698237606) (lf 9298275998224501112872) (lf 127555698237606) (lf 127555698237606)) (node (lf 132506252353743) (lf 14765514844) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 111062083518506) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 3506559) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957911) (lf 963875879145537600) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1004418179583852624) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 14764834908) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 1008923975214694486) (lf 1237139) (lf 1237139)) (node (lf 16980123837) (lf 1117024657037197388) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766813) (lf 7748434226463977652232) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 8560235114981610897478) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564833) (lf 116558702215196) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 12818939916) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 827461) (lf 990868891083964428) (lf 827461) (lf 827461)) (lf 3375377))) (node (node (node (lf 4765048839) (lf 3277149) (lf 4765048839) (lf 4765048839)) (node (lf 12684976269) (lf 131953073193006) (lf 12684976269) (lf 12684976269)) (node (lf 102158438002440724053245970) (lf 882810542673657912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 127555295051826) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 11275624488) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058732695592) (lf 116562057658446) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 51133398278219) (lf 1044956072647655516) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034805) (lf 8117504239017405317170) (lf 8658034805) (lf 8658034805))) (node (node (lf 12349341832) (lf 8264925050528321617936) (lf 12349341832) (lf 12349341832)) (node (lf 11806492703664705601592) (lf 9298122900026426048596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 882782497342128140) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 1044956067077619804) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 9298113862040845713436) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688581) (lf 1826836) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911015) (lf 884756) (lf 16040911015) (lf 16040911015)) (lf 3490079))) (node (node (node (lf 1188972292932182020) (lf 3228009) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 8781505959233624260750) (lf 116560447045686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433491) (lf 1044942878508122180) (lf 7852433491) (lf 7852433491)) (node (lf 16846332147) (lf 12617351228) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059469) (lf 1008908582051905594) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 8559919828922833928200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 7674755362948341383224) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 1008885487811264528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 107764958093380) (lf 1728707) (lf 1728707)) (node (lf 1153045214564843680) (lf 134149814779916) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 8658067569)) (node (node (lf 160535408869380) (lf 7084387486198430908456) (lf 160535408869380) (lf 160535408869380)) (node (lf 100344827939109294114947084) (lf 127550328922132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 1098989367538040852) (lf 132506789388457) (lf 132506789388457)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 138549740404776) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412365) (lf 12819300408) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722712141) (lf 11140956198) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 16376103096) (lf 8265105217603160948794) (lf 16376103096) (lf 16376103096)) (node (lf 134705007206597) (lf 1099000917913403462) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 127556905664586) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 16107462768) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 1080980466318344268) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556749) (lf 101164197019656) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329366077) (lf 909834884116725828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282651873420) (lf 6862972507520915324956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821735768159698950) (lf 1004418174752014344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 7453376395475658784780) (lf 1990819) (lf 1990819)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3227987) (lf 4630683653) (lf 4630683653)) (node (lf 127555698237576) (lf 837765193303277614) (lf 127555698237576) (lf 127555698237576)) (node (lf 131956429430990) (lf 15570108511) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943791) (lf 11409391658) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 9150539929242110165056) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 114356457824336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 16375513196) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 85771570872336) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 8265096221399022469198) (lf 16980091037) (lf 16980091037)) (node (lf 139103053717661) (lf 9002902895471056437256) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054572732) (lf 936859780415881290) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1564827) (lf 131951865233436) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 909804096918732812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 134155989721284) (lf 11140382740) (lf 134155989721284) (lf 134155989721284)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 12617859212) (lf 1008901980485681198) (lf 12617859212) (lf 12617859212)) (node (lf 133605092925651) (lf 105015709368376) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124957392) (lf 108863999754296) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13892968591) (lf 981877088682983464) (lf 13892968591) (lf 13892968591)) (node (lf 12953526455) (lf 131955220676686) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 120953527591004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034793) (lf 8560235103986494619698) (lf 8658034793) (lf 8658034793))) (node (node (lf 6107144219) (lf 864770298393133072) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118368) (lf 9298140915524447191126) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 76973061865484) (lf 1843297) (lf 1843297)) (lf 2056439)) (node (node (lf 15100813469) (lf 8265123215508996046876) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688525) (lf 103360468844564) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870068535266164902) (lf 945857082320945172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709))) (node (node (node (lf 11342520453) (lf 3195245) (lf 11342520453) (lf 11342520453)) (node (lf 1378164162030886930) (lf 136351656640566) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 64327135158341) (lf 122608700719172) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 114362363281476) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817677) (lf 13087801408) (lf 114909770817677) (lf 114909770817677)) (node (lf 94902964506261946789871642) (lf 136354072559706) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555817045) (lf 801715503818244104) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 9002920936257845018680) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 8043744265628499492880) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512599404548) (lf 630578720997998600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942183) (lf 7674674273965792755724) (lf 942183) (lf 942183)) (lf 8658034785)) (node (node (lf 30239724216359) (lf 9150422822457658785832) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 134155384815636) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579048063144) (lf 1098992666072973332) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 100616656707719) (lf 7822284270745919422504) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 1004411579695415334) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 1099005860212703252) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3408241) (lf 5033271307) (lf 5033271307)) (node (lf 16308986035) (lf 9150539923744552026166) (lf 16308986035) (lf 16308986035)) (node (lf 6241820693) (lf 1004417079401119814) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 134153572876356) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 1335372) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 909801896485748744) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 8560280143281303289912) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 9150593946049359642640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561454579844) (lf 9127583752) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990885) (lf 7231970430594467725324) (lf 1990885) (lf 1990885)) (lf 17249050873))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 7046766601) (lf 1134999473396219944) (lf 7046766601) (lf 7046766601)) (node (lf 62127843434513) (lf 13289119814) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788191944845590604) (lf 7674692302657953431590) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (node (lf 134155184283844) (lf 1044946171204460618) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712114405) (lf 127557308317776) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046450943836164) (lf 116553870311491) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559227) (lf 1117010363385823308) (lf 12953559227) (lf 12953559227)) (node (lf 105180088500219139439820828) (lf 114358336749576) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672121417788) (lf 945863681135755332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 9150404801462079504412) (lf 778267) (lf 778267)) (node (lf 963883583311200390) (lf 1044909887320743944) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258181) (lf 909804097791148044) (lf 7047258181) (lf 7047258181)) (lf 3211529))) (node (node (node (lf 107761535877253) (lf 3211609) (lf 107761535877253) (lf 107761535877253)) (node (lf 12550791339) (lf 8265006131814288850990) (lf 12550791339) (lf 12550791339)) (node (lf 131956429430928) (lf 1004410480989077554) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 101167015591986) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 1080953530431176720) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 14227767372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967255) (lf 1044950575089516626) (lf 8120967255) (lf 8120967255)) (node (lf 16577880279) (lf 9002902918560800620594) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416376969) (lf 756683907336044560) (lf 12416376969) (lf 12416376969)) (node (lf 516143) (lf 9150548944137946316878) (lf 516143) (lf 516143)) (node (lf 1135028616763703452) (lf 8560235080896750436360) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007727) (lf 1098989367538319434) (lf 1007727) (lf 1007727))) (node (node (lf 1564815) (lf 981870486714155036) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 1044912086343737356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047274535) (lf 13153894420) (lf 7047274535) (lf 7047274535)) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 102266795671606) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8043744303020015894674) (lf 909834883244310596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 12348915768) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361882121) (lf 1008901980485607470) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711688377) (lf 123159530176596) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 1099005867393450088) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 7453367412465659838520) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 117657408552976) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 9298239994716249522262) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 108861046964236) (lf 141302345474257) (lf 141302345474257)) (lf 2023647)) (node (node (lf 15100813457) (lf 9297942731852075089960) (lf 15100813457) (lf 15100813457)) (node (lf 59929625501773) (lf 108858027065364) (lf 59929625501773) (lf 59929625501773)) (node (lf 13282196222757368004648) (lf 1044942872669356052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162411)))) (node (node (node (node (lf 9518817189505810874372) (lf 3547567) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 127005338427527) (lf 113260972589096) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532684431) (lf 1004423674323501094) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943819) (lf 103365233573926) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3539313) (lf 10403029131) (lf 10403029131)) (node (lf 16443187379) (lf 123157785346106) (lf 16443187379) (lf 16443187379)) (node (lf 64327672045637) (lf 990900776048754758) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681428) (lf 120959567364166) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1812111379) (lf 14228414548) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 963883575726948428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 74774038609928) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 882808888305942588) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 7084306414808068325404) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 891787499385962504) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7453367388276404027404) (lf 1990887) (lf 1990887)) (lf 17249018097))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 9150539916047970631720) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 13959299135) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 8560235097389424853030) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940491) (lf 3359103) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407757334) (lf 138551351017536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667591) (lf 122609103372362) (lf 7986667591) (lf 7986667591)) (node (lf 16980549845) (lf 14093746258) (lf 16980549845) (lf 16980549845))) (node (node (lf 1243039678521843716) (lf 1080977171206242382) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16980091067) (lf 1135026961187029068) (lf 16980091067) (lf 16980091067)) (node (lf 123709890977949) (lf 9127690248) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 9003056050843736145988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319067) (lf 9150449837458353291292) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1099000913752653832) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 8560235083095773691916) (lf 893029) (lf 893029)) (lf 3260685))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 15772115115) (lf 116559910174766) (lf 15772115115) (lf 15772115115)) (node (lf 50033618214931) (lf 990896933328093234) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242064) (lf 114361155321906) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956871) (lf 927831143905607708) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136297) (lf 16107044940) (lf 66524279136297) (lf 66524279136297)) (node (lf 189124053745748) (lf 115455969452114) (lf 189124053745748) (lf 189124053745748)) (node (lf 16577650871) (lf 8560199075189475590194) (lf 16577650871) (lf 16577650871))) (node (node (lf 12349341846) (lf 9297915697060171284496) (lf 12349341846) (lf 12349341846)) (node (lf 1564847) (lf 8265105231896812109908) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 9395404812) (lf 778331) (lf 778331)) (node (lf 909407) (lf 1044949470007853136) (lf 909407) (lf 909407))) (node (node (lf 6509830173) (lf 8043735265026314502172) (lf 6509830173) (lf 6509830173)) (node (lf 51132727140427) (lf 122604942622732) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638257863) (lf 14093533204) (lf 15638257863) (lf 15638257863)) (lf 3359007))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 9150449851752004452406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 945863680263340100) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 114361826410556) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035389081661512728584) (lf 1080963977066709046) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953526441) (lf 119861129461846) (lf 12953526441) (lf 12953526441)) (node (lf 138003407790235) (lf 7305541231908302716936) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 882806689282687032) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 136349106503696) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 9150666047623862812768) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 120955675049996) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9445859000902036996286)) (node (node (lf 1466531) (lf 7822239234749645635624) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 120959097602068) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 1098987168514752532) (lf 132506789404841) (lf 132506789404841)) (lf 3195187)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 123156577386536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 12819185706) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 115459861659686) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 134153036562610) (lf 954865381221695546) (lf 134153036562610) (lf 134153036562610)) (node (lf 121510330785989) (lf 108864469827654) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028083) (lf 114362765934666) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 14631329882) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 963886874261880908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057741) (lf 93467615510536) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 7674755369545411149892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 846764701413228684) (lf 8264898035527627112476) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12027664488512300269574) (lf 936823495659749384) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925315) (lf 8560172032700990390284) (lf 1925315) (lf 1925315)) (lf 17248952513))) (node (node (node (lf 106501) (lf 3342673) (lf 106501) (lf 106501)) (node (lf 127554691580040) (lf 100067235512366) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085573265) (lf 14764728412) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 114360618450986) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279629) (lf 3539327) (lf 10537279629) (lf 10537279629)) (node (lf 101717107859607) (lf 1080969471202000960) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 990906273606893648) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 134155183489116) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237127) (lf 1008923977362178134) (lf 1237127) (lf 1237127)) (node (lf 139101174472861) (lf 1135043453861691468) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218709) (lf 8117369107938839773192) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975676) (lf 8560280150977884684358) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1826977) (lf 117658213859356) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 882782499154460684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443580645) (lf 1044912086612508684) (lf 16443580645) (lf 16443580645)) (lf 3408145))) (node (node (node (lf 9597689991) (lf 3293533) (lf 9597689991) (lf 9597689991)) (node (lf 12617859212) (lf 136351119769646) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020455122562727954) (lf 882806688410271800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419314385) (lf 134152364916786) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706443) (lf 13087604776) (lf 13892706443) (lf 13892706443)) (node (lf 12416639145) (lf 117661569302606) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978123) (lf 1044956066809110620) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121131113) (lf 8560226096787239862322) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269787) (lf 100065222246416) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 8265123246295321624660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 891789696731086860) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 9003056064037875679324) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 8043744272225569259548) (lf 1319069) (lf 1319069)) (node (lf 59928551710789) (lf 105015306240020) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 16375513108) (lf 16577781959) (lf 16577781959)) (lf 3178789))) (node (node (node (lf 9731907719) (lf 3260777) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 1044942872669577284) (lf 5704933397) (lf 5704933397)) (node (lf 16443662547) (lf 134153036005436) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 1080966176089964602) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 138552827412566) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 630578721870413832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410180968632) (lf 7748542339243313807416) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1286173) (lf 1080943082922934288) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 120959097626716) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 8560090967907697573900) (lf 843877) (lf 843877)) (lf 8658067553)) (node (node (lf 160535408869380) (lf 102265856147496) (lf 160535408869380) (lf 160535408869380)) (node (lf 1695823) (lf 127558314950676) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 990906273405468692) (lf 136904835899561) (lf 136904835899561)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 927833887450169384) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434573) (lf 12819333180) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792478797) (lf 134151559610406) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 12885524544) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 936859779543466058) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 13556875338) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 1135023662652096588) (lf 68723570860061) (lf 68723570860061)) (node (lf 51132995575837) (lf 103363220307976) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329235005) (lf 9002920942854914785348) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990895282853224588) (lf 95667980976156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023109831) (lf 990896930509520904) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 891789699281633292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195139))) (node (node (node (lf 565253) (lf 3277139) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 8264979110216524578862) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 884831) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911055) (lf 134151828045866) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 837759150552727568) (lf 1140973579) (lf 1140973579)) (node (lf 7010591510958326464662) (lf 8265105220901695832128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 122609506025552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 7674692309255023198258) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 7895909104260166680592) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 9298113889528636407886) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520916) (lf 8560199052099731406856) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609204125884) (lf 945866979670638666) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1826971) (lf 136349911810076) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 1004413776973873164) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 11408850964) (lf 1892455) (lf 1892455)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 1540236) (lf 1116988373153185838) (lf 1540236) (lf 1540236)) (node (lf 118211795902611) (lf 882808887433527356) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541456) (lf 111063023042616) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7600842263877932630150) (lf 1008898686447255592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639145) (lf 136353267253326) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825607806998102042) (lf 1099000919389798492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 9002956961756329164850) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959644179) (lf 8265006115321614434320) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231151800) (lf 8855446079352376918102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321745) (lf 1098955282677137420) (lf 6510321745) (lf 6510321745)) (lf 2056431)) (node (node (lf 1319057) (lf 9298140883638609985564) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 107764957872148) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 1044936275599491092) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 11342585993) (lf 3244397) (lf 11342585993) (lf 11342585993)) (node (lf 12550856883) (lf 138550679928886) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 1098986074036666436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 115461874925636) (lf 16846315731) (lf 16846315731))) (node (node (lf 114909770817673) (lf 927847087293972544) (lf 114909770817673) (lf 114909770817673)) (node (lf 94905178124558541550665754) (lf 138553095848026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 828737101985120264) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255332443) (lf 936849884811231288) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569877) (lf 8265105194513416765456) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 74773166194696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942187) (lf 7748461250260765179916) (lf 942187) (lf 942187)) (lf 8658034753)) (node (node (lf 10847144912192706764806) (lf 9297996775047603634216) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 43435743043599) (lf 12819152934) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992019110461608) (lf 990907372917112852) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p28276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fa25ec55909790afe1a682be85870d34161428b83de0a2a129c1ed04a50ea61b883a8874b0dc41d243a786e20e9a1e3c373078d0f261b983c888d70dd423544b98ab212e225dc55909750d7e1a4835e86bb0d241ae45718aaa15c227cc55709f113d62ab84f489e7155c27944f78aae13da7b7c3731edd15be2aa856e8adb15542b645738aaa15ca1d6c371075942261709088a0b70dd482d433783b60cda7d9c5591f653eee1a68fbaa13301147c042b783d60ada138c211042e1754138502b807a0dfa44ec12d20560dfa3f2c89d0fc9425e09d906d02991fc644e87f0a12b18e432d509383be041a848c11120e5423e0f08362a11b1f0c44b43ad80ce176c1d6508b81b20354014437f86ce0dfa844c34d0d8a04e416150878a6e15c27b6c16f1ed9421623a848d0912378a234c37508d1420e1a780d11f4942060b880cd03911f3640787cca0ff1c2c188438b80860e2a83ec5d10c0141ee31a86330b3d41e61a68139057d41de2e885fc9b530f5c1f88da8a0eb1d543ae8734a0e70d9c01e812b20560dfa234c68308d141c60b280b1032d41be3c48736a0db15646d6905d0d9612fa835ce871bae11fc758506983c6053a234c11f08d1419e1b986170b3d41962aa81e30f1615c2189c34b0625418e0f18570a0c32a6c82fc1d70372066a82ec05b042d416e2ab855908c917662ec85d50edd2a6e0eb814a93a7274c54d831b1579416638583129fd31e247f4505786ea11a282ac8790f53216c3d4505383d6174410943618692078419a8360a0a3030c133431586960c52139c34f04e5413e1a481db06b941362d385e6a09709bc824c6410c7a167a822c4ab099d0dee1b3837a86cb1e641b24da59b4a41146ca83d71b6941166d2904507aa3662823c5a706fd41161ed8da59b4e36941f68d8ea0871d743a986f4a0831dd4392503f827612f281ec3dd07b23caa81dc039206940e60d781b9029940de0458242a06b16b41c0481990b62062819c1af0372054a818c11300761204817cfb5205b3ebc09547c390b61f0a815c81b0f8b20043e24dad8bb636b220ac555086e034c20a502986921e640f48360a04f18b41a380c304c9221e45388a9110d40960688104866f0cdc811c78d06c540863bc8356a03f15343c0842f0ac940760f28362a03716ac38e8626a0331f9c3eb50178cda1234088812b04f604243df500383ce400a2bac7990ae91bae37286eb0edd4056246812a8fdb022c120410991421fb2081c1090366040a2bac55503d215d2809c5b30b5e3cc20aac21f1c2105460a881b102a9404608f846c9fdb0d047f6500f80660df2806c2b31b59402e04983c48fd322c43f45009843e36f2803c85f0f8f22a43e350058276054a382c7070e0a167a801c0d1020d400670a821f1a4d08560f582149ee7024c1e34dad83d63dca6d0cea907ae3a5a6c8cda11e46364478b4da19b420f641eb8dac9b433cf41f88da09fff0d241b24ffd834a03b27fdc7090a6a1cea7fcc15d09b936461ef83d71b213e662ad80dd1f313fde04983c89feb0cfc39e4ff39fe63c8c1f78dac9fe70fb41f98d909b5736ac7a683f11e413fc62a681d51fda15947f7c80b10c721944314fed83aa0d6a7f5c34b0e263fa6319876e9fcf155429c8570833f155c1a587150edd06760ce81af033d07de2d481f69fcb172402a839a9fc7077c0a94fe18132164c2c8858d04a605ac0144fdf843e3f760fa806f1fb71f643d3c8a30f4d3f6607d80809faf18e432f4fd581f602ea7e9c1770a8d3f463eb81f68def1c2c3b746f38dee1d54379443387d610ca7e7c87f0fb510ce0738649086500b601683eb01ce02a27e6c79d10213f2e2c4858307513f2638d84930d253f1e01b81f89f8b18243124fc383ae053a7e0c37d0c4e3efe40a887f913621fa7dec71d0d253eee36781450585209e41388a110213ee632384408713009400983889f6f1204089812c9f6b16cc0fc4fb38d9e051425e4fb1825a3ebe3ee87c191061f023e8c1ad109e22a43e847ad904e22843d64fad8dc61b9c3b74fab808a0e227d4c6370cbd3e9e0d981b104e61d941624fa58c7209ca7d0c5550ae9198e1b98fa0856f174411682b700c6085a32ec65d0eae198a7d1c60907b6189a7d0c617013a0f1a7cfc71306213e762cf86450cea1dba7cdc7ed114222427ccc64308293e5e1b78401071216141e34f95869e09c239fc55b0c86106239ec73d0ea61cfa7c3c0650051001e00380031f0d3e4e09c82d902953e462ad8414910b1d4432888af1162221240ec8a1104d1e763ce881c8fcf22843f34f8f903e20a27c6c13b039120fe43888911f151e8e3d1883e90e717141cc47a18f4221ca7c5c5e70afa1a3240fc7a1103d3e2636b8d749f0f18241dc4f858dae179a7c1c827114221ea3f1c8a30fc53e061b785b9071109b61a7826c9eff0dbc1c44f7d90c21ee644587b89ef704fc0a180289ef3050409e80289eef04dc09a802886c70d241b14f75818603ba7b9c067042d3dc63fb88b111490d661a083589edf05940b483c89dcf3dbc77d83f11dcd3dbe1ef83d91ddd3c361f88f0c9edb1d6c3a9824d06293da67b48f651ed72b3421789609ed32b3c7b3cb01085625b27b2c429083e2b6a7b1c05f00c607227b0c045071937fe23984831bfd3d7e1b3848b06f53d76018803b006e33aa7adc1d506ad) (ReplayFast.packedGroup 6 0x1f340c351358f961fea867c15b0dfa433c0c3513384923e52898c7a110d144be22d8fb2a25b091c84bc0dd212d08ee0fd85df0475443e1a5910ea25706ec083512980860e1a893c5d7075512b6400815d0df606b425684daa16707548595125819a04126d0cda11cf9448e0f3878b1f41217e427885ea2430d6488fc1870f96202a88ec0c501d9446e870837ea1ff188487f51198f2a3e8280ec797203914ee3c5853aa1e7056c879511782c605940145115827612fa879c31f21e5408e0f290228f9f1ee43e748818eaa1d7439d47b38156189c3d98880a2270f6474251118d8e1dba887c70f062619f633e876ea21b179c885c7a10fb144267b78418a20f185412951058e260c52881c45b09ea1d7425e51018e1214b439d50ff818618b481a50fd86421de41ac4085839643e418f8084a1f7030c07650f98a361ddc2b250f7848e1d4c3ab83150376434287ac15b21e71bf418050f18b760e327c6c5591f1943be3bc90ed86b21c9c875c895100943a63cc887aa1cf116c81f50e5808a0e1a3a1c7830e85438e0d290d2a1c31f8440d50df8fd21ed286ec7bd01d93fe638a84f890f707843e3c2ef1ffd1aee05a80af005118be27c84f708b61522042c6fd02b60d0c28d8777039e153442e885f0fee1f1c44a830105fe06140c387270e4a3fe4042860b0cda0444053862510f61f9c08487d5048209ec35d862f10d5436e0ef8100a1b310bc85950d782720b0a86ac0c321a70d6485d80eca1a3091c7ca4743a17e223c32744dd8c421dd4291815d0df60ec4393874309b9433e39387cd8f9a22b23e4c1870f9203b2866c1b303820532865c13905893ff67fe8186a193174410a50c783ba3e82862c16909ed430e2ed83aaa183057428788ab8df613723a1c8011155194e0eb81988c9b194c3a1864ca17f073485ec78306b142ee3dd880a8a7714ec85350b98f0a0d6285bc17d1ba542d606890a2a1671e141ac8fef9fde1592858c139029d42be4448650a15b0f8c6b25007830e401c2b2488f901a223a855c1e70ae142a60f38fa0a14f07742b85047a08e0202852c56510c7218c44650a38c723e5284bc6431f29421e3188266a10b173c300506ba10a41aa840c5b9070941b607787bd0ca11f263dc87c8a0a31e8c40b504b8df6136a1b2c1c102a50d261a4836483b7076c7ff504780ae01640e4503d83c23ffa81dc1ad10d940d6076864f0f7b1ef444750218c6e105a80ac6370cb1228637d88a0a01f031407740d581aa09b2433c63904dd1ff63fe88669ff31c942d587269fa316c47e84fc186ce3f027c5c5a51f1509c60f582709fe707ac84b4ff1869e412a7efc0311fbd20fe2d2883e9fd307ac8364fc9805e40527dec5ab1f913e9e2d98fbc9eeb0d047f84dab9fe636aa7afc555210d3d6e2ab9080916f0f7c81e48b587e240ea459c033208d22c63838fe8915f0d1c82848a986824082453c3672069228e1b3900e8fdb18343f648a18a9e3fe244dc1b51f4d21ce1b48872911700ec7da486580823f621adc34106b509961a38264877b0dac1de485b83a23dd22b2c54d0ac90e561b4839487370da41cd42af868a0aba133c34704cd0ee61b583b885630d1415842ad868a0ab2155c345055509a61a3826890a30d047ad435786820d5a1aac34106a90d4e1a0835286fb0d9c1be480f807a3d7a1bcc36706f10e061b3838088ab0db422a439786d20e5a1ccc36907310e761b4839c88a30db4228445986da1162229c36d08a513762a784dc901b203c40647fd901e1ff23f5c80f0fd51ef640787bc835b21940d647cb90ca1f2a400c86510a11eee43287ba801f200400747e190021f823d9c8010f651eae40087aa90af216c42b484b90b6212a41ac85b10691ec642d87b09083216c42048899116222244ac8a9114d213e454884e905f22a441747f991521fe2435c8b110d51e9645887a48fef22c43fb48839106225242ac88310a9212644188488fff220c3ff47f591061fd2419c89b106520ae44d882a908f228c4234831914620c23f9c8a30fe51f5645087d48f3722843cd4839914220e23a8c8b70ea121be459875090db22d43a8486b915e1d422c0c86d0b0121a643585808fab21a42c047d390de16020d6c7d503591f3e3e981ac8f4b1f3c0d6400f8f4a003a3cfc79f001d1e6e3cd800ea14316ac0fc42fd86860bf217fc34305fd0c061a1830089bf153c26f44db8a9e136a1dbc36b076d0eee1b583ba876b0dac1da445786da115a6ffc48b1bfd41fe1a5907e87170dbc1c5436583d20d92831c55520c541760f5905c9ec30dbc7b0503f8ab240fa833c1ed20cd41661a59058a13f0b941b0500d8bb6403280fc1d3203d3fb63c28feca06f183481b500b86e6402a808c68320213fde1b98ff6a13b16bc7e34fe783ba3f9a7e5c05d1f953dce1b98f729fcb0da47f24fab86de3eaa7d2c34f1f493e7e1a58f9e84df0d3c1374275869e09d220cc55b0831426e1b98f6089e3155c278438786de0e1a1c6c36f07190e161b7838487970dcc1e543c586e60f121e1c3730785104e2ad84128823156c20844178ab6105a160c34d05810b161a682c4858f0d34163446586ea119218bc34b062d0c461a58310861f0d2c187421783d6085a109c1eb042508660f5821888db0dd4236446786ea119a108c1eb04210eae1b883aa8983156426044bf8ab2)) (q (ReplayFast.packedGroup 6 0x123c23e83f70766336c6668cab09c2477a30ecc3b0cda0d2c1a6834f0c3a086c1138211042646543e9801b0b1a182c1298b828ccb11343448c51007e46ec3328cc704362e62344c36723c61a246248c97007e46ec3328c89043619ac23e81f50fae1f7c3ee8819110622cc4538693243e187e30f87d48d13306c8dd866504361a24666803f173311f45bdd11b03e91a26332821b0c3919961a5834d069e0844109801d23f9187601f85c506ce07d47e887df0fb220643d0837f06fa41342f286890c3a1f52226d1e306960d341a786651732306c226801d00b60a2c2c78679042631fc64d8bad04364822226cc1b18420d341a78211043646ec8f18bf9089a32245bd8be497f333345fc8b7b807e07dc23f911a889b0d2c1a6834f0432163c14580210b7e1634108821b06ce00fc0fb87d70fbe1f64909879d10321e8490e837f06fa1794615861d078e2dec3ea83f7089a0e525f9c22723dd2e7e129825897330d2c1a68c7519ca314401f91bb0cf20a2c663810b17e611fc8e346658cca30ea5c9c09104a52e360ca82588ccb486461091e3007e19945d48c97232a08ac10d8c5d03ee1f643d086df2099199690e8c2b241a19943058c168ccb487461587d30cca19c401f834d069e2dec10d8211042646545c6801b0b1a2e643ce83c9102213841be83ed173d2dee01f834d069e2e4c5cc81f50fbe20641be837f07da0fc42378b9f242e2dea5c9c03f069a0d3c02d82190b1a07d43ef881918660df41f683f1186a47445da47d3a43a00fc1b3921f10d21f4c40f87e1171a086c0fb4b8da3c60d341a7821104264654024801b0b1a2e345c99221878e0fdc439521fa3c60d341a785bf0b8a086402d8b8ca43b0f5c01f81f924371f7c40c837c9f8b0f5c7e25219844e4844613d1e3184d485e270809308d60f2400e92158b1a0862909c03323e148460289206a40b00c490251f180a247c2907c0310fae07da906c34b069e482e30b809d04a5482601f91eea40b481440d51ef80a245f2898c84108a92e961e8862497132ffc8f785a10b7216ec1a7834d0b06084c10c805b0696161400d8587003a0a2c024834b069e094c10d91e324122eb45d48b8d174a2e0c5c4860b06d2171436b866d2262179a904c21b240d442e88585e4a40f00c48be51f1a3e21f7a8d0c6d70d2246840fb52058fc207da901c015071948062c683c6a3ff089c0fb51fd8b1e0a2a8f7d1ef1efd47ae2d291eaa3f7044409551f9873615f422a51f78f46208a886c5a9221a07da8fac03103ed47ce3c284ff1ee947c63d48070a3df010c8f451ed8b5204448d44fb987ee03847dc51eb8cda47128f4c1c3036a05328f3c79d10e5210642087de92c7258c56d842112d547961458298a3c70d341a791e18bb6019c10c51df869a0d3c1e183c50b1a006c10c4fa38b5e07e47e78fa2a3bb006c05d51db807e16d41c091d99036475e3f081f8a3ab00fc2da911b03f1474e2e28394a3a313847fb51cf80ba0eaa8e6c08b0c1a0eea8e5c5bb070947262dd919ea38f40b40fc51c58dae123434851bf8b7646fa8e1c49d0709470633b86b2a37f12747b051bd807604aa8ddc34b069a46e608f8683051546de2dc919ea36b16e47b051b38256423434851b1807646be0958faf03ed46b62e28051073546ae01d91a982563ebc0fa504d8b8a41328d3c5cf07554696338811508a9468e0fc86912343220c3ee519f80863dfa8cec5bb0715466e3368690a33316e41c5519785da053a8cac34d069e464e02d8210a23310d488c502188724082435c3430dfa21aa8c8c78321a70744869518f807e0de487081f4a31b07b40f5826e90f71e5c43d46818f1e17e432d467d8d0219f2393c6fd0e4d44ce014908b226507c601d81f0830f029c0e58186a31716ec7d542059f2a09cc12582050b3d46260f1813b0ae21d5425f518783ce10ec88c5185837213e28c1c13b0299460681f917f8eaa1d9432d435d83c20d728bec07122f73f6c0fa4f87839245747c351798f221bc28bbc0cd019e00a28bac5390f22429a8b9c16502c645c603d8077005142ee85d835aa2df056c37e82fe8d7b1b3416342af88823e82099c6bd02660aba867c523219d3d0e0f28f42a2db16d41bf516b85ce1e4c7ff50cf863e433a8b4cd1d044e399280ec3312039453618f914ca2cf3de40148281058545961428312a2c73dec25f51618b0a17ea8afc6b9055d3d0e198835c9e37369445b8f1b07e23d0a8aec11d0232072287ac5170a3213fc4ef4a2788b612e24fcc45b0949264e51389f921ea264a8adc5170a3214444ea436386620d8a811c2e30eae3ffa19ac335204545660ee85390add2cd659a8b6ea1ff190c06e8416a1730c043fcc7f910092d360ea90b892c7107421589629313262459acb35083a2d324c4c42915a1261e87f8987131210a44bc50ffa1fe10ac2178b34a1ff2dbc2168b30a04f074481387830fd2200c1ad460583961dd405390fe8c07180c2c186049ffb072c3dd87cb1ff9455e05381cb085643e47becf7d01d9082e06c820b04e51f3e3e780eca2ab116c25e51438c86450a8a9c26d03820b1a8a8c7990ae1453e37d8726a29b1884867514b827a0afa8a4c145097d451e8458272a28b0dd41b984f2a2870374139514182ce066a89fc15100fa3ddc0a7513d82da072289dc06b01dd44e60dd8f90a26f) (ReplayFast.packedGroup 6 0x163400d83caa18742343494fd38e760a4c39a4e099c123f4c86150ed899a3ee6423881296872d0c65dc76b0eb2196a5a2c5570ab6402c5e583f119c52d0e5a285550ab2156c7dc8b431646107c65d4fb9968a15642ad8fb90aaa156c65d50e3892a11fc6738df519952d162aa85590ab62d7c5a28b25083a32ee21e8cbaa187156457950af8f0618ac0e88427203f37f41ad48638f0210bc80f88630ca13f4e2ac855b1f73108c56b4e098aaa15645784e058f060d526fed0af101137ee8bd80749bef00442c18f7e9beb19dc82d4df3832e15026f7c375202137b602e83a69bb3148c21680a703961dd419090e3224127564ea8501139d357e38a8173062935762bb837e9ab31de437d90ec98bb16b462e4d5783c20bc47ff4d4b80ce430a688c32d20b1343e24d838a9a0b1e3c37a46f78f121bda680c5a5238933f60158cfd1a223504237902f19fa34442d9866b1a8211bc021802b002207e43eb87dd1072220c22a8691095212ac36b8d05234e343267fc5d11a7933f66888d410086044c2d9866b08de00ac0fc87dd11061a4c67e871d1a1d33f6237866b0b6600ac021811303f21f74441869119fa1b6c67f4cfd8086044c08a8cfd051a3402688c043005634440898d4108de40b46a54d538b9e0ea23d7c7c10f5d35467d8909c9a9b20e43df4d458eca19626a0c02d070934ee36b84ca9a171c242784d0789aa2c6267cc68d19ef18842f14cf38c2e0f22675c7e1213900b602280430056004c00885bb070616e436c8477005920d619f825e886718241ef83b900de3ee431240a984b6097c194825280df021c1ef80a8805b45b401684751a2100b62c285a10b0633ac016806f08ea37d411383c703ea0fdc3eb87df0f3a20d46a28def080210cc6fe4cf182d213e2037ce091be619ac1138cef07920f1c3eb87df09a60fdc3ce88390f5235146f683ab080212a46fd845901ce002c037402d805a11d47044cef844e47d2016c3df0c12021c11381f50fae1f7c3ed881d0f6221fc1dc83bb005a02a405586250c4e0fdc269850701c205dc32387190882151c6fb4ceb88ea357a5d2c6090c922e9236cc5870b0a16842c1802b002a004c008836d0892376467786d919d635746af866b23fe1f5c3ee87e70f3a20e44418fa71aa633c46ac86090faa17146ab83ab095233cc6a88cf71a9a40dc7d982f5051533de2c3801506063ecc1454cf187920f1c26983f708a2351425483ab1aad33ae2d08cf119d63822679c2270cd6045489891f499e316142d08e05044e07d43eb879d19d637f48f18df5078e10041fb8d451bdd33ae335822723410ee6043860907711b662c285a11a1e3444675866b213a1f5c3ef87dd10721ec444186930d223e9c38c871b0db234046858cff051a33f45eb84d30792151c6838177010e0f7c0554cef8b0a16842c1802b0026004467c8d410cd6044c1b68d3b19ee210422a84570952134c1d583c919de33c42e2860909aa160467988830f821a4c7db87191fa534ee42091a90cd6044c22a84a9075612ac69d51a98cd642743ee8883238935062d08d409a8b171402883989a8319ac6a088972389350608987c31f9134f6159821699f316840158d3d19f2044c6a04d3d822616840158d3d1a96350611391a89a7b004c8f781130b0a2b1c1ef83eb1a8235141e483c71fa2134c1fb8d3d1eb317142558f59072947be08985a10056089c0fa87df0f861ea45638075014e049a8f1c3df158d477e4398f59a3ee114a702c3eb158d0ee61ef83b89bc318845744dd98b42160c01580111eb238147038d5b1bb212a41d584ab1bd53766335909d0fae1f7441c888308aa1a447d381150db637846ec828d1bbd3d668ef83ab095247f48f791e31eb147f68f18db8a3df044c816d02d2139478e089866b182e11528efd1df20623ce2420c8411115477e255844915c6471e09d84baa2db11dc23a8e06a2370fc41be50558eba1d54826c6ad0e6d3f462c2858308020ea400d83c6861f09340b7830e9f1f00fc8b64f85829a08c40a74cdb8526053a668d0fd0f4a200a666c1cd22412f5e08a8bd6993716d4610c03f03f12f5e3388456916722cc610803f0b6a07e43ef881919362f5c655c48b06fd326e64d848b17a1326e2da803f17a207e4644c111205931fe08885b520e5227e406889e98db1dfc1ad4c558b0a16543594c1790862f7e3e2812a916746ec1d98c170b6a16cc6368c7f051e31545ef821d007622cc0f887df0f8630ae23b812a982f30845e88c2b1912305c1478c409913122c6444c2ba37600fc615888a992f0ce414e4c89807e22cc8d44c75802a008405d4c17982e0eca62ec3811f7e1892628c21f03e9312616481c3036a053a459c10b116530ae6198481022640b2613c29104b1305e10e8c1c97ff0d2c1a78b9297f3446c0fb4be583e62eb67e78624975341542f24b998b8a17925c4cf8f07712e0e7ed81f0950f19dc82b47d3a43607d21d9cbff0fa60eca459c11306960d348dd828b0cf233423e9c34d069e414c116822f038606d40a940a5814a1e6a1d9cb89076616a42da8c7487672e241d98bfe8d1317147c2466585962a1a30ec495212111360288070876730842268665184e30ec30e803f07662ea48ca822b043631740fa86d90fb21e8482643b3807e1714336836700a2089c90792050f3a1f541bf837d0732))) (q (q (ReplayFast.packedGroup 6 0x435287dc4892021113e2d6844ea1f300dc0fa50e3807607d286cc5a720551bde1a586f6974b168c5d250c383a243ea822c1d321b130562da90448283050460a46dd88de1b72629c51f18a5343e2dd8d0ea13f0c7c8b75091839a43f282dc1cf21f122d60f1900486cf0d9c45a48518f0a2142810c0d3204130463c6909e80a7014c6085045807e0df280cc1af03760412064c4810191287e50f8425144540462d8837e9fbf13841e44fb18d9e45227bac5cb0b9a1dba701c2471abd37d6048808d1f29355e010801501fa064405d4d0782d213d266fc1dd0add33160eb814c98b71d943af868520f531360dc81b1033130a62e983a8984b01840e44c15840e0b12607c42b085e2b3a605c22322d1302624784951c05301e1d9821f170930062ad80d303912fce0f583710bb61c125d9c54d0aa22d825d7c63b0b3d2e763af8f9096e31e147ba41e983d245425a2c09b09d20f224eac1df1eb645c4436c55722791fb63c98d568dff1aa437946dd88ee12342458c811bea31c2351c3d107f22c4a064c03b019119be336827a88cf119c2dfc5bb233e135a23dc4ab2349119e5ea8c250b4e119c01e837f10361f8423d91310b7e044c0fb8225051e316a2dfc4670b4e41ca23dcc2508ce169c839810b08f6044c0888c4c88f715642ab83ff8cee11b21d6c03b1f6207d2063c9d513a1014e0e281b700a630145ea83ff0299014e5ea803f0b4e0eb45b883690b7e15542ac854b0ab6119c1bf88111036205c3ce88390f8a220c42486a3181e1fb423d8c0b095611542298ad715e20e6c33786ff018e014c09390450dba05740e781ad0f4a21b442e83fb0ac911ee2ac855706ea40445fb847a8fdb15642ab81130222302c6f78c008d4715542ac85570d462bbc57884ff15911a8e1d685a708ce15642ab84ab18160dd4808909118011356000837e88f730048f58c1487ff010c23387590aaa15640db81bf0ece155c2ef847b181e0ffc6048b45176606640be89b5136e26ec4dc84c70a0212c44e086a30dd911ee1d687590ab21d9c2ef84d50dda11ec5758af5092e12ac60544d58b7612741c643ff875a2dc42ac81b7037e303c1ff8c150b7613546878bb30332302c0be84ab136d0ffe3ac87670bbe1a1c36b86ed07fd13565a28c090ab2155c8df85bb181e343c60584ab09aa2bba26cc88b20321fb223dc6d71829119e233847b09161234640447b88ee119c2378df5091631c2233c3ad08ce11bc2c3905b0b7611ec3ea912909b1119e237838b08de0eb42ac8557180e3d8426c920308cd13665f98b9d090213645d74bf39eba16a45f9447b88f6337c2408cc488f7124c23d8cd2980f11bc6038df5090e123466f4c07890e11dc6624b81832e1cdc2a143ad97aa301c6148b81044e0eb401891ae972316ec7b043ad822604446838b910d060eb27e3cfaf2379301e237848d08ee301a7dbc5a909162fe2614d17b185137ce01d81f89a0f15642ab810b022611b45c84ce7808202447ea4c8d8f8630ae0898c2a98f312043484c4b9f2a08621d6c5590ab60eb2603cc791bea2e422dfc5c50b8e312c2df81c5036e053417482d922f641746034bf9807e2fe2625c1c5036e053a1d6cc4b075a30025c8c5590ab6302c1d68c8c970315642ad8b91075a2e02671c22b20b92dee01f8b7a88f311e41ea8d0699b3013c8be4ccb86ea404414d4b5388ea2d4a654c6d70d192fde24c8df48c37186c2f14b43809e3f7a3d9c7e117ed0e461fc83908ac720741dc456187b20df226cc5550aae12743d98b4289af07140db814c896326fc2818b0287ff15542ac854b0aae156c56f8b0315fa2bd41ff83fd0ac6158426c84d7096212bc81d4c95844207da63cc5590ab630541d68c9c98a715542ab85090a2a2caa5fbc5a91f8d2f2e11281f6968b155c2ad900a968746fc2aa81b7037e155c6f947b38e6614fa1c8c0550b920e62064c66b21863eda003cbf7000e31e40648cd90f66332c23c8b451952338c1eb803d02260e423d9c0c919b2338c5a28ca9000e31e41eb85590aae0dd48088c5317ee00f4248811107231ecc45340c9838a06dc5fb80c919960e440a640c9800e31e401e8bcb10361f14064846f0ab2155c1ba901123f6314a1c8c39116852f2e064846f19c6001c63c85ad168a32a4227c3d706f103266718b451952001c63c83d716861d843ac85550aae14fc2a0817701922f2c0ca8bf70e6e00f48718df5114e2c64665881b089e1f1409340c98aae15542a0853f19c6001c63c85ad168a32a43048087007203223eac7610eb215542ab853f0a82065439b4007800e46846654391895645ec64a400799c646a467385ab06de2d14654860906d62d0c0e28559036e155c8088c5317ee19b408891c508de125c66c814d07b63ef48bd8891112e325440e87d50f860e44003812aa38b155c2ac846720b6161c90151a9a342332c24d8df4a3432d0c0e281b7095632540a6917b8ab2156c6f6516d806e16cc8ec4b45968a332c890c5590aae156c1e283c300422f7e2ca846c8f672f7c40d40c98e32338c0bb80c90f650f2e04e861707952d165a184ab22423252064c5550aae14fc2a08ce30ec21d640648c79168a32a41ef8bcb032a46fc39b4b458aae156c1e283c3002616141c640c9968a0f5c65440c7818e03243cd51318ab2155c6f751218ab2155c2ad83a5074e) (ReplayFast.packedGroup 6 0x178474e4591a00603f421b8590a2cb4b345545003a2564ad405780b724c2459491b90032525459696392b50c8a49ec05792870676493c895876d0ebe1dac3ab8f9d22ca176493c86baa56b190c31f927b25694b1e3b685d303be4b1a966d263155949963b2911509f649940a882c916e22b9c58192cb898a2bc2964c11f05354b1e927912b020e300492f4591815e02d42c886451eee0532962c63706e230a400f904ca55b0b4454f504d8ebe1d5c39b904d0d3a41ea7b2c31b255928ce7b28acc93e327c451952c39436285c2638a12a583247448f9048883b107456e52bf8992243a95eca1b1422132450b4ee783de3b9a947c683251d340e01d8d02a0e716b483952bb8b5e07d2921c75f0eae490c31986370c72461c19d9281015e02dc12c87370e763dcc0f682530d5e49642a091a986ea46a2921c2e900fe1d5c3b2924924d24a1c92152b98c922b3a95bc3d107c639ea959c75f0eae1cdc82692b29fa71d7c3ab8fd2a56b4a1c7ce52b38d3a2eba6fec7831bfa42fa958c50316314abe58382cd14f54ab60ad8ccc9ecb3d9458052ab8f060d6a3e9c5b50fa54aa62118ac4a54f1e0c32752a58eae1d9435286eea547223c85e52a1849202bc12d529f848e0cbc12c529d848e0ca412c529386761d7c3ab87370e764a6c357837525254a6e19d92998ebe1d5c39b92870d3a41223fed05b0ffa43ca8f2d1550a89401e8f2829c9ff701f411e4f1b88361972700c33f1ff5117622e8e009b4b14c439a41ff83a607fa45bcda51e3622dc1f983ef1e3907fe0538519200d015602a81fea52f482c12d47278e4e43ca94acb9304b1431629790c4a48f010405d51c58a6e4714923907a862b0ca418a4ee79dce00a2949c4f90a8149663af9259250e41ea948cf7702a54a3e08f846aa51b14b439a528ba4be1302944c96312c1459e09c9166a5074a0c12c51e586524792943c33b2099486e02a921aa50b47741d44f9d8eda1d7c3b587570eca0cec12c873703da1a745d786111f394a0e04880ba8047005c01180baa3bb00448ee52478ebe1d5c92347cd8ebe1d943e65137864244da940c33b04bd3b9e3b6876b022e3b9a93fc33904bd49f60f380d3086e0412322c5930b3219121abc77f06ad49ee1b8927a8e731abc39c49a9863a26a293dc3730b22034c2094ac38efa1dfc5615279819e01a293ac75f04aa0c4c93a527780623f728b3c06320c145963af825922ca49d20a0c14122cd49d63088252a4e7140c28a8ae4a4e316dc92141d983b202dc08050aba15610f21d2c5d3074947660d891d8a4b30cec34e906ea2c748fc8b1524f8362493a33cc67924b149be0f6825aa4db146454f526b9246246c2638914a4d30ba411e52678efe1e0c5835265954a2ab42628aa294a3131c5285263898e2a922cbc5230a1e2caa2c8c5910b2d41863b6875f0ed61d5c83052618c1e0f1a50fc08f011a07224a4ca1f129210744a3525f80c20ea28f6d16f23d941862ec821882cb075c1749061033601f403c816302ca00a40f78294a4bb424c0e08fe2a25706bc895525b8c1e3dca92cd23d094948b6554922d153d49360dd83169ee306c492647279ee21c9a7a3c32b050e3d1a8a9c1ed03d607bc8a952578b9617fa92ac01f0751494e03f813905be3f8a928c2e506910a0e16c8282a49f0704083524d838204120c2c5210309492e1748150a4931a9437845978b2e1912923c69b0e6949162958570914b09fc189486f90d61bf418f88a50e49213e427886ea487172c2fd4baf8c7e2eba788c6790de13c3e14383129c0348fc2cf4d8b9e22362c7874de99c0211cc6f448b5a22a45bc45a524182ce34420a1c4bd0972050c1d4523f86ea0dc425c523d83de0dd4341859e86c30b8c1b0523b85b2435a91cc2ed0de10a0e14190d6a46f07b40f58d8888bb117481f523585e63412919c169033148c606f81c89277073c49d522f960a2b4c20e8ae08f9b13e40dc84c0830b1c943e68184a45b107455043ad82260eb28e2c6ab238948ae29a90c4a453007406f522784fe3eea50fc55d0856287a81ec2e52079489613f829aa44706bc27a47a785ae08d23cfc7a70f3d3fbe27b84f102da415a428c7851fde214290fc5c52219487621b90a89bf700c46fd4ee7823607226bdcee71b0a35e41eb8d7aa43717241ce48a787ae229a90cc1450589485e01f81f4a4271ab42de47d3807e1f4a7a2cf451b6e0f6479648a9839a0c84454520f909e201289bc15d226e453a904c41b1f4141363af8757209948161d480d904d9480e000837c94130c0c14c49f194120b344f851ff80c6085a8fec52b03d147ee0338214a38b1d7c3ab91c49c0f116c24f4de79bce302470351f58eae1d9437a48a387ae228a8f7c4370ae947b60a384bea3c7078c7d040d58806198c06a51d9838204028e2c5370e6907960f28ffea35f1d5c3b286eca35305cc27c51a180ba354a7a3c16706253626068826c9b0f36241eb8d869b170f646c54f31835e06ec0804dbb9e623d1c1ec8dba81ab191406a83c6a2fb07640cb516f80ba0ea28a8c66d022209f27e0c6091f8119be088866e9a7b161c2c182b31a7a0074145514982c604825f2c5af17c9354601b8d50a05b00dc8165133a31a44ca102d04904093f062d68fc097f3169c5fc45618072158289ec039223543f601d91ec8c0b10b430250d583a2)) (q (ReplayFast.packedGroup 6 0x205c42485510a9a1332292c54f0a9a149223ec5a1007e11f49ad8c15102e21242a8854d091213329adc3e126b511f623e935ca0a341441bf535b87ca0f349ad535d86fe41449ac535b8b0a33745e68cad23a2333a9acc54f0aa219ac2285357843607ca806cc45201a300a9aac0930051149638d8524a6a715442a6847726a313349a2883910894d3e4248822876b154c2a786090769474e2a9855123a54d3611290e2a69721242665349810e0eda9a3c46f070d4d162a785510226114a429c81d10a54c665678ac526322b3240ac051072d057e2a9854d102902263f380890486057c3cd53438ce209ea7f1c0771fc50eee30483ba9fbb00c405d80e11fb94d063f08ceea67f1e4483152898f021592311c71d0b56188a428c1d510a1258e9448963159a1094562533d869a1b143b74cf3813a33ca99bc067266d4cee0f1856ea67317cc2f6859e8ae71e5431b85730366105a7b1cf6304314cde2ed83a8a66b1b2c25f51358b1a1614300418782b643cc89a8186a34716cc8d153339d6a3a6c1ef8d6ea66319fc33d876ea65f1b1c3b7867f0981205660a88150861497e6a985cf24be019c7d248338ba2085a40ac83310294cb633a86730edd421e116907c953b2d8c18e8a9c8197032c843532b83c61e2c7dd8fb30ae214b494742e78d821afc2cf41db8f260b9c0ed53298c56109c327531d83a24c72993c13903c60b840a7532583a203143c1862b084e41b2991c2ed05d2180a990c2e121954c7e29b856c8f5b1b0c376406f80de1eb41dc531da17603ba98dc435263318dc3ca8660a62f1e4c0f2531587821062989c7870e69369e25a807580ca0eaa039c075000201ca53ecda7044a29f2988c5d70edd4c3e97d8602a61b352c139864307494c2e8c680292116016c13953099d5a374c8188ebaa60f07ac13a43ff894e0ffc250530583a20d62981c33903394c0685d80eca5ff04e40a552fd807607d4092cfaf02494bd697a8410a5f708cc2e885faa4ab164c92a52f98b1e497a247c48f1d023adc24a8dd0a5ef020402b805d082d464621391909b4f369c73252f5875601847c852f380ba0202976c1bb22fb02dc8be52e58c260f0a96fc53d0e794b2e69583db1a494a963af87530cb54a4e3a9875d0dd94a1e19d873ca4f71d7c3a9865ea48717cc2f68704a45717bc2fa870488cf119c003521983c647ee3c88fa0825f044c8d54129825e0014094498d863a263285bd0b71ae13e764c78a0b063e27d246bc49523a919165828aa9064226ea19ad2810eae1d7c19d87370d5e1cec9218a83066a01ec943876d01e64ad405b80af01f642a42a08f9d24f6235c322913d9eee27527ced2431f3a0cec54192a50eae0cd407d913d21521d9488a926b252544f6921833b15060cd495a928706e24b9494988d6a1f71abc14e4cab805e32aa064c5b3019115862d38560a1f316b489e4ac3849a4b7a3c6c77b15850d863c683609ebf078c7af50e1806643ea84ec5af21f11f568df87d485071b241414f478e1e3d1a7c3c70924553bfe36792189ddf176c8fd4ee986e23e1a256c54f09592a0e3af87570b96164439b4a6ba5da4b2c58184c315e927b64f68a8314d62ae2541c2cb05a22a0a535c2cf14d51646356859094fb087470d49eb93d629f416782d114d129f653e82cb155930a62038c289b4f08847064d919cce396c1f88d629b1f438484e4d7d9b22369c1f183eb07a2363a6bcceef1afa0f8c1f58d789afb35f41f88ee89ddf3bfc77783e51b093f4e36d86df1d753e7619a92431fa60cec7ce8f1d0cb94ad607d865c9fa70cd43af87571fa60cec39b8f1d0d5e1a940a392b50eae3c74854876525ca44543b6825904be07b407980b70a8249ac4ea52f184423872965d2ed09924b2a977c5cb0b7217fa976cae715d6131c57152eb89ca05d2801d0030912122c6eb4f1d81f6097a3f2c7e5100d369e6d383d307ca3c726d3cd99079a369a974ca19142e10a450652e7823605d2972c05d18514b8e0a381c8a4cb016c93252e1837213d25abc50d0a322d5a96fc16f06294b766b882211ac14b6e96b8e72891f4b6c6eb848f1b8d4b6e24984911d0d4b6675382211c294b5e1108e0e866b0cd494052d5867641ba4f7c2cd13dd4b4e0688100a5270cec94950a58baa084a512c781214a193a4f5ca0114360b344f54a0394022dc450b49ed944a280c16689eca5a3089c69752cf822240b25a5ca0316e2288a20fc41f16954b368ec8fe2a58f077c954d1d90299223e44790bca54f4aa4567488f911e4a9a689c2231a254b160ef814ca583326c8708c14a5370a74159829a9fb700c40368fdb03f14a662d98ebca52748dc94c52798b5216bc2da8f2ca4cb175410a51a984424432801ce87091a371a69cd0031a7234b2801c227043e386a714c2251a5911e66e58dd11b8e11e46e74d39844e08846894d158cd61a4a21dc43b1a72088468a443b843e089c7144335a4860cd421d8f9d8b961d7c19d928720de1646352860088770cd42e59243250e17fa19ac5910cba10ec20d83350ebe1d5c19d906f0e764b1435786a524c9235e31f8f9c8b23400c3af8757067602dc39b873b0d5e164421e85410c8618ec201825903da2e4c8d492b28b231d7c3ab833b0e6e1a9434e873b015e4a1c8019243086e14b49308591246e4a6c9608917121a242446b89230762) (ReplayFast.packedGroup 6 0x2fea218c46f083610c47c88b53070a118c3634581a65a19dc5b444638862106c7c88b5308c60edc1f1858088c7106c20b839f1f220efc1b983b70a9615342c889070b3e118c5b4c673038612f2494c1e3223116461b9867709c2167c2b689288b033e4420b846f070a0e7c1b9854b16ea4cb4231906703d607bc60c8c03188a182c2d7858118de12cc275876e8b03152c5ba932d08de153c2a8836d08e219c408a8c7308b2139c42187a30ede1f842c086c30b8e1acc63b93570b212d4e1db854d083616ec2db86590d8e2d4c63b864923c62c025a9c3b70b761b1c2db854d08360f8c98c8acd0c9215b4270847319911b1e63d84730906333c2708cdc88630edc2a6841b0c6e2d4c36385bb0b6e10c4270856d16022b345b2935b18f52d961f1864918ed1b1e1db841b16a619dc3b2923f0c7618fc363859e88630edc2dd85b7082a30fc5b28c6718ee19242184b6596ca0ed4653864902bd2d9640e8811182910561db85bb082a32b41e68c7a96a71d949bf84bd08162e72363c76508de106c00b8907071a1b1c85490c71f42008c0d884bf081635f2363c54d1231118e386876f1f221b1c1df859e876f118c20d83b723c510561e883e318cd0ede20d935d08c610543aa847d076e1e2c3c88c430aa64dbc56a447d8a5645540d8856e876f1054231935d08fa0edc1c2852b08b6128a1dbc41508c64d741db852b1c0d0ede20d847d26ba10543aa923f127e118c3ca87910bf60eda49fc58f0b260e7c9c143b788fa118c3ca935d0f16106c62183b7082a1d5c3c8893f19c2260e5768de1158d24fe2378c2d08220e7c1c285fb22711056231935d1886154c2a8841b127e337c3ab87910f2a1e2c5a38b6916ca2c9c21686211306079c20a856f09c214ac5a98cce99bf118c58bc41b23c524fe231935d1886154c2a8841b162e24fc3458cdf0ada3e8429681b3169230b47c84cdf988624fc3458b1708c64d742a985510f2a1e2c5a48b2926c230b420a493f88c64d742a8841b16a214ac98f856d19be15bc3ca81e71592154449f842d15e524fe2a88985130224fc310852319b92d462a88ae2962f1b4c231935d1886154420d87570ada42a4296852b162e4da431b8b5126c31b4c3459361085a2d9a9c4c48d17e930b62428c2d09c2178a9c3c16d00514e162428c2ca30b0bb40a844638aa615348c28ada8287118c3638142a30b4d7423e8c430a96153420d918506ea4d9422d846312322b9c5d7938309660e7c386859f077e3e440e380d30ede25ac9c28b01085a2b329c2c54b0a9a22c43c78b050d162c0a9c1cbaf0822105c1df81c1266a167a8c2c5510a9a46145784b9d837207045ce84f8a30b4d7420d937f27061d943af840b230a12f29c1c13b08364dfc1cf837126ba11f42a684bd0eba1b1c9c08f91077e24642cf53818376103427c537f897612e40e08765082d4df62a7854d0aa22d643b2903ea6f7153c2a88aeea6ef1e2c8f1531f8f164c7a9aed37126ee0edc23e85530a9e154420d935d0eae1e443ca878b15de2b6457d8aff1596105c310839f0bf633829aed35d26e2106c2ba856d2152431c98f84fb0a9e069c3a28aa715fe2b2c4dc896926f30c840538ccca6bb153c20d8c4326e24d748f1537595f64dd4565535d8f221e2c9ae5377883606cc7d0879526e7154c2a7937315b22b2c0699375885a25a29b9c54f15f54dc62a7854d15f144e62448c7689e713c4279875f22713fe60b98ff8a6d3154c2a8936896a325ec2168b50962f2c9c594868b162d4dbe56f868b15c11f363e684108e1b1c34388859ea6db188466e536b81a6105a9b4cb39168e1a2c5a45367a3ee0e5a9b2c5510a9a2bc29b0c9850d16260a9aecae515fe1a2c57e53418b9a1b1c2cf483187ce0fac1c6804517890ede41883b6a01b011404980ba876f310c1db85e3891a11d45f643b798861b5c1db86490b4a4d7c424884710ee224c2f1857d0d2120c61db86491062177c20d931890630edc621900d10620edc1f583e708fa4d045e2849707094d0623e8faaa01b16949ae40038aa6153c0014c57890a31ca61bc48d16fd30b62468bf0906f0fa45e643b7876e11f441b919f175520de62185510a9a20dc66e84850dae132c426d341109920de1db847d188615442a68bfb0dae1234265884510724d941c243b7906e310c2d28bfb007a0eda429c5530a9e022c30683bc906f310c418cbe10b4a123401d935f108a2134423879d0fc2224c8e9934d03ea47ac6318c57043608848064829876a214c29244318aa615341e883b5086220c4414447d88fa16e420d865d106d1eb63c887ac906f4d8423e8c3f0c9216e420d93191886161423e9361106e30fc32483e707a230b461b8ff726ce14ac87253678a9a2c029afc5510a9a34ea98cc5530a9a4c6241bc5a1106e2f343249367070e010c5be822726be33ba9b3cbcd0a9e1544237936710724d645e18497178a0f9c564845b15954d9e23785510a9a211469d4837906e30fa9b2c46f092e4d6466748378aa6153432483eb106e10c29b1c52f19bd4d8623e85b918794d7e3ec87a10dae17aa41bcceb106d11f623e8c22a6bb0f8c9ae535b87c233721dbc5510a9a122436b935b06fd000e410879d105620441db800306f94d762a8854d09121b5c1bc935b9f72132a9a4c5530a9e4d2223ecc4308fa0f8c2d0848906f2)))) (q (q (q (ReplayFast.packedGroup 6 0x106c0cf936308fa15d403a83b70e92154c0d187450aa213d433a867702862aec4e683570a5615aa1abcb4916721a1c290832124322d1c1418357059a2a120a1c075028513d620d819f08160eda23ec78b0a5a15b2205c1e30815118e27a87530ad9102e7d0856f23f61cbc29586b2830b06145a98c7a82e305c49c341a780824d520cfc54d0aa601d456d418587d60f8c5db415f8276331203ac3b7083601d42db865d00ea0edc2db85bb030a102c2a68b0102be2b345b286c716e9057e03a81850a9a311203ac15f0eaa067c91f841b030a102c03a87570a9a24fc0d389190b3e0efc7c880d31bc1069e0af8755033e102c03a83b721ce1e3c3c486b2833f4d940c2c55108c62b24205815f0ea60edc20d81850a5615bc0d784f509362de20c2c4630816057c3cc878b0f2a1e4403a83b70aa21acc2dd85b7082a2de4297818516aa067c5b34185876e2de427086870e92069c0d187450aa22d44363862107c6276c5608c6f064211dc0c244638816057c3c587950f2201d43aa83b7083611f435991cb08c62bac5838ad110622c2a231c463076e01d40af878b0f22106c205875508fa1acc3cc86870e92068c3a2933b207e13ec29784e1082a26c454f8ad306420d5a231c2c9081d102e20582c926e2103c9bd440b8a9e153457c937b02be1e542a78afb02be1e6420583b70a9e2a9c2c085bb0b6e164463d846319c217845fc4591876e1a1c3a681a30e8a192444f4581876e01d40af878b08161b4c359846f0a9e106c57f879515964dcc9ba86210b22079c2fd856f19c212742f08bf918f5103e09d906888174dc40af854f0f222bf203ac07508164dea1abc72521d60d5a03ac3b70cee057c3a987550aa2153403a84f51a0e06e420785810ce612f45a789d90a3e330c23b8bf08ce716040af8753076e19dc03a84f503721d542a8854d097a2c8a2c0c15f08361d4c1db867700ea15ae27a81af0add103e34f83b680eb0edc34f815f076e1cbc3a481a30e8a15442a6840b00ea15242078b63169e1a1c3c7879716c22afc7a38a9d1c0e22b44068357059a0a0c544440f8aa215345af8b63169e19dc5918621081d01d6205815f076e1cbc27d86770eae069c3a2855108361e543cc852f00ea105c069856b0b022b0459289db26f226022c0c3b70d0e1d240d187450aa216044e28ab506420d6487590408b0315442168621081e25ea2b5c98516ce10b4594407582be0edc2b5840b0cee163c3ad87570ea6152c20d93811f2213a403a81c8881f333c23b8bfa8817057c1db86770eaa40fa0afc3b708362c5c207815f0cee19cc2058581173a12f22c0c3b70cee152c9be858088170edc0af8677081e152c20d858108164dfa0afc3b70f9a2c5c0af854d16eb1ac457347cd8836103c5ba87cd162e152c2a6891916ed1f361ba837306e21f325bbcbaf127e4e0c386859f077e3e440e38cdf0edd2dd658b9370926f116c57348378e1a167c1df84f689e707c401d8c88881f2c5c9b2419f96ca1b1a0afc41b23c6067c369840f08de0edc2a785510a9a106c5ac84f302be20dc4ec89350d6616ec5bc8b22926b19d433b8d06906f15442a68b6308de152c2908b77106e18dc9968c150d6520de2a8854d16c62d7c9b68b2282bf103c2a8854d09e62d8c2a78b59076e106c0af85bb0b6e40545af8b23106320c420a415f881e15442a68b23076e11bc279819f0da61acc27d8549070a153c2a68551081e2d641db86770cea33c433984f316c6067c369846f16ea057c31b8b5f1063188436344f38a9e15342a8840f16b211bc1db854b08361c2427988310a6a2c8c41b8415126a3e4420881c701a64e049969057002a31d41c68d7c926b15442a6846f09e624d449b92b2906f0edc41b85bb0b6e484a41bc54f0a9a15442078b59077e0edc23784f316461c2449a89370d3a4acc2cf91cb0a9e15342a88b590a96106c5ba8c2d1eea175c32c841716be034c216897e9063153c2a6855116b21c2439d44f38a9e15342a88b590e120edc20d873309e62c8c5bc85bb213620c441b8cdc89e73fbc33b84f286bf05cc38a831283b70bc41af419f962e1544207854d033e27645d983b70d4a0bb45b1852103b62f74190835f157d2f762078b17176615342a8819f13b20edc3528b630a42076c237854918c1076e2a8854d076e1a945b186870e921d1418c8725115a20348488331157d067e58b854d081e15445d98935126e0edc35286a70d32076c5d78abf033e0ce40eb854f0a9a15445ac81690336065c5ee91bf0916317a23fcccf08fe31ea703c7250a3a2c8a0cfc5510a9a24d449b854f16b20c6454e8d5f049e0b9c0cf44318b9e473a207c40f0a9e15342188af8982b16dc32c4431886206cc904440f886206cc20d8fa1081d2d4e1f28bcc881f10c40e3854b076e103c996854d0836305466f841106e624645a99382913f0d6c370c89f0dc13786566896b085a2c0266fc75d09664e0260ac1c70382152c20d876f182a0dc41cf840d0a9a24643868c45882a2b3260ac4c109d61042207c43103821d9420784be96f330545bc4c2d8a9630545ba876f09ce2de663983e319b92dd65ba83e316f130561f083e718f5057e1db854b265a1acc3b785b709ce335c6398cdd0c920f8c0af4b698b6e1aca2c8c63f073e105a218c4310a9e106c9b890a91f524dd2231cc7b0916) (ReplayFast.packedGroup 6 0x1ff45454dc18ff222a26dad1e50a911c9e18f87269b33132458044db82b6136a6a2c79720793506998846a9a6f1e548534d358bae1b3c8e74d3383fa388a4e7c4ff0a3214444e74d1581a610e40824d1380f644f2683c5d70d86473a184c6150612094a67cc32904bd33de50f923092e725cc4bc4cf18f0e1bd266fd14324c2198c1374ccf8f22431a09fc13f16c11a8633b846a8d2f1a5c350859e999b1d5425e4c898366053a630d1430cc5311609f84bc985b1b14163435d85ca0d7260bc5490a8a305627084a48c3b16c430e48718b2a21c21aec33106b92ece1408fba94571084515497392ea13244b94b9d84be024412c4b7b8eaa35125bcc10d23792dde2da8b7a96eb03441394b679a820e1a5b2c0d30c6e10e47c84b618d8612f25aac1cf0a06159226dc70309b52d4e3c490948c971c8c443864a969f04e48ff487184963fc2007c477001d21a624c8b52805b00b41f88e4a8db3171488544e78c26139c1e4468d88024cda30fc5f305cd186e9a58822812f025c20283c488ab198c12d43938b1e161c2fd436d89ce4b92016c02d1b81049e25585c506d21b5c23a866b06da002c1cd88230f3a207c441887110d2186c34640a59fa210047bf8011002648041d4402d87d60f7c0938013014a00b47bf85b91d8a3b5c7e88ece805b0fcc1ef83eb005a049c00980a5072611bc01a8f7f0b76115430f8fd116ee3b6230fc46f16ee305a22ac03516f10e4e7bf8393092e3b047698fd11d950e4e5ce8ed486db19ac2e285ab09561b5c22a883b10721e844488cf8814b1b64016836d092e0da4093801308de222c3eb87dd0fb220e444187a1169e2d54089866b014a187c1c9845496ab3e0476e4b4f8b562d9a30fc5ab0cd6187c68a46d9805a0db424e8e5686db049c00983f306da3b8c1c1c5bb1efd0db61f9802d08de16ac1b68b4f0b723b8444585c50fba1f6444187a10dae2d521b6c02d08de1b62093c02d08de0fac1ef83f3070616345b28127092e126c7668ed51dc60db45d946d980a216ac5ba436d982a3e5a093cb611ca1003e089836d006a014425586d90afa0e6c41287c50f56003c09380a300d9305e761849d1d8d1b66089803500a212ac22a86d910853056008840107512f76089902c96cb00b41f983830b0a2d3c24b849d233e34d467e8f7e969f467c69b4383805a0fcc1c18b61233e2d3c69b84971a692d3e5b0802d169e125c7284b4f87e60f7c1f58b6116ca00b42378ecd1db60f1c24d8b4f08022ece2d58ec300a22dd64458fdb0fbe029c3e1812890e70144255887288af305c22b4b61805a044c237902c90e74d9c2294383805a11bc1b783eb07be0fcc2c585bb0b720e0c5b08029009221cc7688ed91dca2d3c1e483c71fa23b7c26983f71d8e044c25591de90e70dbc01683830b162d8401480490b720fac1ef83f316ea2d9444587d70f3a21cc24b8ecd1dc248845ce48738b723b2c76e83c71fa20fdc4398ec0973b3b347e88ec296eb0dbc01683830b162d84014804908de0296089836d006a222c6a880a50fad2d8601685b90b7616842c1846f006a0f7c1f98b6116ea3b2c7678b799da22dde33586d723452dd600e810b07920f1c269816d07ee04fc1d58b751dbe3b947ac8ec696eb222c3eb87dd0fb220e444187a108ae3b747608b678dae17145aa4b61892e11841e48ecc969f3b447ef8ee2805b00b400a8386805b2dd45a7802c8db31f143d58127014e01b2016c02d00d60284840838523960e1c36c8b611db92d3e5a78b7516ce00b41ef8b5121022d847674b4f805a0fcc5bb888b0fba220c5a790811dc12dd65b383df07e6123423b8b7516ee2d448e58ed096ef472c7714b75a3963b7a5b3c58707092d9676a8ec91fbe3b4a5b0c5a3006a33bc11387df1bf61f0c3d480a700e2002c093402d87be0fcc0164b5599ee1a525a9c67716a31384235402d870a44a41c385851a6e34cc009802d1fbe34d25a7c22700761b5c680857d22192d261008272968f1b149904b398a2a2dc258bc27f2111217e177835c89b7073c281928910be136a560c55922212afe2c785870c012aee21c8662956b19f41454a9d884e223a0d0c4a71fbe1292078c66b022646ca075c0eb034203c23c9c487090a375a189c1b906251d2e3bc815d0a1e3332156c0c523210aae18d90bf02b642e20edc79303b509a63878f0e83ff10ac0ff41e58f2e07920d4c1fd05560ab40d4874b04d12a2610e821f1a392a166898e0c93b71b1437a43e987d20f9c6cc49cd822a4d0a4c2c76524ca0b124c0c5f10bee167a4bdc75d06250f861f183e08bfb164c2c585fc927f160c1d548ad8b1a458244fc1ed260d20c67d88eef1dfd20361a787950c721dba3e6c281057d1d362dc90848d8f445c0cb4675a0f6196a339c40123410f861bb8dab07ca0f846da46279bd2122c23b8f268b230b648654581859607f4706456d8c16189a2b5c9c3163e146c58d44f587f212ac56b447d8226120422bc66b08ad118e02280ba82db05b409044158f2e196a205c16903ba14bc0cd43b781861f3a1abc6c309710b8e1719028833f0a447dd418588fa16ec2b7856d035e1e44231867709361aca03ac075076e06140a1c49d239501d603a85530a9e050c56c418588364cec0cf4143828601d42a98ac50b0a01d420a8f730309050e20d819f076e050c2c7840a8287)) (q (ReplayFast.packedGroup 6 0x219c13688bb0eca18a43ab875f118e02f40dd81b322a60c5c3e387811182075445f88bd0a9a0bec153833b11920a8c19c88b885471bf40ea83450a9a056c82d851b10ba21443fb87a505460bfa153c34503de07ac0f68ebf1c820a9c71342a98552230c47281eb03da4634136875703660ab41b188d2855b239415488f9231a07b40f5826d0366408a154c2f903a603842a688e5113e07ac0f68373118a0bdc6f182ad231a09b43b28629017a454c15488ea85ef0dcc0f781ed1c9e0bdc71b48c591fe24721b9c8e505f20dcc0f781eb03da4634433826d0ebe493447b462b913e07ac0f68867125d0dce0e9889f03de0bec85982ad11e6245449585030a02233c9208930855b0ab41b983f3120d0bee0f6831904b10be615788e5113e24b446188df11fe24e4315855303de07ac0f69237231a09b446284230eca1d5c3af80bd037606cc8a9831711da23d415487c712010aa61a281ef03d607b43c181d11c9e38dc70a82a785f20bec15382a9207523fe0f581ed10cd230e47281eb03da219c46148ef867a3942461c8e5113e48dc48288c30846231c212892e918723940f681eb04da06cc10d92d90bfa45ac48288e5231a1d948a981ed03d609b405e92371186231c48188ef0f0a0b2c800806b2639230e482878103d64b642ef88e503da09b405e923720023854035821d1cc2230c98e88fe920b239491b821b055e227c0f5892d1272231421190011c2a4b6403582210bfa1fb4992890091ff0abc472889f118223fc480878103a60bb4764890491870abc472889f118a230c48688c088470abc472889f1bca108c4624de5855e239444f842f084e24b26f1d0452166108e21188c29bbb146c8594ddb818a34d244fc0dd0c86227a157c8e5246e46340f5914303da219c13681b30eae0aba011c02324dd36ee28c90b29b5307b412c491582e624526d1c1ef03da0cb483f4d9b9b3611cc23b8dda9b3737742458eea9a6b1dfc98e40cf8032077c067807722e21aec89240cf8032040c84980cf0d75342e3c2931c99a32cc458a84231669325e2e8822f20b924360ea84230c5624322cbcb050b2e26ea5b6cd4b1a6a432a4c2c63913092a762e385a90442179a44ec03d11392a263c98dd0950b2364470862111c5257e11090fc92671b042ee492580860202491c0bb0082460a48fc0190e1e1c4c99c491b8a12148428a8b6c922f10d490c41cf839e07340e5895e922b07bc0f68715062d24466b48e7b07e23a7a486c783203d14462888b7091e318b4478490995122a1247ec85b21be22ba3f9c7f30fb123c60fd8266919b0d040ae8cd0910b1c2c197906e866b0cd432f47a79b7636a478f83df1b351e7e3cf80708b370cec14e45898c5a2212238c3350cb5112e31b865a86eb1e2c7af4371865209fc14a436f84021e9a195c2e9192d0b06195914080333b0c1b7801905824cfc48d42c1922a23c400c82c086df245400c836f06ea130c2638371094224ca1b8c37112290ec66ff8de508ee3c921b9c62b153900962388de280333b0c00c926b122a00941b8c4c31dbe2442012c91b00330dc41d891871d9a3b0c48a8025003202ec0bb8e57122e2424771837312190ec64848ec3122a112c478853708de00941b880190b1202ec49180a109f6247c4928ee30c423b8446683b111fa47bc48645898896166c2c4836f06ea14e429d86b320d62442491c44b1d86245448b852b11e33c3c491444b92123b0c48a8371004a00643c8844b0a6e14ac29c8da3017523360e68783226d112e488844b119a0dc40128019121202ec3f688fd039a1e4490e80a109f6243448f87831be2245c4788d0b229a24926f8cec3122a134c1d885470d4a3c52225cec3122a24240bb8e57122e2444772837386e60dd422583b11dae122c6f84edb867615126d8c1d7032e367e0dc814e9b3b10f422380d308310dee7dc837a9b27178444243719db60dc44844d8d8f0619421b8c36f06e20dd46cf8d9d1dae0f7c6c68d929b3f0dc41ba8f131dc20f646d884ab1b3d3c5676b837306ea112c2448f409b47487448b8925123e368c4864d8d8956363276bc36f06e20dcc1ba8ed69b3b0fc41eb8d9c9e270dbc1b883751e4e12ac78a4ee59dc62334486853b1d9a3b944924da3876218847704d9d86e20dcc1ba8d9d0956368a771cee312213c3e26289109dcb0dbc1ba891f0c42189a770c37106e60dd47704ee38a722332770cf3f09563cca76fc36f06ea1aa42524edb9d86245276cd1d902a53b5e78c84ab1e2512b61a084ad10164242450c3b11141273610f8d1a8e4b1bec3bc87248ff3088c5bb47ef8ff2427a3f1c1bf0edd0a862da921680ab0a844e687ef0fc6015276ac1951fa911662a8854f08b10c4e2da918e85830dd41b784a0857f09fc16082bf0eba0c4a451c5ad11453b4e7e6837e9da31d743a986f08b931e1c92440558b920152767c6af0e793b361b883730c6e10d42084d0b8a5a342a765c77b1d930314213862b0bc241b2199c33305ca413a478c37306ea23c47fc89169d8f0f5c79d4d0b86e60dd46854e578a5e395a762c6c51a093b0e1b88375238d3b0631b84109caf05a48a2473f81ba1cfa728c1d70335388e2c1858f0bda19d2706c1630335289621486211449381e6d691429413282414e479788562a7a16ec1e10f2e0b747ff4de983ae48ca6f0c9ab155e) (ReplayFast.packedGroup 6 0x46dc3ac84670ece1bb43b5827d0cb2001c8bd85550ab62cd436b8c9d19d21a8c65891211c1212ac669427d89ae15542ad91b7197610f20dbc58f0b0e17fa0b0c4671902058436d8c5905b2119c64081610db6316426b86d7000e08c42df84a50aae15643698abf08da005400e80810aaa4b0c3018c97180a420c0db81c594f207f452941b7898e29440fe8a7682c307140db814f0b7e119c26b84a5089227445f182c90f7e156c2ac8ded18ca2f3c6408bb916e607140db8557232e0b9456f8afd15ea2ab40b085b30d2105863c281110712152c448889702121f0c13e812902c20c6c38183fb10a11efe3ac85550ece48e458145bf88ce1d642aa85590ece2ccc3788a6a88cf07140db814f071230e45fb85bf18e22f8c08986dd007646f43e087dd08ce16fc26b8be30dba0e2461c8bf718e2044c8de87bf1072156c8d08c6508f60a3c6234467800e32542334bcf8dba2ff436e848917c52e06018910c966715542ac82ed14d51d86018821f19b106fe1c48c390ec21d642aa81b7037e155c5c04b2f893a46724e1c031009e087c03849a9845a33fa427c4ab109e47dc8d248ef8ba217fa258c4b115f9213e2558fe48e73131c57b46b78d2615fc80d4675804211b2332c9a91381137e1688664895f00ec8d443fb89560fe425783fb109e137a282c6b70ef6364a1c4c38906760ce433a4389871213ec0db81bf0a0a066c33a45058ec21d6439c438989f606fc28288ef0711217600d808087130e242aa855710ba2cac59985071635217642e851309fa2cba42ecb1f0a022c6233ac3890aaa155c2cc8b331656143c4e445998b32272c28089c68b33140c28d8b2e8a0b0e242ab8505079f0f3c28a92b0879f271c27e89c287130f3c2ab855b07120f0a1e7c5990aaa156c21e83ce8b331dac3ac865b179e156c2ab85990786217484c8675195d2f3e2ad85570b320f0c1ed83d51976217484c8c7c977f014479f4bb98cd619b44e8cc712262311a2ccc759071221742cc8675195e0f5463e467587da0f6c63443cf879e0f9c1ed8ca0879f32bc1e78cbe8b3316142cc8595213219d242ec85d179e0f74657485d87e60f6c5df43898b0a155c2ad900b078a0e2442e8c7d07e62ee242ec3ed07de2f3a282c5550aae21744e889c90a0a277242ec5550aae314c42e8b1a9ef71d9434042c585b20b127bcc51716e13dde062863104c93d7e3b287570c7e18ec450c6990de11f460ae854f018a1f4445049a9935226aa0cfc293033d3d6604c814925c53d1e28b88508d331a9c34c859e9e831e2465b865e9e7f12ac08984cd108a1e7441c91f89e770fcc74242a783de07ac1534f33888e105a329c1d71b3e194a793c06b02a13b7e2878ede8c57116c25d40238c56008a792cb97029930960328c249e3f029c7fe48a582e61c5419488a49e3337c40cc4f158792184c39d4f1383ae40cc0cb4f0f81b600a2775c2d921613b9e19e81690a6a3942772c32d049e41542cf4ee383ae06e40cb80ad01662e5a770c0b901622d5a76fc15d2096483c45440018002002c0954ed78b26162c30040698b2617442e7806900513b562f9891f0e1a05d2766c7090e6d3b263ba8621229d3b0e295857103624552512c51714493afe19f819c8bd7174411785fe8bd317ac2bb85e89a2700bc03845d38ba64c4200cc0191a251a5e00c86969c4700647114e578032451a30fc0190c3d21c600c8870930300644c041a78032069a41bc019106d1c3600c870c9c8300649a04675803219d20b8c01902e11b1e00c86c69c4f00649854df18032445a6f2c0192455378e00c924285cf00641734da580324ce26c6c0192521362600c8ee6997b00648264cb98032471265bc01924b1050600c814082cb00640b24baf80322eba4eac01913a9316e00c8c5a996700648b84c9f803245ca642c019226531ae00c9176840b00641024c318032412235dc0190d7530b600c913e9817006483d4beb80323fc2382c0190e092f0600c8f78972f00647bb4b5780323dea014c0190051167e00c859e8cff19fc271846c92732d5c49c81eb1b792d5e5a482a303de2d5c0fe803b0442395480b8eba96af07bc0f58e1b1c16387c01d86d7125d2d260f5878114f924e61108dd2926300ec497c66d2345244e4908919098e244a496c2d920f1014e1d98053039124ae0e0814e8fc706f43f1491583de07ac61646798b0e19e2486c1d106b5228628588a0920f18b46c6490580823b52481c0431fb11d2e190874a87c3106c1f049018e12369247fc375265523e60358c0a91ef024493a48f58c722d22479c0371f6923b62d4934c91d704dc7f148e583a24aaa406c55510191f3609e87cc8ae710d42b948d180ea2faa467c0751861232603a8c6a918f01d45cb48c580ea32e2461c075196d230603a8bc0917f01d465e48bd80ea327a45dc075196522e603a8c84913f006413082a3211519e62c7867890bb147c5ab47c78bf248d2013c59d004e415c835890e8f030a4c6d4462b867236a2211c0d31f210dce2c585930bfd0d8e3c59100862f202c1a942fb8f2a478a17cc7951fcd0bde0b485330ca50abe21582ad9efa1592154c21f1a3d0a8e47281eb03da362415142a7a0f22342151c2a311ca227c15788ff08850a8e47282f9054648dc211862b084a23fc46342a385f2230c47282a903de07ac0f69237231a))) (q (q (ReplayFast.packedGroup 6 0x1ec03b82ed03be15748bf8e1313aa072464f85452222338c88b8fe923da096c8418fe099c703ec8cf825b18ca160c2c2809919c6420c1295117894216641ff5111828e442c25e91ed0b32163c235510f9876306c4af8bd0a21715745354bf797ee03ec9374bf7828e36a42c981df17ee197c09e926f0eda47b407981c91392009a33fc67f094d3df62cc87be93971e3c7be456b8ad6144c28a89ca83b3076419c92ec9efb3df432d51019bca135a6fbcdf71dfd43d607f80f703912b0656084d69c47378c2aa4d118f1e388a196c789065a1c2c837873b051e1abc68881730a8143ae5a781df00c62f3c10a42a98552383a7f1c1df1f252d9676b80d316ca408421c8d1508623ea43aa875b1fc5437e04d83c4a18f018c10a50bf844236f20b7c16f1f1942e63af873a9fcb1d747f250a98b3211aa7bec6330c6a3df22abc3b30aad33de0208cf70051427e50e8a170a36264262cc1bd18b1273e234906a9393129c252818d09ca1512284c27f24750f3e1e78b2b163614244e443cf939e0f3a84dc46722d1401680292c2a1271bdc359507b941a41ec525508595924214568508b8ed64cd42cf45dd8d961772710ce2104423bb26c4c63924c9316e6c480290b32316a842c4c7159941fe5258a0d0b0229c25c4ce15043a39824efc1551a41048614081208d2f36a434b8736933326644c582cd131d13f627e89de8c1b166425243f996ae2f048244391941e0b4456f408b8c1a022c1fc8b89072141ee0fe8a70a0f32e5c0a7506d941a2a7c1658b4714e1416e56892ad14193c3616d8ec49b0f3c346c346ef8f1e388c8bf865b0dde18cc34c44c3942628442618a16a0ab1aa48e54f0d87be3c326fbd3371f6128d61098df7042127ce4f98a0b059a28d2827cacd15a626c428d904d959a42cc54f504b9ce6089c68f467f8cfe1292824c5cd0da1411e7ef906a8b2f45fc68243fb87f6165a19ac78906692ea65d48072a08b16bc94c4c8983823222820c5d90dee40f61748298a057070415b8272a05301040a850238966135a80fc6190b3d406e927814c8d7b41f435e501781261062800c2cd146d3ffe37b875909493ff63b287570de13fc6459859893031c3c38989809fdf173c99a4f598696135c29fc53f1eb13fae14984a69fcb18647204f9b9f363ef267bcb9719ed3ba607980f90082327c0568ee89fc7010404981a716ae166425e4fd98f12196a7eac6c104313f1e3ac905688e31e242384101836a071c080490192020f22398c00707551cb639687309f7303f407a81c89f6b16a497e4fad83663e4a7cbc05f042d33a600d8ce89efb1a648d742e78c720984151834f0f1e0b9c26b4f758aae085a7b1c4c915453d66387859e99d300446744ac195821b2c2cf4f3f8eb2166482b47318e62135a1d4c5d307511b2636686c90b3d3ba65cb81c89dab05c427b46138c26135a744c5950da139361a78b97179d18f63b287570c790d960d983648c7b18f445044b780ca12da714c09501bd38960eb81969c271d6c3b6865a9c132b9c93989b49b4347d43404d938cc635f2678cd410eba33c26a8cda90f1232f432d46eb83f60ecc0e48bc10dd535063528cff8f0e1cda67bc16b039133a600e8e2699b306ec0d9819a99a706440c581c899a31bdc2ec829a8f2f1e5c5544cc18b8e389265fc1d71f1932ee0a481470ecd32d60a48cb1828e0722657c2d723c132866f881c8993b1c6c3908e76909f3a647448e13109e393264acb971f85255e4ab896f059a256a643c07903ae37c40cd4c819f8e07c263ed31703ca180a278c70d09e131c63aa87650cbd31a60898d5098cb096c183825e98b31d8c27b4c538b66438a53ccaa9059a29e2625cb570975311e9a784ca8f5f432c5a385cd0c01007e00e801f003617b476a40ab810e05f401a80ab0f5e04a248fc34b123e135a61cc28d04bd309628d8501137130160b7816b005112de25b912697fb126c8e54bf78cba42648db8102879b368495b8e9f079a3a1209ec4391f51048609e812097c70d3409c81c897ab0d3c09d81d71f1a052c03e8df0979f077c06881c897734dac97b4b739c82458a59ac48309992c9e25984e309ca2c9a599d12902992c9e26b800718512bd609d814e86f316d41bc406380c6017c0e44ab5844e2dda2d8c5b1205507161a7834d038a0eca53bc09902e9287e04c81c893a30bac37949899d76089c698414185ae0502458c7650bae108c1d441f38b5e07ca003c0071849174e00385d29123001c7ac47d5800e33da3dfc0071a811dbe0038ab48ed7001c9974767800e287a3acc00726611bde003932c8dd7001c7b146dd800e411a351c007267919f60038f748cb3001c37b45d9800e19f22dfc0071dd11666003915c8ab7001c8874559800e22c22abc0070bb1155600386ea8a97001c7d6453f800e3faa26bc0070edd072600381c888cf088c714441f800e30941d443fba1ea16621c4c30304fe312a0b0c7e11935001e0b091d5000d09f602d822f219106fe190885082c3001c1bb86dd17a9001e0b0827d09ae45ec23387590ab21d9c8db80070dda0fec6608c87197e06fc65a86d70b4a12ac0938b26837f05842338389187215542ab84970faa14fc2a0833d037d0fee0b084d7236e1d6423387670dda1dac13e8659000e15542ad83fb0c9233a436b8cd11312107a1fdc16109ae) (ReplayFast.packedGroup 6 0x42240668019069a04e41628019003e31c491d40ff89f213dc24b8548819b0064066801f22fe48ea07cc58d0151033600f80f900320d340668f3123b203fc2c190eb125903fe35e8600819b03e400c80cd01ee03fc89a8be30236096c6328a48823703e40668ed7003203fc07b8be3193e10e409c834d13aa437c03d82dd0caa106c8db90b521060924713907d023a16dc12f8319029e41ac25282c90a8222dc58d8ab3079e2142066c01f1ee2006463880f9069a0b1c2e8901921d5007e1408305019a00641a686c5016e03d405781ef016a2f0407e81c902361aec786878f0caa007c26b430580320334786828100320334362878f03de0d3432a84d70bb2369430a825a819b0a0400c8139069a0c14066801902720d3414082c59f7203ec16c9032819b1d648bf8281003204e407c834d04b60334474858d1e6243ac1624759850203e400c913502720d3447b83058eb23ee4182830b04b123de09c81ef069a03347dc811b0d760b6447540cd83be096c47490db25a60332474c1ef01ee43d44ea8099193e4b9a140c01903de0a0406743e587ca35cc8568d6a87cb0f9473e83f11d510f961f583e51d09228624b84688eb3096c181825e8c3f08347d240f9a4a6006607c801900fe05422cbc7590979079651789ef140d03e607c861f00322d940a840f9803203e40ef861f016a02bc2cb81e501f63b5c6c641e58c3e165c07c80af00323b5c68a925c827b046c0e440f98c3e02dc2cb878f0bda17cc07c834f0c72420c6be865f106647fc88582e681f326bc3c7861f01f6197c3198c7101f223dc09e85970bda02bc00c81e520a623a446a88a091d32e2491682cb11d2316a47bcabb0b2e414c30f85f3016e00640f289091b82096447b841b13fa093c19a8e1291ef1e3c6d48c710cbe44ac6058f1111ed370630f80b70032079418c8dc10836384e84f8a1710a228026e0cabb0032497255dc61f015e1e3c09e80fb0cbe49842cb9053213200640f283cd1b8127f66d48aba8c3f187c4fe4d7d849642d255dc5ed0f1e384a30fc01903ca2aec4f5801903ca165c64b90831b82165c8db878f027a096c3318d7d01fe195493780190c3e1bc47ce86151166135a7cec78f1b4a1bdc7a3c1c3029d187e00c861f04a2316a55dc597236e2aea712c78f0de12aee00c825b1576165c64b908303ca370255dcd79157635ea709c61f114126be00c815082d705ac7dc49a3932228741908a008f0326bc16789a28b2f1e0432e80fd1c26165c00c909b2009384e95a8780819b03341294dc1a0fe2a7a5fbc13b222a1da4845478197ee27f219ac781066927f600c92cc93eb27d44f482cd13f92fde00c8bf7246e42d41248d1583be316e03d907897ef165c00c919314fa2fdc07f8af525852fde00c89ff9ee227260ef814e8b2f00642cb498d83d6237e53e88d48f033e74190831b13fd0cd64cd898d131d07f61438310838b372c1ef8d4e80330ba400c4103960a26ec5548dc1137643cc54740198032040c6d481df066a071405780b501f63c920ecc73d1d9a15020e2c25f02070cec00cc1df0032040c6d481c504bd040e46f810305da3b5a081c01903be040c0e2c0af016a3c92081c01903b2040c08089c88033237c0e2801904be03ec93d80f3015e01ec03b81df1e8e3f8437485f318b615520e2d1871dae1e043c78bf68033237c03d807703be461c0fe81c5015e03ec07986bb213222cc7f8801918e229bc21890212016407a0e2cd151c26461c0fe81c5139134560ef8d1511be07f48db825b230e198c80f4e13816e338e64f8e2497ef1b945fb48df99c602d405781df230e07f495a88df1e49338e0fe8e1319c6097a709d1871231338e19c865d1c2627260ef92a903be345412d86630526461c0fe814701ee07244ea8ce3013227242a28cb3116e166480e41c5838a285a885c01f1f71407e1e68acc99a322cc668501da0d62c6a46fc1eb1a72237a0fec2e903f93d8e7b18aac9fc3384c84c88b298b71db462d4e4d8b2a185482484d694df2d5c25e48d990a21994190847186362a52196cc0b203d07f62ae81fd0f1229bc05b80af016a23646d484711bc60cb47f090831c9a41f441985b7003a3b340ba4fe19bc644d42ae832d2529378e6d48de30dd241ba5b2c0fb066929be12f88d9867607f646c82ed1dae29bc05780b5172e07f49624a6f94de07f617681fd11b22d947a3ced700ee02bc07981df192e420c8db9135116633dc94a4b6583fa3c7446c82ed1dae325c0678021210644d405441fd91b22d941768ed7015e02d45cb81fd25892d960fe8a6f83be2364176913521b64b4c06680a883fb23641768ed703be157403b8147236e07f407d80f3016e1aec4598ff113aa31c481f85450942442a0fed01d03f9292604c825283fb23640ef82ed00ee2d948d08c97210646dc0a38319226a157416482931e8e106c07b825b015202640e487690766445488592c3094e13ec4289263149207f45374f47a1063b5c89a80cf004202a2490cd2b043e386246cc2c912423f840f58da91a720c6432e88e311b2106c7a3901d11a53f867f080af016a2e5c49092c49fc324849634e25867238922b5c55d22b615aa490c2ed03be15740a3865d087203dc7f0858b1b5249548cf8921122644543b481c905262722490cfe105da4afc4904fe18cba03dc07d8439028e)) (q (ReplayFast.packedGroup 6 0x2ebc7c841b19b9a3aac75381b11c2902ae1ee80aaa243078c8c14f899f1235c288cc26b0421080e1018c8496932d2446a5113816e444619c86c6a2174654108826b0b323212882c05d185143be7418dd31d76187472a50eb9f1a1d9c6f88922a18f2ba42f08aeaa16b008c63a81a682d70d2c0b5426d84da4782856d1db1b8d42ae11688ee84db425c13650a5a61a036406e83a684db09b499b858324093dae24c91c09c3f387c10f8d309c83390488a42ef85e20bbc3014f67a19a09ca630cc61241510a67b58f67085a10a44b5508b8c1a0b1a70dd07b14da386a5bad14316ea11025c0d09719e61cfa519ce83044e348220eca33170210a420e4caf816202e4014470f816202e43874a89995e3bba387c1d71e4913fe27f8519137109b684b93370e1e4be413646659d4e089c69344719d66089c695431f8cca11c454482f5063e1992844caab16120c844de50839dde0844852805f08313c3e06b8f0e9ed73dac567507f8dae1a3a827d0ab088117761cf85dc9cef2d1473b4ac192e210b4584447188e22aba4f0c13b097a0ede3aa83b693bb1784326450793c2141c4ee43b78eba1d945604347868e0eda810c0a701d5407e3ae87650ed22b0256fced71b5a1cfa53ccdab209d0c4613f85090eba0c420c6c18d0a9118960c8818b0fa90df61be862493330064225c44b0cb91ff650b89f7143a1ff44c844f98e1a13e23c0ca7916050b3e3c0899883cb0b3c0f2444b889610fa539cadf059a29ca4d3c9bb084a26ca3c0c78105a20b2c4d34fd3934a0b344df461383c61e542b8455b8ab63f4c309501da3ba469a80cc1e325fd3f1e382873694e329c454f82cd15a11d663c487590cbd1b2636490ca9bff0d2c7e38ff8943f025450f46138ab637fa04fc613013d39de20281c8998317146604e719cee39d438d8e70a02f184c7fb4fbf880222da6c0c08d202d2f0604e8bc086fb3efc1be494992920fbc1f88f08929336141f68d808b8f25242e3469b8d361aac2cf4d41894a12d46a04c45851646e4622500b8ece02ea802cb771cb53fc650a899114021d2c50e45979fde167c7208596975b16bc5d681f8945f18e45174fdf849e0c5230cc61901753f4e127859e8c33024c12886189f3b18e44744efd95523be61688b029457268451f831b148d25264a48a2b129533f677c86d71df91fce6768cfd1a510b5616a87f303e93dc61ea8e9e89bb287426e8a149eaf155c86342bf9a960afa707c7611c1d12de25b841896df1ccc2a441ed83da2dbc34c4f418032258a79dc019087d1cc62e787309e6347546904f2f882e036c8644f2b9a4e088c7304f118cfa167a786c5b920ed3b5e3218ed69dc728344a2842b142d3b5e06e82749bff44142cf4d41894a129c2598db4899f135c2e986d086f70dec2674b6f8c2218542a545c99a821d742e44695822e0a2a347c6950af21a3a48dcd5f1fed1e363c68b6e89fb13b425143b19236144c27e40259bfe0ec424380249b572b4c54f83211361365655685e115550fa65578aa90a022a9a1f0cdab07c20fa2558c32924490fa61f48f2b07d63652257c95d084e2ac20d8c6d7095d064e0dc81b0831b064c0c681c89d93104c9b5863b1689063e42783d125e106260c78189039104f61a6914b022f045c09e49db8f22276a72bc61307852d467ef859516a12f7e25284a7034213845ef4de78a8a0ffa628c7bd265124464888d651e763a02488c91107da0fbc6b949119d6a0fc46b7449398a22442248cde70922124a719ce5b1c4f122c6e14c15982a129a309c60f0c25386673e8eab11ae3732709c2211c3d37063518f74925f24bc70543d39b82384c1e98d729c270fac1e88d689b8335ac74b83df1d5136366b183eb1ccd0f4e1e98e9e979f00fc5e74c098a322702248cde7181212447ab4d7d8e8e43ba6aac401240245ba68ac7910dd927e62a489f90a89337e0d98418997b43fc6c94bc199be2f02628cc51222635ca628c3d718a1327e70390fe98e3415c8354c5b8a8e37bc2524c5187be3592605c58d0b0a17fa5f5c6991ff92f3e01b803b1aa90a068ed828087970f2c9054bc199e60d7c90543cb86be0f2a5c0d2a715992a261908a8a8f271e4c544848d1d6d2d9670c82211d6509c61388e82957b3f4c73286d71cd12aee618827295671f4c7354a6d941a2b442f08ace945f082c64244939e5e124c7944a07a58239aa045d2c11cf239ec7088e7d011638ca138c2211c2103468ca805b2326034413849fd894e1294295846c939f11bc4e749cb8032008c4e549ef8526097a0d8c1b1032d26be0188c50923f1e3c48f4931844e2e0242ec1cd10b91b1e6d486c6925b16bc2b649098a163b2247bcda91dc523a68c68e5690e3161443841878a46061a33cc5950cf1081646682048e1f23345f541fd8e1e07f21a7c34f179d233691b80229123138424b8585079200842c3846a8aaf07ec2ab44ad8a1e12b2325c7750c9521762a788cc81e3120407841278b4a049a0c3c31f030d1d666d48cbc8d7b370c72d88d71cd1171e4a48a22895f171c257458183ae41c464a44dfa372093c91e432d8032008c19642cf89be29b41678abc8873025444843cf992e0c166448fa4858f1294253853308d90b1600c80231e810a067438e4b1262371a08dc04101760336009885c8033461c00c401f8b022aca00cc019003e) (ReplayFast.packedGroup 6 0x2abc1668a7e82db16d4809413d83d6019c01440d189de0f22029c1df00a6034403b807b222504168528b8081a3077c02992c7016602b47928cc5026a05b48c188f702a2167414982c680a7077c00c805301a20d3409c8767020a01ec03f81fd0c0604f20fec13905c2245483c413d80a6041407980d10272077c1a6876705b201ec0ef907903d601fc14f81df027a29f41538cb2820b3f8c068c05303fa01ec0688da903be04140579078820b014c0fe80fb01e601dc0688da902da11bc0ef8147052e02441a58cb31166275408b8cf3020a0f3454689b106360d7454f429781a209620fec053015e03446d480b503be3c920b7cf9f02dd04166e28e6b18fe3922068c10500a6077c00c80af016a09540a8807f01a241e42c981fc820b014c057816d03be22cc082814701e607241498329094e183497584a4820b0ba417681df00a602d405780191e4a07ac2fe8d3911a9014e0ef80531256014c0ef90b121b6014c082816d03be053c09a813b1b5201ec5cb82970d3e097414a824d05150a5e33f8297158619e41454105909e041407b88ca820b014c082884f00fe05b40ef8019081e0b3c8cb86a9026a1bfc0db89fc859f077c93781050e862f8c029884f06920dd403f807b00ee05b4194814f172e0064301825b254208fc04e821114fa0b3c6bd8e1a859f0b3c4f989f113da27d43ba862119ee1c9a0fec58b0bfe237a082c74300a6077c0fe8be300a604140fec1df1255041602981df1e8e213c00c81df020a10f4937807f00f61d0c029816d21ea3e3483c8135067607f484188d30dfe1aa40db900691a700643018a7d2585232e02989fe909f014c96647438372014c4e4434f843a38aa08ed0ad1fca3aea029c25f05ca0a4c00c816d258e01fc0a384a7094a1d0c12d811d24fa0d3c17682d926460a348c980531b26386a029d2c7028e11bc0ef80f721ea443c029474382da4b1c25384a5063200640a3846f04b604743a190f5076646ec991910e8e8705b425384fb03be006408280d31b261074826411d84b63194272811d14ed13a61f28e1a874b13a486f42759a9609d476b83a48bab361c6c544f589ea365c6db83ed1b6513d627a8f2d07de3d5227ac3f307e23ca20fec43d0782379a0b6c1fd02da44e48cf858703be1376775814f026a401a22fcf071bbe05f46c143c39bda45bc365903e83fb0f0c0ef816d02a604dc09a81fd0d750f0e0ef8ed902db05b405b83c300f6077c0b6807722210f0e0b692c7015a02cc0ef8f2503fb162c7d5418f8b4a32a20b7c1fd0b3d05b60b681df029a04d40b78da9026e1aec8ec416f83be05b40a68137026a11bc00c82ed05d2063c0b786bb0bfa24e20c7c33b05ca0ba418c81df02da053409b8135219a00640b786bb020e0a8c47088cb11a62a1420d862d0e8505be963816d82da44e414d919f0b0a36a40ef825f04b23c7406780f317fe045a0b6c16f092e01ec03b814703be05b481f91c70eaa1d743b483a9180248748cf858b02e23b6a0b6c33b08be0a348db846f02da443c1d9416d82de125c89c846f051a051c0b682d905da0c6400c807f236e01dc0ef919f0a8a160c2c282170756213c3ab85670baa0f0c26e92d9031e3ab474884f51d39063e0c78a6c909f01dc8cf858307560b642c382ed0da201fc10b814702da00648db81df1f4248744818e5709ba4b749848a6d25e20f7c42744dd941e28644c884dd1419175660080d31d9239dc20c445f8b16467a0b7c07b028e44e40ef84a305b217546d488dd08be31ac659829b237605bc8dc48dda272128c14d91bb227d175600c932305ca44e42518449028e0b24237828d0baa116c22f8913067601fc46e88e292274cec21b91891f96467a471c3fb12be244a46ec9391196234c46e8edf11c5257e1d98c4f17de257c66a4913996601ec63581df1f1a1d9c04c825a8bab44e4251814712260cec2ea491383be4cec2b8919f01ee1d6c2c3858b0b32275423645d580324c8c1769139094601fc03b85d52586244c89e83fb18b2118490681a704b5175600c932305b20bb489c84a3028e17544898f5b07f51756251807f00f601dc0ef92c316ca41742ea910b01a144fe0f78def1eb7077c2308f5b196544f61d9822119a905b60ef8f5b02da32ca281c4b1098e26dc2818aeea27316ec7d5919f258d44de5bb8e84929f251c4a68621129d093e1278258a26705240a38041201542d685a8e7c94df008422f8a6ea2332ddc74346758cea0f2285dcb771d0109be8518f9704dd42d62458dcca03f3a9c1128e609fcb40c47564e2983a242ec074426b84d638a27efc7a9001601c25dfc477177d117680f845c9e2b477485a4abb919a2aea772c05f2231177631f85dc8e271c4c7ef4d118b263442438c8cd10e133de27d88b687c313ec1f0491d8046006448e48e18046006447048d986a223621a5c34b19ed14162a885048f93072c3e44e4d8eca3f926d1c6111c991bae0f586ea8fa3072c3e8469781263c52283cda31dc912b60e684ac87631e1c34b40c7818e0ec428347cf818a1f3a898c19b02c605a4236512584023bfa7cac89f186330c47ca508da0e202e464a501f8eaa407a55bd08d0d1d24ee0e9893a8edb04e483444af895e2ada0e3c1c70eda3e42341c683023e4492064c0c91d4544ae02d8924a24f078c08b50839b5a1cfc84151259e1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc368823103ae417c034819a8da310fc2db85fb0ba202dc119833f1b5202dc05c8c86816f02dc352843f0c051b2673e83cd1d52373474b803d1f8102de19f843f106a02dc05c873d031606446d480b1172e180c67f87630dba053234bc72f0e521bdc788446581720e32074c1d101d110fe00c853b08ca10fc19f875888cb0cfc12f86970a7a420431b8789067e36a405c80b1032222cc364906f0cfa135c2a585b70dee0fe47c2860082431b4423281208d931a5c29e9081116606440c580b10c6e0cfc6d4870b0e0e139c36481c908323b8439846c981ba2e7a34bc6370f12380419f8da90e7a1cec75f85b70e0a1a5c2e78cd9083101a60dd816300d109d613a873e8d5315442a78b208d33010407d86dc8cf72f3c1c044b7838212da33cc5b709ae37948494103863e040c4288de08c1b2734705456f8ade15c43ca844087870f0c8e342f9887a0be4220443d9e7610f216fc2df0c17080447a87cd1f5a01f444f42438c16090a2ffc7ef212117f695189068bd70c4c72d45d79e463c5c1ed8f208b3b0fb4763454388aa124a285c757217113e619d8d5089d300644a244c38036004c040c053010112fe2cc8868837314ac22d8ec30ae21d74911409f85d217e4535879503c6130c25f85f50032008c2f7859f0bf2053c0a881b90382070c09a8059027201f401486d11b46027a25fc5f914d60bec3ca81e30caa12fc82044c38bf229ac17d908109861e540f185710caa006401185f50bde13a42cf88b3208113a60ca801918ea165482b80231166053c0a881b902723c5427c86d10ab2151a261c5f914d642040f187950032008c2fa85ef0986167c27482591166053c09c8da289d317d400c80230bde130c2cf85f914d61e5416f825f04b23f846d144c385d20a742fc8a6b05f61e540f186550dee12fe0e18f8487772b3c4b0842715890dce02082e90292051c04092f30dba402c02b9108869b005400e808081bf015c06f43459ffe27f2163c39f097d0ae650689f7132225140c38a1c854f270408089b084fb39541138d1a84af0d141a08a6883cf374c1138cfa83bf0ae410941838396029c0c141bda5264c4a0b8c45b07f5041e41c84528203148c28589b881a7079c0698437020d03ce49f8f7e81a326fc5568afd0e962c2a067c3d11d35031e68c8d3f1a1a13646a440b3894e334c5ab908a815b1c7c64e8ebc80ff3ad438e8eb680f7305467940778966175c33d86d080a7014c0de801f018e45f2029c07b003e01dc05680b300a600640a88c9500fe0dca03bc07700a6007c00c837319c64b1a063c339003d01de03f91d903be3e14029c01f00a601fc03d8077131a3ba203dc053003e051c03b80f31dd206246d4407780a601ec03b801f03be4442029d2c7016e007a013c7570ebe1cda00fc0c7003e014c89488b2803f009c00f81df0032031c03f837301a2033c07bc135029d034601380192645009e01381df003e031c03b807b01a2098415190790042098415186bb2049009e06880c700fe01ec0ef80270de62d2483c801f00fe1bcc5a48021019d009e06380532252031c03d807f01a200647a1805303be009c5a490790042053c775813b232627ac5438d9b1422293c1678d3314e9009e068801f00a6077c0a781350276009c06740d1818e014c89480c7028e01fc03d8077003e014c0ef801901a203cc65882ed05b204046d486bb02e2166412b8c9f01ee471c53591230a8e4cea12bd1931c360f34128ccf304b10406176807f00a600641a640f7a2de160c6f6916f24aa16342c782c713c10346063807f03be007c812801905b2464c17684e8818f007c0ef901a803f007c0e181df0032031c068807f0c0603dc374814e81ef01fc00c86030eb61da499186f081a347a400f40c7818e01ec02983871166007a063c01f02020ecc02980e121ca49e45a18b84803f00641dd807f01ee034430181b706e6031c218801e818f04ec1638b60803f0eec07b81df018e01ec00c807f01a20dcc83c8c7d181606dc3018053233203ec13e85b70dc61b9c2f592570d922aec26b86a504ae1c5c98a82a7267e0db424982511502288400f8a5a84af0ca4126825684fb0eec03f801901a2180c0ef80c711d601ec1b99079004206dc7fe8c8504fa2d1c8034251a0da38ca068c0c703be2bd41dd80c701a2014c6f684371a9601fc53e84c281a3031c0ef8af5077601ec063805303be053c775813501a20e342c385bb200d034606381df029e04d477583bb01f601fc03d88eb01a2150c8fa8c85232629f449988d520f21a64128825a8a87031c0ef814f026a014c1dd80d1150e3bac7a1807f0032150a068c1df1dd63d0c03f805300321bcc14c89cf01a1150e06889eb1b3513be385878b0e6d0eee063815083cb284c2628a1a818f014c063912900a6031c87281df03c90d36149828d21de400c167411d8ba60eaa063c01926460d3407b8147003203ec93789d503be0724174805305da0b6412d80991966166478e9281052641ac16780c7086e437c2a388b70239031e2a18a6b257a3fa45b290b7018d0d3602981df258e02bc05a834d1b523c921a6c2932306009c792434b892628320f2d1d91665034630182cf03ca399204dc419013603443f14087903a021c1dd42cfa18e2842163c05303be275485442a7803210f214bcaa314ea0b3457541fd9616) (ReplayFast.packedGroup 6 0x13848e8895f012e1654059410387f6040a1ccc11308ad0e360bd8d6a86d7073463643438e3a16ac35b4267821600a2115c17b183d06f6823848e810f18b413340498dae01246e384891f1e204c3d08a9d1b7a08ac55a8cfa809337542dd8dd70686021c6e8871b0f261b5c2c58585037a0fcc1f383db1a9e37346e5804521ca024c7fb8f731fa2128c23083f71b9200a402491e7107d0d0e10d8227044233ec6de83238086244a0dec5bb1bae1b5c6ea85df010e374438d8ad3037a2b42043cdd50b0e0c8c1c38b6721ca00546e78d4f112211ac84e8dcb09a61f5c1ef8086864716ec6eb8dd50bbe1b5c1918dcd0cba192450c89d1160d0c8e2dd8dd7092e373c33586d708de168434885bb1bae1b5c6ea85a10bbe2f4444c88930fc21e8484e8d4f05ea37245378cef19f50bd62e285e6845700fc1bb868720063e3c40d87e11796370c115805b010201047c7916d1a9d00b66b883f3005a0bd40a18f3685eb031c6b883eb005a0fcc05281431e9500b66b883eb018e0d0c17a832307e6031c246836b014a3cdc0168f3486d70fac1f980c71e963d24016c4e1092e4a3c816811100590d0e7a880a51e710c8e2408bdc85eb37e40528dea8487224424b838d002600545a842238b5e475c421421d873a15f47de40c79d3a0f5c1ef80c71b2e24ac2d783d10c12356c10e81431b7108765e38bc9111612344f087d70fbe36bc40e87c31096125c5bc912919ea3f24000800d021e04446bb8469251e12a426983bd099a3f6c0e987ce818f3a741eb8e8300db3a741e8892b237e01b47a890e5092e37e48188f48811300ec62991ab1fbe1f7a036c92b0b5e01b48df90e51bae125c7a98477011102ee11191aa8113044c04491ab237e2622044d1bf19ca011489480fb08de125c6eb8f53022602247858149028e402c0c58699043646aa044d1ab043608748958e3080db24ac6e9806d2252467c24b8587206203ec2468cc711161f5c3ef87dd0fce1f0c3fa8a5b02520034085811102ee3b7467392471c8a023c04680cd048632d410d82f51e061f34145406d80a63a741e883df1256374c53b888b0fb621fc3ee8883091a16bc02291bf0c12022438e8fa70c4615f4334866711161f74441848d0d1e1b5436d87ff0fbe1ea43e187d70f3a00ec000812902ee02ec048832300da2e9c5d18589018d0c8e6498c911422390a036d20700da0e6c1cc83fd215e14141a183228113123444587df0f862de43d487d700760dac73982551d2234b461e8e3b00a204a403684d90112072c1a34a779ba6011449585af1f5643942c1849714ee352c1d58049003601840329031198e351c7178cd3043e3f7253bc92b21ca125c7d585871ba6011474e8fb32062351c029848d11161f5c3ef87e70f863f24094810b022205dc76e80bb0516024417a90371c8929d602980ba94df3eac2c190e50786473a52dc03b205d284e3e087dd111528462c484d892573a741ed8eb28f9b1b6c3e645358a7a14d494743c381f6125c8e383c3127224ac223416b82d631d2504c05323b927fe894815089c727fc0298c750d422a1c271801f036615a4223843d0c6e408c20c401f82761d9c00f49ff8ace1cbc2a44841a4ee002c640447d908211f24fec49721c927863ef803b191924ee2d68fc48b3b169c5cc427581ba09d21f1c3e30b39248e00a8a6e919b1e2c4f046cb80a6249225bc13522910b1e3b284b684d71b2c16340d781ae4c5202fc05f04d5183e10b858f03d6160c618821083ab0754029893a81ab183c06a437d8b5a0df22adcda90ab5007e00f89228d0723347ca41ef83de1a0a4fac1730e2a0c524f9c42d08422b724f8d2fb04792786384928c8d831b0437a49db8f221bd44ed8fd483ff06940ff42d785ae0dc24eac06b2495273e0f192448f8f3dec3e349cd8c6e10f24e4c05312c11df6018803b1a1118fe1748a108b27164c3be877f1551164e58187851559108e554842f15550dce2378c70838f0104174808081f318fc7c880d70846071c7cc85930b1a03e4020924706e632524c6c299141246e24afd1d109c2165404b846b1aae166249fcaf31592188457b493981f6008c021805d01e6102409d81e321d524ce0298f149257125c8c049158126008c0208f15172e334a489c05b010123de6748080895712ac57148f591ea148c28b89ba91eb302458242c383820b0c7cb40ad8e3624b203fce71015a01fa475c3ed1ee1238e390871f1d79238690a82528e1f014c011870e91bf122c2418dd091bb0ce48384225844a3882103c1170d2a081c15d87668d2743cc34948d5842e163c34a41df8eba1d542ab81de91a719ac63c443f887e33c2465c0a1047e0972428c053088d213e82191f51b8112e64b28ac708562b9a1dbc3b709711fbe4b78967098e25aa3f1c2fb14d516c600592fc892b12542d8417f890e05fc09447cd853e0b4a3c3c5b30062088c0fa476980a64bca3b1c22f0eb7016c3acc04101011b662d486d921c51d0e2d4822724211cee64482728e63138467947279f5e04a2232cda91dc2064a05bc0b7106a16ec3578464816f0cfc05b825e8e0b009c7ec46d18e7e2d4c22140b7867e4b7c8724069816e01a4195443f9b521e1c2f885f71f8d081e0148207051501a63529281087e49c445685b7067e36a484c806911661a5a034c43f016202e42db85fb016e)) (q (ReplayFast.packedGroup 6 0x311c8e9461b8aa615442a680510c360e5a590cc43091215442a690ed20212c461f98524915b2a244564b0f8aa6153c2a88b0f1622116c5864afd8912310a429cc1910a6319a57bc4d5072d16962d2822701112a267e691d295071f7c540c8570a5129b63f08858942310f41b68567075122de1dc8f83127522b62d6911a8fab154c2a88814876b0f5c1da47bfa26a2afc6d48b690b6e2a0c34b47678ece1f543df922914211f5629784e523ba1f5244fc0b119291c3e86684168ca73fdc2c68ff71d122a0227ac1d700a6008c8388f24824b00ec09281f889230744980424980a6008c44f82490e1d006e19c819703ae014c00d82cf04be0dce020818b0db90b3e174858081e72e3412d406d8f2a196a00dc053004601b4079801100363252079c19703ae014c0368023029e194c09a8041016200a2036c1d7032e01b40dd8057038e0662036c197028e4cec0eb80530ade4cfc69b806d0a762aec0b1816901e610047b78cf3231216142ca88ad12ba1acc1b98ac70ae20b3c24884f48ae3014c011807d00f21a7a248c18904b103ce0cb81472676075c2b8875700a615bc99f8d3700da10643d6807d008203cc25388b70c0629b42488ac681e7065c0a3933b03ae014c2b785710eae10643d6804119b60672036c19703ae014c89480430a7245647f380f30ade1d5c0a387ad151201e406d806d08312a260eb8197225214e4021805301e6008c0e38f188f5b014c011840900ba1a7a387cb970391065e81c81d706721c3c0cb458182a20ce46d880410b0103ce029802303ae14e47f38af50ca61d4c3ab8151029e010409b813520f2069c86283ff0ade03cc6c045c98d0e1eb20dbc1b70d7e3892283c33b0b910c4609d8fc285070cec14183110a0e1422495c05308810816356869d04091b863ba90ce80c7018c495436b8efe1b841b542ff82b60bfa1a7ccef006247c2112c237151208f20dace21044a0d3a00fc1b5003d138e0da84e292bf06d44af43c3836a0f0a059c1b501652aee0da8cb48d2b06d434a48d5836a235249cc1b5127124560da8914840f06d41034a1f836a287a34bc1b50d2d0ede0da83b6909f06d44274679836a19e208ec1b5023912fe0da84be868b06d41a24a9d836a402a0c6c1b503192a160da8e768b2f06d42cb4a81836a405a312c1b50c4929de0da8cd294df06d47ab44cf836a133a0f6c1b503d9045e0da8116831306d40c44a11836a3df24e6c1b51c4525760da91168e5b06d4396494d836a3ffa497c1b51f710ea60da83a8925706d47ba4923836a32fa48dc1b5164d018e0da8062883f06d420f4007836a001a2e9c1b50ba510e60da84388fab06d43ea47bf836a1efa3b7c1b50edd1dae0da876a8ecf06d43b346f7836a1bda36ec1b50db921b60da886c922706d47c6467d836a19f22ecc1b50bb116fe0da85be8b3306d42cc4559836a15622aac1b50aa9152e0da854a89af06d426b41c9836a0722479c1b51e7d234e8aa845b25c11d6602e875891672afc5b441c183824a2a44ec1b5143e094a2c8c59113d922465018a1d141a145c50b483f9b2a280229fc75d0a7d10767a0841c902706d489942ef9a8a0bba3ffc0130042080a3e6c1cb039a014c4ae46bb8d3a1ab42cf469f836a075c6504203840623a21bec60906f9146e09c8fc2837f146c0df44fd83c63baa143c795139d093e194824f0b3e1a7c143829a868745fc138c1b50f12440432d426787da476a036c1b50086467c89480cd0dba16142dd83c9168a13f201ac0350d7601b4246848b090e204c13891bf16c901b6133806d04b1099e0da8d3900a629f402081470292402c0da821b1a7229f413381470312015c3654267836a34e40298a7d1976010435d8147004609c493c834302ee062444e805704cd0d0e0da8d3914fa014c899406d806a01b41a1825525ad0d0e0da86d5102634e453e806d0dae00d402086bb091a051c0a4805325e21c7434788970f861ffc094406d86864b6c0368eb88687095401a406d8d7600ec01a86d51026123402990a10fbe1f743ed87c31032220c43f81290f9a0d0c0bb900d00d91c9e0bd872711e500d601a92dd0d761b54409848d1d7222cc44840358d764b7401a86d51026123436b883f116730e453e4891a59e395241fc221125d204e7098eba8fff05dc80546d58d7600ec36a47cf80861da236ac4d30daa4b6c35d8d3903f21f7c3e1881902fe2d9459787cd8d7609c42458f8e8dab0a4c53e46bba17e374a024c0491ba5160602980230b011ade48881b5092639dc1f240498092375a1f1c3e31e7a0f547a646998c6e43fc7974669a132097a2b1c5630fad052e03c814a8c470cbc27745e7836a449a2c4c07900fa3012282cb9d248e097a274c91b04b9134e2d785a91d7104f65d9813c8903273422343b38fba220c469422b8b5e1d820e1c9230d7506d61d981b50442134c61d41b5989230742408c410526307c2408c4111662f446248c1d051e306c01d81b5187607dc3ef87c30b52044497e817f045630d48df8bb4836b22cc0e181b5236e0532240cbd10b6612342408c3b09a6314c4f08c332376306c08891aa89a722cc8db8c0689032f4401d83b3044207dc3ee89e1110630cc8f591bb183508ae1158bd088d701e403e802888af1ca4397855681cf35cc0738ea887fb13a44a6439b8da641f2059c1910126) (ReplayFast.packedGroup 6 0x2be4566853315ce0e7e23b8c6f09c22d2463d43858812248a0c0c01718e60e042a7818103ba06640b48acb06af0fcc63d41818a9e15346f48af8802f061405985530a9e15442a685bb002e060427d8357070a2be456d8af1123224d40b48837175e06641cf8cde870b005c62681dd033205a405985bb0a9e1544577838517fa33347f34357802e13ec62680b30a9e1544052835703ba06640b48aef17fa12ea1abc0a5002e13ec62680b30b76153c2a8854d070a2be43158af0830302cc0a18180843b0edc1ab8c5483032fc40598bfd07a9005e00b8380822b0a3c5ed4017816616ec8cf8143070a3dfc5fe846f002e087422c8b7f17e22fb40c08dc5022a0a445ec41158aa6153c08a8bd710e620f45f3882b014a2fa41ee934888b305f41ead3531985087605981430b76154c2a785510a9a26cc4dd89b71372275c1cf80a509e106161c080b30a9e153446488d107aa0874461817d137606144dc43d58166050c981438187022ec21e1c671022a11621c0c3c3102e21241c08bc507aa2edc2a8854d16690f0e1ea8bb7078611bc7c745ab8b4e0dfa23ec5a720a24d121eac3c308de02cc24d85bb1786044c9a288430f8a467c5be802f02550f0e1c08bc51182154c24383c3176e11f45e4839917762b1c56a83d508022ef223ec3c3176e00f41c08bc5090e01d43a78553034606ac3a2854d0b56014c23e8ae7158e2b544b2857307da40d457445ab87022f1424385510a9a2b9c8908ae288fb23043398bbd090a2f321e1d1cb01650e06059838102862eda1c0c48b07010e6654490d8870308745db82238aa215342668849102e3e3a10ec1430167310c11180b3043a2ec41c0908122522f245be8cef0fbe212c246935e8703088c10e8bcd01660e04621846f07322f0c24b8bc5102a2ef40528bbb164e186c5e491b716f90e66111821d1762310c2a7847c843b02cc0229347016601141c380b3043a125c1cc83c3188621349af43c3988602cc10e849707322c9c36b83c30166087424b8381188602942d58ba1172a20545d545ab81660e047d58583213201142a7854d0ed23f2c8e789d11272116c5b543c38702310c2a7854d171e323c64c80fb0e3620546418f150d1e05dc540889687330e0405990991886153c2a68ce117ea335c38d8815194e0294649861b174e03ec78a81771506222a10ec0b32132310c2a7821d07862fd4664802f07310f0e621935f108a20e49ac85a517d90876251838101664264621821d19922e6c593919f1916160c1e191ce843b02cc84c8c4326b220ec423935f17ea044c52d40b3988602cc10e8c5715fa08768ea8c43043a1f5c4458be0843b310c5f0821d14da226210ecc430f3a0e0463d80b318e62054633871b0b56154c2a7854d17c208746318401094e2cf459d88cd167d08762a9855100a208722d5c0530166088c621854f0a9a178c5db8c7b18e62e2c38d85ab102a319c78a81770a5225fc5f0481587b620a22d5c5e3016616aa2f1c03f164116ae62b8c428167310c0598be1091a15442a6888b0fbe212c26645258126024442944ab96fe2fec5f487d507ae000a019c033007a2dfa059cc4301662e1c2448524892b154c2a8854d099a2114424879d102e2bda227c0fb1e2a245400d8405087902ce24a8c4309122fec0598be9076a209c22740b3988612241c085ab01f6008c02080931e2a35540598be7094a2fb462584aa892b310c24485510a9a43b424a45ab8446310c5db88d7176114962a8854d21da4382242c3b5104e229a1c0cc430702121424488c8890b088c460838108de43921c0cc43070222ec9ac88430fc2222c46843818702088c460848513fa2322242cc4311ae23421c0cc43117e230c599838111920fb429283b990aa205c1bc438191862ccc45f8c430446230402288d1070e1c6c2a78fab0b0616142dc88c507720f6c23e88bd11763fdc22d8b27070222e48e788c687731c6c2928857112e41fa1c0c6d70aa2153411384cb1092211c43b88931f15088e2d58c43117e088c461848510b1088e2d58c43117e088c46484890701088e11188bb04860ee445e422388ea088a2d5c5e3102a310c61f8381807216ac1f88d8f0701205649f8c2316ae178c61f8c4312fa20545f88859962233ac42c4815988630fc2f18b57184624fc4be8a2713b2222c3eb879d014a323c2a98551164e335c8db8815174127662f18c3f13b2310a536c7e11115289e6528be913b32c444bfca6d111525f62a8854d0486125c5f490811116329c3ef884b1a7524fe5ab85e3188624fc651935910861f844458be8927f308c2f18c3f188615442a680a513b225f4513893f238e2c8c25185510a9a14cc298897e927f02944eb893e944f1544840912916ce33245a38b9a93af289c3aa81b8927f233461f80a108aa154421a893e92fb154c2a785510a9a2d7c3548b59168210d421b8b5b12fa18840538b5d016e275a5afc0a5238d276641288230fc21e8c9ac888b17d925fe5b189d90c42029c5af801912fd2ca658f845b1651088e01b822326b12d5e1dc8c3e9657153c2a8854d1646116c59543b98aa60ee22f1cc43270a30fc6218b570bc50ee61dc8ceb10592d5e2378489091a154c5f09081048644a49c48be9186e158c6774b518aa6154490d4b4987be0fc46334b47a35a322a599c48518852c9e2a8854d0dae))) (q (q (ReplayFast.packedGroup 6 0x13941d440338066000c5f388d1000a001c05985530a9e1534037807515b62be4200845b15ce0ea40af84e280eb00cc5bf806f00062f9c46880050aa6153c03a8ad908b62b541d485690ace246a03ac00317ce23442008be917f6228c41383b480df000c5f388d10aa6154456b840117d22b241eb8bfa8067001c468800317ce01740208023000a02cc2a8854d044611bc1d4895f09c637c400d8af1070a10f2002c54f0aa215345f68473006613340028107108900ce2a8854d08e613342a78551108a212441c881708a215e41bf400b89ee1d4c3af80d7209d000e001800b00662fd2005c00b23a620943f085a7184100ce005848b0b6a1252005c003012e31dc8e988250fc22f8493c8df28007000c04b8c7b000e00cc5d587631826002c5a84033812e000c63d87d50017058441240038bbe025c0058007006601d463788bb000601bc65183ed089e330a03ac03300a6025c00380b30cee01d44648003117a3c5408a915909322cac1f688c2822b001c0298f1500d2024c0118041071e02cc5b486e3199e458c9b24075816619dc0198053004616dc1c7800700ea045463a8f1519ce415c7269114822b014c0598115150e04641a6818183ae3e1208ac007022a02340478922822b014c0118007008202cc2db838f22c62dcc03486c318a901d601980070ec6014c00580b308de126403a85ad022a0fb40c08c0d007a3b4c5a841158bbe01ba03ac0b3093211bc01180070082025c2a7854d180631cc5a88823104221544158525248e05dc17c85270a520f6c3908c6718be10145cb81888067177c04b811500ea11bc019861b171500ce08a85ad00660fb4037403388de002c059803306fe20443ce87d5173612645d0418181662fb424c8bf0822b025c46488c70b5a1f543ce88111956234203ac5df001601bc03a83d707da16b40d187d50f3a20440c0800b022a068e0038b9b1742257c5ca418199562fb208ac7d50f3a20446558bf1000e257c2554075816616dc04b85510a9a2e2c02887d5104a208c3d5884900ea2f84689821b0736134203ac0971716025c60187d5104a1f842d789ae80df001c05080750e9e154c0d181ab0e8a15345668ac5086a10dc567896121ba1942001c5530aa216b41eb83b5000620741cb88112405005e3ad80348017005c005846f08ee01ba005c5510a9a002c41d88470999025e05985bb1f56001a005c0170aa6153c2a893450786114c228800b0afa0e744118849000e02cc2a8854d09962f845ec909917ea1b7c08a406f800e02cc5c88be0802f154c2a7855108e6005c2298451000a060200bc5530aa220ec3d1881f102e0e541cb857709a9001e0378007043a0e0400b80390aa6153c2a88473012e114c2288181801615e47698396812f005c003821d00de11cc1c080390aa6154441d87a3103e205c6ae839480df001c10e80b3119e01bc0c0847f0ad2025c00b8bed09160e640f48cc8800f233c037818108fe15a42b38401074a0db4003421d8166233c037818108fe15a404b8381002e00e45f3821d1916122c23e8c92812f138404b84be843b005c5f3848b016607a62db847f119e06042b383810a9e07a45728fe707a907a623f818100de02cc2a8852b0a5a1384487821d15c506060c08379002e2fec2d681e9092a2f9a0f4c1810702005c5f883ef00de233c20081e883030e0400b83b707e211fc46781e9086a10dc0c041e986f2005c1bb8553161a2c3c250418188fe01bc4678441080246241c08017076e0fc423f81e9153e15443548b2503020f744e243b786f2005c2a7854d08b2337425d852710aa205c40743798752005a037c01700de0de41d4c48b09062fc21bcc38100de0ea41db9349103a20441bc8016876f01bc1d480170702153c2a68ca517d213c40be83b90a4d01be23f806f0a5a14ac27d801707020edc1ec9349103a20442b0848509162f4a242c381002e0f6423f88cf007202cc343874f0e92154c2428b0d163e192c21a8b1c876f11fc037852d0a56233c00b83810aa613c465683f1161a10d44c142c7858e053a037c017070201bc1db847f119e0e042a78b190a720f52037c47f0702005c2a7806f09e20f6400d89c689e3005c2458be880df14cc278806e8a67122c00b406f8702005c01c855317d201bc5fd44f18702153c0538aca88ff1534566847f0702153405384f1003225aa297c053128111fe23f854d137513c60298447119d0f761c080750e9e05f40bd8c8f07ba37f225dc38117f605f466e447fa6064dc4299854d159a005c1bb83810a9a0f641f88cad17f6138423f8ae6876f0f641f88cac8753005c1c083d907de32920dcc1b90eaa0eda003c0070751116600b838107e20fbc66e43dd8702005c01c88ac876f1d4c469439f8b6e195c2a5867d0c010d5e833825a830b100402e8a10802f06141c085530a9e15442a6801715de2bc456b84371592259c05389b7030314bc0b481dd0331005e00b8be1070206041cf8c7302fa0d5c4d8439f8302005c5f0818507020edc1ea8053073e2f8405989b102f6317c149840e873f153c1ee80a713720e7c4da43dd8a9e25a41cf896487ab154c2a7852b13722b645658437014e25a21dbc181002e2f842a785510a9a2be41db846f08b64d4463743b78a9a02cc00b8be1070226ec0bd8b6f18bd060600b8be10702153c2a681810036) (ReplayFast.packedGroup 6 0x240c11a8fab0b16161c021844f120a06540af808d05320cec194820703c6111c2a292a501fd083e10d83230069071602a839e813706ec04d41af867249fc5ce80b9028106b6394872f09ad068e02a865c831726048214189925648620c0c0dd21a1059e053849082bf06bc6cf413f80a6008c22e85cf1c81047636b803b18a644343ee857d11063402079c055046d0356307803480df124c06a83e480cb477402c8214800f001c02a8da105d6001a030c43d019a006c923400785da001c00c80230dde195403082ed087a006c00c91dd10ca0542030cd8102a20104037401d91be121c6e340158ede0a6a003cd11002a00640039175086a4a12003cd11002a1e3c00c8023090210f42258681081217cc84c818102a21ba44e68555094e12943868da7000d005600c806118ea007400a83391396469c0af92c9027d0186030878f023a019407986ed05263412079c06100aa21948c2406580c21e3c08e8c290032008c0328055123e21940a880f30ede1ba414d40658f1e0184614865a80c3019400c91dd00c229dc3c7818900ba43940a890a705b6008c240843d19a20e8c0c5829b0ede059c389855b1b4a16f20c5c1510f1e0064374844a83030104979415f80aa1ba43b48150823b1d74361811c81e70b6c0a840b180ae106204fca5302be25aa02ac0b103c6015409d8f8480ab0154058801b125221ec00c809f050e0dd454f8ad312c22b244d88acb158a031425640b180aa17e4842805510f617e4925820f046208bc77f8a7080bf0324401405585d2017c02a85f50bde05448db83e50926195c32a894d06ad017e02a85f50bde420404f83e50926054409d86570caa084c12d40558bea17e42f7801900463eac0d68055013e017c63a82e902a208bc2828f151dfe09541e68e4d0cae3d6433c876f2079017e02a809f0276060202ad24b0032008c1188041113e006411782310bea3eac0d680550bde008c28292471e2a09541e68657087a25346c0859f065a10c43ae870d0a7e379477f821d188a0fec0d18e8080ab17d42f7821b0032008c3ca8613038a3eac0d6865f125215a402f846f1fce14ac8ee8c751aa602c4174924b049e3bac117894d0ede11b480291d500a902c62fa81c51f561e5402f8fe70c2606b432f8569003d017e00c81c50f2a17d47d581ad0cbe24a430985690bde027c00f8023031606540798465017202c420f8a770b2e312c02f88710ecd071649485431252184c2ae821b236e3e04840849d092e0044009846f0a56354c1e287f3038a3a4c6ea8bbf1d5d07160e28249177e3ac42d7808884933a548188e8c844731940ba421d8032008c13884d70e1a15120d6c7570caa18dc0d642198062340a0e0c4c10812070210ac0570311084e339876b20cd083e8db8231043607a671985ea835b197c92d83cc83570f8c2eb41a3843611bc189823100320a5419c80411e2a186447581150e2213cc2a28e5280ab392c73f8e1100aa39e20cdcbf714d506660be8dcc8323269c49e41638aae08520b0c5711535057e06184908007000c1a34121800640ea083c00310dd036e001886a81a7000c0d640c980061e9205bc0030ea102ce34e86ad175d01d601f803b1b8d01a619f825f067e09640298023067e075c83880b9172e02cc03480b700ea14ec38c80c90b1a16142ca86150c22092c30b8fd91f0e034c27d853d0e5e062c53b84d701b600a431281210d9e041c10c86d4820f1b3c0858069016e49e4059833f066e14ec0bb810709be01dc14a841105920ba420d8b4b024a04566e38dcb07ae3752083c33f03ae41c403a8053004612dc1478c9481b7036c2218f690d91034e7c3833f0b1a01a405b927900a6008c0eb9071172e01d40bb8cd903361a7c0b180d30d420594012847902521f043ee8107006a438a083c05b1f26084a069c33f1d9d03260298023067e075c83880b9172e01d434e86ad0b3e03242858cd903363834160869f1492083c47440c980a6008c03a869d0d5a167c0648ee719e601a419f8d5103ae41c405c8b97016e14ec38c872f0e52115c2e9803525d2034c14792410d921b4444e40d380a6008c19f81d721190326034833f00ea05941748457046902ce3528075865601d2057c33d02c9025e0eb8199189a06ec2b8903280eb20d405c8075067a01a43824075867a0a6c7fa85350322062c03a80530a761c640bb80690162096405780b319fe1c2c34a91071dca025a059c33d00ea3fd4029853b0a7a096403480b100462e5c53b8ee5006a4af204bc03525d2450c2218096815f1654134828904922e4a04bcdcd01923aaa03ac33d05b20a72019c56b160a26ec2908ae6800f29dc2a240058b6e1bdc2cf4003800a000c24582228007000c00380b30066462c6314033800a001c04b88c900662e2c02080fb25e601d441687e1043607c203ac8c9000e03ec01180410a4a2e5c923801b0f5a10f2037cc95248d00ce04b803318ee173c05985b700d6054437482e90c0100ce1138cef012e001401788c90aa6153c3eb87df103a1ea44e18071180600243468c67077a182463d4005800e02cc002918b17c100160028003000e02cc4688be7006603f407a859900de01d423783a9150e1a8427284b5125d01d62a785510a9a2bc449b8af880df001c07a80fd01f6154c2a7855101a62b5c56c890b016a02bc22d85bf15aa)) (q (ReplayFast.packedGroup 6 0x242d4800d1d56017c2dd82911ec239bc6b5807102f616c2004c0a3009e3a9c0068eab00be16ec6e68c2f1c9e04440288e1503d6042c0718d270cca034c6778fb508ee0d3c3eb87df1d463a2c3f381090f523d8433b85db1dde36b468980731ad6167c130829f0012013402581cb02f6181c120827904f61c040ca40e39c9e038c085cdcd0222028c02f800d1d5611bc24d8ea301a61f3c745847b1a9a46f2069c04f1d4e373433290fc80a3013c753822100a237340278ea7007608840fb87df0f52038c4e18d268147028c10d804f1d4e0034755805f0b76373401d85a90216349c0698e6f03ee1f7c3d48d130b623d841c6410b8146038e0068eab233a017a069c04f001a3aac149823c8147013c6e6800d1d56017c24d8ea3022611bc10d91b11d4d01460278ea70b5237340068eab00be126c751849d1d4a11bc2dd83ad1f560662027cdcd00be46dc693802f009e00347558f2b03e21f7c3e18c2b17fa3a8a027c05f001a3aac6e686e9236e349c3be804f0e9a3a2c1b48051051e393c75481110b5e07e40928fdb0fae1f7c3cd87c3014646f46b58487237e3a92027cdcd00be46dc693821b045a3854027807080bf39f485a800d1d56373402f828f01c5017e0068eab01a616dc02f8dcd1cfa00f485a810f0f8204ac6158129021604447518e4f052239bc0bf817b1d4a35ac24c8869008211a40f791a11f622ddc64b8b88821f1f74150821b05862e22069d0b51cfa373406980e398fe393a069c305001a0a3c755405f9b9a349c85a8e7d001a3aac63f8e4f051e1fe4730400d801a1a1c70c400d8362017c00691b7203d00366e6803b036239842d986db01e23a8c343829904ee12346178c5305aa46ac3eb87df0fba0034087810d0fce1f0c44187f502521a3c34882d30bfe0734848857f0cce0a7c403880b131a1fc40698e370562098c122405f9b9a06c473086db0b6600ec2468c2f1a4e3cac19b88410f0e02ec16a8ea70fbe1f74087810d03a242643e188831ad604a434780e300be42420d8cdcd0362086c62987df0f8609a4693833f1f9239bc088832284d316cc6e681b10436314c3ee8883007612348db8ea70dae0cac3478e6f0e3a3aa20d8c5b31b9a00ec343833d1c9e0a34737833f1a4e46dc16c8ea702921b5c0d880f104d23fcc75188a11d490cfe6e6848d066e3a9c84c87271ad50cf66e681111426373424691bc866f12342d2432d80ce26a2182d01f060a3732195c1f70fba220c8cd8323851a393a189c5cf04290c1673e8fb71d4d0c0632687bd20410be60ea81cf13590b9e66584a485b700d415c42c380b623bc10390c885831e4442742bd891239a215ace6d1cd60f5c73a41b98a5606e20ccc1991ad50a9e2c6858504290a5609d9102851719f410a427184e20a262dc919f02a109c62dc8f7f002642641388215210e16342e5828916ea02a2144c6690b7209c410a86570cfa172c8438f7f0026467c84c825b1ece0c22138c5b91efe004c84c825f04b609c42aa865505d64bba138c75f061203fc8558b7480e300ec5c1807084df46dc6b8827100a644ac01a826e84e3086c8db8d7104df47246ba811d1a9d09a6246817f0e3e2ada127caa10842256a0b1c163006909260638f54822f0a7414d8117056a0a2a080c101054e143c2868ad282032b2c0808afe846f467c2c191ce842b180402a85fa8417011494142078c72069c81591b719d20524103820b190a01041468cdb200647547428dc70427392c9678d648417015400c834c840f015431c88f70082097a0d3c1a70f121e5432b875500aa03fc31c864704260c142e88b4f040e435c28d8151236e322485190d1041600ac020825f052208542378237086232f4842423789520f9410e86db06f63a145d6857f234508768ed8e86842b46dc00c86470fc612a425e83e520064a3c5948a97124e25cc4d884b9010a2c6a109c207034e1d5486b8151236e082c020825f05221af2105c63900aa23da0d3c1a70532015407f86390b6e41f439d41a7834e081e1e78150834f18e42ec8fd700aa03fc00c8023041605448db8865027244d41a6814f0366078c44d90a30c3e0af400284d7061a4a0438b81a721ce19fa0d3d1b714d64454339900309262b1a0cac15b01a61fec18040ff85da03fc2f68055032a1b1471281ed2146219c61382c2832b03fc2f985ed00aa18e413781ed1da2092c17340ff8f1e4252055c3211bb900a624b91288017002c8e48e688017370c014800b014a02aa014c687083600a2005c6870016370c8948497233e168401d81f90fae1f7c3ed89e1103a1ec443f8d7f1e0a10cc77b40aba33e44a424b85a1236e00ec0fc820f0fb227843d08ef30d123c0a014c00b225239a425180530051019650f825a8053467c2c5912908de46dc02180ab172e41a40a7843d090206cc0f0802900ca106410d87ce805346dc24084471fb2467c2c585852252010c1e484610052016c03c8a7d112102ae894846f236e033410d8065013a096a032cdc300ca3c246c280ab1df501966e1803b25761f7c3ee87c3110604a422f86d70d1e1c6c731400b808642647d590e501f6161c2c5829d00ca240c11a80ff0532128c0af811f034e00a4046800b1a96116c491840f250e0fec731400b8532047c014815f001637bc7d890068017002c9528ed481ff426407d829d00ca) (ReplayFast.packedGroup 6 0x7e0f1801e81533144054431385da141a156c1d305590abe3bb8517055d0b6e05382d485170ce4006c2c9001909363a087470ca1070e0e18008846327cc1dd422f844e374a111c0351121080e771801925d107b6337827c837716e4189417f83ae04dc789807d0d8d042e11f89f481e71ffc101846b2052011a054c427201d001600286e700bd004e05480130cb902a632e82e90215004e21e806d0f2a42540f19063028605348b3803501e61e540368633212a4a9400d8d4525aa004c05090e5050e3fc2009c25b0152004c11f92a50cba10f403681e30f2a006c00c8023070e32e481c8f2514de093416d410b887a078c00d8019019a0d34030804322521b741438222812b025404e84188133091c87b9097087a1982048c1bb2211007646f801d1d01022e02a806f870a01bc04c876300a6008c8db801b03c6103c64480f7248e3c5477584310122022c22084190b9618ec5f5839324e2401a045c3cd0115026600d82b080df0e1402991b702f608bc08581ed07ee02643ab85cb24e201bc8f18403200605fa0f6c28b04b5026608582a7070a05ec12d822f03c6450c054809d012a02641c5410b870a05ec12d823103c6014c01187910bee17c41c6810b03da1afc8338388871b17c412d861117d505ee0bd8602871710644898430851711041458008871345e468391fb0882322420c438580a610a4428800887031e3c4cc4323864642421bfc4fb063242ca1a1c055196e0d0a1bdc05524d1021e04390c28473202c11c87bb22750de63f488cb04c90db635f8684865b2ab419089be8517364c1dd414b80aa3bbc0a541c7838e10f406c80ff04b2091c02a9143210e34f414d41c7840e071c8668fa4838f03fc8438fd721ee015469e829b01b316dc31c80ff210e3e9406c825f038e3d9a0ecc2c5087a01a412f8019041609646f182a70f120a2c2db888503b201ec5c9873f22860cb414d428b854e0a2c843870b22862e4a1b5c01900461b9448f4369a5823a14690822b1c2109b64c6826c86af148c78f434f80d603aa148c75f0f12142c1488734868f072c051c0a701450cf6195806906790cfe0eb8eea867b287428b8a1700360cae4c8832b0a462872195c33d0656285a19ec4fb20c90cae28c89908647483c86041ff8eee07fc8ab40d584360352006c1d700190c0e00d8aa885ab148c4548321223d0a560b482948327075c0a684f50172064a161c1250c050afe787843c84d309a4284416185d205820a5c0550d3104de09b814a8563014c409421980aa13e201fc03f04310a86029802285130ddc33d42838aba140a13dc5b70d2d05be6d4816e84f3188428e8d7d111d09ce841914284d31b34141400d91ba0032131c44100110916223800883d309140f440598d9601648344237a33e1b2c21e80cd0b0a16ec480804e83d308dc004827103d108de20d82fb01ca16e420d82630032258c7bf8637082e004411b426381f609143a680e4848b01540724237803224941b240e583d2002432e8053085227fc0f493772676006c4d8834900a6002407d849d0a5641a455e8b2d026225e455c8b3710ba03943a541e981f605448cf91290b0616ec55e8299053a014c4bc831904ee01ac20d8c89046e2ae40e881e91016200c3dd87f7201e03bc42d8b15034a297c3218ce904e6425c1c4823f05fa2a6211bc3491a8a111a0f4d305169a1de45988375166d070e20d81c3083903ee14480fa83874dac21440fba0aa1bca051c6210dc1017649982410436017402980fb014608c40f482311cb6397c1eb8e668147090402e805301f6491c047808d04362aec0518eec81f7491c8db808f011a2aec732405d80ba090410d8053248e02340478abb1cb6028e7138b7680bb090402e81c3046e006407d80a307a24ae211bc05d0386090410d806b0142491c046808f046e098c0d18413048a0f443248f69174a25dc589857510fa031425787a11c521dfc2f442458146090211bc241043608dc409918b081e002c6e181a3023a10a478041c380a6204c733405d9d3e177c1208245046e462c02e9247011a023c55d840f13a2002c77a8cfd0346261a02ecfab0b1601041c3823700ba03ec45881c2848b014c1209247011a023c12280a304c72aec0054245a48e023c0468abb0c92090410d8ef10db2370a120c053023508ee13090c8838b19540e24239818607443c193050bfa200c2ef87e911e208e2043c62d0f6a1eec3f4888d010e08ec3284221814e25620f8c359217a1e320f7c44503dd06de0db891083df3da400441b787ca01cc24941b1854e02a20ccd22706520afa0cac055047905ee90c8125827a014c092817a82ff0874856817f23b63a120bfd1db111639ec2b18d6482f7014c176813d181603340bd86a724ae23bc6448273015105ee02982ed1ffa3b44351834d05320a743b7830304b504f6176825b0be6015416187af00a60d342f681ed036e401a094c2ed0dfd04963c88446821f1ad45bd85df06d5042e26b904303da1bc2071ceff027a458a069c41b08523b044b140b188de43c43c9407787da34ba039c6630c2e2a12038c3b318a5017e2db821480a31d9403b8418809f0174058400d82a236a46d88041192900260278ea700be00347558dcd0b520024028846f09363a8c089828f203e46aa028c00d1d56017c2dd838b009e3a9c6938dcd0cca)))) (q (q (q (ReplayFast.packedGroup 6 0xb2405b922702423eec13b831b02b60064043930510061fdc17e823f1dfe1d6c12d40b781da025c05b82d1258502de0ae800d02720b2409f8985012e03b405b841b1606053c0eb80a316161e2419d86af1d9e14c411b82e682bb025c535413fa0b603b4006813905922a6c08380970b26006404380a7206604fc19585191df104fe0068f650242142413f832912f504864fb82d11525041e4c882d1137d03b60068139059241a45548aad24c602dc0068aa920b60b247b18fb115ea44bc0eb81510f9e1d649408252816f006400480af12b60bec3cb40af812e014c0578087016e2c0c2158ad0816f025c05782d1040502be04b805300ce10a204bc0970019026616b831e812f04e41649068810f2514168896e80cf106c0d1400d93d6014c4ab8067001a021c20d80970f021e2c538842d08424abc53980552029025e20d842f084a4abc53980550f124052043c00d00ce021c0348fd2810f02bc0bb8097001a019c0298957004627ac1648a71027e0d0c95792671eca0ad494f8169010e0262057c33b0019025e006806713d613ec04b80af1fa5025e538800d0a32147c3c08375052d0036029895700ce07f400680990186025c7e9909110161eec1648a71027e3c9c0744099a002295a04bc06700a6255c00d87810132025c2158a70813327ac16481d7026e014c0118099016e058204cc01b0f0202f4090400d859200347e1800d00ce014c4ab8099255e006c3c0842f012e27ac16481d7026e008c05bc135195d00360338099255e014c4ab810700ce0264957805312ae00344df8dd914e100360338053001a04fc538409980ce27ac02a86390cba01b420d87810132028c16680ab1349028e1968ddd137d02664f580550cba106c03382c9012e18e46fa81d7010b014c0118c2c80cf014c4ab802313d60b240338a4501da07f40518aab00aa18e40368781010a26ac0eb80b7026e02f4062816117aa428c5508135214a02542358194810b2aac02a865d083618e403688fb010a02645454107885a29c2051c067148a4a74029895701da07f4083832f13560ad40518a70820f03b40338a45155a014c01189eb05920c0c0eb80b7026e02f45ea926281db27ac0338a45020e03b4555410780aa2d4a076c64700ce2914029895713d60b24538842d04c6037410240b780a6255c0fe89eb14e2074c05b406780a6255c4f580c300ce0c0c03481d303fa29c405bc2af01420aea033c9eb00ce2aac0298023068626ac0298957065e27ac0338aab00aa030c5568a690d72095c0fe877302ba2aa498d8aa10c6202dc5538287052e29c43458521049e04fc08380ed15161ed438a81730fd2099411f831482bb26ac0fe805312ae030c8ab8a708243014c4ab81d301420abc53840678c5a019c181801b024201a40298957155a0fa436f88628243014c4ab81d30c5a3b9c0fe8a2514e1019e029895713560484545832900ce07f43028a70816f1bec0ae80b68243095c029895714d22ab435c877b0c5a0cbc4d5815b016e1bf455782c90676048487d82968243014c4ab862d155a1dec53486b904ae0cbc4d5815b016e1c0c553836309921e0205bc0c3016e04843f582a5115d019e4f582c902d2014c011834324d208cc4f885b700cd0036029895713d6008c16482cd02fe0c6400689a506420c6c0fe8a6706864abc0b48087253e28da0b4c053004616240b49058801b05fc18c800c82ff1dfc029895703a227ac1ac880b0f762754075409793d60b2400d817f012e0dfc3c0432f839607444d5431781860314526430f9a9608d207dc2ed01f501c62d98070846f014c8948375046d081619d820505390b6e19c840a85770ba419c817e813318e402a832901310ad65458a93059a299a129c43d0a8a3efa03bcd2b00ee348211ec2b5156505c60b88032845b4b4475c4215818e3d120f5c23d14350766210911c8387056c16d41ab85320aec8034025804a2b1a0ccccf304b505a6142870b158611aa09fc957014e3f4c4d5403f807e07e208cc20b04bd021e3c180c3010d0456061890d09220de440140fd867a280a07acc89082d036699181190526015437485b701ea03640eb93031ca2417c66c909902d208544598fef12b903663748293051e046407a85b7210e015445982a7027e08542e780fd04b22e7406c825281fb0a9c02a805306be0c3c1e480fd05f60fec069811481fb09c407e825e822b38b484292c3043e06ac8db8d4281eb015437482930f7e11bc2db82150b9603d484382a7033204647b5828f1a8a014c12c825f0a0a2e745e080a11ece0da41298ff91fe218344ef8c7f0229066602a805303ae065c1b9927e82d73c7c18b41198d5e0a4c02a86e90f7e076207ec4a106be0ffc08c816a81eb12743df40b583a207344a14067a53e0cbc12f85d1045a3db439e870b0b0a0ec40138623110a180c03381990385019e0f5844701fa03d405a86eb168a30140338d9c845b1c2c1978736833308b48f0843f04be096415381991725046e08d82c484f73f3c0fc411b8716006402a80692502046c13d90870ba216dc8ee8217071f0cec94d427b82360e2c15386550032008c1c7827b038a1cac0ecd06503b10e3e940811b071a0e2c1538655110a0cec12c8f6717250e3603482b082374a04034801900aa046c0a8438b8caa00640118055000e27341c4c12502a1) (ReplayFast.packedGroup 6 0x4fc3bc810b020602840a281a308361f1c1a8806501b60c740ab8a8c81b704fc3bc81a308361f1c1a8806500aa086c32383551cea39cc40185a303e61f643d085e50af6170c2e08be501b6055e7bc8a8e828b068c20d87c7027e0d44032801906320ce41aa893d10161eec0a0c34f06f5040e0d1841b00aa45fc10c87c7027e0d44032825f24fe096c18c8329137e26ec11f90b3098e040c01990e7136d042e09f81a308361f1c1a8806500320c8484881bf1016042c4b583571599042e09f909110061fdc0d1841b00aa45fc95287c706a2019400c806d101a18a408580a104be096c194823f21e60884546410b86421de4085896121aa292a085c74b2122200c3f4880b039a0c843bc852305aa0d5c7b281a512a625a44ac810b04c904fe10c887b059e26ac00c895b153e029c557852300aa068c952917f083604fc18c832903fe2a2c554815b2636203418b87c8827f015416780190a0a49a2099c1d306060cba090ce850e3a3a1a043c0870fda0e1404392190836006c4de805312da2aac0908b09027e4244099880a82430c4c043c121137a05040438aaa828305041a48b0701c23664574412182422c1a0a0c2e505da2aac583814502430384574801b1b3103860708851028203845808c0f001103860708375161103869288aab003626f40708afb0a1e2b3c0e6874b06460c841ef8d5881c32b3c070852b267e47f400d8121155503860a08b01181e03841224145937a021e0438ace8283014c4b6413f8632076c844413386ae2b3a090c0871379047e6c680e4819b285c500909f134642ca051caad01462c0a047c0410c6e00640d192f680b300e4030863700b2023c02a800700821d645dc408f827a0162012c4a10049018620e843d001101661c0803985f61e5401c8059011e09c432d823503c6459c0a74039869200e40308055023d018621a801900c2033409081a7024a06c2090c0390692047e8bf8d0500c900e621a80190c8e047c02a8061019a049415383c71af6396c7338d631cbe00e41be411f886a106c1a487950c8e45fc32d8d05220a18cc72e8e5b1cce3994086821b0b3a21e443a881910fe43e46b18f731276397a086c01900d6362401a8a1b141e28046ed8944820f25845628a9f149641ec31888fc81d30134086879a81cf125c8da40e381ce2d0a062c7951fad030e029834c810f014c1a88177010e2c042148dbb0a320c6c8448b71152209a40064087a4ce014c4b680a706a205dc04380e3063642245488269001a124406180c481c7021c933805312da029c86a90d3018b295406280e315b9021e583805312da029c0e68351012e08c4636808701c6202c50c8a550f76030c4ea80e881c70d44033805312da029c93381cd01c6069416a8b0906ea2ba428f8f65225a2a42071c05312da029c0718e2900d6450c8908d4a810f014c4b681e324ce2c1c1a8821b05a2021c06e8107034a055c0718be31c0d041e029896d014e073416a8b0906ea2ba428f8f65253e2a42076c0a703b1038e87f8acf0836059a043cb07155607341688c6d100e1fc410d860324ce00d40fd8eef010e077c88a8af302660b6453d408795560b44029896d010e014c4b68a5501862aac47c8e28810f029c567407d83a2030c11c835880cf0034164807d2032019c006807d00ca180c04386431f5a04e41648a9b04c20a8c84b914321a2119c11f824b041a4ba43fe86bb071d021e029806503dd01f6033805300ca01ac03e8087003607ba043c05300ca021c5568a0112b62aac550832f1d95021e0298065001a0b24057808724ce0744083837102420c6c1ac880b0f76403c1c8407d801a13f4033800d059201f491380e301da44bc7b1800d225e038c16480af02420c44083831b257a42cc168851515d503b603382c900fa0c44071800d0592489c02980651f661124076895b155626ac5538a8b0846136a076c0e3015e0484083831b1b76416a071cefd142d01f632180dd00a6019400682c916da3cca033c2c9001a0804032823300de0dba032c00d059202dc03e806700ca182c5288a5680cb019c03280b7001a0b7c52940d1937e26dc26389ba80cf02dc033806500fa45940688065001a01f405b81d10186164c071930510161eec077806b06f5038e0e8859306320dec035885b0f722184071856509f629ac0b28ecf0131038e02a8647123a0d0c8bf81af0c890346032807d00321fba047c0552129019600d81e3001a04e405b80550c8e247400c82c91ff645fc0a08a9d00c901f605b800d05923bfc10486cf00aa023c2c9807d1e3600644ad9125148a030c02a86cf1dfe08240478aa90c8e247407689ab01a249b415640d1935600644ad80a7153d023e98d88b480fb02bc03e82c9001a02dc8928055044a3ec203ec2c9001a191c48e80b701da01f408f80a1016e01549528009001a05143678647123a0b247d88fb31bee038c2038401011e3f643178db502e229e406886df0491047e0048647123a03b40a286cf00aa3ec47d98df7080e10047ec8db502e24ccc53c40ed9dfe08240a286cf1f76006c54d807d0ae200240e0811f057d02de006833f01da003416480b7244e04847dd8277020e17fc09f877f0b2623fc585413f81da003416480b7244e0484083815b06363eec13b8019010e4c1440187f705fa08fc09f883106ca428a09fc0ed001a)) (q (ReplayFast.packedGroup 6 0x1d4073807713c2385c10f8d2880ef16e402290c9135220cc6fa8a2f0d061d7c1b68f0c80eb00d406a829f056607b201fca090562000c00e900300ee411401f87df0f8601d48ea8a3313be04ac4d481111c9501de8ea8dc6803b03648df8a3323aa122c0f34003856209545048003003a05fc14980770106089c10f80cf015a3752067c0c704e200241f380ce81074b2c6974077a08a26c40418d2b1a5e33ec01d807681074114018821f0106375403b8dd08107411405680771c7211c44908e9b01063ada056cebd1c7a08b474f8e1d010708ec26c407783f21f5c40e80770e36143c71f91cd1d4101de0fc87db10fe3e8c2b68e34803b00740418a3313be03644d484a700ee2b1a041c01d23a9000e001801d217600741958feb1441000e15882550402039419589b1052641140018d311a5e345c67d871b007603b2001d045006207d43eb87db10fe000c6ea8dd7015a36fa001c15d0396236c0468083014205e407482050012000c4f190971bea428c081875720c5081620d855f2676288a072c04501623744279828d1ca501de03b80e502ab3af474288d71ba90396247815501ca37441338dc682ab3a1c1f68eb681cb0394740861d1ca5039619583ed02aa28cc7258833053e0392029c2a10c79006602980188323014c0c8410780a6041a0cdc2a1033502d602980b48233014c08c420180a6118a0fec2a108d50016150800481e70a8407940d380a6034a0c5c2a1031507ce02982f883df014c10540b3854202ca0f4c05306e5077e029850483b7014c24041d980a60ff20e9c0530add073e02984b881bf014c06f41cd80a60ae20e0c053129d06fe029924683730a8478741b180a62b020d7c2a10d3506a602985c6834f0a841fc41a3854232520cac2a11ebd060602981ce82ff014c8064173854237c20b4c2a108b9059e0298c7482c70a845cb416180a625420aec053128d055e029895482a7014c4ad414580a625c20a0c053128904fe02989528273014c4b5411580a625d2085c0531295040e0298442820318dc20a40ed84f624b2072c66d1f3619ba06dca29132a28b43a58a0481a33b3c56340cb83d201bc07240b79b86396c7338e47022241ca055c431061d027e08d84f880674a940b1402380460b6406d4023867e0b740118aa9135600cc3dc88610156164c04f40ab80aa002436282e101d9027e5568b551ec6498c8978aa68067008c4d5803300d60b640a8403380a6256c8108a9e80470b642c0805506a200cc36980b70efe02ac011800900a6432c86b80d103f609dc0e88c6d1016200c3dd87e90fee027c50b89bb0202040c56d80cb14a6069c47c410383a218dc56680a70922069416a8b050f12196426b8a8f0df20c6c17f409f886a027a080c9bb20422b32019c0ab0046002402a803301db001c3c783890de9036e01c9018806704e401940ab8046014c362813901a202ac019c0331605034609c803312d502ae2c0805506a21b1405b80230012074404f8c6d086a202c56689bb0f76028e7939020813f04e4030803383c600e40a9402385b2160404f8b7109f6008c2ae80090066028c44086cf063203446dd9084814700cc27d87890aba432c86b829109ae1c2425884ff05063ec42648bf31c121aac0f484a6813f008c1a8805500120b2405b803387163b12011c0230516014c3c280190aba3de404f9085004604e466280530f0a00645b8850109f63de402a8fb10eb237a456540238046014c3c28019015615741a88055016e028c5b884c70066309489789b680470d4402987850032008c61290b3162e0c7a011c09f059200240298785003202ac02a855d00460a2c07686c501b503b61a880cd0596269206dc78f0dea38942f985ed0caa1c342a5409f8012001c0298785003215741a88b711ef213ec04f8de914f1027e5b885011ef22b2a00cc9710032036c07680092432027a076c0db01da0b2402c918481db2b4c06d80070836074400c835b10161eec0768b05020614445b88aff15da0bdc47a40ed922e006c57080ed1381036e02a8351016e006406d810115fe006c081cad3160a027c8f9410181b62c2c02a8351016e006400d8b05013e13245b8873915da13ec14a40db95a6074402a8351016e0d6c40587bb003227040768ae101b6040427d88f50a3e15cc98d843515da1d340dc901d07c1040656989c1014e3d9454a832901b6074402a8351016e0d6c40187e9100e1fc450e835f1c06357c13b8a59047e06a44528a7e81b70744569805506a202dc1ad880b0f7627040768ae10c6e029c0808f65152a036c0c08a5881b70064861841b05f6027e4b88ad308562c1202ac019043201544b8809f014249fc4e080a715a5027e10c87c7161604fc1a88065003225c40e88c6d10161eec0d1841b0281015602a917f254a04fc3bc810b013e01b4406862901b60c6400d81a308361f1c09f835100ca006449e8115133d036e02a917f254a027c406931b021604fc3bc87c706a2019400c835510061fa406d927f04b624f44cf89b3047e3dda06dc055013e01b4319917f254a20340d1931b021604fc3bc841b043600640508f7301b60ce449e90d5133d036e3ca8019047a43947f3820a813f042c09f87790346106c3e3835100ca086c00c81030142051406d929d013e055c1748e5882af106c5b8872111c6144c8c5913681b7) (ReplayFast.packedGroup 6 0x32240af80230b1a473c48981e100b2001c01940238022016401c80610c6e001401185db0bba4212012cd4513d9008e02a80111912057c8e7891303c20164035800700460094019c9ed033e097a012ce270015008e56386b102d100162e782a70009004600f804f0086015426180c300660184008802300a2103455d805700be0f245a284ed0049017e2c68585077e185c149828f02de05d202bd003158e2f7c6a084a5034212cc2ac405180aa130c00f804f0086004401182ed00a20a9c06c81a120062b1a028c051083600cc00882ed16f644548424051803e013c021803300220bb46a28a9f13620b245668b71167213ec8428025158e129c357817080470bb401180110066018431b8051083603e497a805700be2b446a28011153e0b247f68805112a007c4d88033009e010c2648ac7058a350400c8dab0d0e1c9408790e71595017e01980111599015e01980110abe2b32028cd4500222a7c01982c9159a2dc427d8d4500222a7c00f89b1006601840a382c9009e010c59c9085004a2b1c13584b302e203a425340239a8a004454f803300c218dc164806b01a6106405e82ed0046342c4e44023966234d408a4011803e013c0218007092600cc03081470292007c0278043000e004409e82a70d6d0046019806100aa051c0a48d450592007c02780430022001c32e841b080a008c07e81b701a900ce028805512521e5400f804f00860044261800700da42549308033069501464948007027a0a9c12f820700ed013e02a808100b63514027865d006a106c02b80510cba106c8bf80551a8a00e421a806d1a2a0b240864057809e197420d80550102016c0618f9d1a8a015c03580070706017c3ca8039086a418c55d83a50046124c083405f8cba106c01a8d4500aa01464cc87890199013e02a808100b635143b484c3000e04f48db805100be036431a85cd0072018402780f5011607142c884e712210146003813d054e46dc02a87690986400c028800907ca0bec06981a1158d014602a807f000e04f4153825f0102016c0618f9d00a210d403bc07704b5014632b865500aa01fc04080571576001c09e82a7236e1da42618061009e026c5a2907500a101fe003813d054e46dc02a8081098600e40308637009e046c028c007182e01060d081bd0205001e02a80070082130c53a801f811e1602003c01f0126028432b86552132001c0a880d9013e015455f82a700a210d47b980030536023c0b39039219a037c83181e3011a37fc62d405182a2023c0a880030126028400382a700aa2afc00f86570caa42640a880d9013e09640e3829b1726400c558830d09ae41244fc807f15d9007e0a8809301b2028484c86570caa007c00181c7086a3f9c94e925f02ce00547d88344803f054400180930142054406c90990cae19540288fe702ce007c1a2405181260284003815101b24264153825917262e7402a8abf0cae195404f843d00f6129c252829b15620c2c18684d700a241240d9808313f102860a88003014203140a881c701250286050815100aa024c82982b30296002406c809f04b20f2c06582fb245d032e84c83cd140e4b0409040a19a8a054400180a080332abc582878500310286049815105da426405c82fb013e028406c816d0cbe1dc406780cb00322aba067ce0f1a3d032e19681210c8a13248ea40a18012015431b81a9245e48b40c883210551024e0a8808f1412024c00182d91a8a027c050803502a2023c0498d45013e01544d140a180aa084484a90f7063d024e0a88003209605440498d450592027c02a80ce812705440018e730b52347c16c82ed1a8a027c05080550f2a006c98d80df03c628241d390950422330421d8093050e053406d813100aa191c12b8a0d175228744c887d11429024e0f2863e811701ac0458d1d0196347400583770126047c09282c30c8e195432b806107ee358c6c88e67116e2b1c72f813308020a9c2db819a82670af4005411f9a3a130c2c081be812734740498d1d04b6002c2da82c308de130c1bb8dc319361f7c40c8289023e25246bd873109ce3c140e290311d79047e005846f06ce358a065c03900dd002e0058e5a8127160402e400b801600247338d1d012646dc08f40938086032c04989328197032c72f40938126068a065c3d10195002e0058d1c8257029c310814481a313ec28a80d0822f0ba450d410392222b1a076c5f10d8103a62ac81ae81cf147c78f40af86a202ba072c1d10265037e00d801e819f080c44840b1808a02c205cc08f00360e12047c08f03ae0ba493f81e9032d023e17680b9067239440ce809f1a8a0b2400d808f0012064c03081db0eb21d6c04882a70445023e19c841b1ca2067400d8061011e40e205cc33902c901a60c081d500d207ca056c64320c1014e3208052811b045c0e44083a4fe02e40b181c9054e2e4c14281b90036018203bc147029210e444e80df060e2aea03ac6211212221c4ee406983a214ba01fc0690f16000c1b186a50d3a00fc04f937720ca0b641c686530e52433403a84cf083224aa03ac0b3125501a635786a514d600fe034809f003e0e12001c33905d2000c164801d86520cc419d8a0d0282264450e89f714020cbc0e1400380060ac412a81671412007401f8201010601d467d900900ee08ba041c9891c3e01de073807680eb023444587d70212))) (q (q (ReplayFast.packedGroup 6 0x14e07d8052805f00140a28059160a006c0f18055155e1e0c02f802f00c2019499380fb14fe0b2c50e80f700ce07f4034831f00fa2964029c05301e501a60c58ac280cf017c0a8406580b22c1402a8aaf005e018402f80050f06006c0a28b0b001a0b4450e806714b2026403e406188364864057402f805e01545578145000a239440587bb00be0164582801b1382028c569405f800a0bb4585805f0bc20ba450e4031814e408424880bf018200c43cf405f805e01545578145000a0b24472880911120164582801b138242bc483824d15c2296484b823f048e0aac54a4055800a017c50e806105e22c2c2f082ef00b22c143cc801b1382051456980a700aa423a030c05906922c12017c02f15a5017e02c90e9160901662ae801280af00244884055800635c2028c6210001013e8c280070251001600280868093001405a4047800a05ea022c0051431010600281f0807b00149874039800a062201bc005107d00ce00281c0805f00140d8402b800a4c8a014c005148100960028a60803f0014495400f800a2144399852d04a10026000802f003e00940168009001e00b47c48d75006633b40088029005601c46b640339aea0cdc6a74009805e007c012802d001e0fac1ef8009006e00cc1138cef0fbe1f743ec87a911061e842268039048602947468e950dae19ac23a85e90c42063a01ccea1066e372a019c03707d600241ef802f003e0094016800f007200cc01482431a4900e61f5800907be00bc012801f007200f4818802b1a4a0294691403d9a623a540c28ea080730014017801f004a00b400781271a6244a48cf838501c211bc29b8049025631a2019ceb11a523a6436b8011014a487c746402f8b76470c00f402da37e008a007c02f004a007c0168d71018e090c7568b2f1ba6003c696402f804a007c063824326110096002801f00de09c42dc800907d642646768d4f07a600bc1218d6d022611dc2d780bb1ac603646ba808901e208ac10d86d320ee358200fc01f04e200241f583e7213235ba00fc01f008a0e0c011401f803e35c46b783db07ce35a400480a51ace00942dd919f0e8633b2012c01f1ade0f9c00483db1ad202946b38d7104de33b47c485c51261007e1f583f300124ccc75980a51d1e009400f8dd107e60cdc6958011023900962dd919f0e8634aa011c023000a01141c283871efe000c2c2858703de14e466c905f03ba3f9c25181d3039244c43ab817307420242011c005157a1bcc0118043053232240088a1b046a0e147bf802520d100ae024919e80471bcc55e8022804b161c2f381aa8047426c0f5401f9aea0fcc75b4019800a180a009c0050709000600c80131d72000406c8154802737540008e85002634bc2458ab48003004c00f822d1d723754697802f03ee1f7c3e187a900463af46898001090e050c75a4023802634bc6ea801f066e3ae200fc0050032036482285b9002634bc13890ab2132038c70e401982a2004e002801900263a146ea806f0916086c01e8eb9006a16ac3ad881b0f6635ca00cc0131d0a3754245800717f23ae2009d1b71d7237540098e6711da1f643d087dd0fea1f7c3e1801109a600ec36f8c2b05ea0b4c7578e93053e343c3e7826d0469004e00891b71d7203ec0098ebd0dae045a009c011236e134c8ce8d0f08de04bc7574011a36e083a003c06f000b009400f802b00aa001c12f8005011e004c31b8fd9003224a432e841b1a8a0c6412d823f0c8e0b641948a35006a0cf40ec801100450066002801900aa0b64139402b800e007c00c8492804b001c00f801909260064003827107a5007e6a2800704be0c6412d823f153e0014164927f25020ca44d887cd06a6200c3fb8ad321e62a3200cc019000b00140a84019804a3c6c00f8025020200ac98d82c9000e023c01980390082006412f806906320ca4023804f155205ac09c404f91b207fc0a94047935623644dd4041803e009431b8fd8807313ec47a92870d5e472a019ca79159a2a7c4d8833b01a22dc2015c01f004a4c6c31b80070056106c080808f1fb2097c12d80330a920a4c03d4033800e244453c402b8cba00960128271000a001c12f8033067600aa019c007008d00ae00381990066015400f802b157e0f040d3801f01b2009421a827100560a9c003825f008210140d0818c8067001c012825f005609c432b801f080210d406c863709ae096c04e8cf30612139c275902b0982127c535402b803e18dc003836b01fe4a5a012c01f004a1e3c7d44025803e001431b802503761c3a012c007003e00240128055157e023c0028637054e03648669003082e073c03d8c15094e129412e85450cea12cc39640259252007e0038454802342cc4c781ff14150016003801f009e010c00880051b223514008805900c9008e4cb810b1462061c4fd40058022016401c9085000a007c4d880110072018431b80070276008c6e180f5029e106c6b181e1159a05f45b88a9e8047001400880591f6201540124005800a004401c801f009e010c011846f091e15042a4878906763b32011c005003e013c008803900c218dc02c8043158e421425384a51a8212cc396829c800b007c02780111912057c4d8803900c218dc02c802b00d6001c32380050cba106c01186070b1a473c48981e1153e00cc0058dc3159a2ce45b88c5d02fa3612019c0550022) (ReplayFast.packedGroup 5 0xe419d90fb005200bc0318039009e016403089a106a2239c0ab80050f0600dc5278041145609a451c82cd11ca202c3e587bb14ba10b428f803102b2048c0c14041805200bc02c800502ae0d4403089a1149e0744020880b14ba10b40734063805e01640ab800500c20192017c00f0036267c017813f000a3764525404f80b2298a01cc05914c900a602c8a4b009e00dc02882eb0052055c00d8791062611bc8318039032a03b42a3840f03c604dc04283ab01ad00a60098029009f013c527402980ce001421681d1006e014413c831d0052078c0314067862600ba032c9a11bb22972031c2f301ee01a40fe8150804b016401b8051005243a4199806314ca055c01289a1068e2972014c059147e019c0b0802900da290c0378065147501be02c8a3f006e43a4028406d801e016451f406780362672032cdd91479018e01b836100a1018601b82cf00a100de10d835d006d00d60038034806f004c007813f0032001401b8a4b14b237644cf405180b2279400789e7008a01444f1403d807a46dc8c2403d8b7246dc015803c8033016400c8aa8806f02e42c040198032006c031806b000a003c0a9802f13562a8c01b8791243203ec54f80610c0a2912030c1e3153e007c3109121219a190c030403780322a8c031806b155a44842628aa48033006c0078019005e019c4d5401980c601ac002800f005e461400c803700da2a7c03286211e9e159c7aa406d800a018c0359185155a006c4d5800f005e054c0f18a01139e478c553841b153e007c03a860520723bac18c831f148a1c4c12384e915bd018e0378005001e2a7c03280630bbe054c01780e50eea18840548aa100e245d44d580a7204218141a3852300d901c60028063153e003c017862102a61dd403780e501522a842ef80651546147400d89ab014e4084302834700db1edc3dd8a45151620bc44a888d048e0fd432783af0e8e09d42e4872280c7001454f806500de018c0078153005e0394310806d0c9a26ac44691750f76200455180eb01de14741ec81a511560b6c553406f806e0014007801b02a600bc4d58a9f00db0194310830080cf148c54f406380c6002454f40639a42019c00393270f22078c50082ed01f6410c0da815f00c5019e5008011006e00647414065885a054a013c32710bd00560048492801f003c032853b002a0cec08c4015a0ca14b41ba806706760dd48328ac7001e0b641748c1105da14b43c5853b09de1cdc01380150e0e00840b383c90032175410a87a70dae274a033d06b251e0cec14d400f8b3641949bb800f0ad2007c05982c70359019601f928080c323cc313405f9312446202ac00907c9)) (q (ReplayFast.packedGroup 4 0xc19d83290672381412d80331016200c11f87f7132618840124017801a400c8ed82132159004e3b083410022286c9038dfb009601340e8915f019227a40ad898a8023001c925400d80260044006803d0045004e147800a801b003412f401180160a3c015800fa006001c8ea8f3100be371c2d28e82801b0a34005c151000f001c174801101720b2400e81de800f001c021801303c6467c1c1858709b9001e00980110036001c120825f0652006c007825b047e0732003c01300360d240038079046a005c017800d19f2002a006c00d00b9002e20780ab046a01e40f1800b003e00c40108135005203744368104806301e405681fd012a096a017c1e301ee014c4ed401789fa004a005c017060a002c54f402991c2096a00bc0971af1002e008806b0fa602bc0054011802600a43b6803500b6086c0148017008e078c017835d0022464c10d82170b1e160c772800f0582091c46a82990d6611bc00680b6805300d400b825f063207ec017814702920b2410d835d0032004403581b713de49fc61c90030052087436b8280805f005c12d402984521f94013c3531c0a012200bc21b000e005a012c99b008a0cf42168f1e800b00dc0288027000a009419282e2800b0014522402780b200dc0288005148e009c0124005806e014401782e900c6) (ReplayFast.packedGroup 3 0x2c00085af000a0034003800304be0a6c06c827d002600ec08881f90fbe1f0c40c80091466122c6558f30801307bc0168177016204b2001c0010b5e00141648011000e0c64001833b05260ca419c83311eba096c00c81f9047e009c3eb87dd1006042444187f7001200f400b801500aa015c6308c170ad20adc0394009801a001c4c4827d001e19b400489b10026454424686928027001c0f3400580220b9400c82ed05b200042d7804505920034003801b04be096414d803f047e00cc4729027100e200c00287f1253a065c19a80131a3d006e00882e50032000402282c90632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28276 : (runProg 6 (evenMask 217) (s28276,get4 s28276 0) p28276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h44 h74 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,(R (R Z5258 u36 36) u100 100),Z948,Z948⟩,⟨Z2004,Z6244,Z2004,Z2004⟩,⟨(R Z2697 u100 100),(R (R Z7161 u74 74) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z3817,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u90 Z1264 90),(R Z5618 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2146,Z6568,Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4538,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1471,(R (R Z5783 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2351,(R Z6737 u74 74),Z2351,Z2351⟩,⟨(R u63 Z3137 63),Z7672,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z691,Z4891,Z691,Z691⟩,⟨Z1737,Z5968,Z1737,Z1737⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6978,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z974 18),(R Z5278 u102 102),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2034,(R (R Z6362 u24 24) u88 88),Z2034,Z2034⟩,⟨Z2767,Z7333,Z2767,Z2767⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1343,(R (R Z5709 u36 36) u100 100),Z1343,Z1343⟩,⟨(R (R Z2184 u74 74) u108 108),Z6604,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3002,(R (R Z7545 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4582 u36 36) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1516,(R Z5802 u102 102),Z1516,Z1516⟩,⟨Z2367,(R (R Z6796 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3197,Z7750,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z5098,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,Z6015,Z1809,Z1809⟩,⟨Z2541,Z7009,Z2541,Z2541⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5451,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6398 u24 24) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z7437,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4006,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨Z2241,Z6652,Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z7599,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4764,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5823,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2396 u102 102),Z6862,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3232 63),Z7807,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5156 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,Z6075,Z1912,Z1912⟩,⟨(R u49 Z2595 49),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z5503,Z1129,Z1129⟩,⟨Z2116,Z6519,Z2116,Z2116⟩,⟨(R Z2910 u88 88),(R (R Z7505 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z353,Z4242,Z353,Z353⟩,⟨(R u76 Z1430 76),(R (R Z5767 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,(R Z6703 u118 118),Z2326,Z2326⟩,⟨Z3093,Z7627,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z5858,Z1655,Z1655⟩,⟨(R u44 Z2466 44),(R (R Z6918 u24 24) u88 88),(R u44 Z2466 44),(R u44 Z2466 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5189,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1935,(R Z6131 u74 74),Z1935,Z1935⟩,⟨Z2665,(R Z7125 u74 74),Z2665,Z2665⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,Z5265,Z952,Z952⟩,⟨Z2010,Z6264,Z2010,Z2010⟩,⟨(R u49 Z2706 49),(R (R Z7172 u74 74) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1271 90),Z5639,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2150 44),Z6578,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2968,(R (R Z7531 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1482,(R (R Z5787 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2355,(R Z6741 u74 74),Z2355,Z2355⟩,⟨(R u127 Z3153 127),(R Z7683 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,Z4901,Z705,Z705⟩,⟨(R (R Z1761 u100 100) u102 102),Z5978,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),Z6984,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z995 u24 24),Z5287,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2044,(R (R Z6368 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2806,Z7350,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u22 22),Z3875,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1356,(R (R Z5713 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2189,Z6620,Z2189,Z2189⟩,⟨(R u90 Z3007 90),(R (R (R Z7550 u24 24) u88 88) u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4606 u102 102),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5806 u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2371,(R (R Z6800 u24 24) u88 88),Z2371,Z2371⟩,⟨Z3209,Z7763,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5128 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),(R Z6022 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7015,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨(R u86 Z1052 86),Z5462,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨Z2871,(R (R Z7490 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z318 15),Z4046,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1394,Z1394⟩,⟨(R u44 Z2254 44),Z6663,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3057 127),Z7605,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4776,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5827,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2400 u102 102),Z6882,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3239 63),Z7820,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5161 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),Z6091,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2610 49),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3455⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1155,(R (R Z5598 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2133,Z6540,Z2133,Z2133⟩,⟨(R u49 Z2917 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4430 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5771 u36 36) u100 100),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2330,(R Z6712 u118 118),Z2330,Z2330⟩,⟨Z3112,Z7645,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4863 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5862,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2495,(R (R Z6951 u24 24) u88 88),Z2495,Z2495⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z794 79),Z5235,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1939,(R Z6139 u74 74),Z1939,Z1939⟩,⟨(R Z2672 u36 36),(R (R Z7135 u74 74) u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R (R Z5270 u36 36) u100 100),Z964,Z964⟩,⟨Z2024,Z6284,Z2024,Z2024⟩,⟨(R u113 Z2739 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1321 90),(R (R Z5669 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2154,Z6589,Z2154,Z2154⟩,⟨(R Z2989 u26 26),(R (R Z7536 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4564 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z5791 u102 102),Z1495,Z1495⟩,⟨Z2359,(R Z6747 u74 74),Z2359,Z2359⟩,⟨(R u127 Z3164 127),(R Z7710 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,(R (R Z5063 u36 36) u100 100),Z712,Z712⟩,⟨Z1782,Z5996,Z1782,Z1782⟩,⟨(R u113 Z2532 113),Z6994,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3690,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1016,Z5309,Z1016,Z1016⟩,⟨(R Z2051 u36 36),(R (R Z6375 u24 24) u88 88),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z2826 63),Z7396,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3881,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1367,(R Z5717 u102 102),Z1367,Z1367⟩,⟨(R u44 Z2198 44),Z6628,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u90 Z3011 90),(R (R Z7556 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z512,Z4646,Z512,Z512⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5812 u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2380,(R (R Z6805 u24 24) u88 88),Z2380,Z2380⟩,⟨Z3219,(R Z7768 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R Z6031 u74 74),Z1873,Z1873⟩,⟨(R u49 Z2549 49),(R Z7025 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R (R Z5467 u36 36) u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2104,Z6438,Z2104,Z2104⟩,⟨(R Z2884 u24 24),(R (R Z7495 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4202,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1412,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1412,Z1412⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6670,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3068,Z7611,Z3068,Z3068⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4801,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1606,Z5840,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6888 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7831,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z5174,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1927,(R (R (R Z6114 u24 24) u74 74) u88 88),Z1927,Z1927⟩,⟨(R u113 Z2624 113),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3793,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1179 u88 88),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2137 44),Z6548,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2932 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4476 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u76 Z1439 76),(R (R Z5775 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,Z6723,Z2342,Z2342⟩,⟨(R Z3120 u108 108),Z7652,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4867 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5890,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2503 u108 108),(R (R Z6956 u24 24) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3264⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),Z5244,(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1943,(R Z6155 u74 74),Z1943,Z1943⟩,⟨Z2682,(R Z7146 u74 74),Z2682,Z2682⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5274 u36 36) u100 100),Z969,Z969⟩,⟨Z2029,Z6311,Z2029,Z2029⟩,⟨(R Z2750 u118 118),(R (R Z7316 u24 24) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),(R Z5678 u102 102),(R u90 (R (R Z1338 u74 74) u82 82) 90),(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,⟨Z2168,(R Z6595 u118 118),Z2168,Z2168⟩,⟨(R u90 Z2995 90),(R (R Z7540 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4574 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z5797 u102 102),Z1500,Z1500⟩,⟨Z2363,Z6790,Z2363,Z2363⟩,⟨Z3177,Z7742,Z3177,Z3177⟩⟩,⟨⟨(R Z719 u74 74),Z5071,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1788 u36 36),Z6006,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2536 113),(R Z6999 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1020 u82 82),Z5439,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2066,(R (R Z6388 u24 24) u88 88),Z2066,Z2066⟩,⟨(R u127 Z2841 127),(R (R Z7407 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3978,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1376,(R Z5723 u102 102),Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z6643,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z7564 u24 24) u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4710,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5817,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2387,Z6836,Z2387,Z2387⟩,⟨Z3226,Z7795,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5152 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,Z6064,Z1894,Z1894⟩,⟨(R u113 Z2570 113),Z7035,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5472 u36 36) u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2109,Z6456,Z2109,Z2109⟩,⟨(R Z2906 u118 118),(R (R Z7501 u24 24) u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4218 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5763 u36 36) u100 100),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2304,Z6692,Z2304,Z2304⟩,⟨Z3086,Z7617,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4839 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1630 u24 24),Z5853,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6893 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7852 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5179,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,(R Z6119 u74 74),Z1931,Z1931⟩,⟨(R u113 Z2635 113),(R Z7104 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3799,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5613 u36 36) u100 100),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2141,Z6560,Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,(R (R Z4514 u36 36) u100 100),Z390,Z390⟩,⟨Z1464,(R (R Z5779 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2347,Z6730,Z2347,Z2347⟩,⟨Z3124,Z7664,Z3124,Z3124⟩⟩,⟨⟨Z678,(R Z4874 u102 102),Z678,Z678⟩,⟨(R Z1733 u36 36),(R Z5947 u118 118),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2511 49),Z6972,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z5249 u102 102),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1978,(R (R Z6162 u74 74) u118 118),Z1978,Z1978⟩,⟨Z2691,(R Z7155 u74 74),Z2691,Z2691⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,(R Z5259 u102 102),Z949,Z949⟩,⟨Z2006,Z6255,Z2006,Z2006⟩,⟨(R Z2698 u100 100),(R Z7167 u74 74),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R u90 Z1265 90),(R Z5623 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2147 44),Z6571,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2958 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4542,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1478,(R (R Z5784 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2352,(R Z6738 u74 74),Z2352,Z2352⟩,⟨(R u63 Z3140 63),Z7675,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z693,Z4892,Z693,Z693⟩,⟨Z1758,Z5970,Z1758,Z1758⟩,⟨(R u113 Z2525 113),Z6979,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z984 18),(R Z5281 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2038,(R (R Z6363 u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z2775 u22 22),Z7340,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨Z1344,(R (R Z5710 u36 36) u100 100),Z1344,Z1344⟩,⟨(R (R Z2185 u74 74) u108 108),Z6607,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3003,(R (R Z7546 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z466,(R (R Z4584 u36 36) u100 100),Z466,Z466⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5803 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2368,(R (R Z6797 u24 24) u88 88),Z2368,Z2368⟩,⟨Z3198,(R Z7752 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),Z5116,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1810,Z6017,Z1810,Z1810⟩,⟨(R u49 Z2542 49),Z7010,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5453,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2080 u102 102),(R (R Z6399 u24 24) u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2852 127),Z7458,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,Z5747,Z1390,Z1390⟩,⟨(R u44 Z2243 44),Z6659,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3050 127),Z7601,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4765,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5824,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2397,Z6865,Z2397,Z2397⟩,⟨(R u63 Z3234 63),(R Z7813 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5158 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),Z6079,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2596 49),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,Z5504,Z1141,Z1141⟩,⟨Z2121,Z6535,Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7508 u24 24) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨(R u90 Z1431 90),(R (R Z5768 u36 36) u100 100),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2327,(R Z6704 u118 118),Z2327,Z2327⟩,⟨Z3099,Z7629,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4860 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z5859,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u44 Z2467 44),(R (R Z6947 u24 24) u88 88),(R u44 Z2467 44),(R u44 Z2467 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5213 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1936,(R Z6132 u74 74),Z1936,Z1936⟩,⟨(R Z2668 u36 36),(R Z7131 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z5267,Z960,Z960⟩,⟨Z2015,Z6272,Z2015,Z2015⟩,⟨(R u49 Z2707 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R (R Z5653 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u44 Z2151 44),Z6579,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2977,(R (R Z7532 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z406,(R (R Z4558 u36 36) u100 100),Z406,Z406⟩,⟨Z1490,(R (R Z5788 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2356,(R Z6744 u74 74),Z2356,Z2356⟩,⟨(R u127 Z3154 127),Z7686,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,Z5060,Z706,Z706⟩,⟨(R Z1762 u100 100),Z5991,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2529 113),(R Z6990 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨Z1004,Z5288,Z1004,Z1004⟩,⟨Z2045,(R (R Z6370 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u63 Z2814 63),Z7359,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3878,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1362,(R (R Z5714 u36 36) u100 100),Z1362,Z1362⟩,⟨(R u44 Z2191 44),(R Z6622 u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3008,(R (R Z7551 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4630,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1532 90),(R Z5807 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2375,(R (R Z6802 u24 24) u88 88),Z2375,Z2375⟩,⟨Z3210,(R Z7764 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5138 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1815 u100 100),(R Z6023 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2546 49),Z7018,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3730,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2084,Z6416,Z2084,Z2084⟩,⟨(R Z2881 u24 24),(R (R Z7491 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4122,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1399,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1399,Z1399⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6664,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3061 127),Z7606,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4780,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5833,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,(R Z6883 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3241 63),Z7827,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5164 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z6092,Z1923,Z1923⟩,⟨(R u113 Z2621 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1167,(R Z5599 u102 102),Z1167,Z1167⟩,⟨Z2134,Z6543,Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z376 u24 24),Z4438,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1435 90),(R (R Z5772 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2338,(R Z6713 u74 74),Z2338,Z2338⟩,⟨Z3115,Z7646,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4864 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5864,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2496,(R (R Z6952 u24 24) u88 88),Z2496,Z2496⟩,(R u127 Z3260 127)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5237 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1940,(R Z6143 u74 74),Z1940,Z1940⟩,⟨(R Z2673 u36 36),(R Z7142 u74 74),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z965,(R (R Z5271 u36 36) u100 100),Z965,Z965⟩,⟨Z2025,(R Z6287 u118 118),Z2025,Z2025⟩,⟨(R u113 Z2743 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1327 90),(R (R Z5670 u36 36) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2155,Z6591,Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R (R (R Z7537 u24 24) u88 88) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4566 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,(R Z5793 u102 102),Z1496,Z1496⟩,⟨Z2360,(R (R Z6765 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z7733,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,(R Z5064 u102 102),Z713,Z713⟩,⟨Z1785,Z5998,Z1785,Z1785⟩,⟨(R u113 Z2533 113),Z6995,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5310,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2053 u36 36),(R (R Z6378 u24 24) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2834 127),(R (R Z7401 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,⟨Z1369,(R Z5718 u102 102),Z1369,Z1369⟩,⟨Z2229,Z6631,Z2229,Z2229⟩,⟨Z3012,(R (R Z7561 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),Z4668,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1538 90),(R Z5813 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2381,Z6810,Z2381,Z2381⟩,⟨Z3222,(R Z7774 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5149 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1874,Z6040,Z1874,Z1874⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7031,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3742,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1075,(R (R Z5469 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2105,Z6440,Z2105,Z2105⟩,⟨(R Z2885 u24 24),(R (R Z7497 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z4210,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5760 u36 36) u100 100) u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,⟨Z3071,Z7612,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4803 u36 36) u100 100),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1627 u24 24),Z5841,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6890 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7841,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5176,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1928,(R (R (R Z6115 u24 24) u74 74) u88 88),Z1928,Z1928⟩,⟨(R u113 Z2632 113),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3464⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3794,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1180 u88 88),(R (R Z5609 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2138 44),Z6555,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2940 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z380,Z4482,Z380,Z380⟩,⟨(R u76 Z1440 76),(R (R Z5776 u36 36) u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2343,Z6727,Z2343,Z2343⟩,⟨(R Z3121 u108 108),Z7654,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4869 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5914,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2504,(R (R (R Z6957 u24 24) u88 88) u118 118),Z2504,Z2504⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),Z5246,(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z1944,(R Z6158 u74 74),Z1944,Z1944⟩,⟨Z2684,(R (R Z7150 u74 74) u118 118),Z2684,Z2684⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5275 u36 36) u100 100),Z970,Z970⟩,⟨Z2030,(R (R Z6350 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2755,(R (R Z7317 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),Z5691,(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨Z2170,Z6598,Z2170,Z2170⟩,⟨Z2997,(R (R Z7542 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4576 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R Z5798 u102 102),Z1503,Z1503⟩,⟨Z2364,(R (R Z6793 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3194,Z7744,Z3194,Z3194⟩⟩,⟨⟨(R Z720 u74 74),Z5072,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1789 u36 36),Z6007,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2537 113),Z7000,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3699,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1021 u88 88),Z5443,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2076,(R (R Z6390 u24 24) u88 88),Z2076,Z2076⟩,⟨(R u127 Z2846 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3982,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1381,Z5726,Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z6644,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4757,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5818,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2390,(R Z6854 u118 118),Z2390,Z2390⟩,⟨(R Z3227 u118 118),Z7799,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5153 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,Z6067,Z1896,Z1896⟩,⟨(R u113 Z2575 113),(R Z7036 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5474 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2110,Z6472,Z2110,Z2110⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7502 u24 24) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4219 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1424 90),(R (R Z5764 u36 36) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2318,(R Z6694 u118 118),Z2318,Z2318⟩,⟨(R u44 Z3087 44),Z7619,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4849 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),Z5854,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6898 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z787 79),Z5180,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1932,(R Z6123 u74 74),Z1932,Z1932⟩,⟨(R u113 Z2636 113),(R Z7108 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3810,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5614 u36 36) u100 100),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2143,(R Z6563 u118 118),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z392,(R (R Z4515 u36 36) u100 100),Z392,Z392⟩,⟨Z1465,(R (R Z5780 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2348,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R Z7665 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,Z4883,Z688,Z688⟩,⟨(R Z1734 u36 36),Z5954,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2514 49),Z6974,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z917,Z5254,Z917,Z917⟩,⟨Z1983,(R (R Z6163 u74 74) u118 118),Z1983,Z1983⟩,⟨(R Z2694 u100 100),(R (R Z7156 u74 74) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,Z5260,Z950,Z950⟩,⟨Z2007,Z6256,Z2007,Z2007⟩,⟨(R Z2699 u100 100),(R (R Z7170 u74 74) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1267 90),Z5626,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2148 44),Z6575,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2961,(R (R (R Z7529 u24 24) u88 88) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z403 u88 88),Z4546,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1479,(R (R Z5785 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2353,(R Z6739 u74 74),Z2353,Z2353⟩,⟨(R u127 Z3151 127),(R Z7676 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,Z4893,Z694,Z694⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5974 u24 24) u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),(R Z6980 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z985 18),(R Z5283 u102 102),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2039,(R (R Z6364 u24 24) u88 88),Z2039,Z2039⟩,⟨(R Z2776 u22 22),Z7344,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z256,Z3873,Z256,Z256⟩,⟨Z1349,(R (R Z5711 u36 36) u100 100),Z1349,Z1349⟩,⟨(R (R Z2186 u74 74) u108 108),Z6615,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u90 Z3004 90),(R (R Z7548 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4588 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1527 90),(R Z5804 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2369,(R (R Z6798 u24 24) u88 88),Z2369,Z2369⟩,⟨Z3200,Z7755,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5117 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),Z6018,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2543 49),Z7012,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u17 17),(R (R Z5454 u36 36) u100 100),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2081 u100 100),Z6411,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,Z7476,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z4034,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1392,Z1392⟩,⟨(R u44 Z2245 44),Z6660,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3051 127),Z7602,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4774 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5825,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u102 102),Z6868,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7815 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5159 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),Z6087,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2597 49),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5505,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2130,Z6536,Z2130,Z2130⟩,⟨Z2912,(R (R Z7509 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z357,(R (R Z4330 u36 36) u100 100),Z357,Z357⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5769 u36 36) u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2328,Z6706,Z2328,Z2328⟩,⟨Z3106,Z7631,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4861 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),Z5860,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2478,(R (R Z6949 u24 24) u88 88),Z2478,Z2478⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z792 79),Z5218,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1937,(R Z6134 u74 74),Z1937,Z1937⟩,⟨(R Z2670 u36 36),(R Z7133 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R (R Z5268 u36 36) u100 100) u102 102),Z961,Z961⟩,⟨Z2016,Z6279,Z2016,Z2016⟩,⟨(R u49 Z2719 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1315 90),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2152 44),Z6580,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,(R (R Z7533 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4560 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1491,(R Z5789 u102 102),Z1491,Z1491⟩,⟨Z2357,(R Z6745 u74 74),Z2357,Z2357⟩,⟨(R u127 Z3162 127),Z7689,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,Z5061,Z707,Z707⟩,⟨(R Z1763 u102 102),Z5994,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2530 113),Z6992,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z5291,Z1005,Z1005⟩,⟨Z2046,(R (R Z6371 u24 24) u88 88),Z2046,Z2046⟩,⟨(R u63 Z2815 63),Z7379,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨Z1363,(R (R Z5715 u36 36) u100 100),Z1363,Z1363⟩,⟨(R u44 Z2193 44),(R Z6623 u118 118),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z3009 90),(R (R Z7554 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4634,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1533 90),(R Z5809 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2377,(R (R Z6803 u24 24) u88 88),Z2377,Z2377⟩,⟨Z3213,(R Z7766 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z741 15),Z5144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z6026,Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z7020 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3732,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1057 86),(R (R Z5465 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2086,Z6428,Z2086,Z2086⟩,⟨(R Z2882 u24 24),(R (R Z7493 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4152 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1401,Z1401⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z6666 u118 118),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3062 127),Z7608,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4781,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5835,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6886 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7828 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z761 15),Z5166,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1925,(R Z6095 u118 118),Z1925,Z1925⟩,⟨(R u113 Z2622 113),(R (R (R Z7088 u24 24) u74 74) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3771,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1176 u88 88),Z5601,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z6546,Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z377 u24 24),Z4454,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5773 u36 36) u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2339,(R (R Z6717 u24 24) u88 88),Z2339,Z2339⟩,⟨(R Z3118 u108 108),Z7649,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4865 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5865,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2501 u108 108),(R (R Z6953 u24 24) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5238 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,(R Z6147 u74 74),Z1941,Z1941⟩,⟨Z2678,(R (R Z7143 u74 74) u118 118),Z2678,Z2678⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R Z5272 u36 36) u100 100),Z966,Z966⟩,⟨Z2027,Z6292,Z2027,Z2027⟩,⟨(R u113 Z2744 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),(R (R Z5671 u36 36) u100 100),(R u90 (R (R Z1335 u74 74) u82 82) 90),(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,⟨Z2156,Z6592,Z2156,Z2156⟩,⟨(R Z2991 u26 26),(R (R Z7538 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4568 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R Z5794 u102 102),Z1497,Z1497⟩,⟨Z2361,Z6768,Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z7739 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,Z5065,Z717,Z717⟩,⟨(R Z1786 u36 36),Z5999,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2534 113),Z6997,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5312,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2064,(R (R Z6386 u24 24) u88 88),Z2064,Z2064⟩,⟨(R u127 Z2837 127),(R (R Z7403 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3885,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1370,(R Z5719 u102 102),Z1370,Z1370⟩,⟨Z2230,Z6632,Z2230,Z2230⟩,⟨Z3018,(R (R (R Z7562 u24 24) u88 88) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4678,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 Z1539 90),(R Z5814 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2384,Z6812,Z2384,Z2384⟩,⟨(R Z3224 u118 118),Z7784,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5150 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1892,(R (R Z6046 u24 24) u88 88),Z1892,Z1892⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7032 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),(R (R Z5470 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2107,Z6454,Z2107,Z2107⟩,⟨Z2891,(R (R Z7498 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4214 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5761 u36 36) u100 100),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2300,Z6690,Z2300,Z2300⟩,⟨(R u44 Z3083 44),Z7614,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4809,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R Z1628 u24 24),Z5842,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6891 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7849 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),Z5177,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1929,(R (R (R Z6116 u24 24) u74 74) u88 88),Z1929,Z1929⟩,⟨(R u113 Z2633 113),(R (R (R (R Z7093 u24 24) u74 74) u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3795,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1181,(R (R Z5610 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u44 Z2139 44),Z6558,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2943 113),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z383,Z4498,Z383,Z383⟩,⟨Z1447,(R (R Z5777 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2344,Z6728,Z2344,Z2344⟩,⟨(R Z3122 u108 108),Z7660,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z669,(R Z4872 u102 102),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5915,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2505 u108 108),(R (R Z6958 u24 24) u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5247,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1948,(R Z6159 u74 74),Z1948,Z1948⟩,⟨Z2686,(R Z7151 u74 74),Z2686,Z2686⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z972 18),(R (R Z5276 u36 36) u100 100),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2032,(R (R Z6354 u24 24) u88 88),Z2032,Z2032⟩,⟨Z2756,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),Z5694,(R u90 (R (R Z1340 u74 74) u82 82) 90),(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,⟨Z2179,Z6600,Z2179,Z2179⟩,⟨(R u90 Z2998 90),(R (R Z7543 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4578 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R Z5799 u102 102),Z1504,Z1504⟩,⟨Z2365,(R (R Z6794 u24 24) u88 88),Z2365,Z2365⟩,⟨Z3195,(R Z7746 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R Z722 u74 74),Z5090,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1791,Z6008,Z1791,Z1791⟩,⟨(R u113 Z2538 113),Z7001,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5445 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6391 u24 24) u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3998,Z300,Z300⟩,⟨Z1382,Z5736,Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z6647 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7566 u24 24) u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4758 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1545 90),Z5819,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2393,Z6855,Z2393,Z2393⟩,⟨(R Z3228 u118 118),(R Z7801 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5154 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,Z6071,Z1897,Z1897⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z7054 u24 24) u74 74) u88 88),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5477 u102 102),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2112,(R Z6486 u118 118),Z2112,Z2112⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7503 u24 24) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4234,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1426 76),(R (R Z5765 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2319,(R Z6695 u118 118),Z2319,Z2319⟩,⟨(R u44 Z3088 44),Z7620,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4850 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1653 u88 88),Z5856,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2454,(R (R Z6899 u74 74) u118 118),Z2454,Z2454⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z788 79),Z5183,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1933,(R Z6127 u74 74),Z1933,Z1933⟩,⟨Z2645,(R Z7112 u74 74),Z2645,Z2645⟩,Z3493⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3811,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5615 u36 36) u100 100),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2144,(R Z6564 u118 118),Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z394,(R (R Z4516 u36 36) u100 100),Z394,Z394⟩,⟨Z1468,(R (R Z5781 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2349,(R Z6735 u74 74),Z2349,Z2349⟩,⟨(R u63 Z3128 63),Z7666,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4889,Z689,Z689⟩,⟨(R Z1735 u36 36),Z5955,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2515 49),Z6975,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z922,Z5256,Z922,Z922⟩,⟨Z1989,(R Z6168 u74 74),Z1989,Z1989⟩,⟨Z2695,(R Z7157 u74 74),Z2695,Z2695⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z951,Z5261,Z951,Z951⟩,⟨Z2009,Z6260,Z2009,Z2009⟩,⟨Z2700,(R Z7171 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1268 90),Z5636,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2149 44),Z6576,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2965,(R (R Z7530 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1481,(R (R Z5786 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2354,(R Z6740 u74 74),Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z7682,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4899,Z695,Z695⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5975 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2527 113),Z6982,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z986 18),(R Z5284 u102 102),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2040,(R (R Z6366 u24 24) u88 88),Z2040,Z2040⟩,⟨(R Z2778 u22 22),Z7346,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨Z1355,(R (R Z5712 u36 36) u100 100),Z1355,Z1355⟩,⟨(R (R Z2188 u74 74) u108 108),Z6619,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u90 Z3006 90),(R (R Z7549 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4595 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u86 Z1528 86),(R Z5805 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2370,(R (R Z6799 u24 24) u88 88),Z2370,Z2370⟩,⟨Z3201,(R Z7757 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),Z5125,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1813 u100 100),Z6019,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2544 49),(R Z7014 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3726,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u86 Z1051 86),Z5460,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6412,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2859,(R (R Z7489 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z4038,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1393,Z1393⟩,⟨(R u44 Z2248 44),Z6662,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3056 127),Z7604,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4775 u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5826,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u102 102),Z6871,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3238 63),(R Z7817 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5160 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),Z6089,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2598 49),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R (R Z5588 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2131,Z6539,Z2131,Z2131⟩,⟨(R u49 Z2914 49),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z366,Z4355,Z366,Z366⟩,⟨(R u90 Z1433 90),(R (R Z5770 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2329,Z6708,Z2329,Z2329⟩,⟨Z3108,Z7644,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4862 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5861,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2494,(R (R Z6950 u24 24) u88 88),Z2494,Z2494⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z793 79),Z5221,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1938,(R Z6135 u74 74),Z1938,Z1938⟩,⟨(R Z2671 u36 36),(R Z7134 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3620,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z962,(R (R Z5269 u36 36) u100 100),Z962,Z962⟩,⟨Z2022,Z6280,Z2022,Z2022⟩,⟨(R u113 Z2738 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1318 90),(R (R Z5668 u36 36) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2153,Z6587,Z2153,Z2153⟩,⟨(R Z2988 u26 26),(R (R Z7535 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4562 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1494,(R Z5790 u102 102),Z1494,Z1494⟩,⟨Z2358,(R (R Z6746 u74 74) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z7695 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,Z5062,Z711,Z711⟩,⟨Z1765,Z5995,Z1765,Z1765⟩,⟨(R u113 Z2531 113),Z6993,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,Z5296,Z1006,Z1006⟩,⟨Z2050,(R (R Z6373 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u63 Z2824 63),Z7385,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3880,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1366,(R (R Z5716 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u44 Z2197 44),(R Z6624 u118 118),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3010 90),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4638,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u86 Z1535 86),(R Z5810 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2378,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2378,Z2378⟩,⟨Z3215,Z7767,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z742 79),Z5146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7024,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R (R Z5466 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2096,Z6434,Z2096,Z2096⟩,⟨(R Z2883 u24 24),(R (R Z7494 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z4158,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1403,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1403,Z1403⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6667 u118 118),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 Z3063 127),Z7609,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4783,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5839,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7830 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z762 15),Z5173,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1926,(R Z6096 u118 118),Z1926,Z1926⟩,⟨(R u113 Z2623 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3774,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1177 u88 88),Z5606,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,Z6547,Z2136,Z2136⟩,⟨(R u49 Z2926 49),(R (R Z7515 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z378 u24 24),Z4458,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u76 Z1437 76),(R (R Z5774 u36 36) u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2341,Z6722,Z2341,Z2341⟩,⟨Z3119,(R Z7650 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4866 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5869,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2502 u108 108),(R (R Z6955 u24 24) u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5240,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,(R Z6154 u74 74),Z1942,Z1942⟩,⟨Z2680,(R Z7144 u74 74),Z2680,Z2680⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,(R (R Z5273 u36 36) u100 100),Z967,Z967⟩,⟨Z2028,(R (R Z6294 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u113 Z2745 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 (R Z1337 u74 74) 90),(R Z5673 u102 102),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨Z2167,(R Z6594 u118 118),Z2167,Z2167⟩,⟨Z2992,(R (R Z7539 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4572 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R Z5796 u102 102),Z1499,Z1499⟩,⟨Z2362,(R (R Z6779 u24 24) u88 88),Z2362,Z2362⟩,⟨Z3175,Z7741,Z3175,Z3175⟩⟩,⟨⟨(R Z718 u74 74),Z5069,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1787 u36 36),Z6003,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2535 113),Z6998,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3696,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5433 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2065,(R (R Z6387 u24 24) u88 88),Z2065,Z2065⟩,⟨(R u127 Z2840 127),(R (R Z7404 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3886,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1375,(R Z5722 u102 102),Z1375,Z1375⟩,⟨Z2235,Z6639,Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4680,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1542,(R Z5816 u102 102),Z1542,Z1542⟩,⟨Z2386,Z6814,Z2386,Z2386⟩,⟨(R Z3225 u118 118),Z7791,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5151 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,Z6063,Z1893,Z1893⟩,⟨(R u113 Z2569 113),(R Z7034 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5471 u36 36) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2108,Z6455,Z2108,Z2108⟩,⟨Z2902,(R (R Z7500 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4216 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1422 90),(R (R Z5762 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2303,Z6691,Z2303,Z2303⟩,⟨(R u44 Z3085 44),Z7615,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z618,(R (R Z4828 u36 36) u100 100),Z618,Z618⟩,⟨Z1629,Z5843,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6892 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7850,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5178,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1930,(R Z6118 u74 74),Z1930,Z1930⟩,⟨(R u113 Z2634 113),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3797,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1235,(R (R Z5611 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u44 Z2140 44),Z6559,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2946 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z386,Z4502,Z386,Z386⟩,⟨Z1452,(R (R Z5778 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2345,(R Z6729 u118 118),Z2345,Z2345⟩,⟨(R Z3123 u108 108),Z7661,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z671,(R Z4873 u102 102),Z671,Z671⟩,⟨Z1712,Z5939,Z1712,Z1712⟩,⟨(R u49 Z2509 49),Z6968,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R Z5248 u36 36) u100 100),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z1977,(R Z6160 u74 74),Z1977,Z1977⟩,⟨Z2688,(R Z7154 u74 74),Z2688,Z2688⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z973 18),(R Z5277 u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2033,(R (R Z6358 u24 24) u88 88),Z2033,Z2033⟩,⟨Z2761,(R (R Z7319 u24 24) u88 88),Z2761,Z2761⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨Z1341,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z6603,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3001 90),(R (R (R Z7544 u24 24) u88 88) u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4580 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R Z5801 u102 102),Z1510,Z1510⟩,⟨Z2366,(R (R Z6795 u24 24) u88 88),Z2366,Z2366⟩,⟨Z3196,Z7747,Z3196,Z3196⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z5092 u36 36) u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1808,Z6014,Z1808,Z1808⟩,⟨(R u113 Z2540 113),(R Z7007 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3703,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,Z5450,Z1023,Z1023⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z6395 u24 24) u88 88) u118 118),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7410 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4002,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1388,Z5739,Z1388,Z1388⟩,⟨(R Z2240 u108 108),(R Z6648 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),Z7581,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4762,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1546 86),Z5822,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2395 u102 102),Z6860,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3229 u118 118),(R Z7806 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5155 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z6072,Z1911,Z1911⟩,⟨Z2594,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2594,Z2594⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5479 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2113,Z6495,Z2113,Z2113⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7504 u24 24) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z349,Z4238,Z349,Z349⟩,⟨(R u76 Z1428 76),(R (R Z5766 u36 36) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2321,Z6700,Z2321,Z2321⟩,⟨(R u44 Z3091 44),Z7622,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z630 15),Z4855,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1654 u88 88),Z5857,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u44 Z2465 44),(R Z6900 u74 74),(R u44 Z2465 44),(R u44 Z2465 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5186,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1934,(R Z6130 u74 74),Z1934,Z1934⟩,⟨Z2647,(R Z7115 u74 74),Z2647,Z2647⟩,Z3495⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3813,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u90 Z1262 90),(R (R Z5616 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2145,Z6566,Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z397,Z4522,Z397,Z397⟩,⟨Z1470,(R (R Z5782 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2350,(R Z6736 u74 74),Z2350,Z2350⟩,⟨(R u63 Z3136 63),(R Z7671 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z690,Z4890,Z690,Z690⟩,⟨(R Z1736 u36 36),(R Z5959 u74 74),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2518 49),Z6976,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z941 u17 17),Z5257,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1990,(R (R Z6238 u24 24) u88 88),Z1990,Z1990⟩,⟨(R Z2696 u100 100),(R Z7159 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28276 ok28276)
