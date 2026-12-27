import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440913) (lf 882803393432010772) (lf 57349)) (node (lf 221199) (lf 16107044931) (lf 221199) (lf 221199)) (node (lf 99740291233317385855918146) (lf 100062001201206) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 1004418178241675324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3522875) (lf 8560136017098110894116) (lf 11476770955)) (node (lf 15503646887) (lf 138551552344160) (lf 15503646887) (lf 15503646887)) (node (lf 6510223377) (lf 105013292728328) (lf 6510223377) (lf 6510223377)) (node (lf 1085498367919587536) (lf 1062972121565462608) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114359947894924) (lf 3342691) (lf 1098987168514752560) (lf 114359947894924)) (node (lf 12685041813) (lf 8043600154838469885976) (lf 12685041813) (lf 12685041813)) (node (lf 104575551798932480008470554) (lf 1044912086343999500) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 1098971775351734280) (lf 2039929) (lf 2039929))) (node (node (lf 31338296188937) (lf 878287699444989976) (lf 8707755018878469062716) (lf 31338296188937)) (node (lf 12685107357) (lf 136351119769646) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 122606687027238) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 76969572433932) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1204363) (lf 3490077) (lf 7674692292762348781588) (lf 1204363)) (node (lf 1826967) (lf 1080971124630487086) (lf 1826967) (lf 1826967)) (node (lf 59929625469003) (lf 981890277923455040) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 115461875818578) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887797112474236461066) (lf 3375433) (lf 9002956954059747770404) (lf 9887797112474236461066)) (node (lf 129205167055019) (lf 102264245534736) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668770955282) (lf 13154902024) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 1099000919389798492) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 3277173) (lf 1099008059235991600) (lf 14161436819)) (node (lf 65424767508531) (lf 9298140881439586730008) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 1004406080929234964) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 1044938474622779400) (lf 17249018089) (lf 17249018089))) (node (node (lf 85232590957988797898440714) (lf 1116999920173121560) (lf 1044946177378549834) (lf 85232590957988797898440714)) (node (lf 1581121) (lf 119859250413626) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 122608701227050) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 882808890453360652) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 8560199058696801173524) (lf 13221666949)) (node (lf 10805813393) (lf 1135014320964337722) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 119853210615884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 909835989198389318) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239495) (lf 3162451) (lf 891820489767960618) (lf 3154239495)) (node (lf 91277957943850287122137102) (lf 981863889644388368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832787605) (lf 129749620613128) (lf 14832787605) (lf 14832787605)) (node (lf 16980549875) (lf 1044912086343319560) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537345173) (lf 3506557) (lf 9002947954557074407474) (lf 10537345173)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 1044940126843371540) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846119099) (lf 1098989367538040840) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 107212853477404) (lf 1099005865581510760) (lf 33537050976269)) (node (lf 1630403) (lf 786508) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 127550328922160) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 8560199054298754662412) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 891803995751956615) (lf 3326257) (lf 909817289648767012) (lf 891803995751956615)) (node (lf 160535408844834) (lf 1117005970372755534) (lf 160535408844834) (lf 160535408844834)) (node (lf 5436465229) (lf 1135024762163822678) (lf 5436465229) (lf 5436465229)) (node (lf 62129454063665) (lf 1004417079669555274) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361882121) (lf 3244381) (lf 107764756480048) (lf 44531361882121)) (node (lf 1369155863667154960) (lf 9297861658262689251352) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 12618104422856248573974) (lf 1004406080392364044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 1098959680723648520) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 9663963152) (lf 945870276460675128) (lf 10268893331)) (node (lf 103916399583387) (lf 1134992876326453276) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 1004411579561197604) (lf 942181) (lf 942181)) (node (lf 139105067180253) (lf 882786900220477452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682637) (lf 12885450816) (lf 8560280156475442823248) (lf 121506840682637)) (node (lf 1035945575865442498) (lf 138553095848026) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 13154902072) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3285391) (lf 882795696850501652) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 107762072092692) (lf 155655)) (node (lf 86441664369572614215221262) (lf 16643981379) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 981884780768084022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792478797) (lf 1099000917242314812) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 3375425) (lf 936856485639094308) (lf 11476885643)) (node (lf 15637733541) (lf 83572547584016) (lf 15637733541) (lf 15637733541)) (node (lf 132505178595473) (lf 90166329114632) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 1044950575089516626) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3244397) (lf 1062960569982206000) (lf 3422724115)) (node (lf 16443138197) (lf 8043645190834743672856) (lf 16443138197) (lf 16443138197)) (node (lf 121510733439179) (lf 1098955282677751820) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 115454224236552) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893333) (lf 13087473688) (lf 8707854098070271393852) (lf 10268893333)) (node (lf 16980123837) (lf 12214435894) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 122608701194278) (lf 1876069) (lf 1876069)) (node (lf 1007735) (lf 936825693676109836) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 8707709960891962720276) (lf 7158066364012550996100)) (node (lf 1318945) (lf 107214598144054) (lf 1318945) (lf 1318945)) (node (lf 51132727140365) (lf 9150512907644345892928) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554371817700) (lf 120959433171036) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720901) (lf 3244363) (lf 107763279986726) (lf 86321394720901)) (node (lf 1053944578863022218) (lf 117657408552976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134419) (lf 122608834625544) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1099005860212703327) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 3375481) (lf 891820490304831538) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 9298239960631389061144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 891817739512496148) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615723) (lf 111063828348936) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 10469531676) (lf 990906280384888912) (lf 14698127515)) (node (lf 96718788228421268288176160) (lf 138550948364346) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15369543845) (lf 1098971775352168490) (lf 15369543845) (lf 15369543845)) (node (lf 2023647) (lf 8560136003903971360780) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 8707800032884510294036) (lf 1006706695)) (node (lf 12953329809) (lf 113262784528460) (lf 12953329809) (lf 12953329809)) (node (lf 114912858300559) (lf 131948912312396) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 1004418178912763974) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3293523) (lf 1044942877098836010) (lf 11745239183)) (node (lf 855780147877691534) (lf 927820694518611984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810581) (lf 134148203995144) (lf 1810581) (lf 1810581)) (node (lf 16980582645) (lf 765693303332175880) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253525) (lf 3408255) (lf 9003074055346641010738) (lf 1253525)) (node (lf 1531963) (lf 819740900531290140) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1062972117538930708) (lf 778327) (lf 778327)) (node (lf 68727732019261) (lf 1062963868517138440) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127537679366701088780) (lf 11677319203) (lf 8707800060372300988486) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 117661569302606) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 107764085678130) (lf 1908841) (lf 1908841)) (node (lf 17249050873) (lf 8560226075896518934540) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1677860873) (lf 3277107) (lf 1062939679261065252) (lf 1677860873)) (node (lf 1351813) (lf 117660831187030) (lf 1351813) (lf 1351813)) (node (lf 7583965263) (lf 9298239996915272777818) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 1044946171204460618) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907356971112272592904) (lf 3375457) (lf 1062952873400696880) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 105563317338136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430036119) (lf 891817738975625228) (lf 14430036119) (lf 14430036119)) (node (lf 7986798647) (lf 891802890870751240) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 878297594512916496) (lf 1098992666072973368) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 1116978477548699676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 945846088077295652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 8707529812508821061644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730829) (lf 1597516) (lf 9003056057440805912656) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 122609103093816) (lf 7315742795) (lf 7315742795)) (node (lf 3457287) (lf 9002758786880050085908) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 945837291111645204) (lf 1106053)) (node (lf 1564833) (lf 878301994572759086) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 864793389479493690) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630988) (lf 122608835657798) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1155085) (lf 3506497) (lf 1062957275205697572) (lf 1155085)) (node (lf 15570616484) (lf 8855121781696298680336) (lf 15570616484) (lf 15570616484)) (node (lf 131955422773392) (lf 105014769303560) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255332435) (lf 1062972121699680338) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 3375473) (lf 1044949469739221040) (lf 10134659219)) (node (lf 103366039732372) (lf 927825091357147160) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029675210) (lf 860278798225293332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259417144) (lf 107764085309448) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 878304192119652376) (lf 945864786552963142) (lf 1946378259)) (node (lf 532543) (lf 12214599734) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1004423674323501094) (lf 7852630117) (lf 7852630117)) (node (lf 974943) (lf 1098955282677366796) (lf 974943) (lf 974943)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 936856484565352468) (lf 2483101701)) (node (lf 6509830173) (lf 107214598307894) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285802504204) (lf 1116998268757999680) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7584210991) (lf 127558315704424) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798154) (lf 3391821) (lf 936856485773312038) (lf 85771571798154)) (node (lf 26941189349391) (lf 136349106503696) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605361377491) (lf 115455096930312) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407239156768882) (lf 666609712007053320) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1243008891927830532) (lf 3506553) (lf 990899682107162674) (lf 1243008891927830532)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861196) (lf 909808494965243924) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980599027) (lf 127556503011336) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 878304192388087836) (lf 990907379896516690) (lf 14698111115)) (node (lf 1153027620231151776) (lf 119859653066816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 14966882352) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 936856484028481548) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 8707854076080038838292) (lf 4764852231)) (node (lf 352291) (lf 136352529055820) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 1135043453861691468) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946225) (lf 1044943978019749958) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 3424599) (lf 107764085309488) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 1080943082923098128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 1004384090159480844) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 846758097832804360) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 3539327) (lf 111063828348984) (lf 1237015)) (node (lf 32439015923739) (lf 864776896805077020) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 860278799299035172) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 1062977062656868360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 12214255651) (lf 8707800062571324244042) (lf 86322065875085)) (node (lf 6912925767) (lf 138552290541646) (lf 6912925767) (lf 6912925767)) (node (lf 13282196226605860044900) (lf 909832140035276850) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018049) (lf 8707809035685718540300) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1812045835) (lf 3424567) (lf 9002812838871671652388) (lf 1812045835)) (node (lf 56628003266567) (lf 119857706958938) (lf 56628003266567) (lf 56628003266567)) (node (lf 62127843434513) (lf 9298276037806919712880) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 1099000918181838922) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 114362363281456) (lf 82209907429036952849055752)) (node (lf 12550824083) (lf 119856968712216) (lf 12550824083) (lf 12550824083)) (node (lf 1761433) (lf 1004413776973873164) (lf 1761433) (lf 1761433)) (node (lf 16712130775) (lf 1062939679260966920) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 927848735286345744) (lf 891820490975920188) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 102266258800686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1044925280483532836) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 7453223273088327909388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939724) (lf 14362894422) (lf 9003074085033454960744) (lf 8117414157133615939724)) (node (lf 7047094281) (lf 8855301942174068244526) (lf 7047094281) (lf 7047094281)) (node (lf 16846266603) (lf 127558314950712) (lf 16846266603) (lf 16846266603)) (node (lf 3293449) (lf 846758097833033748) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1098959680723943444) (lf 1597573)) (node (lf 1564827) (lf 927848737299611694) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 9298140900131284402234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 114362363281471) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42333143965709) (lf 3211591) (lf 8560199067492894195748) (lf 42333143965709)) (node (lf 10994736881380318601250) (lf 702640713149677584) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033618214931) (lf 105015306240008) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 1044957723861254236) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 3506545) (lf 1062964968028782640) (lf 12013723795)) (node (lf 1098981675118133396) (lf 1134990677303197720) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956382669815962) (lf 122605479002132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 114354578456584) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127827) (lf 927848735823216664) (lf 1098987173883838534) (lf 6107127827)) (node (lf 1581247) (lf 105565599039546) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1099000915765919782) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 107761535221772) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 1062957274131955732) (lf 10000375941)) (node (lf 4362346513) (lf 927848738104918074) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 113256140750924) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 129757338959980) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3457359) (lf 936842186350526506) (lf 1140973575)) (node (lf 61026049777679) (lf 864770298393133072) (lf 61026049777679) (lf 61026049777679)) (node (lf 2007251) (lf 122610311200776) (lf 2007251) (lf 2007251)) (node (lf 139104933028083) (lf 107761534861320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 3375485) (lf 9002902918560800620594) (lf 10537312403)) (node (lf 1107989974220161174) (lf 117658213859356) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 945837291984273428) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 990900775847247880) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 963877533110681628) (lf 1044956072983199836) (lf 15944730714125)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 122609505796144) (lf 16577798375) (lf 16577798375)) (node (lf 8658067553) (lf 1062957273595084812) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 9003074038853966594068) (lf 13355835527)) (node (lf 1400995) (lf 981897981551394894) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 1117005965339394126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695729) (lf 1098987173548294214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 3359067) (lf 108856349229104) (lf 1187857)) (node (lf 62126769446929) (lf 7084252369413516525592) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003847) (lf 860280996711710732) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 936830091722391560) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 13087014947) (lf 127556503011384) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 981870486714155036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 107763146154020) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658419772) (lf 666609713886167052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730843) (lf 12483584058) (lf 9003002010946742485066) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 138552827412566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 1062972119552196658) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195139) (lf 9003074034455920082956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2885902347) (lf 3277113) (lf 1044925280483213348) (lf 2885902347)) (node (lf 12282355879) (lf 131948912312355) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192781) (lf 127556167467103) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 990906273606893648) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233932) (lf 3195235) (lf 129755526299696) (lf 936836693155233932)) (node (lf 133602945163411) (lf 138548666662936) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 1004418175020449804) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 107763548373000) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 107212048171024) (lf 990899682778251324) (lf 31337759301641)) (node (lf 68723570860061) (lf 117659421818926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 105014500917286) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345000124) (lf 8560027917512914272268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 786499) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 8043618185729653817398) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 122608701374524) (lf 16040943787) (lf 16040943787)) (node (lf 3260685) (lf 990873288056373268) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 8117369114535909539860) (lf 90117)) (node (lf 188431) (lf 16107724912) (lf 188431) (lf 188431)) (node (lf 99739700883462732043010058) (lf 1116992771199696950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 1004423675799896124) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3244349) (lf 9002857874867945439268) (lf 13624254603)) (node (lf 15503515783) (lf 1117024662070427760) (lf 15503515783) (lf 15503515783)) (node (lf 7583965201) (lf 81370235961352) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837136) (lf 1098992666073096272) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 3211625) (lf 936859778536783920) (lf 1204243)) (node (lf 16443220147) (lf 819738701508034584) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357961242) (lf 1044957718492545036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393785) (lf 3758489608) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330320810210796666888) (lf 10200834072) (lf 8117477222917199183932) (lf 10330320810210796666888)) (node (lf 16980091067) (lf 138550143057966) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 860290894061338662) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 846753699786522636) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335435) (lf 3522845) (lf 7748479269057321205780) (lf 1335435)) (node (lf 1564815) (lf 1116999921649516590) (lf 1564815) (lf 1564815)) (node (lf 51132458688525) (lf 105559559340096) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 115461875032146) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887797112474035109892) (lf 3424585) (lf 8560280132286187012132) (lf 9887797112474035109892)) (node (lf 837765199679471754) (lf 105562780467216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222074355730) (lf 13154115592) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1062977062656868447) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 107764085358642) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 1080947480969609240) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605901) (lf 107764958527508) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058410315284712) (lf 1062952873400696840) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361555) (lf 1135014318682636312) (lf 1062960575888064586) (lf 10537361555)) (node (lf 35738222010417) (lf 12483035194) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 909832139498405930) (lf 15906676901) (lf 15906676901)) (node (lf 2056415) (lf 7305757406889440149516) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 9002920916466635718676) (lf 13221798021)) (node (lf 12953329821) (lf 105564055797824) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644899552838074382) (lf 1080983764853276748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 1004417079401119814) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3195219) (lf 909834888277475370) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 79171280273424) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14161584277) (lf 129757338238984) (lf 14161584277) (lf 14161584277)) (node (lf 2007283) (lf 1062926485121237000) (lf 2007283) (lf 2007283))) (node (node (lf 10537345173) (lf 3539325) (lf 8117513246216660074546) (lf 10537345173)) (node (lf 66524279136281) (lf 138548935098396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1044916484390510612) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 945870276460675080) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 1080971123422527516) (lf 1099008064604766316) (lf 51129237020685)) (node (lf 1663171) (lf 16107044940) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 134148203995184) (lf 16577781959) (lf 16577781959)) (node (lf 8657969249) (lf 9002920912068589207564) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1677795335) (lf 3162419) (lf 936838887815643172) (lf 1677795335)) (node (lf 1315106069256880132) (lf 1135020368882270286) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412365) (lf 1080983764853325914) (lf 53331750412365) (lf 53331750412365)) (node (lf 111225898279995991999184976) (lf 945866978798223434) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44533509398541) (lf 3277149) (lf 936852081955274800) (lf 44533509398541)) (node (lf 1466419) (lf 95667712540696) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 107764958461964) (lf 14430134471) (lf 14430134471)) (node (lf 7986896983) (lf 765702099425329160) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268893319) (lf 10939924496) (lf 990906273405468728) (lf 10268893319)) (node (lf 138001394393259) (lf 963856088607408156) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 909832139095752740) (lf 876647) (lf 876647)) (node (lf 139105067180221) (lf 7453151215494289850380) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719763613) (lf 13087801408) (lf 8707854109065387671632) (lf 121508719763613)) (node (lf 963883583311200390) (lf 16107044960) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 13154115640) (lf 1925227) (lf 1925227)) (node (lf 3293443) (lf 7674584206371291693076) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 891794094777892884) (lf 155659)) (node (lf 1319067) (lf 16644595832) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1080963973644025910) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 108864805060671) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624369291) (lf 3408193) (lf 945863684893851684) (lf 13624369291)) (node (lf 1360036) (lf 6420151563962208682000) (lf 1360036) (lf 1360036)) (node (lf 16107839694) (lf 105014500835336) (lf 16107839694) (lf 16107839694)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 3260781) (lf 1098989367538040880) (lf 5570207763)) (node (lf 12684927125) (lf 864774697781821464) (lf 12684927125) (lf 12684927125)) (node (lf 138003542139083) (lf 1099000914021089292) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943288) (lf 120952453464072) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805780629) (lf 878297595049787416) (lf 8707908141265799938108) (lf 10805780629)) (node (lf 139101174472861) (lf 113261912113206) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 945860936248999974) (lf 7315726437) (lf 7315726437)) (node (lf 1007727) (lf 945832893065068556) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3473695) (lf 9002857866071852417044) (lf 1089541)) (node (lf 2214830105) (lf 927848737836482614) (lf 2214830105) (lf 2214830105)) (node (lf 59928820162573) (lf 9150548936441364922432) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554573168868) (lf 122610312052828) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 3260747) (lf 882803394639970342) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 119856431841296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309248211) (lf 111063492804616) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867123) (lf 1099005867393450088) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243008891927830546) (lf 3408249) (lf 909834888814346290) (lf 1243008891927830546)) (node (lf 93696104730989123407757334) (lf 9298275989428408090648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 891794096455729172) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615707) (lf 114362363281416) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 13087506460) (lf 1044949475913433168) (lf 12550627475)) (node (lf 96718788228421268019740704) (lf 12885524544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 14965735472) (lf 1892455) (lf 1892455)) (node (lf 2023615) (lf 9002857861673805905932) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 9002947938064399990804) (lf 2617319431)) (node (lf 864779649611399312) (lf 119859854393420) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 131405666967751) (lf 136347495694412) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 990900782491205702) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3342675) (lf 1062957275608350762) (lf 13892722831)) (node (lf 1071961176664260774) (lf 963849491537641488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2007237) (lf 134155384815624) (lf 2007237) (lf 2007237)) (node (lf 16712114405) (lf 81367081844744) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 3441023) (lf 107764756480056) (lf 10537312389)) (node (lf 33539064487979) (lf 837755299040804892) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1098983322371915796) (lf 778319) (lf 778319)) (node (lf 68727731888189) (lf 990907372917112840) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 8707809067571555745862) (lf 85837127663781805736280084)) (node (lf 5839118407) (lf 13825212494) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642341) (lf 122608701292594) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050865) (lf 8707800028486463782924) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9739988966106397196292) (lf 3309875) (lf 1098968476816900132) (lf 9739988966106397196292)) (node (lf 1876133) (lf 1080981571400237142) (lf 1876133) (lf 1876133)) (node (lf 5436465169) (lf 9298276025712291807322) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 1044957722653294666) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429028706310520840) (lf 3408225) (lf 1098981670956531760) (lf 82209907429028706310520840)) (node (lf 12550856883) (lf 10201169944) (lf 12550856883) (lf 12550856883)) (node (lf 16577650839) (lf 891789698409218060) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 909817289648668680) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 878301992559493136) (lf 1044956066809086008) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 1134992876326617116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 990882084351082532) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 9002677717688710758412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6936696433977169445004) (lf 13825761358) (lf 8707854110164899299410) (lf 6936696433977169445004)) (node (lf 7047094343) (lf 138554572243056) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 114362027737144) (lf 7315742763) (lf 7315742763)) (node (lf 3178761) (lf 6936741465019331723284) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 990873288056438804) (lf 1138821)) (node (lf 1826977) (lf 878304193596047406) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 9150449853951027707962) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408036) (lf 111063829307466) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3522881) (lf 1098986072224727076) (lf 15944059559947)) (node (lf 1900710) (lf 9297843639466133225488) (lf 1900710) (lf 1900710)) (node (lf 16107839632) (lf 93464864047112) (lf 16107839632) (lf 16107839632)) (node (lf 8255332403) (lf 1098993765584724050) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3408241) (lf 1062963868517138480) (lf 10403094675)) (node (lf 134153036513444) (lf 963853888912982040) (lf 134153036513444) (lf 134153036513444)) (node (lf 8191345281055680184474) (lf 1004393986301149204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710125199416) (lf 990889780730806280) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959660571) (lf 878307490654584856) (lf 990900782826750022) (lf 3959660571)) (node (lf 516155) (lf 131953610063926) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 1044940128051331110) (lf 7315693605) (lf 7315693605)) (node (lf 115457138689183988937637950) (lf 8117369110137863028748) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 945863683820109844) (lf 1409392645)) (node (lf 2214797329) (lf 1080971125167358006) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 1135012667535917120) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 129755526299711) (lf 7449960495) (lf 7449960495))) (node (node (lf 85771370446980) (lf 3359055) (lf 990899681301856294) (lf 85771370446980)) (node (lf 61026184060971) (lf 138548129792016) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929206034056095482002) (lf 120952453586952) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675405039932162148) (lf 738667307118723080) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 86321931657363) (lf 3539321) (lf 1044942877635706930) (lf 86321931657363)) (node (lf 135801968320663) (lf 105563585773596) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839366271999406604316) (lf 1004413777510744084) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16980599019) (lf 129755526299656) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 89620667269148) (lf 1044950575425060946) (lf 14698373275)) (node (lf 1153027620231151776) (lf 12885688384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798663) (lf 122608834625584) (lf 7986798663) (lf 7986798663)) (node (lf 2105473) (lf 945863683283238924) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 9003001981259928535060) (lf 4765048839)) (node (lf 417827) (lf 138546787221539) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 963883576398102606) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913457) (lf 1044957722384859206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706439) (lf 3473751) (lf 1062947375842476080) (lf 13892706439)) (node (lf 35737416622097) (lf 1116971880478933008) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443285653) (lf 860277698176778252) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 107762071797768) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 107212852977692) (lf 114362363281464) (lf 1677910035)) (node (lf 94902964506261946789871642) (lf 9298023790048298139676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695248) (lf 1004393987374891044) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68727329235005) (lf 1099005860212703240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 12215148598) (lf 8117513259410799607882) (lf 121506572230805)) (node (lf 5839052807) (lf 14362083414) (lf 5839052807) (lf 5839052807)) (node (lf 136905372803303) (lf 936846585403932722) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952513) (lf 9002956940865608237068) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2885787659) (lf 3473719) (lf 846766893926121508) (lf 2885787659)) (node (lf 10847144912193109418018) (lf 119859854442586) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6510223437) (lf 105012756471820) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 945870277333106768) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059469) (lf 3514795) (lf 115461874925616) (lf 114908697059469)) (node (lf 16308986035) (lf 10201333784) (lf 16308986035) (lf 16308986035)) (node (lf 16711868569) (lf 936825694683004940) (lf 16711868569) (lf 16711868569)) (node (lf 16712130743) (lf 1098968476816801800) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 963877532305375248) (lf 909834889485434940) (lf 7896026202252887867526)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1062939679261450276) (lf 1876131) (lf 1876131)) (node (lf 139104127525053) (lf 7674584201973245181964) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414155484147122316) (lf 14631329882) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 180326886932550) (lf 95663954690094) (lf 180326886932550) (lf 180326886932550)) (node (lf 15906726091) (lf 129757338239032) (lf 15906726091) (lf 15906726091)) (node (lf 3326217) (lf 107762072027156) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 882808890990231572) (lf 1138823)) (node (lf 1826971) (lf 963877534318641198) (lf 1826971) (lf 1826971)) (node (lf 51132727140427) (lf 1080966172667281466) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429788193594314358860) (lf 114362364190800) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143932933) (lf 3260743) (lf 7748569349845961801764) (lf 42333143932933)) (node (lf 10994736874783047434250) (lf 9297861653864642740240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512453668972421186) (lf 122607492284424) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662547) (lf 1062970465587028060) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 3539313) (lf 1098993765584617520) (lf 14161207443)) (node (lf 134153036398740) (lf 927825092565123096) (lf 134153036398740) (lf 134153036398740)) (node (lf 1810525) (lf 1004400583371014164) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 107764756480008) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959644171) (lf 981891931351760920) (lf 936859786321461322) (lf 3959644171)) (node (lf 1564859) (lf 12482871354) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 122606955397162) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 936825693676175372) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 1098986071150985236) (lf 11074117765)) (node (lf 6509830161) (lf 963877535123947578) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 1135020364117164108) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 134153573490804) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3490127) (lf 882803394908405802) (lf 3154255887)) (node (lf 91276186993368266130636814) (lf 864770299735310352) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728661) (lf 127556167467016) (lf 1728661) (lf 1728661)) (node (lf 16712114419) (lf 936825693675814920) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 3391869) (lf 8117477217419641045042) (lf 10537312403)) (node (lf 1107989974220062870) (lf 119857237147676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 1004418175557320724) (lf 14832853149) (lf 14832853149)) (node (lf 16846315707) (lf 1062958370958917640) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537051025429) (lf 981870486713819164) (lf 1062970471492714588) (lf 33537051025429)) (node (lf 614467) (lf 13825065036) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 115455096930352) (lf 15638257863) (lf 15638257863)) (node (lf 8658067521) (lf 1098986070614114316) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 882796797435887652) (lf 11208417415)) (node (lf 1466531) (lf 113260637192270) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125265038) (lf 1135020364117311566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186161) (lf 1098987168514957382) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 26939175854093) (lf 3391835) (lf 114354578456624) (lf 26939175854093)) (node (lf 1369129474381430800) (lf 702645109854011416) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 47834326425623) (lf 765688908842614796) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147507) (lf 990873288056143880) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691175955) (lf 136352529055779) (lf 129755526299704) (lf 3691175955)) (node (lf 94905178124557991190806554) (lf 85768350040092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450596896) (lf 122608701177892) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 114852675792889672658288700) (lf 6567707499954620760076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 13087752250) (lf 9003056054142271029322) (lf 88521223348365)) (node (lf 127008023109831) (lf 14630518874) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 1098976173398417458) (lf 16175145189) (lf 16175145189)) (node (lf 3219847) (lf 738671705970737172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033517067) (lf 3359035) (lf 1098968476816965668) (lf 5033517067)) (node (lf 11745419399) (lf 131954482479200) (lf 11745419399) (lf 11745419399)) (node (lf 53331750395921) (lf 105012755791880) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314385) (lf 1004423677142073424) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114358941237388) (lf 3228003) (lf 134153572876336) (lf 114358941237388)) (node (lf 133603213598867) (lf 7084333434206809341976) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 990868890211549196) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 936842186350477320) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 1080971122617221136) (lf 1044942878306795580) (lf 18143619751945)) (node (lf 68723839311901) (lf 119858445107246) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 860285396503117862) (lf 1892515) (lf 1892515)) (node (lf 9445872513899808129212) (lf 8707601870102859120652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270351) (lf 1597536) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 9150422830154240180278) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 1004411581171810364) (lf 16846250187) (lf 16846250187)) (node (lf 3293453) (lf 1044916484390125588) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 9002812830075578630164) (lf 155653)) (node (lf 516119) (lf 16643981347) (lf 516119) (lf 516119)) (node (lf 99740291179273090748661770) (lf 1135007169977614390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 1062972120223285308) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3277117) (lf 891820489365307428) (lf 11476787339)) (node (lf 100617059360903) (lf 1135043458626453624) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 90164181630984) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 990907373118521426) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1543675923) (lf 3260777) (lf 945866977925742640) (lf 1543675923)) (node (lf 12013838485) (lf 9297978751853001097240) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357895706) (lf 1062926485121916940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 103358119936008) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428900450345598996) (lf 10939990040) (lf 8117504244514963456060) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 102266795671606) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 107764958674982) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 107761535156236) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597579) (lf 3359007) (lf 8117414150532183326740) (lf 1597579)) (node (lf 1826959) (lf 1135014320159031342) (lf 1826959) (lf 1826959)) (node (lf 59928551710733) (lf 1080969471202000960) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957302051044) (lf 122609640964178) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9887797112474236461060) (lf 3457353) (lf 8707854084876131860516) (lf 9887797112474236461060)) (node (lf 1053944579064422562) (lf 9664299024) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698602707) (lf 14966882312) (lf 14698602707) (lf 14698602707)) (node (lf 16309182643) (lf 1062977070374420584) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 3342709) (lf 1098976173398360114) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1116976278525444120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398229021) (lf 107762072412180) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056315) (lf 1098981670956531720) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 10469269532) (lf 1098989372907094090) (lf 10537361547)) (node (lf 96716463925156082222497824) (lf 131953878499386) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547845) (lf 936842187357421610) (lf 16443547845) (lf 16443547845)) (node (lf 2056383) (lf 7674692288364302270476) (lf 2056383) (lf 2056383)))) (node (node (node (lf 882795696851353733) (lf 3309863) (lf 8117504222524730900500) (lf 882795696851353733)) (node (lf 10805780625) (lf 1080971125838446656) (lf 10805780625) (lf 10805780625)) (node (lf 114912858300615) (lf 1117012562409111628) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 945864786217418822) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3227987) (lf 936856486041747498) (lf 9731956875)) (node (lf 96218744414351) (lf 1080943082922934288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810629) (lf 134148203733000) (lf 1810629) (lf 1810629)) (node (lf 139104933028069) (lf 1098955282677071880) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876933) (lf 3359103) (lf 9003001997752602951730) (lf 10268876933)) (node (lf 66524816023577) (lf 7084369465202851627036) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1044957719029415956) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 990906273405468680) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 1116999920441557020) (lf 7674755370644922777670) (lf 51131384569877)) (node (lf 1728707) (lf 16643981388) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 134155384815664) (lf 16577781927) (lf 16577781927)) (node (lf 8657969217) (lf 7748569336651822268428) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13745036271621) (lf 3195187) (lf 945846087204601892) (lf 13745036271621)) (node (lf 1315106069256880132) (lf 981902379597906006) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523155985) (lf 1117012562409160794) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225898279995991999184944) (lf 990902975072010314) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26940249612297) (lf 3293533) (lf 990895278289027120) (lf 26940249612297)) (node (lf 63225878470707) (lf 100065759117336) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650899) (lf 107761535541260) (lf 16577650899) (lf 16577650899)) (node (lf 7986896951) (lf 801730896981164040) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175639) (lf 9664225296) (lf 1044949469739221048) (lf 12282175639)) (node (lf 102816351084699) (lf 981870487116922908) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 909817291058266148) (lf 942183) (lf 942183)) (node (lf 139105067049149) (lf 7674512144379207122956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386137229) (lf 622627) (lf 9003002014245277368400) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 16643981408) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 14966882360) (lf 7449976939) (lf 7449976939)) (node (lf 3326211) (lf 9002749779680795328532) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3277077) (lf 909808493555810324) (lf 548875)) (node (lf 1319063) (lf 16912769148) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 1116992771199860790) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 108864806051910) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3440961) (lf 990899681167638564) (lf 13624500363)) (node (lf 15570616484) (lf 7084234350616960499728) (lf 15570616484) (lf 15570616484)) (node (lf 14027440272) (lf 91265840758792) (lf 14027440272) (lf 14027440272)) (node (lf 7852679219) (lf 1044957723190165586) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 3342701) (lf 945870276460675120) (lf 5570256915)) (node (lf 16443220133) (lf 8855301930079440338968) (lf 16443220133) (lf 16443220133)) (node (lf 121510733373595) (lf 738671709124853780) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515448) (lf 129749620228104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87971199107220) (lf 819744752580083736) (lf 909835989533933638) (lf 87971199107220)) (node (lf 16980091037) (lf 117659958689846) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 945847187588923430) (lf 7852597349) (lf 7852597349)) (node (lf 1007711) (lf 990868890009862156) (lf 1007711) (lf 1007711)))) (node (node (node (lf 872488965) (lf 3490079) (lf 891820488291565588) (lf 872488965)) (node (lf 2214830097) (lf 963877534855512118) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 981890278326222912) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 127556503724136) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3342667) (lf 9002812839971183280166) (lf 702640716170477700)) (node (lf 1433647) (lf 9664462864) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 111057050353672) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 1099008059235991647) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1243006692703223812) (lf 3424633) (lf 936856486578618418) (lf 1243006692703223812)) (node (lf 93696104730988573316399126) (lf 95667980976156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 1004411578487455764) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 115461874925576) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 878297595318222876) (lf 1062963874422947920) (lf 14698111123)) (node (lf 106115624304800) (lf 113262583201856) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449944167) (lf 13154902064) (lf 7449944167) (lf 7449944167)) (node (lf 1958111) (lf 891820487754694668) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3260715) (lf 8117513229723985657876) (lf 4764803079)) (node (lf 303139) (lf 10939531340) (lf 303139) (lf 303139)) (node (lf 114912858267791) (lf 138546787385420) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 990900776048754758) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3359063) (lf 8117504234619358806058) (lf 11745222795)) (node (lf 1071961176664260750) (lf 981863890047156240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1613973) (lf 860268902083624972) (lf 1613973) (lf 1613973)) (node (lf 16712114405) (lf 801722100888010760) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286293) (lf 3473791) (lf 990895278289027128) (lf 1286293)) (node (lf 33539064422427) (lf 9297996768450533867548) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827035) (lf 1098959680724262932) (lf 1827035) (lf 1827035)) (node (lf 70926889558109) (lf 1062964968028782600) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663781805736280076) (lf 11677491246) (lf 8707908146763358076998) (lf 85837127663781805736280076)) (node (lf 6912860231) (lf 131955220676686) (lf 6912860231) (lf 6912860231)) (node (lf 8121032805) (lf 891817741525762098) (lf 8121032805) (lf 8121032805)) (node (lf 17249050817) (lf 9002947933666353479692) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1138699) (lf 3326259) (lf 882803394505752612) (lf 1138699)) (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 1135039055815114848) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 1062972121162809418) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 3440993) (lf 108864805060656) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 113259898847256) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 909832137485139980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 936838887815544840) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 878307490117713936) (lf 1098999263142838328) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 9298275991627431346204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1004423674189283364) (lf 1925349) (lf 1925349)) (node (lf 141304224522429) (lf 738667307924226060) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117288054694580748428) (lf 13826023502) (lf 8707908153360427843666) (lf 8117288054694580748428)) (node (lf 5436399625) (lf 138555109113976) (lf 5436399625) (lf 5436399625)) (node (lf 7181262891) (lf 114355585286200) (lf 7181262891) (lf 7181262891)) (node (lf 3211529) (lf 9002776801278559600660) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1044916484390191124) (lf 1204357)) (node (lf 1269911) (lf 878307492130979886) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 981886979791339578) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429734148749317144652) (lf 111063828521034) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 42333143932939) (lf 3547567) (lf 7674755351953225105444) (lf 42333143932939)) (node (lf 1900708) (lf 85771570872336) (lf 1900708) (lf 1900708)) (node (lf 1728595) (lf 6375735304) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1044956072647655516) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3457393) (lf 1098992666072973360) (lf 12013707411)) (node (lf 134153036513428) (lf 981868287690899480) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675162) (lf 1004396185324437524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 1098976173398310920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 89620398833688) (lf 1044943978355294278) (lf 6107144219)) (node (lf 516151) (lf 136351656640566) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1062972118746890278) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 9002812825677532119052) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 990899680093896724) (lf 2483134469)) (node (lf 4362346521) (lf 1116999922186387510) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139655) (lf 9298239982621621616704) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 129755526979692) (lf 7449927727) (lf 7449927727))) (node (node (lf 85771571798148) (lf 3408207) (lf 8117504232420335550502) (lf 85771571798148)) (node (lf 26941189316623) (lf 783705506442493968) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810643) (lf 120959097602056) (lf 1810643) (lf 1810643)) (node (lf 1675407238955417700) (lf 76969572139016) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268876947) (lf 3187075) (lf 1098986073164251186) (lf 10268876947)) (node (lf 855784546461073558) (lf 10469605404) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12839492374438441861148) (lf 936830092729516052) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 134153572876296) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 107212853313564) (lf 1062964973934575698) (lf 8043618171440365453450)) (node (lf 140750441922720) (lf 131954281152576) (lf 140750441922720) (lf 140750441922720)) (node (lf 6912794663) (lf 114362027737136) (lf 6912794663) (lf 6912794663)) (node (lf 8658067577) (lf 990899679557025804) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79187223900077411688054791) (lf 3457327) (lf 8707908119275567382548) (lf 79187223900077411688054791)) (node (lf 1351843) (lf 138551552344140) (lf 1351843) (lf 1351843)) (node (lf 8781650092566125297862) (lf 981897974907617358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084186217) (lf 1062958376529264710) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3490135) (lf 1098976173398310960) (lf 13892968591)) (node (lf 62126769446959) (lf 1134986279256850448) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269451923604) (lf 738667311078342668) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072821) (lf 891794094777597960) (lf 2072821) (lf 2072821))) (node (node (lf 1677910023) (lf 1597475) (lf 115461874925624) (lf 1677910023)) (node (lf 94905178124558541550665770) (lf 927827290380402716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600452128) (lf 90166329212964) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68726792364093) (lf 1099008059235991560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 12214362166) (lf 8560235117180634153034) (lf 103914386186381)) (node (lf 47834057990151) (lf 131955757547606) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145191) (lf 1004423675128807474) (lf 16175145191) (lf 16175145191)) (node (lf 3162371) (lf 9003001976861882023948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033271307) (lf 3506487) (lf 107763145834532) (lf 5033271307)) (node (lf 10847144907794593103878) (lf 1117012567442522202) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583965261) (lf 13154902111) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347177) (lf 1004418179583852624) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114909770817677) (lf 3539297) (lf 120959433146416) (lf 114909770817677)) (node (lf 102816619585683) (lf 131951596797976) (lf 102816619585683) (lf 102816619585683)) (node (lf 2039961) (lf 1004417075508805644) (lf 2039961) (lf 2039961)) (node (lf 16577880279) (lf 107763279904776) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 981891930814890000) (lf 936856487249707068) (lf 1253401)) (node (lf 35738222026781) (lf 11677564974) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 1098968476817285156) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 7748371178268217606156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615890572) (lf 786467) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1477237857751449608) (lf 1080959575597350958) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15906726059) (lf 107764958855228) (lf 15906726059) (lf 15906726059)) (node (lf 3178765) (lf 909808493555744788) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 7305757411287486660628) (lf 1204359)) (node (lf 1237135) (lf 981891932828155950) (lf 1237135) (lf 1237135)) (node (lf 59928820162635) (lf 1135009369001033786) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 114362363404368) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3293511) (lf 8117504231320823922724) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 95667175669776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470404365078690807826) (lf 122608163454984) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 1062972122370768988) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 3178869) (lf 1062970465587003440) (lf 12013756563)) (node (lf 1499191) (lf 981868288093667352) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 122605479067668) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018101) (lf 936852081955274760) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107127819) (lf 89620398997528) (lf 945866985576218698) (lf 6107127819)) (node (lf 1564855) (lf 113262180548666) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 107764958707754) (lf 15638241445) (lf 15638241445)) (node (lf 2105535) (lf 990868890009927692) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 9002902902068126203924) (lf 13221601413)) (node (lf 6510092321) (lf 981891933633462330) (lf 6510092321) (lf 6510092321)) (node (lf 100948774286038799349235726) (lf 981902372551442508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194319) (lf 134153572876383) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3211601) (lf 9002812842170206535722) (lf 5301739535)) (node (lf 91277957943850287122169894) (lf 927820693310636048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832787653) (lf 127558314950664) (lf 14832787653) (lf 14832787653)) (node (lf 16712114419) (lf 945832893064773640) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220755) (lf 3416479) (lf 9002920932959310135346) (lf 1220755)) (node (lf 9076653868811560468630) (lf 10469769244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 990873288258060308) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 1098987168514752520) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 981891931620196380) (lf 1098999268511744092) (lf 18143888187405)) (node (lf 680003) (lf 14362001484) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 122609640030256) (lf 15638257831) (lf 15638257831)) (node (lf 8658034801) (lf 7674755338759085572108) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 882798996459175972) (lf 13355901063)) (node (lf 1351717) (lf 113262784675918) (lf 1351717) (lf 1351717)) (node (lf 8781650092016033906830) (lf 981902372954128470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 1099000917913403462) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175854089) (lf 3490139) (lf 127550328602672) (lf 26939175854089)) (node (lf 1369155863667154990) (lf 8043483061248158040088) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12617996332616565440534) (lf 860285394758287372) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147495) (lf 1044916484389896200) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659591) (lf 878285499884830736) (lf 134153572876344) (lf 5838659591)) (node (lf 103916399648939) (lf 1080949679992700956) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 891817740586237988) (lf 843877) (lf 843877)) (node (lf 114852675792889672121417788) (lf 666609714423037964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 12885426211) (lf 8117513262709334491216) (lf 121506840682645)) (node (lf 118211393151111) (lf 131956025983066) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016101) (lf 1098983324385181746) (lf 16712016101) (lf 16712016101)) (node (lf 3227907) (lf 738671706507608084) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597722763) (lf 3391803) (lf 882808892063973412) (lf 9597722763)) (node (lf 15503581351) (lf 136350381572192) (lf 15503581351) (lf 15503581351)) (node (lf 62127843418129) (lf 76972189384712) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107210014928) (lf 1044957723055947856) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 936836693155233932) (lf 3260771) (lf 945864778902454320) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 8855220865286147522584) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978075) (lf 1004423672578670604) (lf 67626206978075) (lf 67626206978075)) (node (lf 16577650871) (lf 990885382684229640) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188949) (lf 1116999919636250640) (lf 1062957276816310332) (lf 31338296188949)) (node (lf 1423205656265465884) (lf 11677728814) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990891) (lf 1004400584578973734) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 9002749775282748817420) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778273) (lf 16107044899) (lf 778273) (lf 778273)) (node (lf 43435877294091) (lf 864791190456238134) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846250155) (lf 1004413780195098684) (lf 16846250155) (lf 16846250155)) (node (lf 3326221) (lf 1062930883168043028) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 846758097833099284) (lf 90119)) (node (lf 778263) (lf 16644333688) (lf 778263) (lf 778263)) (node (lf 99740291233316286277107722) (lf 927841585239539766) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722712141) (lf 1098981670956818492) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624270987) (lf 3350935) (lf 909834887874822180) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 5756068777307456864272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901350691461298487312) (lf 105014366601224) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1153054011597586640) (lf 1004423677276291154) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1812111379) (lf 3178861) (lf 990902974870536240) (lf 1812111379)) (node (lf 16443138213) (lf 864774696439644184) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825607806998102042) (lf 1062972117002059788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528306077753) (lf 13153730568) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 10201096216) (lf 8560280145480326545468) (lf 10330428900450345598984)) (node (lf 12953559197) (lf 105565330604086) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 107763280371750) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 909804095509233676) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3408159) (lf 8560136008302017871892) (lf 1597587)) (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625501773) (lf 1135012667535753280) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554573168874) (lf 120959433957468) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720907) (lf 3162443) (lf 8707908128071660404772) (lf 86321394720907)) (node (lf 1053937981793255562) (lf 113259361976336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16309215443) (lf 108864469516296) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 1099005865245966440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 3252619) (lf 9002857882564526833714) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 1134990677303361560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 122608701046804) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 108864805060616) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 10940022812) (lf 945870284111102032) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 136351925076026) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 1044928579018416170) (lf 16443547813) (lf 16443547813)) (node (lf 2023663) (lf 8117414146134136815628) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3162411) (lf 8560226080294565445652) (lf 1105927)) (node (lf 12953329817) (lf 1116999922857476160) (lf 12953329817) (lf 12953329817)) (node (lf 131405666967755) (lf 1135026961187029068) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911023) (lf 945864779774967878) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3277139) (lf 990899681570291754) (lf 9731956871)) (node (lf 131403384971431) (lf 1134986279256686608) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007261) (lf 134153237331976) (lf 2007261) (lf 2007261)) (node (lf 16980582645) (lf 738671705165299720) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876933) (lf 3383707) (lf 9003056040948131495986) (lf 10268876933)) (node (lf 1405158271937331224) (lf 819740899189112860) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778331) (lf 1062930883168428052) (lf 778331) (lf 778331)) (node (lf 68727732084797) (lf 1044949469739221000) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569869) (lf 1135014318951071772) (lf 8117504250012521594950) (lf 51131384569869)) (node (lf 125357547602052) (lf 16912449612) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 107764958773298) (lf 15503777959) (lf 15503777959)) (node (lf 8657838145) (lf 8117504218126684389388) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1677795333) (lf 3227955) (lf 990882084149395492) (lf 1677795333)) (node (lf 1315106069256880132) (lf 117658683703382) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510223439) (lf 1135026961187078234) (lf 6510223439) (lf 6510223439)) (node (lf 111225344864161882050265136) (lf 1004423676739420234) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44533509398537) (lf 3318163) (lf 1044938474622779440) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 102264782405656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650887) (lf 122608700981260) (lf 16577650887) (lf 16577650887)) (node (lf 7986798679) (lf 107763145670664) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 13087408144) (lf 1062963868517138488) (lf 14429659287)) (node (lf 138001260109995) (lf 9298140883638609985564) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 936838888822538276) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 8117234002149041668108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572181645) (lf 622659) (lf 8707908152260916215888) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 16912449632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 122608834625592) (lf 8255283307) (lf 8255283307)) (node (lf 3408135) (lf 747678905762365460) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 936830091722686484) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 16913031292) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 1135007169977778230) (lf 129206509461643) (lf 129206509461643)) (node (lf 68726792429645) (lf 108864805265478) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 1044942876696182820) (lf 7453250302387237781643)) (node (lf 15570616484) (lf 684626314640162832) (lf 15570616484) (lf 15570616484)) (node (lf 131955422773392) (lf 122606686879752) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896979) (lf 1062964968028889170) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570453523) (lf 3285391) (lf 990906273405468720) (lf 5570453523)) (node (lf 16443023509) (lf 9298023787849274884120) (lf 16443023509) (lf 16443023509)) (node (lf 138003407855819) (lf 1004392886789505044) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872496543863466164280) (lf 134148203610120) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 878301993096364056) (lf 936857587298205766) (lf 1269787)) (node (lf 1135012671898730652) (lf 119858981978166) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 1004418176765280294) (lf 7047258149) (lf 7047258149)) (node (lf 974959) (lf 1062926485121531916) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 909834886801080340) (lf 1409359877)) (node (lf 4362346525) (lf 981891933365026870) (lf 4362346525) (lf 4362346525)) (node (lf 12249052440094493458444) (lf 1080969471202164800) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7584211023) (lf 127556503011423) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 3375437) (lf 107763280052262) (lf 79174300680324)) (node (lf 26941189349415) (lf 131951059927056) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309182611) (lf 115461539381256) (lf 16309182611) (lf 16309182611)) (node (lf 13724936103172250681444) (lf 1099008066416705644) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243008891726479364) (lf 3449251) (lf 945863685833375794) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 909832138022010900) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255135803) (lf 120959433146376) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 878301993364799516) (lf 1098992671441977424) (lf 12550627467)) (node (lf 140750441922748) (lf 117660629778496) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 13154115632) (lf 7047274567) (lf 7047274567)) (node (lf 1958079) (lf 909834886264209420) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 9002956945263654748180) (lf 2617368583)) (node (lf 319523) (lf 13087014988) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 1135039055815114828) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 1004423676470984774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 3408215) (lf 8560226092389193351210) (lf 13892706443)) (node (lf 1071961176664227982) (lf 9298140877041540218896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2007189) (lf 666609717040283660) (lf 2007189) (lf 2007189)) (node (lf 2040053) (lf 81367618715656) (lf 2040053) (lf 2040053))) (node (node (lf 1220741) (lf 3506559) (lf 108864805060664) (lf 1220741)) (node (lf 67624059232299) (lf 864776895462899740) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827031) (lf 1099000914557960212) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 1098999263142838280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 13087653934) (lf 8560226109981379395658) (lf 85837127663781805736230924)) (node (lf 5302181895) (lf 136353267253326) (lf 5302181895) (lf 5302181895)) (node (lf 8121098345) (lf 1004411580500721714) (lf 8121098345) (lf 8121098345)) (node (lf 17249018097) (lf 8117513225325939146764) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1006739467) (lf 3359031) (lf 8117369123332002562084) (lf 1006739467)) (node (lf 56628540203047) (lf 1135024766928781398) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 1135043453861691488) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 1098989367538212938) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 111063828348976) (lf 82209907429036952849072136)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 2040023) (lf 909804096918732812) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 990882084149297160) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 107212048007184) (lf 1062977062656868408) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 100067235512366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 1044940127917113380) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 882795696313630732) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615939732) (lf 14362632278) (lf 9003074078436385194076) (lf 8117414157133615939732)) (node (lf 7047012361) (lf 8855256906177794457646) (lf 7047012361) (lf 7047012361)) (node (lf 16040960235) (lf 122610311200824) (lf 16040960235) (lf 16040960235)) (node (lf 3227913) (lf 81367618945044) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1062930883168108564) (lf 1335429)) (node (lf 1269903) (lf 107214061273134) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 8855419042361449857082) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314408012) (lf 122609104093258) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 15944059559941) (lf 3162439) (lf 8117477209723059650596) (lf 15944059559941)) (node (lf 1400875) (lf 702640711807500304) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 14965669896) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 1044956066809110620) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 3482023) (lf 990907372917112880) (lf 14161191059)) (node (lf 134152365310100) (lf 83569326784536) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956933029609626) (lf 81370236190740) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130805) (lf 13153796104) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959644179) (lf 107212584878104) (lf 1062958376864809030) (lf 3959644179)) (node (lf 516143) (lf 138550679928886) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1098983323579875366) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 846753699786588172) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 1044942875622440980) (lf 2483200005)) (node (lf 6509830169) (lf 1135014320695902262) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806791) (lf 981897974504865868) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 129755526299743) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3440975) (lf 107763548422186) (lf 1171471)) (node (lf 61026184060967) (lf 7896026197850478526480) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728709) (lf 120952655151112) (lf 1728709) (lf 1728709)) (node (lf 1675407239156768868) (lf 846753699786227720) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10268876947) (lf 3219847) (lf 8117459203021131530290) (lf 10268876947)) (node (lf 1107989974220161190) (lf 113260167282716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441746460) (lf 1004417076045676564) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 16980598971) (lf 909835981346619400) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 927848736091652124) (lf 1098993770953605202) (lf 1286173)) (node (lf 1597507) (lf 136352327729216) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 114355585286192) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 1044942875085570060) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 9003056024455457079316) (lf 11208351879)) (node (lf 1368227) (lf 963883583041880142) (lf 1368227) (lf 1368227)) (node (lf 8191291231262545068174) (lf 1080977167783559246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 1062972120894373958) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 3539287) (lf 13153796144) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 85772107743256) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 860278797688422412) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 909808493555515400) (lf 2007269) (lf 2007269))) (node (node (lf 3691192343) (lf 107214597963811) (lf 120959433146424) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 963856087936237596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 107764958658596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 6051198665889813790732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230797) (lf 13087719478) (lf 8560280153176907939914) (lf 121506572230797)) (node (lf 56630687883271) (lf 136353804124246) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016103) (lf 1044940128856637490) (lf 16712016103) (lf 16712016103)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885804043) (lf 3522871) (lf 936838887815708708) (lf 2885804043)) (node (lf 10847144912192639614982) (lf 1135026965952036954) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436448785) (lf 120959097626716) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 990906280049344592) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87970662170764) (lf 3162467) (lf 127556503011376) (lf 87970662170764)) (node (lf 133603213631667) (lf 136349643374616) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644751512) (lf 945832893937762316) (lf 16644751512) (lf 16644751512)) (node (lf 16577880247) (lf 1098969576328445960) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 89619862126608) (lf 945863686504464444) (lf 31337759301653)) (node (lf 68723839311931) (lf 113261375242286) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 860280998456541222) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131196) (lf 8117306059743079727116) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270363) (lf 1335392) (lf 270363) (lf 270363)) (node (lf 180326886932488) (lf 927837187193028654) (lf 180326886932488) (lf 180326886932488)) (node (lf 16040943819) (lf 107764756766780) (lf 16040943819) (lf 16040943819)) (node (lf 3244301) (lf 936830091722620948) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 7453331363877431509012) (lf 1597575)) (node (lf 1564823) (lf 107214061436974) (lf 1564823) (lf 1564823)) (node (lf 44535388921869) (lf 9298276008120105762874) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 122609506746448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797105876965343236) (lf 3342663) (lf 9002947946860493013028) (lf 9887797105876965343236)) (node (lf 102816082649227) (lf 100065222246416) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512451469747699730) (lf 13153853448) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 1098999263142862940) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 3228021) (lf 1098999263142838320) (lf 14161240211)) (node (lf 31339772796967) (lf 9150566928849641881624) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 846758098034458644) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114409) (lf 990895278289027080) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107389979) (lf 1080971123154092056) (lf 990902981850005578) (lf 6107389979)) (node (lf 1564847) (lf 117660227125306) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 107763548807210) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 1098955282677432332) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 8117477200926966628372) (lf 11074183301)) (node (lf 10805813401) (lf 1116999922454822970) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929465358) (lf 117654187327564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 134155385471092) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239499) (lf 3293521) (lf 107763548487722) (lf 3154239499)) (node (lf 91277957943850287122169870) (lf 963849490866470928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443482323) (lf 129755190755336) (lf 16443482323) (lf 16443482323)) (node (lf 16980549875) (lf 990868890009567240) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657349) (lf 3441021) (lf 8117504239017405317170) (lf 86321931657349)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 1004423673115541524) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 990902974870536200) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521685) (lf 89620667432988) (lf 1062977068562481256) (lf 51129505521685)) (node (lf 1614019) (lf 14630469708) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 122610311200816) (lf 16040911047) (lf 16040911047)) (node (lf 8658034785) (lf 7748542315054057996300) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3260721) (lf 107763145768996) (lf 13356032135)) (node (lf 160531180961796) (lf 1080977173353726030) (lf 160531180961796) (lf 160531180961796)) (node (lf 1712209) (lf 1080981565830070358) (lf 1712209) (lf 1712209)) (node (lf 70926084153393) (lf 936859779543466058) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175837705) (lf 3178845) (lf 129749620293680) (lf 26939175837705)) (node (lf 1369155862660497424) (lf 702645111196188696) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12618104422856248672278) (lf 122604942196748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 1062930883167813640) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 936859778536783928) (lf 5838921751)) (node (lf 103916399648923) (lf 1116978477548535836) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 891802892548751396) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 6936642381429482881036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638221) (lf 12886237248) (lf 8560235120479169036368) (lf 103914654638221)) (node (lf 127008023044231) (lf 136354072559706) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712081641) (lf 1098976173398679602) (lf 16712081641) (lf 16712081641)) (node (lf 3260675) (lf 6936714443421567451156) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10403029131) (lf 3506491) (lf 8117414159328276348964) (lf 10403029131)) (node (lf 12282290311) (lf 138549404860512) (lf 12282290311) (lf 12282290311)) (node (lf 7584096337) (lf 81368088477704) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731837160) (lf 1062963868517261392) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114359947894926) (lf 3309923) (lf 990900775847247920) (lf 114359947894926)) (node (lf 12685041829) (lf 9297942723055982067736) (lf 12685041829) (lf 12685041829)) (node (lf 50033349713947) (lf 1044940126306500620) (lf 50033349713947) (lf 50033349713947)) (node (lf 9150697582724241866934) (lf 1062942977795899400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 1135014318145765392) (lf 7453376421863937851452) (lf 31337759285257)) (node (lf 12953559227) (lf 131953073193006) (lf 12953559227) (lf 12953559227)) (node (lf 1925315) (lf 105014500982822) (lf 1925315) (lf 1925315)) (node (lf 9445872510601273245884) (lf 801717702841729036) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221207) (lf 16107462768) (lf 221207) (lf 221207)) (node (lf 58829979623499) (lf 981884780365316150) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772246187) (lf 936852082962071612) (lf 15772246187) (lf 15772246187)) (node (lf 3375377) (lf 1098959680723877908) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p39450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105220bc3c3082d0ebe1cc83ae875b0e641d645198a9a146228ac54d0a29144e2a685128a2f153428b43e987820fa2967c259259d0e2e121838aa4af0e7492b5317807a485298ac63f0d09207e2a2855711d624f440f83930326492c0e680b7012203da989c185262323b440ac92f1029209e413820891ab23cc46a4871925e21c2987c057044d4c3631f867ea617091407f5309848e0eca983c80f12454c162e285bd0e454c0e30e861f0b0d48c60d8923087d3017c2e383e8a603096c39b873105f94bfe06880cd00514bf62a287c70aad4bee1cf80c9246d4be6117837525ef064c0e552f5846223d40e58823912a208a974c23d25d14bce122818ca5e31cdc1b5455b8a8a156a977c63b0c72161a976c39d02ca0cd2975c7091e4323b4496c92f12593b067908ec103823b72972d2e516814ba62a287c70aae49fc1d452e7878617fc2c352e5976e0dd45d3436d87360db2971c20b042a0632428c88710a14b86109822103194b7e96c823f042a07ba96ec2fd00520a7c0d7836ea5b717142e087b085cf094c17352d9847e063296bc73706d949d63e592748fe3239c3f852d5878216ec1f243b18732091c1c483b0a5a702ec160436f87360dba968c39b0e6e0dba967c5ff011a0aa2167c39f059d4b361cc824307594b2e16592c98c8e190c2c352c784a201cc14e52c59f6a3ee42108fae9f0310a420f919e9d6b3ad478180e11f013ad607180e71d69313e6218c4f0a3e3122961c7b70eb5231e21191ba90a7094403d829c9097042c01b924d10234914096480f91ce203a132c24d118e243c41b82649007221c40846e58b2e16f494a415b890a08ec3e185450c620e5c05d834911d223bc4a38917104a214c4a28803122a4b0416080ed01de19a433582970b62012c039802d0bd6162c14e884f1096239c49387e311f62104007856904ee056c37282090f26063c392836ea58318c41cb82d701760afa489c7b70e561834291875d0cd224ec49e891287170e2c95fc7cd07654af63dd83a6a57715143e184850ab14ae60188262a56f16443a88618a56b164c959c5eb04a201cc133829b108e20c2958d05f0cba4222957c86310114ab694a87c90f614aae1e085510a9e0fa2954c07b0535218e49a886282032f043068be681f7040410780faa54f4a9c2ca859323854a9e848859121254a9609084b286530e54194527d872249f2951c02924160be419c52a18106104a94fc1a9034a104a94ec54f02d600a40d18226a537251c429529991d64a5e49e881ea52b1ccc3988586a5272cd405ac521177d02c6058801301694a460418414876b0e643e883b4a51746b4945919aa51f0e641da528d832a1412945c4251f6111662a880d508b14a260418416a50f1ce42558514a50b46b42168fb0a507165c2f98624a503151411e927d0ab249fe44888f191e623c293ec23d075549ee01c8111005149e6397819f06ad49de1cd873f24eb18e43d843c780820f1a0fac0c9049203da0f9c1f3041607d2930c56924c218623f6c833126e1fb2939c63f0d0549c6126883104c949be39b87b0a4db07a4059526b8f961dd2934c9091069499e3a7842d0c314996016842b01c2027a931c7730c4d4986483893511ed497e3a786b484cf093401a8266a4bb17a430a525b815607440ed82269213249c48452598ea21ad23f0c7e112421ad292bc6fd02e20ce292ac64d091d229e45389351061494e0128013078d494633a866f0f61493e085812ea49b1654133524b846208242ab8825128e23a2924c3bd0d16042c2505247825e491641b880d921e203238ac7150e361ec2921c1590dbe49060c3923f8e2248f640b88f3126148ee31e8682a473083c10682cf0f4e0cea91bc63f059d48d61ca81570dc20cac388923390de251c49452318e6a1452917c081015548b62f092298e321a1e39087b08c370f0c91446178c36157c30b46818d021e64343522b8bd2108430c52298bfe023420a5227861a0bfc80241118226044411352258b361684853522390c624d448e44598c921162910c39f0c920b3a166c39f05991dfe2a8864908b91df63be87950efd487e0b2818ca43b154422c489d908a239c44e521b8f2619ac4a289471221225e49a88a68faf1f5c44b4847926a211a90cc167044d430e2f585e92185240e3f088c68fb71f6c48148698fc221a244cc7db113121961df85a9078d20fe41f893710c9485e49b883ea42b0efc2cd83c685930e7c1644f79806200b40158f7924263dba907c83f126e21227bcd20f1ede166c7bc483d926a20f2909c3bf078d219e4339211924e212a907c59d0b523eda906c8ef0c57245c401416b82d605bc01446278c5615b4313520b82da05a4014520982c6058401443b387320eca903c73503521452902c0bb05a603ba901c6830b2e1a121d4c39107514806330865d22dd47fe3cd879907820f0c22e51f7a2a210948ad4a4587860efc8b9842522f91abe2c687070d5d2856107821703e1098e126826292f71e743ca81a706d925b64bd8a4512da0b5c50a497ba3ee2884169897aa1cf47fc32e865721cd47fe8748661231547ee8fd91fd88ea11fc2348c38a3f747e46248481158947e6239847708c22b228fbc2d505b225a28fac05700b6089a758d1f51d6200b40188f569d6347d476380351d6147d60178033006e3aca8f9c23d074d) (ReplayFast.packedGroup 6 0x4ebe05d82d301d94eb629687b90ab1056e16b815aa7571e841b753a98e5a0d629d3c5f505494e9611e87c70ab548662a79218a7431eec9d053a38fa61a129d0c3a90eba4e7e490888a914b2294477539d827e04cc014539b84f20cec10e9236a73322ec47e539791a213829cac06901dd4e4e11d80692723156c9888186a71f1e543cc85170a2a4b3c25692ff05994e3616482cf0c860aa29c5c193039a4a5c4758554a71301a40789387a41a156a9c2c24526ea4e0e10e818ca7031cbc1fd8504a6ff0e9c99a8186a6fb030c220537b8e8214629bcc3cb26ef1bac0af84e08dd31cb40c983930a5a1ee4118854511d223ac43d929712420d641ab81cb039a1d743ad924b00e617ac346810901321854483884710c620b414d82e70dd218d447c5375848a03da9b9c16506714dc601c80ac85f71cec0d582fb06e1250e3ae88239046250a9b7c0cb01fd4db60cf872f06b14dae0cf8504a6d3059419d5367854e0dc29b2d3250ab1073e94b81cea6c705640c353618352145a9afc5c707cd4d760ca852726b71cac28246198b264c6c9348618a66f4cdc33442bfa5360afa336c1b30e82145a333c66d0f0a199a9acc22f26a54d5e9a69355912223c42ad53538f8a0ea29a8c80511214d3e06482cca69b1f1c1d4534ba53207329a4c0c926594d1e3e383a9268b49fc2ac5343922a19aa9a0c08301654cfe0e692990ab14cf6317933b8796110248dc89312354ce61018182a66f4cc42ad5335902e2242999c3cb07e94cc64788918a65f201c077532d8c7e0b32995c64905990b0631b82c0a65303bc403866aa64f1cac28153258eba4c8e49088eaa643224447892fca63f214441552dd817603ba969c7e711d14b2e121928ea57b1f8c41452a9848e4a3a951c20911f9201e403891aa51b18f422d5285921e15a2940c72b126949d605e80eea4cf1ee492fc52d2639496e48a86689103220447a524d90f60d5a925c75b0b221d7240fc231103d056e1cd815aa473096c96e52358072496a913c39d254548162a2924aa3e70e7c96545578f7e155a4a8c59124bd253e2ca9258929b1644933494b87224a024a4c3432469251e94291a8918f109446349458e6649d249ec39725a51b9612b86e492770e4495e484b849a212a49bc5ed255124d62a3928c925f084491c4927806e493248bc59504c523ce2c7826291cf0c2c913425f849a097a1d5c39107550afe1cb82be8533094414c429d84a20a7214dc251053510261dd840891bb08e490245598a8a1562195c395065509de127827684e7093c1394275849e09d2160c39705810aee1cb82ba880b0eec202432d872a0cb2193c395064d0c961ca832486ab0e4c1aa42c3872e0b0a15ec39705790986126826085d3094c1744895872247ca1d3c391074d0e961c883a4893f0ef424f43d987720f6224dc3bd0935128e1de84a2893b0ef424e45018a8e1402282c5470a0910fe2a5843e9037225440d4893912a224a440c895110121de44a88769033225440c4807912a201a104c8f3041120864798820917723cc45d488791e62372402c8f31009205e4798816801f221c0074861910e218241dc88710751ff644387fc8fe7221c3f9486d910e21b23f1c8e70fc5239647388e4917f239c45f47fb91ce1fea464c8e711911f9648b87e4922b245c48a48b9922e22e2452c9171149215648b885491a324bc46848a3925e228a490c93d1275236e49e88da916324f4458487d927a21f247cc94711f11f9e4a387e691b3251c46c48cd928e2332459c947116521ee4a3887a90df251c437490f921e2482471c90f11c52216487888490f3243c43c41a1924e0682470c92711c122a649388a89107249c441485d924e21723fbc9270fed22f649b88bc90b724dc42d482d926a20b23eac9350fa9230649a88c08f2725343c9490192a21e4a47fc9490f2523f64a7879291f7252c3c948f9928a1e4a2b4c8fd0ad123de47d8568905f23e42b4482d91ee15a2415c9010ad120a647f8568841320b410448259056082240dc82f04111fa641482088fcf209410441a19036068202ac7e700a91f963f48054801f1f9400747e38fc6003a3efc7df001d1f763ee800e8fb31f6400747d58faa003a1adc39306b50d4e1c9835286af0e4c1ab435987260d62283c5470a0d140e2a3850289bf152426f44dd8a921372270c54909c110f62a5843c8887152c22144418a961102201c3bb0805101e1dd840688030eec20044a1877a128298ec5450aad154e2a285528aab15142aa52318a9a48c297ec23d25f94bc61cd92f0a5cf096497352d787364b5a95dc23b257549f63e3927c90a717b4429529f87864a7a950c3c325414a9635292a4a5130f0c944531b8b26099a93cc39324f14a461e19290878f0efc1e352878a9a4a1a91bc39f246d4c6601e9212a44b16a491252078a7a481a165c39f05950b461cf82d088bb154422e42a384b20a8a153c259054d0a9612c82a48a231534288441987861062209c3c3082510461e1841088af154422b44558aa2115222dc55108b50cde1ce833686770e7419d433d873a0cf21b8c39b06e10dae1cd836a86d30e6c1b4428784ae0a1a154c259055112ce1e284b287cf0f041f344ed8a9e13b219ac39d06690ce61ce833885fb096c17e42ab84b20aaa1f2c3c107c90f861e083e087c70f041f144158786)) (q (ReplayFast.packedGroup 6 0x10cc06c925499db0e6c1ce82fd19da321c64c810904be20e4407812f0386131465a4ced87360e7417e839f055652f420b8cab08460fbc2628e9499bb33fc67483ef18f533662508cd3919220e2655cd2f1c82368c6558d631ba20ee41288073009a0424a5f9482999b33fc6668ce919ba33b463d8cd319b20ee41298109009a01ec47994bf8fc620e2a5ec7a5043212dc2628514a9770e741cf94b98b8e017c14354b78aea006c1434d858be64a22688c59304c649a49154bfb9b0a2fec2668d10815b006c05654b59076098a6bfc831107220d444b87fb1212101404f84710c2935e603a88390ff6028a6a8c4450c35322e284928897f735e45fd8d51006e322ca5a8839101e04b40bf8d7ea96b2feca418d509b2f20e41314d938ee20e3a6c5c379173135ee1c68b329af3042c0848d8b1af235ea6c1c68d006e098c418886302120b9c41b890f10961ad435987b5129135e61cd839d0243048435282fc9aef17cc3104cd79212184a609c48901fd2feea5a8cd7296235dc6bf839b0f3a0e743d583991b2635e4688830f060a0c2c6cb87231af6360c38392e506962fec0a08c13067e2bda6bccd7f296e52e41868d791b0552e60928d931afe087c3ce82110f56365c3918707191606340bf8af6a96f04946bf821f04220e64645818d02fe2ba2a58c39b073e527a66bccd729620c2c6888033061a365c17f8d7b1afe52dca5c94b51b261634a5454b9861635fc10f8211073a0e645db8b870686063457454b7a9620c343ce87ab0e4652d66c28043242952ce0bf8a88a96352c46c14d79874635e2a58ccd71afe088c10883991af2322c07b83a301be2a8aa57cbb7067e2e52a56c39b073e4e9aa55c75117d552a6346810929520b9c4358863101e247409683450d6552a61a0833f025a4c1c35954a78b16529632c8614a94717ac96354a18fee20d2a4fc0810545527601b812d2937491413154998b760f9aa4bc695021e127aa4ac2630d66524e4878836a9231a3435954098c625022a47c489251952361c9872d11f1522e4378888a913096412b82caa90f1f4c95446a38f9e177c33f469f8d461a7aa42c72d0eb9520e01b825ea903169498c547f8dbe1c22a3ec63109060b5c335547b8faa202409653bf81864efaa3cc9030ad151de3cb87a70cfd500e36f815909c1234e11d80bd2806156a3c2c0bd11a6233445c88e908821e14a325475848e0eb2a39c1b30e821452991c7b9264551c606280c700514d469a883aaa8df064ca36c72d06ad51ae3dc851f0ab151a63e39464a8cf08b447488ef0fce18ac0dc80e8a8cb08ec240855aa8c71bac0af832aa89b09241da542b84920324a26942aa8c314b40e6545f82b2517636f84de928714bc4a1545b85c61aa418c494386f2250a622c51f1889516647688ef125a2454388878f0cc5515e2ad944728ab21dc47a5453a41600a41768338a8a30dfc9c6527b8102096493d544f810202ca080c10117c55136124928f075a0e640fa87d3070e03243cc82cf04fa0dfc3cd879501020aa42b680b3007648b414a544b80760a52a24c231032a14849a5d34b263950b61a1942ca88f0d0c0ab86e1065551165798be31722173c4a454438a3e14b459d544182e213b2570c51f15c150fe3959364a87b08dc0c3543b8dbe1c32a1cc15702b22e32a16c1572859047e96288c7233d046e08f811b044d50de3068beca86b129427b5293a5262d9e294852b0a3a2d9aa19caf90c1a2bd2a18d4310a5214b456d5431963214ac570542f88ba122aa16c7bf272308dc9c8542b859a1e64947542987124f22a13c011003602caa12c1a7070207aaa11c39b034e089aa10c1a706dd480e3ca873b0e7e480c2c3541f80d24f2a595cb2b0a3e2c7aa0ec27905a14f6e153864127b5506e32480d508b54e5e0af9396a8330204a0bc5f5054d50565e2847317c94f1e1c293c6a69b08f49a654138e5e067c43d8358a6d71cbc9b5525b8a5e18343db823108f24eb492d9364a82348340764137826e051c014538784764e1c077540f8a8a0564969855aa7f719249fd540d80d2061aa05c5fd0551502616b8668a80f061c43ac81710e94fbe9f781ca96d350145b4852f18955016296852916bd500e21f9401917223ba991d31d26461d6a480c87712014d963dc9364a7ff4bfc16753fd878a0f0c28953fb81aa0b3a9fcc1a703dd4e5e375832888b31164967932a916f4e5c45b53f78a2e4fd610b921ca7e74a3c9f8c7970f324faa9f7c82110fd250e0c9872d1286073292dc8ef0f16496a9f6c39310f61f9c1ab815105c60ce2417c2170a2d1f6e3ed882ea7d309e416582c90f4e4fa29f5c279059e4fa610e833aa657035499553e78fc6213a9f2c26d27c7172414953bd87364ef29f0d32326394f7e10b80fea7bb205444683aaa7b717fc90e5347847a4d1a9ecc8d111d94f5e46d88eaa7ab0ea40e6882111214f4e46682f591d2156a142c28505ea00a294ec0a9253905560aa815305ce21a43ef53d1824a06129e6c1932799068e0d181a500514f3e1368292a79b0de49d453cb82ae061a9e4c249257d22d646d88b4a78f069c96853c5834604ec0f747fd8ffa24329e1c6f50f614f061fd93bf8c6e10fa9dec73b06da1a7e34f87b0a777090c3e983b2a7731e6416753b78e7e0dba9dac19306ea07329d9c37b0f760ea29d8c3790dd1) (q (ReplayFast.packedGroup 6 0x15d4250849f0a8e135c39583e7190a25343f284c51df91f96373824d00e64ad43ea83970c6a0574060827107ae1f943c94c859dfe3cec03983d70fa90d46008802b0082010c2ff85f30bc61a2c6448ec7190a3bc47718ee50216164412880731de60d44774829b1dee2424780c94d1ddf13147774ef782161a2c1de88c5101623dc3ee849f249e0574060827107ae06f4a824ee98aea178c1de884f242223243f188f7093e135c1eb8ee89de70ba443394a29dd30f9c7744cc580560104770810b00863bcc6628f552a0e491a662cf3d1e82010c779824d00823b840858cc51992539c015801700260efc1de84950be6105c27c950f108e2304250849d0ace158434494ed0b0e3c94a7d8f0100e64b1c14d87d501823bdc0ae8f5311e620e4407812f037a06e4104887f2a11543e0208ee1021600ac4049507025d3cf60208ee100563cf4a86c0750216070c21184fb025e202444b88c1080e542e2b384a0aa131a4434a8356aa0f070c79ec4c51e9d3bde2de85bb1dee014c79e4d7f80ea17a46bf55058fca2092923d2472635540e345810b038613eca80d24f094253fe46088089dab0f9c76a54fda98e21ae464886aa9f717d4a7b9473055153e61ae82a8a9ef1dcca7954f58e6a1442a79c5f50c5153c62fa8624a9df1be42c354ed8382526aa75c5f3082953a62ff8416a9cf010c2cd8294a9cb10ac32b8614a9c710ac07080a499ff17a421294d129c233fc30a54e180ea109404f54df87e2412aa6ec1a90a31536e2d8804b04e953661f7903ca9a301d42f494d0a9af093446594d59076249aa69ce550382248c407924e8fb3485c3ec54d1884a1012a67c8cb100604b2a66c79f0f2e1b4e3698776a9971bf4a2054c98ada15ac22283e51ca3006c20a4e21806a00c475c484184ea0b7c42e88409aaf1f041d38c190e19348e494871084e7355c720809d1b8e338c69194b1006e04246ce94c91c42394441882630ac21574173883f04e5394641e88631ca153267208dc7013a0c7c6f053d5845e4f52a4dd49b025d531e08786950941531667688fca98717cc3144c19912624ca5a6cc19183a14845a654c185d221b441554bf8f820eaa027c37b1751003e1278077009e003a728c2730aca0b9a720ce411ca2355aa5ec7d5101139466f082ff19c637d4a588e511b3952ee3a883a3177152de41e8274a63f1c8c38392e49c9702741cf83991c9549a60108015015d496600d80aea4ab06dc0584ea7804202ca74ac57d0ade1dcc3144e898e0213da6b1c5971ac53966025817f00d5395634592589ca302741cf83991b5a392e1578e4587462dca492d4b51249390604e826d1c7709741454e2d84da0a2a713c7070d6538861578dac9c3717ac4a64e0d89f6101a6ebc02105f937461308d6fa4d21852650c7f5112e101257dc2d705b22bea64cc17f021604b25ffc33f153d2fee19f8b6e957f164c30a409d97f62afc04e8c98968b0794059409d86fa02742678e3a86fb02746f0839d073e16f4143801b008e004414494bb1c1a355c6508dad1c760df42c98e350b320fb46b78e1a910b1c7c2f0437d9aae0df4691409d9bc20e741cf85bd050e006c0238011051202746ab8ca11b5a348c2ca837d806205fc13188390fe201ac06c80df015e338a04ecde1073a0e7c2de82870512355c2648595194200c41318837110a243c41c87f11b5a006c0238011013a0df403580d9015d0df6713859517fe2d140f2837d1be92d161ce83990976388434586b306860d145a24bff9c4e1e9410c839d0976388428a868b0d661ad41a1852f0a4e2ffa04ece270b2a32840188263106e243c41c87fb1b5a338c06f8dd1013a027c29786b509761a2c7104dd180e601d46ce8c911c250df61d1875306f937362f98da38b2e19dc3124d8382ea01aa6b7c71f1ac719dc2f04d5d8bda4c7c4294095812a1f526a0c343068a2e1a688c5e30c4933a61cd839d073e0a94a5b82a299bb15d43104c9997f62afc64c4cd38ad633362ba8624998f045417e4cbfa47a061265dc5750c5132d61d1837c995f0e8c5da4c99993238b2655c011015d329e039809e99333284a5d83ef1c1932461cd839f055717fc04682aa990f334c24f4c81806223ca55fcbfb29762afc2c485a90b3616942d0839f073a15ac143839b0ada006c155856f003a0bf46408c8707de357472c8e55098a52f40188e4b082e1d3c6888e40990f35bc7538dd7096e13347448d831a8132066638cbf194e32ec6438c91193217ac1dc85af049a1a34416883104c12afe5fd839d073e2afc2de828718f700449094abf957e0f1c98c92130056010c25b84c51976320463d8c87195e32d4479810b0386491a589c57508292afe55f8cdd17f652ec1cd87af04460e741cf83c72632484c0088013002a00ac02184b7098a52f414385750aee16f4155841705fa333422e8cab1626084410c81ed1c9639146748d2989f62d62589c3cb07de30dc74484fb1d292afe10f8211157e0f1c0c64abf99ba2feca5d821f044608443d584b709da2c4c98c806901ee2afa674cce91a52070c7254cdd97f633749094d2f82161a2c24f4ced8a96030c1044cdda9760e6c1ce839f0022004c00a802b0082010c01e82870aea15dc2de82fd19ba33b47288d291aba37342c7810904c620e4407812f038613147254ced99da35041f78c8099ff) (ReplayFast.packedGroup 6 0x3652755c6e111f13a662fa82a89ac317b44164d539aa60fa46b04e8d847a1f1c99083aa9c6332f45704d138c22196468c4cbd898a349a570ccbd1a7e34cc5708d26987b153c2a885b10b5e344c1f48d2c95c3108c2a7854d0aa212dc69d84fb15c234b461e83cb186d2b862a7855115c132f665e8e309cfb12641ea87d49cd711bc05e93869cbb153c2a885b10b5e36266c483e91c2138c63cd87a90e4638c2729ce1107de3292718c54f029213da6ccc54f0aa236641f48e5c9c1b09341298d6d060a37526f8c54f0aa216c42d78d919b220fa47274d4589f62efa681d3310cd132f626789bb8996349a3fcc58f04cd028e3fc80a31c61136e3458b01249d028e0518b571cf9028e05189bb1a06107c21584da9377028c2a68551254239ac20d84c51d31028e71880a3098a3a6425b8e8d16ae39f42a68551254239ac27d89ba96af1eb43cd8551091a383424549bb8a9a154461b84671881028e71880a31cd6131474c8d030426086c2668d4503da070c2a7855116aa2d5c59083cb1ca5028e6818cbd005a38c475580a30426086c2a683bb00ea37c474c84b7099a3a346a281ed0d1613ec08581c31376128403187df92061f7a775c2371dd31efc98e8ee59e421c4221dc1b70875136e26d8e6a9dc71a3435a4cc582b208dc3dc93132639028e0518e3095bb012c3ea40a3896e3a3456e8eab198a39ac05186030f461e6c2a684c51d321dd42108edf89f61d3c6234edd8bd2108427d840095bb2b7426992e0997715ac65d4ea58b424c62051cea50146168471840a38146340c98c8e308ff3132c71840a3814637c474c40a3998a39ac03a84231dc63b7c6a281c301461fe44068edc9dc700cc6a28edf899a38c276ec033038604c276bc54f0a9a15442098411004215f42594ed586161dea6cbc7fb1b2d3b362a68551083302342ff841889b7241c752443b8e86150221cc4db09b210ec21c92a290cb010c4324ecb871a1dda744c92d0e212b7656e8df1898a38c2595c54f1d112c9e2a7854d127d2c862a7854d0aa20f841f185750036106258fc52116292c160968b01a60e1ad256ece990f362c0458287a30ef20e3458f854d16422b742958b149643148428e8ada963f153456f8b1d0a4a2c5a587c33906760bbc584c2810b0d2c1674c8b0516122c9c2918b169613147c28e8b18960b3a642a68b1d164214a458a4b019d32153458086d5021b04345828b1d0a5a2c82582c5210a4e2c9a580cdf11d32084c10d8b01029a07ba580c2210f5215341c68303070e0ce45828b0116120d043678b1e960b15345828b0b16060d043678b24960b147c5878b0506821b3c5954ec9871a1de2763c14925c1383633f8d7f844a084c2d0931901ed33162a685510822104c2b68013242638c2659cc7f07553216998866a98ff4d0c4474ae187c60f84008856b242525361578274920b243c482493f878a4a92483c54d0aa223fe2f9841090fb2f1c5e0851f177d1f9636f81590f820d141d5888d102a2344496818709c20fbc38846938d261cb417443d78a521c34790931c86a3095c12a828c837b017c9af415d87064b5a086cadd15c22b7a060c7cb24dd0156084868d025a014695782e88083331402a805100860104763810b0d1600ac009810d1dd6105c27c84a11196200c060410d80860104763802b02b9030692781c31ddd014602a8cc50182043402885950d1600ac009931b248e20c441c88350386225c46087fb1212128427c8417098a3cfc2128cff1afe3d12028c02b018233142ca810d29da093434583bd124e212c4188839106e2304407890f0942127c92786b50d66151c0ac81bd0372070c3da872b0dbe1d7449f894111a2221c270850500ea1f8c0288209098a32ca138c05304e904360608cc50b2a015434580410056004c13188311182128427c84171dae13ec08640c180aa33143458595005601040858263106e243c35a87430d6620e43fd800b29ce3b3c3838edd098a3b6c3a78edf0c4219dc7658ed90852038c04f4055998a010c020802b0bc60154060810b1d8e3b5c48b8831112e18d4086c4c51db5030666280550d16010c020802b002203047638ed7049a165403a92710aea178c1de88c1105a1f5424f84d707ae3b52060ccc500860304138835129aa0d442ca8043018209c42f1868b077a232c415849f07a200442ba84d707ce01540158f372a1a04321a8c04300aa178c3458eeb06a223144548eef0c6b01d42118e0c86a3010c25084fb1ddd09c612682511de217d477140c180aa010c01580c1049a09c2060c5910bc61a2c1de8351018220b21a8c02b00aa010c418892704e33bac0aed50d1ddd030601580550aea1a2c00883bd1182127c26b83e701821f541eb8f372a0604362628f38818301d41e88f3680ab178c3458043008200ac00883bd0be617fc1a882e3021a3b1c7788ee302161644128807329a63ba4963829b0182015441640c18086241c7804055877a23043ea84a1093e0574060827107ae49e443e8054821b0d44171802b008217fc2f985e30d160ef412685950fca098c085810d106220dc6418c7f1dbe3b24423882d121e253c95a92c70d6a1acc31a872d0f6a1b7447f887d06ad0d4602083510fca043c0858ecc8fcb1654008802b0d1617cc2ff8263106e243c35986b50f6a20d4484824d0bc60ef4418882d1182)))) (q (q (ReplayFast.packedGroup 6 0x380e9c682a29bf316dc2dc87b09bd314ec6f443298dc20ca26f9c28b0b3a0a4a6f8c08100fa0b326f7c559280211026f4c4a51bcf06a428a4dd98f4e1e8435392ee9b9f15e42b885e09b8b01741f14dbf842a08340f64dbd8bde165c2c34db38b7e0f926d5c059044d2af68fc8abd158611ac61c4abd8902119c55e4ad195a2120423f847315892b466d58ad108ea2b0a6d5c48308ee31226cdc27f0675366612080c7044d363e6cc8d9b07de363a6cdcd991e560fac7984d999e4e363c1f8918e9b1f363c8d54d958b6209d26c7c3f107da46526c4c5510196089a6c0c235030935f612b83c10b8e4a526b0c4b92881354e290931c9a9f23844624d49a2f210848b94d3b8c82161a69bc2d701761214a0892ba92971f1c4a54d21817a11c431784409a3b098c3f6806a9a3702041544d198f321e843ba4d158fa24aa2689c23f270a02a405392090319343e0ca8cf89a1708c40e54cf984620732670c22f2769337e16c8aac964b0d0419f8b2499a31efca1d4cbd806e136a647c68d05cd31a63df823727a6517a61ec51f163126ee01b949a927f233449448f7891639d231ac7bf2891125e27d950b0c690fa61f4858d18d236621f4c93f0b92323c65e849707d205fc47b43e993760efc6348d99187a17246478cbd092e0fa449f802f025a203c49186b30e0e23da65ec54f0aa2354a647c5c918e3097414a4c69899626ee2a785511b110fa6085810918d226ec35283e898d749145294c698a9e1534081810b096626ea627c1e526e130f62a7854d0d161a344dd92a507d1307e1c680b0974300dc1314b21859a0a1a1f4c54f0aa20fa2529c03702590fa66e783e91af926ee2a785511b1e0fa472449058b524c622d7c5b10b5e16ac2e4893f13760fc44828e5c9377153c2a883e0927f153c2a88ca907d2323a482cb571c8523de2a785511bce0fa46c047db8afa15bc31446af81020a9a308c3d519a218446a48ea51a4d18461ea8cd10a9a15443ed89bb1a9e1abc48280a3092e343c2c7824d187a0eec47b89091a4e13145ab8d3f1a6e1d3c21086570c2124162f485eb1a663b3468a47dba54234ca24bc4d31a4e131424b46af8a9e1534345868d1a7624fc68d45d18d6624142e844d38992125a24cc5e91059125e3d1879b092e126476a8499092e134c18786af1d5e3a843aa8e088d5f1abc3a7875306163812357ce9d0ea20c2c70144d38932125c3d6879b0cfe028c3d4854d061e1c8c35784d31b8a36ac3838c6f18d6147462844d389a619647578df30e0e2fb2269c6af0a9a31a42698c6c8d5f3a746df8ea11bde19643838c7089a714746274499892e0f5405187a30f36153c2a6855119a230f46a48d3f0b1612646a787750e9e4a8469983bb0bd210845298a55188e13ec69d92a51a361a3447b89091a25126624b83d519a234fc6a485510a9a4a8469984210f461e6c186877b10f9125e1ea87a30426086c2a6849719a234fc01d8d851a661264183830d1a360db40f78d21016612e40408d3b1a2a13ec1a58ba089330f5424b854d19a2361469983bb007634fc0518c3d0b461e6c3d48d4f0b1a126417f8d1b1a3a1c8c129868d0e0e134c1c686270fb618a2269c7070b1a0eec61e80b316d202043578d151ac2247224cc3d5092e353c668803b1a7e1e8c109821b03de348405980811a2a0dbc26984991a35125e187879b06161e8c3bc8b21092e153443e4b21892e028c3cd87a9061e3a843918def0e0e2f1224bc30b0b46028c3d1879b16420eec24b8df11c1a0c3c18287791d4237546f786270c52163434687070fb719342f187db0ba1125e187830b0f461e6c3bc8b2101461ea42a68723092e339c6708d0b19be130c3a9870719f213ec63544978b4618a42fa84971afe2d360a680b09643241c18580a30f461e6c3d4854d1cce37f418787791ce21c8c6f487530e0e31bc570c51d18d5134e6a780a30f461e6c109821b0f520bfc0f78d2106de34741d9931e89331e8c3cd8213043615341b98753069607bc3bc8b4c892f0c2c10d87a306de028c3cd87a91b4238ac6fc830f060a38fc39187791b9637943a9834b0e0e307a1eacae1120e0f5465e80a3092e0f545708ecd1a2a34fc61e858b093226ec6a74499885a17ac128874f1a4e12dc69d83bd09310f561ea84d3099a356a269c49715c2132426680a30b163b3425d830f1b42389472e8e2b1c7e09442f583bd085a1d3c24cc68b24c1125e051849715c10f5657080a31cfa0f546a484d309323b5c74844d38a9e15442d885af1b291266269858f049a15342a884990bc61042269c8310ff112661de882d0d2a1a2c6ec83091d5d125e5908e5707de330a1eac4d31a32366c2f5807315c2134c01a80a30b1e09342a685511dae104c2088dbd003615d49558db30b5e0f542168dbf09a236c21eac3bd0a9e15342a88bbf17762ef424c83d5092e4af26cdcae11d9a134c6cd4e7d920e2b82269cae1120e028c3fc88351212163c5708ecd0f5a1e6c2a8867f09a634546a485eb29ca393e2458d3689a71eb43cd867f014613243fc8835121220c401a858f049a153c2a685511dae104c208806d0036178c2ba92ab09a61964a528bd517ba2f34500842d1d0e39f472744d39076163c1268e911cae0ef42d78e391056134c3458eae9c63122c70f4e0986163822570cae1099238c26cace5707d2) (q (ReplayFast.packedGroup 6 0x192412e828f04f636cc24791c99e92479c1f791c8aaaf2eb416c8aa6aaa30b645d69557175d0586aa8816090e712043df8872aab32e2c5c6955787963482aaac2c7218955463cc91d1a59602c266bccd7106921ce11d855b241a03a2138c5b504e1058667c825d02c22ed455782d304722dfc3248bcd08d60a5414585c90bba09e45f48b930f821b841a0948f17c505868408649091e42043249553055a33e412e862d052a0a2c2e485990b36177413682c704f2528caa8954f0f7a1b844a490c529ce09742b7858904c220c442391d12aaa063418b815102c20b8c19682fd10e60d2448a82990bd6198aaaac14126e1554e2418469154d5546840825d052a0a2c2e485dd04f2528c3de954f1292539c11f80b0a3a324dc0368083053617ac8e8554f970e0b6454f554d8f325292aa5c85b1066098aaa4c22f2a8f0dec49d5545891603ea653c0351b2e329a001c0351b2e000aaa1c8a7080d550639588fa8da71e843cc86d2aa7f0f9406882c8aa7b135c27b553b89ee12d4276520186ba0c5a8b3c7c126fd459690091670cb245929bfc23526fd02ae03f80aaaa73020c0575307a60e4242a9bc6e12a1954d60d98370a9170284848523f8dc248fc77950738f8208d4a4547dd846a3a220d0c1a10fb9412602e84e907cd411e82386610cba4152823d0490cb2411a67cd07304d633e4a9a550b86fe0e245d2950b17d554d64fe8a0106e61e643d38295051617742cd8be920ea54d45da94a506fe0e241c38be3155e2e945f58b3f0f7e1ba4a325535868a0d0457a8b9326e6059413c830116fe06341698245155d54ce3708157254552ae11a8467295554c63df952f846e156a056c011015954b628d8774aa57118ca8340ab83aa02aaa94c1572721549e16b806915c5483e9078274aa4b112c02f83e4a56301fc0ea80b299f309ac3cc8cf9294a0a542cd92b0aa472a24a8fc2d715c5545e5b782d7153d4ac6848849325614f0657482d515c533e6839826b0d9a0a54a8f95170b3616642b6856b0f4e424432e865b2a46192c840951d01965494574937527822ccc5d9951b0a56183467c552585aa0d045718b6f048a05949b98301031933e61b98ae917662ee49ba8553070635ec04888eb17324a5c0c98cf8aa47166c324848b2561548612293aeaa3f0a542cd95172a42547a999c3cb2666138446688a0aa431974366856d0ad60a2ca8a834506862e1c13c864b02ea5484225844709ee2eaca6584b5014154860ba8eed02fe13dc7f1830124ad547e2cd9090aa3b54445db551b9756546616a8b74a917511ca4583a6aa2f166c83a5515976e0b5419f8b8104f22e52a89c34115c9544616a8b808d9b1e643d386cd0bba1c8a452c8a50ab5543e0178ee683f324a4499886f11260cac0fc83a6aa1b1efca47550b8dd2497a744c3a71d122232a83c2352955541611e948eaa0708c4a4754fba626156a9e0c1e91a324f02a76c3cb09c1539e57482d91511539611e94aaa9c714fc058543fa87e535610e80f6a9a70fbc8cb54bda5fa49fc44a54ab8f8e4d5444a54a584924a3aa51cbb729370b64558546195624d0e16b8b809f973f2c06f8f48a44b2e0c16b8ab2a103420416b82d5154542065b982d9153941fe0f480b0a0f70b645595079823612ca839c799268648941d787a104d641fc5da9073074641e42cc8777295641ea839c799075e2ed484090730b3217745f4834515ea4ed60a4831aa0ff1e641d787a120fe4ed42cc859b0eee51845dc83a320e9523e772855aa8df09e419d54618b3218343a8944920f54ed683f8799075e1e8483c83a3276a1b4c5dc53b5a0f20e8c3cc83af276941fe3cc83af0f421e9c84090730b321ddc83f8bb90bba0b545f68b8306820d145cb8af9210709e49b4507f8b32420c3a7907f09920c6aa24c3a3175551063fd94e0a87f15b42b587af24de03dc6c480c90c955046a088aa4814b1b8438840a1a11a10848434003814a000c050541f8c92122aa08c2d91755503e2378bcca7a73c842ad53c197724ed63068baaa44b4d0c135922521214ece12093af891603fa9d6c0c905914e4e559837715414e26124922ea70b23bc48a8662a7032abc9afc2d316fd4d0e2e4933d84d60a52990c0c9048203fa98fd087084a3dba983c42b1edd4b8604080aea56b2f1c5cd837717554abe59682d516654a96a5e812ea4df082c10b80f6a4c30dbca1081af0165491e12081eaa48b111c94852278e5a2402908c83d29b5481e0649203848203da8fcc9290e193d5616382a49ea72a545508379156534760188d1c9ba3164c6e84f41806a491a6aec3bb1ab93cfe3d092029e7b08dca07428584b60a1279cc23327113cde2c192269c4f16347134f25806a53b2780c59129a53bfe01694e29dfb147ca1f478588d61e12469c46f11a53bde11894609de708cca0f4ef189024e4a6dec5b71b79354e1188d529a6f08ec69b4d0f8a42343a060c39b018135ee1c48d7a99db0e5c6764eef848e063276bc0c327813b560cf93809d9b08e49d74eaf88d24cf22abc5450aad3a763df89489cfb1f4c9474d9b82da366a6b0c6fd1ac12d5e98b8b569ceb0de4a374e71845e4eca72ec231275924de1288936924f093449348958f8e2252269c12509a5395e065948e87631f341d84e438a9a481a706c9eb08ce27da704c03d2681381603985eb0535) (ReplayFast.packedGroup 6 0x26eaadcc4b709d956de1bd8b3cab6b1e9ca92828700b613b2ad9c467177556c625294ca9067216c41955af96e60d14a83837306ee0dec5b88b2d034e0db417182eb2ac62dbaad6c53d26c156ae5d582d316e956a65d682d316ed569e57182d315d156965d982d316f9568e5538aa508c62ab2ad0ccbf0e19567e31e848c800f001cacec5db2679566eacc8bed1cba2d02accc7bf0ab5565e235847717755656237847b17754c4e9898554ab270bac92b5591896a1462ac7c387277556360af84deab172e4ca07942d17d156265f2834317214bd697a8558a81f503c5575587a5324c72003c0072b0b168c2cb8294ab070dfc17e8316ab030dfc5d2557f8f321e9c391557d88fe38caabdcaad05ae2df2abcc1570f7a50b4a1e8661102e24c4052557788fe55b245bc8b7088155d61208d88aae72fac59f95718a5a0deca5e556f8a7e1de2ab6c23719f155ae1a080a4aad312645be864908d22f2aab3c1592ab55596175815caac7055c194556185c60ca2aafc5cf047a33e29a2c7c7268a2252aaec7bf2a29556e1e586df09c155564448894aa2b08dca2b54b78f86156aa08c15703094a1694286b4a48b2ecc574823724894e461018440a6bf2e445c5846d29c949165748bb3170e2eb45db87c308da515a7e4c5cf1f91465e8408aaf21974d7c5da50c395d22b8c16a8af49eab05bc1434e338b9e33e270cc46729c9044608881729c171b841a1871099f31f0c9c2855a893311e423684992a35327e3e39390893319245dd41cf8dc2055c920400da3ee3e62003c007001a036467c825d0b121e64a52829505162ed42cd85dd17d2073c156827905be2e4c42d83411066098c0188f16839f001c3cc800d294a2ed467c825d052a17745f487c10b922f8c11e8bc308e6073c2ad88ed11460fda0e7c5890062098c41c87f11062097414a85dd17d215b42b5864b17c61e64a528bb50196166c2e48a0101b2093423981cf088e08f43e0855b11da228c1f9804d00d60d14a47915122b61b6c36e84988c0f1d1447c41cf88e64c2c57a834522a5001e003800d0c0e073c64f8cf90b12097414a859b1c42098c41c87fb001a03642b6856b0c96111c75c8f3329c23ca20e7c607001a073c64fc6492a89073e67c858904ba0a542cd86071c42098c41c87fb0fe20034a1f8241041e0834114926f0ad6001c14595250f32529422f80d90ada1e9c3258433088e327c026806b039e3d54153801b050e0bac19c41cf84ba0a542ee951d0f7a0a2c13685c91292546c2cd85990ae615c43d087990f4e073c04791f7296e2ecc5c38b330ab6366c19c945311d20b8c175804510f62e641808e750eee2ee264fd197231a53847d64607800e507c2b68007248a02442b58cf904ba0a2ca9282950bba166c2cc85c90f320034a52845f01b21624316864b0d5e5474219951b039e181c79948a197661e4e16a8b7c8c0f1ef43038f171946327c7948ef91e6a01ec381826107ee20c44508847112e1e4a0e7d51d0f7a1624316803104c620c44238897039e198c4888e3722b6470c71991a321961c0c03d85ed0f27214c47c872f0811073e2c4803104c620d442e88390fe220c4a8d951d0f7a09b431687a70c1a181c705804d00d605d44a481cf0f26454427b82d508422e1c8ab81712a75073e3de87a10f320604a5b817f17662ee42ad87771a3235ec47583730a36073a705c897108e453c8c690c11c1e46647059554800f003406c8cf904ba15b42c4856b0f3203eca0894a5052a166c2ee95150c961abc06580ff26160834795825d052a166c8d685890062098c4188897108e097414a85dd2a3a1ef4219859b0b32172431687a7000e0f242278e1d22a638648d7919b218a430caaac70300f6214c1f984091142554e39788f8aa4f2dcc1a28ae2800f097414590c50bd6001c16a8ae922a605fc27b9031097613b2a8ac25d05161e64a52941101b20ab4aaa8f2b000e17ac8d640078062098c4188839106a211c3f8885d05360b6c003806b22a652de1a29514a82311a423f8bcb0c92032c5be80ff05aa09245d947938f421e645be8b7505b61834a728b8306e61dda247c5b507b105860c3923d0e19003667c8161001a1e4c557864916fe0b4c5da825d052a166c249879925522bd40348be309023caa006c48f00193bee0b8833a801b33e40b087931df617745f4859b179a15b42b5864b19f205843c98aaf08d60ab412685890c5a3f2c7108263106220d442e890905ba1f0400695551be54ace06f8f2a801b17ac00686129df731c467c479389261624638859b1c42098c41a885d10624acc32d865d0bba1e643c992a90742097431687a71df619247d8828b251e09b4114820d28220b6c556855b11d24a6ca5b928b128e113ca9d54b784c620e43fd8ca7013e02fc16154118cba549c7954efb908e19741d0856d0ad6192c15682db2822381406f8efb058e37caa08c59b1f614ace2498c710b363ee48d680e323cf11d45524fc98f7a252245cd4b710611e4e8408649055a15b42c495531f92166c71082631062211c8f3848f2822181c945861b082a01b4066829b2aaa0b2214cc2d915490036423854b126e0a6c14c800d00ee0e4c396843f11721e4c36d86dd1059479e7e4859b21021924aa9848f23593f2684086492aa60ab412e8589051e0b1c8f38659091e3f2495990cea3cf))) (q (ReplayFast.packedGroup 6 0x528e324863f179a503c55780bd0c5a08cc5f4959911d222cc22083c913fe578c034958aa8770bcc1b653ad967e0dec5f5535f80320094059523d867e2e5a691c4ab1bcd337e91e8d8090ef057ca764819834e0572321cd232acd137649687130d5250ea258c007096213745d98cdf1032190c5794819819218fc35ec6492a41190e35e87c509de2f4c0ac82350c8e190caf7864917961e9caa78b91067e1baca7686bb11ae21dc4498819272e0e9c6c082e306e6205e09283148d7b18fc06486490d7a548457946bd97ca18fc32385e12c0205d43e293cf28891376a5182ad096255a4003881709ba1e9c324863f275a4d7c11e94b711da21c446895e10192190c32387a109de555c35e95d526f21bac0af8aed09be4dd424a95ff0d4d5756a908aeeaaaf27ac2c3937913e14d7e32386490f4e190caf0935f019218fcaa79556a75b03245d68ae9210613cc5c393b3175e2ccc9bc8231119a23a4a5b44dd902e528caf082ad096255a432186470c92001c11b94b711da205446884dd02ae5754afe833f29ca36041b986490c7e032409295790d7a0c5418d82f305124eb49c680812a8957f6003864909620ab4ab494a3102e13745d68237296e23b4468937909de2ebaaeac9eb0b0e48469bc84ef13e1137611b94b711d222cc43d88ed11a25784064863f0c921e9c90892c92baa57ec5c584ef28722e341e58eaf29da13741008789092a4ecc3d087a7165e1af435382e305e62e141ba8356abf71e9caa755d591d222cc43d88ed11a22eb45c382792c0e4eb419d8337175e0a5c0a882e305ee3abca768b9904021e241ad5211804a275c13c938d05d60cda40bd4a301921f0c15684b12ad218fc3238649000e205c11e94b711da24b490895d52bd2548457b55d58bc20324b009557aa422b929afd5f30b0e420c4eb5211855a12c4ab48817047a52dc476892d10e22344a5195e10f86190c3238649000e555caea924526be53940ab95e9179e48449bc8bd72bef1e843d384a70d861a9a908c0c905c60bcc19292112bf957a62e7956aabab001c323863f0bc25802aafc77717b14d7e11e94b711da24b43d087990c5a49145ca935f0b9e557c1b9870f0c061aa43a895f6aaaf27acaf885872ace173cab59551878a0f044f894afa996275a40bd4a3019212c431f8649102e54845744817800e528c2588bb70c9218fc32385e101b20ab4ab482372b3223b44969601248a205aa51c6492aa20b6415684b12ad208f4a5b88ed11a21e9c32380070c8652bca51954f09de57eaaa7c2792bd1528e15684b12ad2554411e94b711da24b43e187a72946173cab5954f210609e477d84f6aaa3001c3238643096252bc32495570f860ab4ab48aa328ca23b447488a311663484aa895d529ce01a4abc85c907ed581e13c8efaaaa312c4324955715461f0ca3288e9116634841e495512c0e13c4a7356078962528c00386470c8652bc2c282ad2ad201a4a1695e32a9d58162558510ac071aa4353483f907e0ba2b00c279052557fe17182f3065a346cafec26d275957e63d0879929ca1c341b986a90e8e57de3bb8b96abd30bbc19b55d98a322ec2abcc7990f4e57a2a57d5df05b251464ef89e30b0d49166a094aea4234b9468d9202902f05d43e182db170e491442c957924220292352c25b078a1a942c344b18c86191c32480070f3218b43d392a927e612c45e58b912bde11a440b944d076a2ab4106820f075e02f4a2895d92ab3129c276481795e62e445f295890b9e1ef40528931102e3bcca158aac89634fcc3cc92a90c86191c32480070c5a11fcafc944d076a083410783af28a255645768ae52be62a2405e84b1116e2bba258c7c30c5a1e9c27684b115e2234c1fd8aeaaab31e641d783b5048608a4a2687c308fe1514316855b11da23a440a88d1116613bca1c95fb00d255640c1838906fe57f45e48bd12bee2e72afec39511da23442a29379017a519c59c55fb954e2a7c9bc8aa8abf31e6495484f70c7e191c00385e10f32190c32487a7075e4a3c1a8820d041e514427683c5094e161aafbc6eb29194fce9f9892f84f224baa28c3e5003609eca285515aa2a4f9405255f587120ebaaf9c9851312161aaf8ca071416161a4f5c9eb13da161aaf7c9f713f6161aaf6c1d7016557ae1778338abd31af439147138dd6057c3d087a711a221c438955e785de4dcaaf2c4611785348e36f88cd1a45578ea6583c5094e4b22af0c25904ae4eb2389c4df272e125417186a68e1f1c4c3c1870eabbf259c4b18586abbb1b7c38855db86fe0ebaaecc8b717a5575e55882d317015696ad28aacab9f1ee4ae755d5879613cc5d755d38a522eaaacfd59f0d01035e06b82269abb357416155d18f324aa2ae7c5290aa5573637087bf2a05572e2338b36ab2b5654ad155c9810a0a9aae3cbb3175a2eac5d882372b32500476b55c5978e2f4423095c4987711cc2338c3a916b3b5445a8ed6ab8b1e8431687a7178e2fb45f38bd10f7e08dc2ad88ed11d2234445995671dae4df49df8bd917c20f241fc84a50a3208542765313846e055c98955c3818622de0af88b69047208c0e54b1188e6119c5884def88c637ba9f0d3e12909541e1a29506916f0f2c37588b6ab8356c427b55bf8d5e0a9c04280f690fb1d0c43e95bd8a4614a45ed55b3ab662f2c2308bc0ab6711ccad955bb8216) (q (ReplayFast.packedGroup 6 0x126601292ee84130bd427e8785278213d417a84fd0f0a4f043268209000e12640a192d9043a058c0b293b30c8a17843a2c287052512663c282f52a3a228424c87c3041213f49e082450c9a001c3d087990c5a4abc118874502921b540c6952102a20dcc1c194611c66207c301952c89331e1424c474585ea1e1445082310f86151410484fd2782091431694a30a5a05240c684f102ca4c7424c94ed2baa23b447485cf1c661b7c1ca892d11f21d14a3f5523a44a0a4a0e4c125039110c63068430a7c71b7ca4651f78bc20a525bbcb77175913f632691f709fa001c3d0879927c614fc3639522a7c70bd43c294a31142126427e87990c5a1e9c36793e2aa3715fc32555178f420e04a10958b03d547de17a878511420bd43c292af046e1f0c32684fd0412001c3cc862d0f4e1b3c39184990b92156cab688ed11d6180c45192972aee528ca908d1906e60e0c28d84c528c2545ca8d8193039a02441fb817f2a8a03ec22391f6aaef0bd43c2862d09fa1e9c3cc93e38e4617249f1956caa2f0bd43c284fd0f421e6431687a70d921c8c2e495770c061ddc1b983831a16064ca3053e38c1a546a27ec2f50f0a547445082370c9a13f400395170962546c31693e329461834abe53e38f421e6429f86bf0ee913f617a87852a3a545c3d087a709fa3504177925729da1b0c3538495093231a227ec2f50f0a4abca8e84fd27c65752a8bc2f52a2e1e14a8e92452baa13f4450545796f60b545d844fd8dc21ef417a864d000e1e843cc82372bfa528ca2b92af09325664476892d071a1c3435484fca8af0bd4afe94a30c9a001c36a952106e60e0ca3081932a3608dc0ab83950f7a11e429594572a0e481415a8b72abfb08dc2a286e102ae0e543de82f50f4218b424c959929f6515c47688e9049e21c4496948d11f20ca4ad7870d0e4e1ca408482d504de1ab44f094c0abf7173c38855d596de0b545c355538bde188a5bbc2d516ed545ea8b82f50f0a547432680072aa6528c36a838d2a41554e17a87a12ad2518445082370f7a12642ad88ed10e223a42a2862d2b5e5234aa986df29d955a60d3838105d60db2aa9c2d513c61e9c17a95e31142126400387af0f421eb43cc8de91df64b6c2c386412b8d548e2588774aa2f0bd43c292af045654743de864d000e1e843cc862d114215149f1834516e6278c1cb951729461b54a90838328c255a4a7686df2a461dd428d85392aa64c72ab4c9e305ea2dcc3d395e31142001c3d787a10f5a1e6477d952325b61dd42c385390c82546c23c95c6aa2f1e9c17a95e30a8a1ef400387af0f421eb43cc862d0a5a4c74474887b2ad2495c19b833929da4b6c10a86df0b0e52342fc837128c14f8e11582f52baa528c36a82f50c9a15143de80070c5a54841b9838328c20e4c9f194ed0dbe545c28d8539263a52f4aa9c8e92aa62ec2a8bc64d000e545aaf1c25704b60cda9f1c0070c9a54841b987bd0f421e6492b82e32a461dd428d8539263a52f49f188e8aa4718b4a9155d585ea151411587bd04121e8431687a70a5a4c74474887b2ad2495c19c94ed042a083410e86df291a518407b83712b1717e4357556985c60bac73a9460aaaf3c8438755238c0655f2a90c7a10f3213f2a8bc4b11a313b2e3d087991d9553b65bc82d5175d528e5dc82d5170551865cc82d516e14f8e43d9279176148962db85e08f0b553410446918b9e1c3a323c2d5165913f63bb84b18bde1892104c2f50412191ca8b420985ea1e6484092a92a4613f4a76815904120ed4114957b0f8611fc2ad88ef122a23a443d88ed11a215141218785075e18b41ca86eb11f2137c27086910d9e0e2425883bd021e0f44abf922504a6172439687290cc6182ca60464785ea1e648408209076a08a4abd87c308fe156c474887b04861e141d7820d0f4e528c19c44fd89de082617a879921024aa4a91862d28c21ef4abd86470a8a08dca9094ed0dbe0564aab9517072a0d0c9f184dd11f6198424288ed1292029454e931d12620ad428d8209031e13f49438aaaaaaf0bd43cc90810c8e1e9c947820d2bd5548617a94612af61e6484092a92a465484a8b847f27c5548632382ef24ad53b65bc82d71551191e17a94610f7a1e6484092a92a46001c3d3957b046e191c2ad88e910f64f8ca8b928f075e083412183390f0a528e17184b1a1020e241bf92251cea12c29f1c2370f7a156c476892d06861b84a2b826d27c61c42323c46d090a191c5534d3b8c8a34eaa07c2d716e11e1659682d71529191e32286412bbd12c65b882d715410bd600382ad0c7e12c44ff8a0325920bd406c82df10b220f432384ef09ea2f5457a8be30c7e51345da82350c922f343e384670ab623b446895fb26f22e4a323c63f17c618fc5f480c913fe280c96487990f4e191c57a92a9210613c45da8b9326162f543c1c45f0881191e11b863f17d21efc3248bcd0c8e0ab43c14441847a11023c1c5e12c02119c5c99457285a0d0c37094db291d0bd6324863f0962001c4ff8a0325921e643d382f515ea4aa48418bb5172613c45ea84f517d22f8c5578239281e11063e383410ab6137447642f58c7e2f8c31f8aaf046619245e6862d281e528c2778bd502b202f41e5878508821384459878305e9528e31f8649281e2abc11989ff14064b243d38be90f7e566447694a317aa553c5c9834309b9) (ReplayFast.packedGroup 6 0x23b45d5852b2639130610482f5000e1e843cc87a72bc6258c394863d0daa274c17786a72a2a0dcc3bc84c10629274e31d863d0c720d141c889eb25de0f141e089cf135627a4a6580c308c627c40ac89548e530d141048007167e1b54a9083730e51258e3d087a716e62ed44f192ef0d820bbc353863d175a12ac23395c690fb4f04a8347298dd252f2137d2d304120bd4003862d0f4e21f45f18bb313ee27ec5f3863d0f820d1411a92ef1796152c13784fd17460ddc1d38889291a1b8436f8b9117a605c4af5426f8a961a245d98235068a1f041c88be716fa27d44fc862d167a0dec1d3888d11222224438892d2536258c5c881570dc241cc1948ced291a23e413781910e525304356870c92c7030c3d0862d0f4e0bbcaf5833702a208541368ced0586064c14b8371174521f69698209000e1e8411b887d068a35045da8bb92a5a55a49f1487da5a60bdc10482f52aaa2cec120814d1a46566c31e957305ea09040a68d23000e08244b187bf0a8a18b44e9887d13ae2e7c4ed49d38f7e15144e989d9173f1b841bb950a90fb082417a8241029a348cacd863d000e258c977887d06ee2e14ad98157046e1104acc8b9f1307260c4764d23834e545a4b1c7bf046e2ed45dc84992ba6258a43ec7a125de52f443e851b1a452ceeaaa92d304120bd4003951d0c7a2cec5cb8bb916862e0c5e8839502ae030cab04b3b8f7e151431695a3072255c459789ab134e055c37092ef16760b8c1798329244e2cc259dc9a713564bbc361862d2bee376459c84ab0e26550459d55a38f7e08dc59984990a5a258aaaad2d30412001c3d09555029a55a4acd86390c7a18ecad48bb909ba545417786c32b4556a63d395e30f4255a43df82370a8a001c31693e32b520f141e089db29960ddc4f888950dbe523444455a98f42053400387a725de0bbc36186a7095621f4ad1c373062921f643e94bca7c71efc2a2862d13be278cae98b9925de4c7417788e92bee4f8aacdcbb517d62e941bb94bd2aef14a45e15573ab8a2e0aaaad2d304120bd400387a72a3a18e431e863b2aaa2ee45a18b8317a213741c880c32bd60544ab0d5b312a9555631e80070f421e9ca9695711356269c97782ef0d8657dc3538b39092a572c634552d8f7e08dc3d087a713be278c59992ef0a5a0bbc361931d2bee1a9c4768baf092a2344a2f551daae62ed2a8ad5b32a0d542ea46955489fb069c1c084fca9db55c459753e3a7c62ebaa51caeb0a56118c2ac88e911663b5c9df8af107f251fe29c9604a8c3087407f53c18c7a56ca969d54d05ed28364eb89d325dd258e476931c8dd314ac5e144dd941a283c2c342f784120bd400386e92b4a261c95784dd155e2a8c31e834505ee2a7cad184ff846e5664790946085ef18f4aca8a9d0c7a2a9c061834512c6259c97783970f421e643d394e506e613fc54a82f727261b04ab744ff868a25540a895ea89bb0bd43748987255e569411b8209219618f4ad4846f2b3223b449684ff248a1374a3082d3170d13fe17a92af2b4a08dc10490cb0c7a56a4237959911d21efc31688d307f202f42a280070f421e9caf192d3068a2dcc4f1839725de57ac0a8821502e21f9c5d78c69092a13fcaec52d38f4e578c17a92af2b4a08dc10490cb0c7a56a4237959911da21c43df80070f424b4c16994e5139e56bc5c1837325de57ac17786c102a20c5409294faa5a71e9caf182372b3223b449687a113c64bbcaf582ef02e22ebc6348cd1092a580a957d5a71511261eaeb8bb6930721c4ab095f692ab1efc11b85452b325394a7d88e903761f9a26ec2372b3223b440a8ef316dd126643889df13c62e1c977815709ba0ca45d782e32bed0bde31c87a1034e50841b68259054e0bdc24c481f85a62cb2374c20905ea001c3cc895517d228245028ab117ca18f411d8bcf08de4a3c1d7824306e62d0440f8389174e2fb4374959a92ab082417a80070f3218b43d3895517c62ab45be89f713f62bcc31e8233072e4bbc5e5854b251e0ebc1068243167a207c1c48ba317ce064c3da872d2bd62e440ab86e12989255610482f5000e1e643df928f075e08a4121837312aa2bd45448983130e2b5c31e881f07122bb45738af908de1ba42ad49558f320ebc1b9928f048608a43df854504120bd400387a712aa2abc54e8a950c7a0e5c40f8389154e2a8455980c303261cb4296931d240a23a40ab93ed153d25563cc83af06e64a3c121820d04521efc10482f5000e228431e92af0686255459789d113aa2e2c40f838908de2e149698b9692ab1efc450863b0c7a18e41b987a72bc60ce49e0837f05de27ac977846f076e25544d589db25a71ba4acc52af84121efc3cc83af251e08a412188a10c7a083400387a7255e26ac4d38b3725de11bcacc88ed125a5184af58b2ea55f08243df8799075e4a3c1148243114218f4106854505ea001c95793c106fe0e245d48b8317a22e5c1c98193017611bc0ab92d32b314f063d395e306720e241778a0f25dd4abe10487bf0f320ebc9478229048622841b9820d05ea001c296931d11da23a440a892d10f64abc40f93c102ae5184073943ca78327549e054618f7e54529e0cb8513a21ba2957c7a72bc60ce41718e7506fe276c17792ee91430dcc4fe8a012a162cfa40fc79906fe13f43c2c20b076513f631c87a106da0dbc12d82f3054e))))) (q (q (q (ReplayFast.packedGroup 6 0x32fe0a2814101652f260a092de973f057c4c14a27848a289c5bcc16512c5289e122863b0c7e2cec3398295052609a4143801b02c6063451380c726e9289e3d787ad01e6089c506c1d10165282e10593de93ff0bac0ae89ef842a0ce24f5cdb32a75272e3da85292639264e1a2852b2979260e2908195240923ee1e2947314ed22ee295933e916f523447447838a5a561c77b47138c7e12c2283c6df02b232fc38843538462064ca5b888106a5140631f941e89ff00ec91744dd85fe0a5217ac34309fd08264c98343144d051eacc86df1dc9001e0038147041218e431d85df0f06051c10485df2af213740a382090bbe1e9c2798d150c7618f431c82f5000e18b44f585070a021c4c4fc8245060a283226ec1470412177c31d8639000e13743c1d5792bdd137600381470412177c31d863d0c720bd43cc862d0f4e1c8c27786bb0d8e1c4caf989eb0a0e137411b87b904dd1d2e35284ec8a03082431d8639000e1404a28471393e227bc9774507939e272c9774209828e13d417a820916fe051c0038af50a0e1e0c5f18a0313fe191432085870d7651345da8b7f072e18b42a287c7116e2e4c19f84ef17aa1bac38988fb111a23b444a92fd06e61d2ca908bea916f280c4ff86450c82161c35d87990f4e1c8c3d087a705de0cdc353828909760c5a3c1d44d176a1e0c5f148a1917622423c1cbcd046a18b43e3826f0881141e1048af505ea051c3cc8aaf0466432c1da824317c60ebc45087b907122faa220c4ef17a90be62df952484df119c1e589830ab5051e10482f5000e18b4137844117022fa45038a0b0c7a2f3c2788bd70a0e261c0a38b9513f22f920a3c24525de1e9c0b2830526e6063433982f9028e51c49854441800e09bc3c184f10a0e0bd422088b70ce62cee985821d13a709144b1c149031922de122863b0c7a0f8431687a7060a258c5be8b9117962f4c0618b3b08be22da4b1c63b0c7a0f8431687bf13a6258c11e8b3b08be19c42ad88e911662de41a08b8b16de030c99d4b798dbe1efc3168545072208f42ad88e911f223b449688d10f421e64a72870d2bf20dcc354874726f21ddc5e84963975a119c4b149d38f7e151431d863d07c21e843cc862d175e2f245c68391047a119c59d86e10682156c33894e511da23a41b9892d11f21c3435487472abd11063c1863d04de13c428382f52b4a56544e98440930750049be444185ea2de431e862d1306140422087e896f32ebc55482d316f12cee07d93191b1d1e0e283826f04120bd400387a716fe2f8c5da90cb155e0914912830517261e0c4fdc4f117a91e0e50189ff0c5a27e45e686450c82032c2c38783261527e60618467116d0c160b29373031a0c1414a49f7831a04d40a2947093eb051405949d9ab562a924e9c0070f4e578caf3850113c64bba4c1cbad154611ac4b1cb73175a2ebcae18b86919f04d40c64887828208fc90f487d84ae095414547e996de0b4c54f4729847611bc2ad4507aba209ba280c63b0c720bd400395df0a020b4c4e545018c7618e417a80072bbe4bbc27ec2d3139d0bde5d68bab07f62ec2137c20905ea001c3d087990c5a4b4c1378af515c626144c48af715e62ba431e92ef047a2bb417b8ad70a0e1efc2a2839715f2119c2ad88e911664df41e483cb15de129c6f494cb15e22b943958eaa85ef18f45768ae9047a1efc4c2898925de1e8417b94a315f10bde574823d0f7e26144c492ef0f4e14b4ab8931d068223b43618ae511a20bbcaf595f71bb20544577849528b909be96982f704120bd400387a10f3209bc5f48a0714162f949778501168213f4283c53f0d7e3b2227ec2410c7a2f3c5038a0b25de2edc3d38bed09fa05343618ba706ee52ac9228d9b2bd60bbc10e831704d2514c05380f68a032e0431e8bcf01862f945db87c7046e281c50592ef072e1e842808bed178a14ac231931d11d222cc9df8ed707f251fc5ef450197ca2edc3e382370a8a281c50592ef0f4e14b498e957111ea4914af582ef0d8605446ec881b095606545ef42b5841a5352137d2d304120bd400387a10f3209bc15a8be317662df44fb89fb0c7a1f041a2823525de2f2c2808b3d0a7e1afc3bc8bc106e60e141d38ba311222224443887b0a0e2f6c2558e428a0f0fec0cf872f24f221f428345018c7a2f2c06189f713f64bbc11a83450f820e443d087990d821ca45c881570a021de41b98383074e2e8c448819319d914065e0863d1796152c4fd89f70a3614e45ed819507f6209c3f488db10e21404194887d892a0b8c6ec472993ee27ec97786c1178218f45e587a705de57acafb8dd9042a2f4c24a84ab02ba517c5ed8ba3119e149446d8ed4898314e494342b584de1e843cc82b5071a126636a956e856b08dc13792d304120bd400384c1248a126415a863d0e5221f45978b37166a055c23184412b32260c59c487d8d121b5431e87bf046e1d0c17a87a10f3221f41b983750ef2146c29c931d11da23a440a8871125a22cc4b181570dc202940c283290e1a163408482e924461ad24b1cb6f17162e245c7895588c63b5a394c63b0c7a18e41c889eb141a055c39492ef1396269c70680c312a91ca61c889cf135627a4061846312a90ad61c882370a8a082417a800716fe2cfc5c981570daa54841b98383112a41cc5d28889056a064c3f344998f7e08dc5da8b330932) (q (ReplayFast.packedGroup 6 0x3626ae58bb49a4748c4a754ce18b4212c23f6c7ed04bd31fe2ca9120983b163c8f84b23802a3a9a513c68b0d6927de8788f0707da43b24fac16525e527aea6584f68e8b43c487b83f11e0d1b4ea288a0b01fe362486546bd9e0e43dc1f790ec8bf31e843cc87770da61b049774499858e17e21d2c0371da50c162c9826281f303e41d28a2706090e962ef95d8860b03e431e941f0f421e6436a84990eea0e94a2e8db3284e0c1407d43a5896a13dc31f87a72a76532ca2894c1060b19cc14940f9874a507c3d08799060a1b24aec8ecb0eee1dd42e483730706146c35e8799294a1d149ba80cb01f11d16122809113ea514422f80070e8a56e459947458c5a582497489f6860b0e9435e83a5048a0c1491295c5287e37cc1c68c1c860b348c12287a705261d14182950513ea49bc77243a5874a19244f586cd2a8a4c6424580072b6643c24f5c3a501921924a0f87a727665514591848b284e51444f54b238f421e643ba8e0d2675222e20e90ee8f0347f4af28bcc8c6b57f487843a58f325294a0f87a10c6a1b24aec8ecb0eee1dd42e483730706001c28d862d18fe4ba459e922715be4ba459e8ba303261e9c07d945101221e0467093d505c64a5c3e2833911162c8c1d2533ba9460a5256fcadf27c519a6a13926e8c6b1264a0f86690c6938363d087991c1935ee9228ae88cd3348c3d087990f4e13dc24586d508961dd4a9d84b502e256d46f995228c6b507c07d8d7b012251440038799294a1e8431687a70cd21b5419c87770eea0b8c1b9851b0a721e0431a466981f602440038799294a507c3d0862d0daa35ec3bb877506e6146c29c863525d22f943348b3c8c971f0c64240f9a676192c24580f8ac134ba459e55b997662e649c5c231271531fe28d93e318fd489e22f89f793ee2f8a63fcbb3176a1f0c98e88ef122a11fc335478195be4ba459e8ba303261e024fbc7c518fe4d6207cc24501f2489c4fb5513845e540a926c25504d200a26bdc7a10f320e0c60dc6d50eed1e069ea81cd0f021f1440e924d1835305e922951315ed2fe6adc84f68cd308bc3e083a927aa22340ca819317f224b4af48c168c6b0dcc1c1838d27c62ecc5db8bb50f7a4c7447488ef11b224546bd8bab17322ec423c872f0c6a19a42128934a7c72b649f1560786ea2e6aae5d5cb167d303600b802301652c96a5b85cf19092c0e2e7866a948f2c946068345160508261048a46ac0b06542908d0aac070324324863f276557fe1358624aa831f141d54209aa820d1410443278dc20c9a5fcc19503262fe2033c067030d577e3e28668a83f577c513941f09330e343d08799093157f687b83eb21d9507eaef866f2bb2187c338863d052a514407d825504d202cc00d8db3283d57e62cb8624abdb4cf43124c0ba662199a591cc0b067e2c8a9aad35524f9577e2f795850c4957663cc87a72b9957563e193369a07340c2aa498d868a0d044c655d1847a4d5e3e39356ab8f571c59e55cd8d921c8a332c7c50cca246c9a955cb86ea2e92ae3c37517452c3eaf18b0e9613578c0b88efb2bd62c22913c20d043a03e260ed55f13eb063491389f496970dd45734adf95b208d41178ade9047208c1bb837b1695208e60e837516d512a625484f68ebb208c3ae55c58f421e649ef94a30eed56be72e8881279922564498894981b2c9460648418b6a2102523ca47134156ae2948558a58b1efc9e98cd0918f14e43ba48bb847622ea08fd2c5023e231c21691a29177026445d4f199f36037c78c55a9829a07ca92fc7b524bd4cce03484830b9e1b7c0ac9332ab471834a42559b8a4622d2619c7c11865566686682af21691d160b28744ab0f14bc561557984765662a95c3452a5555ce11e855aa61f24843ab4ee58f5e1eb4a60930f050d051e3df81468e531efc36f8ee50e5155be370948eaac3432c276555f82ca5302a82c14125b127be17589ef06d9540e37083411d11123e029848e961b08ec586548f8f825412586c7bf0902523a57dc7bf08ce540a548c4672b990f761ee806095172a4457d8a8d05aa2a2a55bc6df156d2a465868a9105a62bf2aacc37b1325555617786a69d3b198474e5391a722119c2398a488587030c1614dd18bd23742aa0c2090682263a619c7b51865291e523833f146921060298840a7c314b49f0552d8b3e1882a92c6c105de0c4aa90c7c5074d546e263877a914b22941fa4ae195c2546a325c57b0b02192a608c7c1074d2d465a88c1106f230caa8ec5211841546e5b48c6e95c32da46288b6915c1545e36a8778864b055c19255158c1a3bf27a4c60d26c93d1e7a386610cb23d227a3cf470cba3d42a85c0cb08ad30be3df87c1185d3a263e08e88a9ab031c03047dd8f821f72a60c05b1c852b6611e8231046e2b62a55cd9b28a5528e2cc9224a8ff166c91254618b7e0f82a2ec05f1b653cde6cd8f36a83f507c27b5451841a5182a0fc7a709da55641e292eea7c72c2c1158b50a7bf165c91253c18f7631ba9c8ca4f08c2297299fc52f0a4e31023a2c1630e894cee2bc951a9c871ebc3d087ad0f32390a969c0cb09151d166918744a44f1ebc3d6922380fe01f411350cb80b20f9276ac6df07964e442704ec980fe57b22fcc5f9054d3aae04482269c874b6c14348cfa412233c0144e0d8eea0c343bd46bd81921af26ecc2ff06e1348e2db85c10525) (ReplayFast.packedGroup 6 0x14c42a585430a921514182850b0a1a26746298a6708a2113c23b8acb2c2e1a1cb2f966f898a38ba343c5bb2092089c12284f728fa1a1ab0bc4c518e926762ba840b07c10c1601185470a92151462e40238786597c29885470a86151422f966f060a585c9448411082e004c0118087242638bc63a8ce5105259cc22d899d188211d423b842b18c62b3471b824124a21d842a056738a8e151431e9671988211d46315617860a59bc920c08b082d31b63c881fd040e1e1c9204a798f4e113c276499d89d2114411348bda9de3a8a2d5c3ed1c1d0c16285966f0786597c298854b0a8615142628e2f18ea0c149488a5b2cda33944148c570856494471b43059a9a142428584c51c46596c46188bd18ea597c717853909e259bc1e185310a8615141828a4d0b5638dc3109251105316e437a85868b57151458b854b0b5619342438069194516ae2a28100860b353428484c51c46596c464868b077a597c717853909de59bc298854508ee11d418285e114f2188463685ab1c6e183c3048828860b3534284850b098a388cb2d88c1123a232c41d84c91a4a31d4b2f8e2f09de13c4b3783c30a62117c31e96710f2e19d43e98e371caa37dcb0b85bb194600bc4ce85870d4e0c1417f8d58933b1e442a28a7d133a290c0bf87dcac2f585ca9d56718c7a150c2a28df90f621bd427385871cae25dab37d66b0816152c2a28bcaacdb152c2a28c38acd7151c2a28bda8a6759140e188ab11c614cab34c5f10be61442b33cc811ad517b62f9858680f7152c2a3807b0bda1022b30c5490a8a2f4aa77c6250c5218f43e587350f621bd4a77565f8a620fc46518cc1a4264c6463e80412cc914c66a685310b361684b2f8ea307e23302b2fd65f0b3612dc745965d098a3a5ab24c4012c92594ab2fc3f12cca16a4b2f84c52cc1599625b8cb0acc3596c465883b2cba5984b31c4cd1a79598601b88f2acbf131425b8d6b1ad259762138d4e8a6314c46a656458a96151cb2254ff83ce4dc2298c531191738bc1f88ca28b1353fc92745318b2e38dc298842b084e10746728e291c2a15b46458588acb71a2c2a385490935353e2a385490d16594c6a7849aaca7151c2a29652acb3535cb2645318a621626711859d1ab2162465180312caf49c434585470a92230424d45318b2e38dc2ce85311ab1595632e8dae8a6316242a385450976349401b84b504c638a441c874f11ca14c2b29c74f0a61353671e8d4d2ca616847568427098a3a7ab29cd4d2632131468484291d3d594603e8083243910062a585470bd21002b22c0750805353671e96451a9a33241f883ed1d52396c2cd85bb2426004401e83e71a12138c0708e932c9a166c2a58545118622f4243864d09de1782b27c1c30a6559362a3854902161272b25c4032c93225c46f5647829a02cab22c4cd1c790b9e34a82e6ac871f341d744078bd2101ab20c7c30ab158fe3a885910c254d1611e9344ac7b0e7437987b0ac771b643d3832b04da0b3ab1cc63f2a9d53a604694e8ac6f122406492372c67017cb195635871a1df28fac6f10e4543068fa82869df3430486483ef1df158ce2e383e4ac4b18fc91b9625059558c62ca9494a7df064c9f793ccac5f1a8434e87b0ac5b1bd43d886a109d958ae0668363281558a62d09212ac4f03341665625819a0aa2aa5d2d50b76432c02f923685bb552c16e51d18fa64742b11c6990d2e1ec2b10c13902964bfa160c0c30581587e1bd9604abf71b7cafd561d96061e3c388561b8b2e17829aac7c5047a11fc9aa547d8dde1bb42c3480789061f1446e880728f94f7611c833f27ba3bcab0cc7d125954d463e793030dda1ae4391532984724d42238c239017a1f1431784712651585e10e845aa6a34d4407756158de6420ab09c2d92a815036119940ca66b4cd4aa0560d8f865832b08c40d08b9583e3de84852c1a23b4477892d122a1c243c7866aac1b08ec242855aa4fb0d1493e560b83da0244139560987025082afec3e128c257d62e187b0abd737e42f0413f837a0b3c3249460826704fc099839f25fe089c0d2939c85a3095c16855e784720ea29ccc63707961cb49cc937c96071ef458155e5851616f42f055d98c6223e2ae5c577219533762b58cdc80b30f9c02c921cab8f17c431155c58f421e5433f55bf8f421e54ab1867e964b1ef423f8b24ab731f04adac23d26a956b63d087950d0517662ec85d32529558e2ea85db2529553e2ef87ed8f9e1a12098c10b293904ae06f87ed00d5001609880050255551673e820f246d529e2f494a6a947042c084912e96a316dc442482390462d4261ac7c30f7230d265ec595197939660178e589cab164472a4f0180663c02a2ec67119c130ce3df8c32985f1ef461753df8cde4f7aa1fc7cd2be9507e37b95eaa7c71bdcaa753d58686558a9bec63726f94e3e37b95e6a70b1cd4ad64efb8dfa3bea9a9d3fd271d10e62a5843887af1ed41eb415582ae0552325c64b296d36ce2258db2a5174a2c8d1d1a3085610747d7533ba2b6454c2158f98a5e310748a85231883643ba913c5f7082147f65d596071669468e7dc841f23450d960448365023a06d262bd1fd08e6118462b5225819203da681c7c31a0547c60c980c3240943b617592f09d971f0c9c285589d4f091407b80c92b7d3836ae38bb29237246c9a947e5846a1f9248dc91b2bbd))) (q (ReplayFast.packedGroup 6 0x58a433f47918d1612822b1c5a11aed157603985630abe15743c6d20f0535158e13187591062158c423829a8eb322e413146cb8fa619fa35dc52d04624c8a33ed60d24fe584a2d5c20d251d114e36586bb0b0d0cf69778684865308c49a542ab8606495a0d6c5bb07c105860d881ac8047058419e85490a8a152c1948c530046117c22984e3098e13c42778b1b1916152c2a3854518aa51ccb198a5d14b616ec39c85e10a2a1444505954b15922fdc1558069192632341578c9482c31514194854b0a92314c27885450652152c2a48c5300461aa43c881fd040e1e1c58d867d18b2132c6b085ab02c2301a33ec5450652152c2a484ef18a5114e265802287b70c1c1b6433d804616642d28c8a8653008c22983290cfa1e643ca87970a92151422f833d187e293452784b90a86144c20583db14f10cf601184530e3a0ca433e87990f2a1e5c354878d03fa1e1c2a2845f099612e4263854328e614546f38d850786102c10a82170b3e1d9ca9687d3104659842788d4d0b0e095c12d8a7d148629fc4df833d131a14bc4ce43298a8a151c2298a710652152462e802309e22c741a28343185a30243e9925718c60c0c2418acd0e1709241d6432994e2114c2a385450eb20ca463387cd0f9630b43858c62865329c44958933112624a443784530f2a151c0fe82070a8a305461683291821305622985470a8a1f4cb38475994e224ac22980230d521e342a382070f0e1514b3887cb0fa6319c3ac8c2c9257008c35487910f0e1c323acc795125224ac43789210eb20ca61b9837b06ee2d9460a897b2ad20b8c1948c088e17008c354879103fa1e1c32b865d0e1529c622980230a8e151438e8c64933b1d6c9cf8c108cfb1b0c011454388aa31dc90e4513933a116a229c023098e598401185470a8a117c2298a710a26150c1ed86c30bda33022a1c0230d86114c2a385450a8629c4539845f1a76316c22d454380461694682451380461b0c22985430a8a151c5388a731a76144a2a1c5470a8a31e462045138a8a114c2a3845f18d9114eb30845f08a6144c271853088a759842a1821708a619f43cf84e50a29150e20596610046151422f8d4d0a861e7c3d086990e6a48cc00b8573149a484c3148c74a4670f0c0118a798dae161a2a1d6610a86117c2528515042a086453c87b109ce116a60cc7390b0e102c28b4811a90600dc084881092ef06cc3a0836c8e170eac60c870a8cfb032c111821d0a86117c3d8923307820f6c011854508be25dc39c859f0b3219f4568523389da143c22a4d85a46638a20b0c34302c131d69198c751b0948ce2138e369b0b150c3d8850b1c5134162cc8d049a9b19141ed845a9a0b38bc1f58e0e9983310423a923b18c517b61e1859f0bd931e6011859f0b4a38dc20e8e14835b06b40144c77842e114428c4c73868648fa636d21d18b7032c56684771881299e22a84570f4e267610e84ec905f085c28c453188aa115c3d0882e8a27144428987a127e90f7e0d9937a8047008c2a585490a8a0f7c636853118a6316c45ec4a50a7253d2298c99d09e213bc22f8531004631b41ef8545286a299c90e8455042e0f0428988bd0a7229fa533cc6d286a008cb2f85310a861e643d087af0c7a299a636c0232cbe14c42a585470a8615242a2845f18ba315427884ef163a3194636921d0f321e843d7863d000e57ac6e043df8046597c298854b0a8e151422f899d07be315427884ef163a3194636845709c631ca636c5450a8e152c62a820f01962b34241806918c631b41a28e7d185931ce2a2854714e2152c62a8a730f0e115c90e84e70f42190469d8b090d4e30241718c579c1648cc9ea43df8a62008c4ce965f1a9a152c2a28c7314b6297427784a518b21ab462b85130a2208540d881ad0f3e1ce427683df0b7600a49268e8b1ae200acb2b4c578a8a152cb2f84a514ba296c011853108be1314b368c57157a38bc2ea873914161462639c45f0a62008c4ce854518e6487422a80cb078222f44bbc97708ee2932639c53100462674b2f85430f321e843d7863d09de1294533d5eb2cde14424cec5490a8a117c011854b18a6267490e80cb159611dc61f499d8a9215142a58c530c7a317c23a8c3e917b115490e84e307b6085c28c87398e721cf42c346878c7a4872011d65f133a38bc4ce965f0a6259ccb2f899d004612dc74540238a961514011965f133a3a5c2148c390a8e31042058a4d18f21a1c1e185311a9a150cb2e88bc933b1a1c298854508be26745339317198213c458b806901f62b0a533cd4d0786008c343899d0a96151461c85471882102c7148a671c6e1d3c62687350eea1f2cb2a8c4894cf31d42a585451872151c6208a4d0a62150ca77499d8d0e008c298854318ee109c2148c73262e31d471b85f31b0a26740418a6699f716543a98a2698e70f0c2a18ce51a0a31cc90985f30026005cb234c778d0e008c1e185310a8631dcb0b9317242633ec009801708563a6c2f99647a9d653bc20b5617804638a2533c4d50072591a4cec4e50a1e49443124687933a151c2a2854918ba102c5338c3f00460f0cb2f853108be1a1c23b8acb2c2e161c2dd8e97085238bcb39d3191a01585e5059286933b15242a2854b18a50c16065845a8047008c18286878a9615242a28c3f18a611d423b8c5f1cae2b2a182c0230a92151461f80230786) (q (ReplayFast.packedGroup 6 0x50fc4f1497392d6532c4b949758f7e154a4afc95f293625d2b0bc60d13d1575eaeb8a80ac2726bca6589b8abaf148453b54f587860f14a7a55cdab9a149c2968a72ab9b270428f89bc9e9f3f547a780df223d570e04c8dd4ab7f0a5cad755a3829a1352aa5c2eb062554b61bc9484aa2b19241e083c301aa1172a80c215041a07baa77c3c1078618f422e54c98b0615c42bf85792bdd52b631e8454a93706a49fe547ba3723cbc1f7919289fb13f44b354558f42117277ec23d06ee3bf23bfc0d50efd301e1758c06a883407c81284fb204550f62b585770ba62c6aa1dc6df068a517c49f870ca813090c1c381eea80311e43068d02a7eb08dc92f945527a94806900831aa7af2fb4ab88b40a63f4c7c84853cb8ed21d843d853c389c613529cfc76319754e06118852125e922064408e74a6f714b41189364a6b31f24ae6534b8bfa0a9a287c50f09a948fe2f785f10f6148ce0ab8343287937be06186371bdd035e91180d6a4434b242c385f50599485e3ca86a6a41f17bc2fa934e9143107484344439142110a8a1c20f0f320b32789c0cf1e2544de35c86c50b0d44c65db949b17d144be9fd861aa25b1e541b7433d8f9e0cf27a0c5f51e8144a603a809ea1a30e1c96650bb8d1a0ba2855c681000e18a43e58684a0df37c405950018f2e1e9c3424f419d320a9404282ce9e27103c90e4eaf81920b3a755c0cb0c7a122490e4ea1817a3abca00960c9d0f17d468d4e358f964c3223ec47d28113366003867e8fc7091c90f424f860e495a04ac0950fc6093c85547e38fc6109404a912b085644b4720912907de3c423f1c095084a44ac215912d0fc642ac7209129226633648008e3521a139ee2fd850b082d38d601982891e2241b4891804d1c69390622296329c6b05fc0954849a9d24cac20947e3812a093e66c9001006610ac896842d22621094895824f1092021c2248e4b082a186c28485752176528c89790cb00e60ef489480530fc6213c7204849812a09b471a88492176109489585ff011a48841534849812a39ec89490d11b5a0abc424921704e139ee04a842b225a109489584451c69392e0438449082539066d690d09c6b10ac04a912d084a44ac30d848b091a42ec32680d921a20abc6d6885b9092216c16f4e138aee15bc2f04cd9812a10b42649130812b025421684cd098a400a589d4c9088a484c008801316260f9204ac42d084a10ac66c8013012a484c2628e129c571a2cb184e139c2644fa04ac4c5085a02542659144812b10b4789842d009a219483780951c69336625b8e4b19b210b47154cd99c8233640268865085a132c2629145012a41ba66cc42d19b2131489b4cd999b215b49098011085a10942ba83e5088a131489d4e67888a0f92725c42b085a131489f4e41885a13147894cd9898a10b466c8e35896e450a66cc49502161314265886519b138ae26291429c2744eca649136812b042c1de8033049a249c7a0809510613366212842d227641bc8a29143082e1a2c49384f919b137d646084a09bc309e41674dd786ea4d626eac19306f207326e3c33f279536b61578e049b3b0abca6d4d918a9e4f0a6c2d3cd032656bc43f845f104203f40488ef69af71a7c17e4d778ade18826b6c5a3052935361c681fb848207ba078c10b1e4a1584a8040eb81d607ec078488f8f7a2234447892d122a587269fc39502ae206a682c4792a2933f610a836c99c714741fd85058ab24f5c2824b9f8f7e2e7a66fc7d3075d330639d943a917711ec45d4cb98f6e568a649c7d3294932363b195be99170dfc1d64c0b890a302c95d42bf83f60afc4884c85854602147554c7985ae18c4631c7c32c1a1214642499798c63eea4cac997132a00a263ac429084e3ee2173c10f05cd31b6844841f210d318e8e1842b235d316e8df842b235531662f9841698ab175c2ee8586822304441134c538f3e13b2616cf9922a6107c8a84a4d949a35ea60bc5810ae61882489c373122530562ba856d0bc10b4612c82d0980f1bcc19c4bf785da0cd25a2c7c102b2337caee4b1ba5de19fa3ecc7d904e929fe127804b02fe51ea53ec0df013d29c62c98d6f2635296ea2088388fd336b45388e3514fa29fc52d87e894ff0e6c96794b11c2610946714a7d9bc229c43d787e916361a8c53e47e99b5a29c46f08a7f0fd20274111839d073e2dbc18f833f1b8e2b8c720809126e92c6e6d68a711bc229fc3f48223073a296c16a94b117264dd4547c33f15e91fa63d7839f073242043f486a3270129fe04e839b073a0e7c1cc8b73170e296c18f82a50546371c2be8dd68fd30e741cf95d706821fa253ec39d073229e65c48bab06822f12538cdad14e252b46ce8e4b1bc129c61ce839f1b5a37d4a568a5b16de0e645b9809d04da087c1088de105160cfc185818d15c5296e04e82af1b3929361d08c16948708d411c8a8e937f18dcae1425184a201cc3ea48b9917238aa4cec6770c4d22e645c88651ad922e62a888b9137e267405183f1197126fe2458e7a9257153c2a881ac917324ac715803d117226767159317125732e44958e671c5615342a88411082615b4929492b933a3a842ca8cfd00ea0eec4df8035049a098c4188e2b0faa24ac2668d3e937f153c2a8804b009a36424cec4cb1c5524962ca8925144d263601c8b449257042c0848dd5164e3a1a45cc7ad0f36) (ReplayFast.packedGroup 6 0x13b421b94031371054e507817707820f144f581530686082486889ae82a708dc3dc8545076e0efc1e083c504ea135428d931d11da23a4496819b11b248cc0c389af12ae05440ff820502b2054c29d8a2d145228bc276872b26b64c9c36c88f907fe0f5c38687110b5a127c356947884eb04940a6818502ae26ba0cdc2370f7215141db83bf078a21c40cd83d704ea055c37093d51c16511c0c2870d04a604242c685b100960494017924f09aa202428d883d10c620b498e8d95057223a4319948c84eb1ee40cd83d711a20efc1e289af029a135428d853b145228bc13a810b005e04bc40488c1093e10e6a0183ef2bb90f5e34786ab0e1909d611b87b9263a23a446c83c107860f140c28cc502a207fc516935b09da0fec3d38a2b00d21174065896a833721c411b83bf078a066c0c28157135e0534819419b846e1ee42a283b7077e0f14092802f09aa146c98e88e911ea09d4083812f1012218c0cd83d7033e067415c895700c61f5215cc6e127aa42ec386419b876e0f0c1e283df0a7626c44a989af03362b74a23427591b2146c01783c3078a4c9c1eb83df0a7626c4a6289af291a1c449ea8d3f288e0ae42d68109009209d4097880f10890f5e1df83c1078a28bc70583ef232106ee017858d09b505de354817713462a1411b87bf0376131ca4d8a7707ae4c7428e8a5487af23b449683d7068a43444f141bb82ee2a144d186a9138e131c3df82370a8a0f041e281bb2c3a278c5128397087224c41eb8343146e532c53781590d2623a43928983016e02ec061897f14c647fca524725872e29dcb2f93fd294a063c4bf80bb0fcd1a4e3df8237263a14ac52a44398f7e08dc1e083c3078a23c46a9953114ee117c9fe85110a62063c10a879f14c633b4276815914dd0f5e3df83c1078a0f5a0ddc7bf046e0f041e2834503760f5e3868cd10dc259720ddc931126623c44498d53074e23ec1ba8a4082ef1aa434984c702ee587411e81bb08722604a62834507ae26d221cc3c3078a0decab8852d2b420d14392872b0a22266a0ddc3c3078a27141bd852d2b421c94395851114e905de21c8693098e1ee435483c3078a4c8c28895d702ee278c56c92fd11da23ac47a892d1242224c0dd89c514ea0decb4041bb83762604a6283450e1906ee1bd95472d020d144cd4177878a0f0c28887b90d521514801837329fa1e5c3e981771342266c4c0898b133e1cac6a98379072e18c447488f90dbe1b844e1898e82ef1f4c1b983c5078614443dc8545046e4c7447488eb124226f41bc81bb02ee29d4541872b0eae18345284177846e4c74476892d0fa61e5c0bb8cd10e1e1c3437089c30b9e28ca4e1c3c1078a532c4f78a3a82ef1e5c1a181771386284c4f78a1093871e5c1cb9205016e030c8ff8a3913de28aa4dec9c5135a26f44e194c5072e1cacaec54fd93561aa48018373004a15fc1bc83b3054e276c105836ea6474c8c9fe95d713121aa439295a106e61e543dc8545046e4c7447688e911d624b449087570c0653f41bd9617875e278ab09c6df0dc25542a7ec7a10e4a27144d68397298a1c3447c8709068a18c42e489e30d96270aa62c3c1078a1b7c3709612a6471e84392879f0f7215141e083c3078a063c10a821709da1174991852d130227144d689b9136e08dc1cb81590dbe4132991c3c10f3e0f1410a84ed04161e5439286a92b424c8c4f192fd06f623b44c089c5137224b41a28cd0a6470dcc1d9530f86d20dac10587950765413631b94c4a0070efc1e183c52b421c94396872b0a2228f41bf91788d2710e435484c72936292ca4d81250f72160c2b880250afe15e400c83c12be627cc11b872b263a4c8c4758373124207cc3ab9617015e27a45018e57048227b40f783fb08c6063c2824439898e10e4a4d814d0d25347e98788ea9497147c2948a4a8d270efc4f9851f206910e635483c5099e10e41b983031a3e575c8269003021e568439594fd0d25568635d9323046e260268fc7b907820f0c1e293fd0a2208543cf872509da0ce435d89b9135e26044e281590dbe0d0c11b95a088731ee41e083c3078a5a5480f901d1a3e408c812852d2b9a26049fe8511046e063c10a82170f3e1c943d084ed08ba26e421c89b6ad2b0efcb4a95d720695a561e183c507be4ff4288820b0f2a5a5c1bb9694ad2f26c41bd96958766278ab49d61d13155a463e387bb15015a3e50f82d514f5219e34a8866ad1b0f041e1968b8916124cb44c0cb08b94ca63dd9328ad0f1f1416a866a9d9711b43178eca94370b6416b961d143538ae01a8e2aad0b0fec940568394760f7c53256818e561eec3ad567f84361ec2b3ec6f3066d219e087834b05d2219c429567b872a0e441a3567987660822b3bc967140659d616c82d72c3a273a2aec0350ab935be01885931ade098ab39c7b90f0559c607c934eacdf0dcc1d189e32cdb1f441d74cfd85d60cdc19a879f19f9597e1e183c50f2a1f342888a76acbb28dca658a6e92bf146c296851f12bd22d628e88b4acaf1b543be4d8586f23612aebd5cd2bae271ab0ed61d2856278ab0ec9e32c3a43444d5561d93c658744b3822d2a2a160c2b8857f0af20f041e289ed141e152c05e93f313ae0e54af7846f1cba23a447a96551a7e1f9c4c4815102be4aa44f8879709d959561e183c5032a064c4f983df13b5591e0db8540ac3b)))) (q (q (ReplayFast.packedGroup 6 0xf0c3c185ad12d2301c17587d910ef085422e88138f424d9a2d6c7570b5a287c3ecc0c314b916b600c86f3078a0f0c1ef83c12a1616b422f862d0f42293c539968f14f6244c4f7449980320094512897f0186301c1758a63042a1264b3e47838eae006401287d90f06288460382eb01860854b3e8a5f093316b43d0849906e11f6600c86f3016e0e841e083c312da25a44af92e901860dcc4b8945513dd1e0e3ab8201078a0f0c1ef8783143a147c97e88e911b24d6c50b851f25fa23bc48a80191a0a0fec23c860d2cde2864aef862d0b591e0e06182d50c62006437983c507860f7c525940125d229241b985ad0f4227ba3abc3c10786284405d80c312d628aca858eab0b5a117c519862d01f228a4b488a3105aa4cdc3068a368e4b1bcc19d4693a89a0062347c9e306fe59b400c463587860f14b414633872e41322a9c6e106821c32231c79f0ef110f607c8682886f470c8d284251f7509d66a4917c82ef1ef40bb419d88c622d2076c0f91d5d006600c8274813703e433f401981da006427889f080335324076809b0e860f041e284f72996006422f8989033a275ca9888ed125a21c43df83bf07820f141a186e11c164f5438685cd07de1a3435a9191123a2304a4b43ff80d225aa0ced4c907820f1427b94cb0032262422f942d13ad006604d83c109ee0f0c1e28a67299653243df8437077e4e440ce85c9003254c4476892d1c1628bc5158a2907f6466a00cc7bf004e007c01280191336263c4cc89950a3a154c47688e9125a22ccab58ed72d2506760ce85710afe0efc1e090ab0c6906766e7819d077e0f046c743d787121de20e4c23729f5067604d849301f25a32076d4c907ae03b4240847312dd03b61eb89670f7e0f5c04d953d086e08eca3288ef0c560ffc29f86330f9610f44f989e91356072404c89ed2a2a53bc4e780b71d9a03b44f1819d19b110f63e58773087918ce1df83c11b9e124c6c7443d93e627a44d581c9013227b4a8a89cf1d9a4c244f143ff813654f41df83c50daa052426a43d787820f0c1ff845f07ad0ffe1ff809b086e29cc1df83c1078603e42d68a5d149e0f2c1fd918c87ff54f404d87bf086e0ffc1d880f913c608f4ab988ed11d2234445985ad0d1e1a4c31989b707f6556c1e5820308791a4e2d687bf0dbe29641378877143a066c517468f8b5a1efc36f8a4904de21dc50b819b145118ce0ca87bf2ae623a445988ed11a208f43198ce30f163b52319c0f913da16b61e083c32d1114c63df8d5288cf2474513443fa622155a21bc53929e90ffe29f83bf078a1b54ad143d7aa164e421e7c1591b010f3611b89ca833b15c42bc94870bc1066e0648de08137026ca648a0f03360f34a8a819d2a2a160c2b880250afe15e4af889ed1c320d044eb827925da0bac15493e8833b08f43dc84f102920dcc1bd8377135627c44f689db047e119c0ce855b098e23b418a88d105d64de44eb43cd82920f3411e85830ae215fc2bc95f11406273c16a83b6879b08f43dc84f1078627c44e7826f13da3aac27e87b90b0615c42bf85792be2259ca3284812b7223d41a0889313ae39c40b292d91355066e507809b2992278c12383ad079a278ca43961d06fe280c3dc85450b0615c42bf857908fe52dc47895f113b61cb40cd43cd93c608c4a3a838713550ede3188b2484df18dc13742758b0615c42bf85792be107261e083c308660fec1e5848d238906761c093f8833315242a38a6482ef173c6394153868a552204dd4c9077e0f0c1e28177141e054c0db819913d2026c1ef854109aa04940ce8a752ab2587413a89e2813727a40cc8a0f02a614b43dc8231263a23ac490929711d221ec0db81c913c60decab88993147e1cb46ea8e7525f25684925809b295107261d0961d0a5a1ee4118931d11d6248447488b3036e15c42bf83bf07860edc1b9862926be468cb2a89db139e07243c1952d1972259c2128a031d564efc4f643b78a5a1ee4118931d11d6248494b89db06f23754a96860314890ae6175831484eb14b43dc8231263a23ac94b8209147a0dfc012857f075a0ebc153820b225908261bc92f6840b0f041e28972833b1ee4296819504624c7447592972c3e5874b0289e306e606740e4c231263a23d42a289cf072e02ec9028d3f02b255420cec70b12cd066e4e783970c62584c47e4199941e054c0bb8027003e009400c89a1132a14b43dc8231263a23ac94b81b7077e0f0c1e2819912ba570c04c899107be266c2a08195039213520ccc23107820f0c0cc89992a2a395ca85898b133e117c318860d1c65066629687b904624c744758921252e23a446c88b310f60f0c1e284632d0a266c1ef899106f237549e6952d19720a5c212899f277e4d244c541538b0615c42bf85792be6283c3dc81770a8a0efc1e083c3078a08dc0a989c5029a135428d853b263a294453a88ed11d21cac40a8871116654f453694cb146a0664530819b29de1174541862d000e50020cdc3c1078a532c51a8157072a02dc107821d01961f9c276897d033e1e5c7798a3f070259e20ccc47302ae256c11b83b719c63b5c1fd820103320674511843d087e58741e683cf0f1e0cfc19580670fb1054e11b8a0f0f7205dc2a283bf07820f0c1e281531026205446688ed2a624c7422f851b09aa0534a6295cd07be4ff42888531136208543cf89b7291a) (q (ReplayFast.packedGroup 6 0x1f0441283410dc207e203fc07f1419287e2c389450bc128761198069265e2c0a44ec5bd04ae166438d87152c4617f42c345bf8b7e57d219ec5b500a60abc1ec889d04e1006600c833c943700649104a19803244da50bc0192879284e00c93fe942300646464a0f80323152229c01908a5280e00c8c188e73006439c4829803220a24ffc0191635058600c816093f3006494e41a38032068a4f9c0192ac5176600c85d893e300649a849ed803251f24f5c0192c4104ce00c81328bf300642fc49e980322c3a4f1c0191611276e00c924c93af0064a5548cf8032233a4e7c0191a75272e00c8d12938f00646de49c5803251c24e1c01928a5270600c939c826f006409b49bd803249ea4dcc019259126de00c8f3e850b006414249b580324c0a4d8c01925dd26be00c9238935b00648f946e580321b924d5c0192559268e00c929493430064905499f803248220b5c01902d500a600c80288b0f00642c348498c36212491396269337056464f49998f421a124cac2192cfd23ee11888fa932708c4b3943ab84720eaa349c4270d251a3e3dd868e932318c4b43498f8f7a57ea463c735118d19f611e867c91b716645a845858b0a236a4c5c63f1bc1262601a891693071f4c9394981847a290a4bfc16917ed25f63e38c3492f30e0c87649738c823c4a011c0231a6925c60118db692df008c70e496d804639e24b5c0231ba525a60118dec92cf008c6d2495f8046359a4aec02319e5256e0118e7e92b3008c72f4957804639ca4a9c0231d0524fe00c887d25fd24ce1ca9532922708c497a48fb8f724f820aac25302a91f761a287dc91b71bdc79b48cd8f8257a2464c34522cd22d62408f3890ef08ac92f45c18b823b9242ac3431de5209e19f9072904b1f04ab54813819648721d5c2d30755160ea9883430b0623b23c2c25b04ae59f23abc0231bfd1c962108f2e8e3b08fc0a181ee876708341d947178f72156a373c247257d1a4e210842d1f791a3e1bb95e685a3035432482d08ae715cc2c086248b570cdc19a87970b5518d63cf879706fe1e141b646338c6651a2310c7bf0149160e3708157102a21c4496818527aa1c34092945a8aff138c0de457986da0da42fe86ae89fb032c60944a3abba24fca0144718e2e1c743d843fb8ce219e4b1143c5a1e248c487a43c39f4a46140e1902081e3070407843c182e21bf4a9d43bf8f8a32ca0ccc5970c41007e78d83ef22f50066a648019077e007ca2689e2803f0f044e7801f05aa06621e0c3bf0782007c3e180192a2a58744f681992ae6001c4768eaf11a209e490889d6877f0f0400f8967077e59d4238961c8333007c0cc93548783007c23f848309fa25e21dfc01f03320efc1e089cf12ce02ec16b8c792c1a08ec477862b01de009e1f7914e804b177c146401f8c6a06642c18027004a15fc1df83c107860f148a7915122aa007c156951507f613e41ef82fd0552448c85f810f0d2a27b449b83cb109e232425143fb803e54541df8199078645444f689f307f627a200fc0250afe0a9c31a801f0af20a1c0cc83bf217e42bc86b82af139d16b631b89f888e306641ffc7c72b690816003934e8333066427a8018833326241028019033251342d689e283330ffc102869313c608d400c83c10de606641df94c908fe1b9c9ac960108e21a3cb3786bc8dcf08141ff81990d26278c11a85c908e31934012857f05524fa423843ff87fe18d600c86f30d9e280c2b8c7cf0bbe1c8a1ffc0190ae215fc37389e3067e28cc31a85df0f9e1c8c3d386a307fe18a2373c69304091a3e9ab82d51426289439687c526ae0b5432c93651dfa4f8428d8a1d293626b231ac6cf003113f61e083c308be11a423f950b14b911c62c185710afe15e4af78a03139e11fc3e386310ab64cc4b4343ff80324d6437989d6840b066400c802509fa587419f82050c6a0ffa102c3c1078a1a3c10294af2c3a545400c8a2d14ae1bcc9cd8a6b143611c42e496008d1f54541df83c10d1e28ac1e58f268d1f0064012863584f21c9410e938c89fb1a3c27e80190bbe59dc1df8f0689fb006431a86f3077e0f0435e82950dce13f439187d113c51b9e00c871d061a13f4b0b46e38f421de2347c06912cd18d64b3819913ae007c2bc8287004e160c17e8069077e3bd41df831f1e2118ce90688dc83331a3c19f819913ad12662ad88e9116625520ccc0190de612643478391078a0f0c1ef83c1180e0bac4ff8151042a0874b3e827903325a4431a845d0eae18ca31ac019180e085417580250afe204a319ca5914ba260c4db41998d1e126400c82eb2cfa09e437989ff07820f14a65823507860f7c1a4969103322874539826f0c69066600c86f313fe5a44175967d04f209b4603821502a20f141e183df0782532c0cc823507220d2443b8a69143e256454086370e561d5c4e095d7032a0dec3f38827104a18cc49c88db10aa1b8c373924b1aba4a023abc0250afe1d5a43bc0190de627fcb488c0702a20e444c1801905d659f413c8c07042a00942bf82a706d20e044d5475787020a9c1b4449989321a3c2d6c33f13ad1266347833f046a126400c82eb04f259f224cc0190eae1bcc2d689ff093116b605b8019004a15fc1e083c3017602f450c8c0705d621da24cc0190eae1bcc24c85ad0fb31f3c2ef87838d9e1c8a2d6c757016e0064012857f0782) (ReplayFast.packedGroup 6 0x22e405182530e0e131471f425384a6028c1f793cf07d1094e05185af0f4609ac665858d12960fa41dc8c970aa2326c129868d1c4e174448e864d0cb220b46888cc28aa3252c64b80a307d21e8c3d4879b0e4611b42a7855105fe32741d18c29079630aa4a5c7a30f521e6c391846d1d8e0884136833b1499246e11282130aa24eba47bccc10b0d20fe06f8a9c8fb3008415447a38286131c45c4497912e230424b4695806224921eac55109220f522a6c54d1c3d184601a96308a9b0fb4652446f8b2a3b8a1ead1fb1b71086e3a78cbc83df0b5448d414387aa050c5e041bf867e30020a1c1ef0a9a0f540a1861111ee27fc0df851b0f4608943cd821307ae1b543bc83730d2a086ca72845f08de1f6407f8ac08fb307bc4ff87a311ee1e6c28d86d50ef20dcc2a683d507ae1a540a18611037e086ca72846f08be0894109852101fe2a5a34ad51d169d184658f8ada843723dc3cd87a30a361b543ba861f0c3a0f5419f834504421ea42b889e9180507be0a181bf07aa1e6c3d4854d03de086c34a92cb13660d143ec8a448437146c109821b107d07be28d8213043618440f7883f829a252a0f7c3d50a36084c10d854d0aa229140a6961903de26cc1b9883f29c9292e0a6940894932b1c28f8ac08c232cac0a1c1430c2129166228c509367308428f8c26907f30ec28f8e19186d050e110821302860632308c611037e0f5428d87a304421e6c3d488f7136613d45af8a45107e2d3c1a08b470daa4e3c19d8775050226d2522c61107aa146c47b87a3148a0f5c5a74a4591ee146c3d1879b148a0dcca8b4a459c3227fa0dfc3d5037e2f0241fc83f11ed06fe0df861187aa153405a41bf837e05343084a4382b2072234acc3d162918461ea8b3488db1e6c109928e837f0f5428d8213043606fc0f68b350a36086c10981bf03da1a542a683d513fe11b430885510386122c67a48f787aa153447b8c4d1882149c5ad48f794822d8428f8b588c23146c10d8213037e07b44ff83d50a9a1544308869587aa2f02308c46d1c9d06fe1ea8bc10a3606fc34a88f70a9a0f543084a418a4214b462348f78f461e6c25c87748d2b06fc2a685512542146c3d1879b11ee1a5473648f7837e23dc1ea854d1a8923de28d87a30f363a4434ac6950daa1dd241fc7a30a360f5a34ac3d50a9a0404308cbbf0a3e2f1a0dfc51b0f461e6c31381bf0ef20e340df851b164615342a7843509663a9426a446d88da2d742908c42886b15f42b78624837f189c301854d0aa24a841ea851b0a9e084c10d859f0ee218940f785750afa2c8ca1384b3255606fc3088695086a0f5447b8521166910d61ea854d177d06fe28d8213043607bc2a6855125420f5441f81bf1a5a37ec72481c51a5106fe28d8213043607bc4ff8435037d27fe1ea854d0aa230dc61c852116a906fe2a88e4f0a36084c10d81ef037e23de1ea854d18822d6c27d81c51c0106fe2e4855111ee0f542a6855109f6310c5ac8c370c5e06fc67c483f8436146c10981ef07aa34cc34acdfd038a2cd21eac69507aa1544520841b107e38c2483c551091520fe41f869514820f542a8848b0846106c7528cf4907f1a545208421107e27fc5ab8e388d2b15342a889070d2a1042520ce1707aa154424589ff1cc23a942148cf089a7168431243d58f5a1e6c520867f14821eb43cd868509a615442a683d50822291470b4a4189a615442a683d50822290498b8e16948320fc678867708523982269c5510a9a0f54208841b084610842698a410cee20fc98b8e3894831eb43cd8a4089a7108c20d83d50a361eb43cd867f014615445248ce71c3e12346528a431ab6134c2d1821b0c5235342a78551284e0f8c5254a439b6232945218da1283258dc525c3ef1c21290e01888f307de20c452183e8949315447528a4519e9252e1c681ee87ab1eb43cd83d51296106c2118a419c3e290467a494b929617cc1ea8e61085233c470b87ad0f36290698b86848b03004492c43d5929619dc2ba85810afa26d42f98a4107aa15b498c8e1687ab146c109821b0a9a33c41ea8125038607b45b38b3c9483252c2a884231482339c522cd7f091929062b693191481290e41e8d9c9483252c33b80a30aea153c2a883e11ca528fe345868d1c4a2c9c6e5494b8f361a5441f894b1c72108470b49ff93fe109c2108e6093ff39b420d8e80929715b42c0857d262e27fa41fc83f1a0e108c736483f885a108467846958ada15342a892a10826494c71c842d19cd09c637593971476138434a883f04e1143e294894a8a17142c287428f846a209ca81826d051d28f63dc8ef094771bacac64a3986ee52f21d9c63513de0ce43ca83b287b70c341ed41cf846a1f040e74a3787321f4cb174a35885a43e2519c3e71b1d28c623d8529268d11f63db860d08f90a3e2e4828e945f23c4b06402584aa095c0124a2d84320844b05405d80ba36aa1ebc7cd0daa0f5a515c08d0bfe0a9a0fdc1a7070a07ea514c23f25c607aa512c0d3005120a611f821503d61c7605380a9133d158e29d81a90e390ae61c082b8889f17cc2d085bb2426004400983e507ce105c22788290e7249443d885e10f92158a511c0df0062296c98d4a21a5224a8439e8083007a3824057929f0a7607ec2618de680030004004812c90b7216c7024a0d8216128203fc03900fd0b0e31b82c283f3))) (q (ReplayFast.packedGroup 6 0x11b271fc7cb0cfd06be17f8371035e06ac4ed4e39936602ca719c639198538c60408381054538962df83e70dea26d270fd25703790d8e1b182a49c3b0dc41c742ed85da363a04dc7cb0135385e7088cbb1b4a0dc2708cc93071d26663ca89989c0301741f34dff848207b26cac71512551d963b28d949bdb33a41078dec9bfb03d407982269bf7311408f4df999d249bc90182411bdb57242ba892a8a07083c281921e9bcb18743e5861f0ec6374e6bd846c9ba3114c39143df8a8212d41ef4dcf8de64d626e5c7c9123536f637e84f6998b14b46624db981ce48ca6dbd3d928bd36c67d68fb707de3ae26d5c4d5095200a26d2c5f11b431cec2c346f99b221be42c34d0789aa139427b4c319d0e0e049174bfd97fa341c6184a8d846e2a326cec9ab09a9366639f85869b2f00ec9704d958eda11b26c0c5bf07c935fe81b8ed307de40b26bdc6fb0dee161a6b3c7391abb058428b45fb8bf611b26add41311d1354e25481229a9b36449734d498afa1bfa6a2c4530be211c269dcf41059534d62fa85869a67364427b4d2d89d613da694c383259d349e74e955c9a271d8c3b5846c9a2345d478d83ed22e1343e2d1920f0c51342e92b84f69a0f0d0c5854cf9841e0874281818c99eb21f44d18c3a99e703e4aa940ff8422088c07f4cf18daa12a409e84d499db03fc11186d299cf3bec27b4ce3a6b2189a668c79d0f5e19fa666c1e1278613da580cb01025d278e8df94d31e650bb613594b9037a58cc02f92570dfa278c320965105da276a665c6290e62161a661c7cf08a633064f68722996706240c58226803f007c8b84ca9875a0ebc10793b8994b04e44e24ca194aa29443144c9fa4de491a4c9c193132532761b7873f11ed326e30d928a990b32147d24c9798761e7c9ac408b811653aa646d57f0d45321607180df1e3931ae3e58cd89827304c7d44c358cf209b404e887d050e15d465d8715186a4c0418a4c5584da027434f833114aa161a623c083082a02cc2ba929f187931162a087392b21297e52f918a93871bf40b889b31385310e13589d70b0e1e7c3d38600987b09b404e8227134224aa61dc6c90f921dda610c5a3184130e615088f790fa09ac47b481989de06f23d8c79f0f2a1c8a142c1e103ae089a0b9c0c9073e02a40d388190f620a14530816b133e05ca3d1c0810f464dc261bc94b0d3e0c623d1c0810f46076c02d87ac986b167c1fd862896cf08fc90c43fb8c3e1f2c1fd875f16cd30ae1cf82c70b7a17844f685d098531d9c4a54c21a41e18924dbc87d136d13a627483e29833165ca784c138e0e3eaa4dbc9b706dd300e2f8854c9803165c66685e097ef114cabf4bd98e2a0a1a5dfc9b3015d2d9e38a858696c3068c1134115822a00a25afc74f0eaa43aa5aec9a30ee92d665728ae315da26fc5774b5798d6520a5aacaa3153e0d045584b5181f217425a3c08f00512cae39c8510964f1e5c3d3868282e704640b947a58f4a145a58dc4ef09da1e5c3cf87a70f561a0c4de455f963e157c58d4b238b26165482c4b218e9e2492203c8971182101c005849c963f038c01a8d97161d2c6e071807519422c3a58ac65d1ba12c3e01a912896130ee41de90fc95bb17a4aa14adb86ee2cc256cc149062916b65ec8bd117062f9c2d68b9695831ce428b44978216070c0198497101204ba545d57117c92a160d78a83835600a2540c907284d29ee135862894ef29dc340931701f529de75280fa911743c444590f894eb122491d4a738c620b5c5814a6f88fe4e92536c48107fd29ae107938294d31f3c2ef930c94cf54c493f927c926b48cc1f78e0a90db09043d8482f8b764122099c167047e04cc0c64503826a051449f43bb88161cf4417845c87670bac1bf83b286b313c41e0400f8e5e08c42ab88e911b224d41dd81950a0623ac94b887b11da21c41c987bf1a1e342c1ac83572a1201d4094812702aa525c90288cb001e21b4a2382e694cb0a7c0d793ab0599298e2d08a1a94c3016c02b822694bf3c8c1f7918094bb495ca5c4a5b8112089a52cc72d06f21aea52bc65d178528de20a84130bf61452372c5970dca571a130c59304c1028e0518a3680bb028c02e489d814622722dfc0a30b7d287e0518a1e889f028c22743fb81460fea238c0a308e1035e05180d694ab028c91f4a5181464f2a088c0a30221293e0519228948b028c6424a3f814635ea4ffc0a32c5926f605195ea8267028c09949b38146488a4d5c0a32c5d252e0519622928b028cafe492b8146430248dc0a32c79241e0518d989173028c6fc40c18146030234fc0a30d3d1ec605194228f5b028c4de411b8146046a3d4c0a327791e8e05192348f37028c4a2471581464b6a2e8c0a3135516be05187148aa3028c928454f814649da2a6c0a3245911b605187b0844f028c11343e9814658bc83c43d5814601741f242538cba35ba110c35d05d62c82109ca2b0cd9050eb2389ba8147050c45c84c5194a028c0a188b90442153c10980310f461324262818d09ee1c0471f8595147e5252051c0a3028622e42628d5a844b06549c040a38146050c45c84c51bc9028e05182250f463b1c0a188b90a9e1ea4262892b1952153427b8571120d08960a188b9044a13142648d26844b05fc0518289044a1eb4167846d1d8e153c27b8ec70f461ea42b8891b15160f52051c7a30286) (q (ReplayFast.packedGroup 6 0x457c4c95073868a3ebe5c08be5179e09bc5eb4ef994560032007c521001d1d1e2ef925304ae3dfc9299259091258cc12b8cbb0f9e19c422f826d013a324c83982870022006cb149417052a137453d85f114aa1b6437885ad16b21d1c5d98bad16e63ebc5d74747a87202743dd86bd1df2007c23883a322ba1d1c85d83910a8a4e9447688e910e223e419582b316dd496692982570d021f6c00c52538bbe0a4a926c26d013a095c143892b134600449378ec90ef138ce3e5826d013a095c71946f98df211b28b8d1711731491e9d2924d29ca47c41bb955d172d2fe6a3b867f19b253045fc86bc94c309b404e8a0b14c120ce419825ea46b4f5c5db518da70a2f6a230c87d0b9219dc4f9918d0e1d0ff65ca8b81179e2f142308bd68343546c70b4107873a1f2c6fc868280c74e9447488b311da20548b08391046e15145028a09172a2f3c5e28bed02ae54a406193bf1dae14a451c81c90fce019c03183fd020e0682917cae515d255bc57b458395be48d4917920908e6160c5c39537176d160e8b094e5274a4f5c1b988f50b06224c5979549172d47c65f68377174d45b68b68ae896972d2c9238b8716e62eac5db8b33175a2e641ca81570a561efc8f852478f8e4e94a7288ed11d249349728815125a22cc1ba8b2f166e491c5964b4b95d22d2ca7252518416085471c926e926b08dc2aa88ed11d2205449688b324a22e0c5cb8bb917da2f449be91611269494611b855511d222cc476892d102a1ee49268a39170e2dcc5db92471759493647488b311da24b440a8ba7170a2dc45ce9247926a4df291fc3c91bdd23ee1bc88faa4734f5c91c8bc716862f445d483752a5548e6ab88b35166e2cc41bb952aa38b4714574523595d22bcc8e2d15f23892c465748af322da2c42918d4ed172d126624c8ae8a45f2ecc5f28b9124520a3a916c52b0aa91dee3e5877aa453459c5d944e984aa0914971818d09d21c744f18dd9240d489e05380a90051488e7d5811ea44313dc25d94caa423574c5dc520da2be2ba2905cbc124132eac5e395711669481e8a5875122b947fe07b82270152068a4c9caf915ce264c56b51f3a84e03ea8e6c37b29c9472675594c32475329643e8ca506352c468c08b11268947168c08aeb08e64d128d1cb4106f62fb2027c375009d20a60a088292a0946363548e1695e30ffc5f2449995c62bcc5758aed15e21f1c11e8498a25344a4579518b9df62eba8c0caf90a522baa8b8c19d176145b657c837715cd459eadb8be6a2c31f043dd8bec96972d2c56b515f95f20dec56b5129847a1f1c577912915c544de2d0862924261cd4896c01318b144a61378aeca1fb50845d14e19976e2f3c70c8be4a1db2f04ae88baaa1a71d7c31450c187da42127cfc4f70dfa2fe279dc1a31e75335e7cf842d22d927c666b82628ddf27c4377935897ef18e431d8bf68e2b027438a50bb96fa2e445e989bf179541e62df8e009f0346a47c08fb4994b052c65247a584321e92088c1a3022115e6175857898db31b47b750738de629546e84faf846e1ee413740198f9e400400c859f0e45106e214841b1f5d41361c7900385d64dca230c461137d3ef678583ef21fd145eac885169c3b00ec93041e583ca38727d6d1531e2e0fc48ac4371871e0bac1b84fab878213da70ec3011c393cee542838e87d747241f591cd07e23cea1f5c3eb07da3d427d4c5fd05493e962fe846c9f370ad479c4f7f8f9e285ca3b867f0e4618e422945a58b4a484a274c05d09d2089a4a2c7b123ea25127a0d5051c713ce617f83389d0316e437f4e6d848a3a0497941739d0e17d4a0c80810c5241bc0b992fa9c670a046fc4e178f961dda4e5c14113953846505826d013a09049908e829bf3187430f89a31ba5137612a87cf0bbe0a4c136809d1bf2168c3388e1108da246c4f6920f09b938463b185f10c5113762ef829304da02743e78f390022006c02d8283282e27c426e92b124dd37e612a87cf0bbe1a8c50b8c8d0b4e38ca6c0d2071bf129d601d92b104aa1a0466895c51bfa058c4cf80a7013639b24e1d3190d79241e6b083c11a311d2e2ea85db0dfa495c3a5890705d63842483c2410152270a3a5c7cb0f3629d46c0874a887b1f2c21e44dd99764d24149828709ba241c70b4d3384ae1d8c38a8d329e7f1f2c07c86849e7309b404e8287273e2f6279bc24526ea031c06288cf84aa09a44674d339a6626d263fc59318fd3c9e7bf809521a5313e4d98c4e9e27175433786770b2e21f478985869e3b139c22a4f138be6487455e4efd9af64dca6eccdd9071d028e1cc80a31296135277ac39f059e0b2cb158a4e9de74b8c90f8e829dcb1efc975946484430c5c110838e9dc713c437f8d9d92963672300c6010b0d3b56108821f03193b36741828a9d8f1ef438843e987d213526ccc3710e76366274ec08308b93a460c48e389d0716f44954e81828a233a73fca550c4939e6175838e858f0b1c1454da18e761cfc507454f873611b42a78da0827b04f401440ff81fe282ca288a8100761b4c12092d52ca202ca729c79f1ca539ce3d5839b043e13b425d812109720c5a738d1530e0e46ba712c7cb1c4a11b2736c1af1c21125e80791611f36457c24b91628c4729543114e61a60a1c8c37982869cbf029c4fc43638bfa0d8a729c6011af5393e09084d49c931d04a9a4d079a0e) (ReplayFast.packedGroup 6 0xfec30f87cb048a49341418f37119e3d04010818918690846031824505260d4414a826d013a3cdc01d821102ca487c13f89b3138238e2108c063052a091427e83510526026cb19886521ae084479b803b01e619e43ca800704da02746498f410e3a267c0408a751c3a007c411906f00760914136809d1e82267c04081890e3a059c10a8865188e16b42748517098e510c8ab4211800e018c1a88293052a091466c85a31a1e18a465d85f1018a487c62a830f06162b62062c29304da02741228bd91b2a006c9718cbf24dd026e03182452616514453080c51cd900962ef87cf00c609141498295004a585413f921f061e3982012c063052a0a4c07f80250f9e091404d84dd1efe0686149826d013a0a541228cbb1a1e0a1c49588290cd1026e98a868514c2390a031cc9300c61f2c17b809b034229341ce82ed0baa03e410889f3020e11b422f84890dfa031c3a49129046e10f45db8b73175e2eb43df826e887b08dc3e3907284232614503834513bd068604d82f700c61f2c0d0839d042219cc6de95e313e611b2176c27925f5068617b809b0b92018c649821108be122433b82ed10fa43f44f9823503420dcc70c94e52a062e420d0c7cb03410846031843d00c6026c33782f70baa21f410895b31bd61bba108c09b0cde0bdc2ea806309fa13dc108858281370bdc0318c930da6293479f874b01351b4e17b80630f961b4c387874b28ee19fc6cd8db3120e13da3a5c6710e8f38cc149470f9e7e018a369c2f700c61f2c1a886d3073e18fc97d930d04fa1bbe2c184f68da70bdc03187cb052652e45fc80631e7e19c4149826d013a0d4417b845f09ee160c2e28a5101820a0c24487cb19260a546998865229633c461a814d169638322c1c61f0f9626d44d18d9085ef018c07fc5df06a21bbc1a887cb19a251dc50b8c8d0f362862031c06325f6324c17b80ff04f2293207fc06325f609e403180ff0b920bdc97d863f2692324c144827b09ee1b4c2c140ff80c64bec13c82f700c64d2407f84890c3613dc97d827b0c7e4d24649829510ca1b4c687826920de003490546d3819257841cf82411b0237c44fc40ff80c603fc34042f78bbe018c3e7863f0cfe03fe9078d6d0c51031eb1985bb1df60f82031c0c70e8e324c03180ff21761b4c3a4870f046e1d2c339867b05ee08dc1ce9161068a4e945038b81178a2f3c7d788e90baa176c37e88b308da3b5c39c8bde8e97324c3a380ff0e921b4c0318a770e951d263a48af28e9742ec38782370e960bde5db8bb916e62eac5d68c332a6214a44748def11660f249df95c105ed1d2e11b9161068a2fb45e28faf0a523bec37e81712c6654ec8d4470f95d22b8c575918115da44a48b0823d247d1b4e649874701fe42ec031839d018e3aac72b8489145616ec369945101f6282c114824101222a0460683e724ae0b8c2ed91c90f661e5433a874b136e264c387874997ca0d145d9470f8ab623a443d870f17722ccc73a8b988e1f0d145f691a3168250149c58ba681ff018c06385c90e8e324c07f845f0912494c3a496330e1e2ecc5db8bb9175608dc0a38529175e05c41e08f9f22ad1c3e07f84890e9258cc649806324a6117c3a380c70b9245843878b7d17ca2f9c5e08bcb0c862f4cac995c11746566c5ed470f9926018c07f848924a608d43a39161018e1d2414485db04fe16f412b867b0ce6117c1ce85c929ca156c1b988ed125a209ca86870f0db21aa42a7923906260904652832f23fd209e8b08faf2b2647c23a4c0630e8e339a07fca7722a629dc031839d018e324cad98e5728a203ec50580ff09fa2a0412b81bd0482176c8e487950cea1d2c8a5922908e64822031c747018e17246498a4d05da209c22f84890ce619dc33d85d50bb621f487e916100c61d245f28b9110ca38b44a447498722458411a806316fa2f945f38b9117961b8405295030a9618dc49488f90e92456a031c06305ea523c5cb8b890db214a42a78934904f031c42085bd104d210653b87471926293407f95b322a503fe0638e570b7618f407d80ff0515209e70891f3050d1266157884085db2934579915f245d031e3a38c9305260bb422f84892c66031ca3b849922520a54432882710da2ecc5b98bab175a13dcae0959322e121b68b08235068a3ebc35e817107463ce400f482785da324c3a3845f0912031c24c82932c6644a414a886528ee21b44138bb9175614a47d5915690db21945f389e309ee35840b88f39240d209e22f84892b8a0a54a3b825729ca0dcc13489ef13ae48e406280a72405126606395c50e8e0bb414984892c66117c1368c93149a126487e829510ca0e448b0886d16fa2f945f38b911796278c3708827288e152c31b8749120121b614a886529ca0dcc4f1806305ea2e5c9038755098e455a031cb8117da55c40314499949a2bcc8e28b591bd21262063c74705da0a4c12b86790ce232ec06382950b46315468540c799261d1c14982ed091232ec22f826d149a0a1c14a80110036031c02d8a7b282e17c44368b1121fb2ecc5c382f5176d2c465888be517ce2e44413837322ce0ddc87e4b11a2c20274a72924706e658249288c9c90db2bcc8e2886d162144a657484992b6244a2929cae91622564c89442ed852629dc14a82ed01f542ee8af9415068a42ea8afcaf308e62baa85dcbb308e62eaa4c9cae915e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37cc2ea80251bda117c33d867309ee3bec05892691b2e02bc6f7814d1b02020c3f48a3f0276131c18a4e11a9623e9468d4ded851600ec01284f71df637b43cc80af0da22f04b2895951bdf2f145e08aeb05ea2e226f6c0250d0648ec0038abd21b5374e29480629b8b2a8c1ff8aac804f45640138f169b6718a42f885f3028a106a6c8caa315620d145444087810e089a6a6c69f12960c5268fd5d107bd25565d68b7312aa2ec21efcb3301322a8a0d8cd1f0a820f7c0d882a29a3f0f7c7d481448ffb00ec05584ff1bb1074608587fc8277347c8ad405d8276074402e80288d8321f413589a304221b0470b44ad895a379a648cc911a99360643e854f0f3e5082543c23b04622a1a6bbc4c91ac3131c18d4d339df62932368d33b19e600eca9c46bf8d7e1b442c34d1fa2ae10848a84d0fa2b6455c2168f98998f0c4c663831a9a1718fc464405980b206b2679d15b25e2454a678c1e70161170eb1985c299d312041a083fe99cf00942464cd18b0e3a042fb4cbf8b763802176c2ed054932ae9d8886a994b102c2a04c939d6a3c6486d4c8d9172161a63acd7b0675170e77d83e11b8a170c19d4c3587ce006c61a4c47804a02c261ac02519560f9a4bfc97f005130869db8586981b0dfc66f4bfd88da16fc37f4bf986fe50aca4f46b782320bf2358c6b70ac21ac25efc2352a8104f60a7813c97b30b8c92b4bd78c6257525cfc6312ad92de64e7845495070dac1b6829f15052c463dc8e6a928f251c63a91bb08563ed220dc41b16223e025accb3d03262e8a5a9d3072111274e10a89d2969f078c0ec822696971ce428a46578cae3ff208ec1df03aa089a08cc11902392d1e0128626940f281c313479d8f561e743914b45835214ec6ff4b3b9ec240e4212902e882317dc2084b1f8bee105a51acf85146a43d2531ca6321dd2c563e487228bf716f475745f78bee17ea588cfb10846466a583c87d0ba12bee36285d095230e743798a549503001c22e441f95022a4420f8f8e952310ac20e8f8695033e2488184252225107e20f910894ff1f246604a778f921de253ac39d1ba529ce0d18b4694cb46147e381c1208925de4bb94e894c743e42128f8494c34cac967877e948f437c86d865721b9290618d8e79062d286e5e28aeb1756299c5e04a1789562caa48fd491013e1fdc48f4a1393720b3a503c59f0ece39fa4fcc7150b0d277e2be8d7693a708340f549cb883a2c522afc41f0abd1e8e67487a2938b21f453149b7883e2c7a4dac5df191926b60128c20839f0d140e7499390fa286a20dc45f083526162f99136926b0b146f64931890629ca483c02519e524062958a408aa71f042a948d58f8250ea464d489142521b61a28b448e7721f44d643518e760d42435c23124cd0eee32083ba9083033453248298c3e1874413c87d0b0d1c5613687148ffb00bc53f479b8f7a5162095c03102551d2e01293b281e300dc0784729872a2e7a38ec37927dd17e643e85f88e1f2f145e08aa5177a1ca45dd46018c02455a108c87d042118ce24086328ddf19cc33d899485cf531c43582e68da7309c2968b4e8837106c7c046699f0a43c421590f88c03454c213915a8b5b146425e8ac089fb4c5c274c8650529126685f914f093242ba26ed37f11924f02244ca4717f906fe0df8b16823b0474113443da9c21ff492e43fb90fa27121cdc7cf0e450d46179836a85ef57dc4d842ed8afa17f4740846c850726ac5954211936218020d0c237160d026e294809a828b56442a040c58a5214ac5a9409b8f724c94ae740638f72347c2ac402580c603140128c9317662e441a08be501fe026a062c0c500c70bdc03140c580c6091427e8c93018a117c0b981a1028a2eac5c38bad166614ac4ba88ed11a24de421e8bae828b0684031802502e60314122845f09fa4e941a088ed11d62e2c5c48b2f11a24a5c29582ed25e60514092839b25f22e120d0cc93018a084407f81a08423031422f8063048a13f4649821117722eac5c38bad2b9e23b44689379050508461088025018a018c0b9824508be13f411e93a5068223b44758b9717162e2459788d1252e14a417692f3028a04941cd820917090bb60a881672ab62e32108cc93018a026c0d0c063048a117c27e8bb7172a2f3c9d288ed11a20bb204dc0c500c621f43e785df05260a5426e81a10d463234986955f061e4bca012c063048a324c012809b0b9221f427e80c50cee19ec10889f307f60d445f28bb317962e44412893111aa4de45e9843d82ce274a0a2d2f310fa09140a243fb848a487c26484cf0ee90d4604d8063048a009427e887d0b92324c1a88bb7170e2eb43708afb13962cca1a8c0250136031422f8063048a084427e93a529ca23b41b988d1125a11845e78b9505db4de42788bd68423018c10882ed17220bde122921f02ca0e7443e814582e6051409a8e39138a4dd2176c063048a13f41088bcb19262ecc0128be501361724412893111aa4de42788bd2850713c45d7421180c609145bc809b00c6091401280c508be13f42e48c93050648d41088b87175a2a445994211a74a3c84108428382e6018a108d2350c4248c20b9c87d1395031659d80628137018c122835105260a54432821121ae001c6358e330c3e187404d93491d4e00ec0b9409b8f96018c062876300c60a5413483510526026c30e826d013a) (ReplayFast.packedGroup 6 0xf241f942b797662f941a08b90836300945aa83730cee117c8768f2721523e1418f8099165d031e43e838f0a9e366451581b11dc5018601282f7015619ec33b948714d648dc623828b0b3a19cc43e85d504d2031c24689d9056e3b546a6858714d64b8c6fd8445081e267c1fe806112fd0ff62788ed686c73c6c06f8fa0818f009417b80ab0cee521c01f8a6b246e311c33d828b0b3a3b543398d4d10fa17542c392e3091a031c22e90e11456102c64e91fd146a15042638686818f11140638a630f3e4da453c40c788da139c5fe92ed05d60d8a01fc28b05ee02ac063803f026a342c62380250cee521c86b84c907f91a1e4d18776818f0a2c17b80ab290e19dc22f85c9018e4bb49b482eb05fe0c1c36c879f1c2e456c8a5920725ca3834a478bb887fb343c4ec40c78516031c17f80ab05ee521c9718a6b0cee175486b8025246e311c76a859d0ce619ec43e848d07fa268c1c1846d0d0e2764006844509333e6470e84988d0f28ac17684e708b90ff61c7920b1df23662063c28b0b3a0bdc2ea887d1daa02ac339867b1a9a161ca438c470baa19dc33d802510fa123406382b79346306a063d20b1a1e329400640ab85ee052405585d505160bdca4385c9004a4b8c5358ed5056e031c11f888716ce32fc4fb8b5514f211dc9598fb0818f172414585d501560adc17b8a6b246e3b54971859d290e031c17f92ed0d0e001c1fe86750d8221f41c794f31b310ff6ad686830f960ff46ec468785ee0a2c06382ff25da175453592371daa4b8c2ce948713ee1a1c33786750d4e0e3c360cd130ee63b8a353c87d1b32153c51584e700b11a1e17f830d0b3a21f459395ad0d0e1f2c50f923b0d06354c3534687ab5a00946ec8a2b0d0e17e655e90f0818f172414585d501560adc17b8a6b246e3b54971859d290e009443e85f9018e001c36092ed1df64da41758b271af636cc2f980591cad1b065aa86d107462ccc5dc83791732327447b85f50d811b4664280e301ce3ada360cc9d07fb28ac9458a78818f175417b8ed50bf2172414580ab056e29ac91b92e30b3a521c43e89f72092063411490e107fa3bec9b480c70f4e2c9c6bd8e6d081648722fcc7cb0bf219bc6a688288bf31f2c2fc868287fb17240128b5507fa4b944118c330902156c7c48ff711da07044968b3308af209459743fd8baa327447b8a2b0c7213c402c43e99f06438c0708f04856f0bdc5359237290e00944b48c9307d208fc443942514520e341b990d7153a2a8c5588a9f15422acc1cb87c10dc220940fc872d12520adc47c43e999260bdc9719487004a0fa41b982ff25da2a8c5588a952a262a7a1f4cc93004a435c0038aa3152a452c1bd837515662a843e58c9d11ee17d434140ab851600ec2ea859d05ee521c012887d07fa19bc33a95390da20c2c18682ff015630c483f8c1f14d63b541f443fd851600ec36085d505ee521c012887d164e4da4368830b015629ac76a9237188e54147188b67133e41240418457157a27dc1fe90c521620abc3fecb730e1f0d045b746d185ee1b440a08c468da30bdc145803b0d821754a43802510fa29ac91b8c472a0a267c8248d970106115c4fb95b31a2243141d190b1055e2dca360c28b007617542ce82f7290e009443e86c10cde19d4a9c870f25c629ac76a86d1061a0bfc618907f183e0fa66cc8ac1071e08fc5b383e88e1f009417b814101611b4633a866f0baa009443e92e314d63b546a68587016229544438b671d011b06145803b0baa0bdca4385c9004a21f4360830b015629ac76a87fd047e54145b38e01133e1b4404184570e1d1ff6ad680250ffa1f2c341800721ad1b0614585d505ee452c62395ad0076521c012887d2a0a267c3688d970106498436092b49e2f35ec9b44ed79daa35346684a5b810a296a75ac94b24013086239847715591ea63d48c209d5743047734ea7954a12045e04e9d93664dc273fc4e717f939e64f18db1085a51ea728c3e107c615d47284e6d835a0f9c00d80d318b248724f9c9f324d5395e1c792b51a21309e3e780252b3e19fa17bc2f705252de690e8b7901a60f9a602caf9247a2ee258ccc27180a0cfc58c4e5395ae0cfc5974bff97fe2a22701cbab067e2e220dfc1bf184537ce5dc83ff17cd37be5798bb3067e2e425ffcbff15450bde2ef82f69b0343ac874874f21c90f762fb928882df05bc1ee4d5389c65182699c0df1f690bde1498d8105ee34cc27b4d0780fa3a721b1cefb018e0f9c22684450036366c7018e5285ef0bdc33b8e7d041e082c1458df319be563c012943f05fe16ac8e88db30fb63c4c6f742f789ee37b473e820f041a082c1458df319be0c2cac795450fa60e642ea802510fa50fc17f830d1aa60bdc341848d07ba276c1b1808f088a103c4ff858686c70e6451583630362341a17bc87d05ed37b6ac78c469b030a4c6c086771bda324c2e4802509ee3bec5588a89155a2a7c11b86e12a1a38e62398aa49bdb36043378677004a0a2c01d80af2ca22af48a94d819b020a4a24cd0d70c9a12621eec0d307b936066f6845f1b02009427b8efb1c32435c7cc8e1d81be3c5a70cca8915622ab417a8a9e9bdb36040128c9326762a926c0c02510fa19341458df30baa3604185830d05fe13dc83f84d5094e161c2f1915b22ae45743a785910c26242c48786b50d1a448a6c0c28b0076)) (q (ReplayFast.packedGroup 6 0x2ee276dc025000e3abc7664ed782e600948614ecd975654645e1478d85aa2cb41ba8b7087f70abc029878c83a70fec0e947778f321e843bb45bf8b7e0f9a748cecd052938ae01c8e908c8f191c59f4d0b804e007c35e83d52976278a65fd5830635303ea679248925709b404e921f25c624aa4facbe30b9e2f924dec50b09d90916068897e82e705cc0a489f502924bcca288d0b0292509c27a84f1004a122c9718ed525e60914607826b119e0204041932b137a557ca914c0fa5c63b541228c0f1c5526f601289bd197e0f8c1494e2b804a09142458295051616f471585e1265629842cc92009d77393c18a4eab884a468273fcfb7237e10b48dc4d0b848a193e012864f01f5303e65f81bd05212d266078b490a4e3022546cbdb1a162f0239ed473259e0aa439e8510911f173c447464fa5a603da29bc1c30a6d181e3278606930326045464b0b93022c2c1198aba956f1b8455b49e7953e2ac437089e715112c2e4c08a8d161539ce5d88bb926ba2cca394c72915292a1e5438ee893cf2ab47758ab093cb2f1c59a8aa513ca279c5cd8cab178139c6a72921096f72ec41698b7a8e4b3ccc3928f289bc33ccc79484251d712efe05881e1177d347e0038de1232d31be13c93fa96d32da45584b6d800e465c1cf846c96d34d0c5f44b65a3022bca546c23b151906765508a9d154e2aac556819d15491ca654f8aab155a2aa43948ab096b72e0c5968b7111f62df2369c6d308b92b1e7398f1695372da45b68c50953314b42958ac6952f2a6454b852915351c5638a8286959f1b449498b5b16d6148c5b24acd84da027433c86711ce228fa561c19306b529265248acd18de2b0a524cacf149131be2918ad496db2da45b6852b18dd2c262a08161188928965128d1f16112b3e294851d159d39b67368f1e9ce7307c77e4e718502307a736c0df1f4d395e4f6839a94e707cc50a813914e537e61ce8df8993b1e1464e49019d564222368c9010da134d60128624942721f450949358b2a4ae2256c53b0959096e10b8934822b096c08a425984b234d2718c7971dc509c60af8270988709546214ccd847e3332615c87d26a5251612b8c2a8b5b1ce42d6479d8f3a25126fcc7cb1bf1006600c86809c573b547794dd1804a3c4a051c7d3014532763798dd098ab0e747394c3d84ae30f261ccc391939307e12d8c54943b120c50e4a83804a307a179c2f31505388648786b09c3b2ee483d8bea9c2f3694a104e0d875e450c1d64e01950e155a6fdcbe511f62e9a6d9cb8315660b5c5f54d999a46071c0e28f5c9aa70b3c69d821725ad304e6098f969a6751bc10e941c94cb2cb416b8b3e87870f0c5324d23a00e45340e18f969a3f039c0718ebe85332eac14c8bc28cfb2ccc59e8b3f0cfa2a52685c5251679340e57483ff15e5334693480b1278e0bf2652c2f708d932165568be305b22eca633c7690ec239fc5284a87846e2a1a24cd12f1455021e24c808718b1313613c8efa927f24fc4dc82cc8a171e5c2854c31a13a47947e38e2b23b9306e73891aa93d335ec4f447af8f7a198a368d33f0da11e9675d80411e850ade11187af2439069610782b6811f069404742838aee1e94141480780d2201a308cf8d20ce184488f4bfd8f56273c90e43c397a20f0a584cf0b01c23e32411c03529691cee3d5845a82df05bc27b456b806201aa1f1d4b9027f4cac2b540d1827e034406a83e285f71cec17d8b088ad7208cb19856b2a7d1e6e2e7879a80bb076c02e46d1989a149463343e98da20fa25e8c1c5038e3d924dec0f3285d1d9e3af876713792e7679a80df1f752d9e3c58d02961324fc16449c193823fe2514c26d1a4d04460a58110944b443c7e380df1e891c363df870c93833b6c06f8f6692ff4caca74877e92d334cc79746d381a60a1a062c0c50da523fe06f8f7c90474cacb19873b2b960b220f5c217041e07aa40fc93f05991f6631888fc8f57033c51246e3a9261ac2360c7990dc51a9e710859504c6524c23744638f2e118a0eecd2311fd074e0ee81d3044d158e2dc8a5081d70264075450b8f3e1e9c3d586f8893317cc920436b85d6400c3cf836a891b2f445d683771739103e4e092d881af07840eb80d687fb3ccc2168eb887bf00fc14943d59e6a46641f791c085ef17f41b387d9147d00fe2ef803e85db1ce428c42b7842e088c83c421f9a3e074201fc03f052507465568099167906c61bd9346818f037c86a40ab8f7e4f4c3df870880c311341ea403f807e0bdc05594870ce619ec0129505110e050410e821f02ce48dc063838105da07442ed85d516aa29e40b3821f047e085465f821d08be172443e848d056e117411d83f9036233446df89ab0a36155447688eb114622c403083f701be10ba0e8c5d5015619cc17b803f2a0a059c443821f043a48dc33d80250282031c1c082ed047e085465f848d08ba435c24c81b190fa41fc0418ee31b3a2c7c2368cd10b32142a063d50502ce087c11f8215197e050410e8887145235342468e8108ba158c1ee403f807e052417b40619e0e2c248548f851fe642dc879807303a100fe17b80250156117c33d8677290e00fc5359237188e0a2c03082ff25da0c342ce8ed525c619cc43e8b550baa06c42468a79018e268c935851b056e08ec2aa88ed11d6228c45883fd08ba0fe421783df0132207a1fec45f0b92) (q (ReplayFast.packedGroup 6 0x2d043798b3119fa27bc39f82810f2a0d566d08c9c86432cf411b8a9503762cfc23f814716861ee4a9788ef0c5601a440088e910f623b4451854502ea0efc23a82d9166611ac9f98fa50fa20ed45978373041e0e54a9482cd052e0dfc598872d06aa0c8447c862f0ca62cdc1fa83c908c111d659e8237152a06ec59f847f028e2d0c3dc952f11de18ac034880111d221ec0ba84571cd603bc59b820118de4cac7be8e53052e2ccc3e895db075e2cc41b993a888af1ee451e8203270d06ee0dd8b4108ae13bc59c4457967a051c5a187b919b208dc2ad88ed102a009454a847503762d042ef87cf08ae1b643c1445782b22cf40a38b430f72336411b855b11da234427083c908ae2cd42948ce7004a2a5403488ef0c5623ac49081bb16821f3c66c8b3d028e2d0c3dc8175077e1a8c3018461165a23745998cdf2bb60dcca428b3088c331bc5308e532bb62cca22bc1bb16820efcaa741bb99b2009454a8b3d028e2d0c0dd8b3908ae0d1423e8b3288af1ee411b855b11da205423a41bb83761bf45978343004a2a5459e81471f062d0a0ddcb3d0e02009454a817503762ccc65c80691efa18cc0b8946f165906ee23e8b3c828f051ca1f8b32828f2cf41df89a70742215450c8b41028e172466c93a507fe5394476845706e624b42ea84610c42041c597414799b228645a08855167a1f1c3a193a507fe23b4438892d028e2ce40dd8b2f02ae2094a16855327aa0724017858d13371a340848b0083770e841df96011df6191c7198c6a828f1f1c11b8c69258a051c4cd81bb1485286642a87c90d8e28642778b3919b2287459786f30e45287659e93a511da21c49e7946294331f2442a8b3d0f8e0e841df89a70bba175c2ef8cb913462cfc33e952f26aa246c4768647165e21c41cf80c902ae58ec2e8485582ea0efc4d383451ca62d043ffc7ff1b9511f623e8b3490032cb453292dc88d705d45a08f7d08d64fcc59647ff8e621ccc5078dce8f7b2ccc59f8b3d0b9e115c93e447582b25032235c0bb0c620b5c50e4457967e1ef41df8b330c8e0b6454a8eaf04da09e44a48b2e877f18b40038a19168211ac1df8b3f004a18f431f8a95166e2cb422b8ad700d208cc93a88010ffe2054468929b10aa559c49e8b2f167209b477d4457967a0efc59f863f165a18f459b8025152a11ac50c8b41000e18b43d387bf28ca39ac47688e9125a4a6c459893d26fa521c13683ef16664da422b43bf88d628645a080070c5a2c0c48c88f1077e2a54b068b3c877f28645a085cf08d6001c316817315ae55345998235068a0efa235c46b166e18f459f8475166911ae23584691f0d286650c8adb89ea2b5a50ccb3d000e2b6c54a8d2100d22cfc31e8a19166e2c445a14adb804a2cfc65c823702ea1f0c00387a10c5a1e9ca5b95d511de180c48a866b0b923e3c5a0944d16663c5c1ff83731ca6325c4f78adb16853e3e003879914ce52945994d218f86001c31684852c1a23a447788b30c5624543358f8f165a192459b8e6b07de34827c7c485046e3e7a50ccb3d000e269c31e86390c762cdc7c78b4114321e9c2b84f8f804a2a543df80691cd5336659e8cb99f1e2cd223ed43f168611f459f802519b2337a23ed43f168614a47c7953111d624843df847d0c1a32e43854cd98f7e14a454a823b1f1e156447589211972336430187bf04763e3c2ac88ed125a1f4ca438ad71f522cb498685c91c164fcc5974fa984763e3c2ac88ef0c563e7e05d939499b3180c3df8a9504763e3c2ac88ed11461f4c66c94870b922b5c03483f699730dcca428f9e88fb14a43dc8f8f152a08ec2ac88eb124232e454a85290f723e3c11d855911de245423e8b2d1f4b4fcca3a8b2f15ae0ebc3e882f5168132e61b98cb91f3f0dfc5984f978c622cb27c7c47908f63e1e59f802515293e0e0ab8a3c962f1efc3dc8bec887f08dc21f8184853b17ac14e41a18342308c11a8b16834308f40d04bfb951e0b545fd4c03aaa6300c0cc4f81804a2ed4547c173004a2a3c5c946e38dc6249a7bfd58915e5399e1a28bb89c2f1b5446343fb8b6a0fea539d1ad233610848d447a3804a567a1bec5bb1ccd021e22a845b043a021a01fc66f0cea00744a5809d04da00fa00ec5d50cea19dc43e859f0b0e17b400e87a30db21fa452a401d9dca17542cf887d0cea17b4337802505160534188825910fa385c1be8c1f147e005400e92691aee29ca3d1c5df0b921e8a772c28907bd1e8e01280b10d521e8c263841a8f472a945e28ee517810b1616287a28917339c24544dd97222ecc0ab84dc9e9742ac3a24ebf800e1d1243ac85510ea4f52629c77f08ba085c107821d18a63652147caa3153e2ac41478a888f533d2c0208ebe86330c6461b82fd0f524b4465d45c584b217146524f7d95ae2cf45978b4100d250b27a2d669159d3d0e0bb8b969e830ad407b80c914893cfe3cb921683e31efc79f41d3848207c409c814b03a53cfe3e18be88f272ecc3c98be29e6f1e3ca864f2981024f6a793cf2708e611d45f14f27978211fc5e14f218df213da78cc02105e23a6278bcb3d2ba22cca109c2131c912bc65788bb69e272e0c5dc82d517d53c2e9d68bb49df30b545d94ef38a562a32775c0250f012bfe3068afe8c8f191c599416f82e600940b7848a9dd3010cb144b5f8ea62d7c8904ee3a23a1d4488f4d8b9b16) (ReplayFast.packedGroup 6 0x24ac8564181818e05742d19125120e43549a781810616239c0488f1524de05fc9318ed7228a50240e180668303057406385a3120e43549a790bd012244946ee8ddf1bb6449c18a870b07463b5c5da8b73055e0ac415990ad0512451c78a926f056a197c0bc818106d2074c5cc8067069a0d3c1bc81c725462ee48a286d914a1031e86a80070b86031c012815d0b46449412a8ddd1e2a037c55183a3224e0c2c4738de50a063bf444392e30be20dc22e1c0250b864492063c025224a031c2e1d0d5290e337c4738f150a07037ca5940c7818e00940ae85a304aa435428185df1cae17cc89e89d9084644d42c6c4c52289140e86a8007224a0b2c166820f019a015c78a88cf01be2ffa063c025224a2d540638f1485e71ff44c3415d8bea29ec281802505e60214044912502ba4e9c4c590d5287e03fc5aa856981be3c52281c5f52bfd0bce2fa95ff1d32505c89282690bea168c12a802521aa051c13e827904f60a2478a85871b4a330c06f82f306fe2d52270c905226911f67528f9483bf44f451590bc80c3077c030811c88eb1d548de446b8e5a0de49bd44618eee38fa1fac87d0f92175c2ee8686877f555ca9843ab8b2627c21cecb7517860b5c552436b89ce41e21b3d039206a108481743278eea0c9c3998731141d081601282051d990c9e3d887748643170ca654267806a35e413342fb8fa64c32178ca4d004d0aae663831305e20d9c4d7426180ce07266fd8bec837714bc2958be683571f2c2cc875f0c3a19bc6148c8c82e3001c351919682b709b404e825715f5051e2d181470e2634ea0a3c2690b460bec2fa81470c7e18920a3c5a305f617d446481ab1e32057453d40ed8b4621f401d815b028e3a1c2fa80810e6e0e0c0b880ed015d05c613d827d05e6161a0adc03b0b46056c6f88627004a02ba0adc63f2aa5051e01d85a32ce249a4389881e815709b49fd4067967a33640338ad702e62a5411d8147167e02ac5a187b90e2e23d4449815b165e05c4596948716660eac1a084f5168105c60a38b3f00ce2b5c0b89487166505c60ad806715ae05cc54a823b01562d0c38b88f5112623b44968871165e2d0c0338ad702e62a5411d83bf02e22d041a0855318221aa41b9837715b24ed459882e305e209a4193826d1191056e0dd8b3300ce2b5c0b98a95047602ac5a1871711ea224c474929b028e2cfc0e4815b165a0b4c05d868f16620dac67e829704da0aea0e4c06715ae2ccc0b28173152a0dcc1c78f1705d60b4c15583348377019c56b8147290e2cfa060c61d0c3e27a2055c06715ae051c59f9487166603041ff8f1706e61f2c0b98a9504760efc4d380ff16820d04597839d271e02ac3a3867e81571f2c2e485d50bb6287c41486870db21aa405540c180ce2b5c0a38b3f290e2ccc9d288f5112623b449688710f9605cc54a823b077e269c1698b2d01fe2d040dd85c90cfe187430f81c918220dcc060850b1af62ce4597939728c60b8c1368d5281830e7c3e5846d0182268c13e962483930d04b008b2e8377019c56b948716662094597815b8a06262a0a3c06715ae05cc54a814702b60b641d88b3282b7051c0b88b4100ce2b5c0b98a95047652dc477891511d219344d381bb166619f40e4834106e62cbc0ad816504c22644b078667165a1aa4301946f299a1e5c37d868684c32cc45998341165e0e4494d87c30a8a019c56b8173152a17243829601165a18c4960834f11f106ee0a3806707622b5a0a3c1bb165e2d0c0338ad702e62a5411d94b711ea224c474929b0f8619342a2832116721bf477d814704da0984841878f165a299449e432183762cbc0b88b4100ce2b5c0b98a95047652dc477891512623a845968c6f166d056e0338ad702e62a544d489a502b633f4155c279165909861d993f305562cc20ddc1711682019c56b8173152a08eca5b88ef122a23b449688d103762ce49bb83c9131e0d041308b3285573e5ca46426180ce2b5c0b98a9512623a845968b3728ea0dfc53041c980ce2b5c0b98a9516660b6478b41bb80ce13c456b414780ce2b5c0b98a9516660b640a3417180ce2b6a0a3cb3300ce2b5c0b98a9516861a3c8018b3080cf0c8459e814716861ee40dd8b3f08fe54bc477891511d6248447485451352269403381c9289a5294a15870b16821e5c596837306fe173c17a86311662198c597948d0e5a181430586df0dba1b6c3818b39105615a49618171055620ec48192930a3e3ce4130849b094a42820e4c06707ea2cf40a38b430f7206ec59f847f2a5e23d44498175077e2ccc3de86471ca62d040cbc6f327d5019e1fa8321167a051c5a187b903762cfc23f952f11ea224c4768871046e0efc4d3806716661ef4323952116823abc9a7837306ee09b413e827916622cbc1508157064a114c0e482e3102d019e1908b3d028e2d0c3dc81bb167e11fca9788ef122a23a443d88ed125a205411b89a9134a5134a52942b16821c2c3cb8b2d0b9e0bd44c7869106e60dfc31887110cc62cbc59c86ab0d5a2cc43c486dd0c0a05c492b882b1e720b8c180880310760d5c13081ff032e3f74033812e87eb2cf40a38b430f7206ec59f847f2a5e23d4449846116660fd45ef4461864206ec59f8b3d046e5134a158b41076e2cb21facb3d028e2d0c3dc81bb167e11fca9788f5112605d44d38b331e2e1ef4729837306ee)))) (q (q (ReplayFast.packedGroup 6 0xd3c01f80132426008400d866f0cee2af4083873b0fb6028e3f48e24807f17542cb866f0cee19d4012887d007e0d3c0e9857d0fb60da40518417016a2af415b921d295a142c0d240b58cee014c0338a8d1de602d2051c6750b2e17540e9857d0fb60da423e803f0cde19dc43e82830982197c2559473092e085c10c845b089e028a0e9c025007e02c443e85970baa0d3c2ef86770cea161c41485f3020e014c56783e900ce50d433684bb07864aa41c741079ba2088c0e9403f829a1754253859708fa21f41a785df0cee041c516855103a6153c11f803e8a9f21f42cb85d5069e129c23e8107145a074c2a885df0cde19dc2a7803f89ee1bf401f454fa43e38c226ec4eb1a5a487c74041d38aa2009443e85d50b2e161c2f986770cea374455e8217041e0daca5641079d4a041c6e88217041e07b2083c677020e074a253c5970baa19d42be87db071a0da224bc4bb0e72197c28a84a7042e142c22d81bd05150ade33786771a26105c15b40a38146364c26a436990fa1afc1b443718b2e0d3a0e4cea5169a3672086c79f0fb653cc1b886fe807f014c77285d50cde553c2cb86750b92180c012887d1c3213dc24b803f099e05341f486f50a9e129c086943f0b0629346f5410d80ce0724949810d16923dfc5f38c730e9a45a2253c739132a4a1a1f4c5d50b2e21f42c388291e8900fe012887d0cea165c2ea8ee50cde553c27b84971c32014c26a83e9007e1dc46f68373149a2d94738806909b9125e25384e309ca161c62a8a5487d319bcaa780530baa21f426a803f0ee21b0c5b285ed0836125c5c483431789074e2ea866f2a9e165c33a8025098a3a9402981d30aba386425b887d19260fa47bf8a4d251e563c1c4820b16964a4a2aec5d50cde553c2cb86750cf9041e2ea80530b2e19bc33a887d0aba2b1c0b28107096e59a4a828ace8abb11f42668a6b1daa157426583168abb0a2c2cb866f0cea1a7c2e28c7b04c1074e1b98bd103e6019a029c1d30cce443c73b85970cde19d4012887d2a9e175408386870d1e42d477d86ad0d3e161c12c80b108fa17cc8668fc7213a0164157855d00a6471a356cefb25da13da347c289235213342658a408d0f1754337954f0b2e19d4a43867d89ee0c7e77d8c1f24ad074e3339163221e39dc2cb866f0cea180c012954f0baa074c52683af251e0e2470c84f7041a083c606831f274e1a1cacc8b5a863f34ec22c89932c6627fa0e9c5d50cde553c33391631cee165c33a802525522d5433e831f0d1e0a2467c8a2513264cb40e98eb48d1f051c145431fa21e2d5473b859705e60b4c5c38687216a0c7c157913f219a1a7c12c467d804a443c337954f0cea4aa45aa85d50cfa4e9c17990cd055e42d4343c287015a289233eccf9144a3a1c99646679cee199c33e91631cee19bc01287190b7243445268b55028228947528e308cfb19f438c86fd110e13da33ece770ccf165c43e85510baa0d3a32fc577250e022c50b4261a65a09841434653ab2606f419b46479b022d7c771416d82da0cd22f3c7cf1cc1170e16b8afe8b5706f435e458d88ba122a2b5c4cd0fd106ae2cf81ab0ecd15a62cb8cdd18051196232847b1795157e068941a8a071e346c444e18be6134a1c8c39507222e1a251c3f5192d035e2c080d7016111f64328ee486d30d3c3bc8628869f17c466542618baa0a5212fd44d0e1650a4868837f04c1094e1d18ae883bf166444241c78d16042c406890f144e04b435987b502fe128a063c02f12490256063828b226a02548a481c721aa3c5406f847c812b02548a381df22720fbc78a41dfa26a094c89e81df1e29094e0e390d5162645040738f14838f3c5404a9147018e41c464088390ff6071c89a913d03be45247528f95098a2c3c211914483bf031c8388095228e435464088351212529c210858c812b077c7ca80c720e200d404a883904bd025689a90d503be3e5478a80df018e41c43f88095227201342b584cd200a05fc8924095917e1fec89a90d503be3e5478a80df018e41c412b8ddd2c6610cc1a791410abe44f42279149012a4c6c77f865d04a620d424385e710ba2424170861706f61aea1a7c05f0b7a44d41f3963321aa077c7ca8f1501be031c8388ddd16260be4226913d14462c3c8a484230cee358c37291450de2297425e846d1e7e27121a3c17f07460d1a0efd3172269074e0c58e2a838f0fbc1f8913522722c4c8a041818de62c520aec1bd24ae0f8a063c4e11f2a031c8a4815d224e0c5404a913509a245143be8755178d057689a84c511ce0c2c0ae802509c23e548929145038643540338dbf1e2a4b64281415da1aa031c8a484e11f2a0254892800702ba0a2485681811d5e071c893870b2891071e0b98f1509c244946ee88e702fe3b5c571824906fe0abc7a090bc830313847ca815d1e2a037c0168289215a001c0639149224a2abc32e81810616239c72c85030fd61fbc53588470fee0b3c6d694e103bd0606892912707462a8cb3685ab28ea38620aec4e11f2a031c8a491470cb205742b48aae82bb031c8a48659224a05cc57a818102ba239a0c0d125224e1c2c657415d82fe3c52063c0c71f2a3a9489a40c7a1aa06040ae9125018e449c1d1856915464c3ca1f90d11ea5031e06380070302057485e91250616239c78a80df0a0629ac1669197153a0e2412382af19ba) (q (ReplayFast.packedGroup 6 0x4f2476b4407887a3cc2059c03b03d241fc05980f501e6020487b8f31000e0b341859037080e10f60bf9158880f0f1476b876d251d0fee1fd8fc1085a475c2628eaa87f70fec8d04001800234721fdc3fb099a41021fdc3fb10ca42621fdd48123b6131425b91d723aa1d3c1f4852519790fa6a6b9248878b05cc012943285071e1414140b58b2602d21e1c6f72aa90ade3ca82b6873f15ac3d64399819e58421b5c98116150da69708223804a088a138c27128c504460a0811086bf09a46214319939e2de20edc1db1999017601c805c85ef090472f42f18ad63a7216fc56b189d01662dd8058856f1e8417b42258a5a1f0c0ca872b044a19743ae42a783261edc1cb88fb240a197415895ae85071bcc4eb42778d0a008434142738d46177c5fb42238c4e088c4d682230bea0a5414585971289088e111862684cf579414a4223844617d4153801b2bf253c466985a3050e0a4212ccd991a463e740e09012844717d415380892aca4e9a10cc0212745078e2d094c283bb00c401b8ed883b3191422a85bb0b8e0a4a0ebc31724020482086d03b003b0074432828a809703ec568401d8096166c909801700224c5c770801d1a9616f42f084c509de1c648299499207a0fb48258493091649bc15a9575020e2d445674107a50e280a025c04b1dc102d6212807526362b742f4842504ce149c30c404b9ffe415c05a8f6b07de40f475290590cb20fc4025904b1c82410c26288650bd2414c7f284211add02d682b802d01be02d482c8107021a410c03a809f0ff620e46408ee91fc9041e08681072085043682b810d29bd02d61f7903d03ae10ac21280b52095075e1f7903d0cb2162c06f802d0122007421e9043162603ec56240d7884a10f200ed03b1dc23ffc06b8f6b01be00b400e90590c9a21947f28b23263620e441a87fb10ba0b7c15684c520a610b46b78ca7013e178c7f6806d054d035e06b8fe5120a40ea0e9c4450915069698b8ee481af40ec06b9043262e00740d28ee081af40ec770801d164600c4131883512124164326925d0842035a0d2d0570d0204361f78b132079007600e8f6b1d4a40ea00ecee1003a06947f28fff01be0a4c01281d30cf2075c80c8fff000e168c301826905fe0764086827904fa2d545ff85710dda29ac4c941d9804a3034ac7943f155a2a8403388fb1565043680c90571dc20434a5c94d8821b009443e827f05020c7c6fc85e71e763644443810d26e5075e80c8fff20560ebc1d18aa283a740647ff8007004a40043f693a316aa2a8c6c8816507463ce481541a598e20076048801c820f108c06bc4c520a502d658990428097012c4328fe480973fa402585b10062163ca6f845f11e61d64418883d112e09dca6c80b51ed640ec5898ea52086416426284b720a6413c2108edd09f626fc20340b5a9b200c44798835121220e43fd8831112e537c2c780b520b240ec5898cff208502d67f4858f207658a4009803111e620c441e85b100961d6415694171fda25347ff40a389c63f3a04eccbb0fb618a412c85f307c64cac36940878b2e4f7c2f0856319b9015e136809d015a015c02d828480a7014c432810680a7008404387cb0c3a187c7a5867110fa1dcc0298292810f021c3b1887d0c3e187405a86710e6e1d7c4d180d7014600841ef8e330b8e3aec0a482f0810f1b54083861f0c3a1f2c43e80b50ce200843bc830b010e0a4a083c0210529035e05a86710c3a187c05187cb10fa0e649548cdf14223c8205ac61d0c3e00847a540a390fa27b4363857080a709b404e84c900a5021e136809d0ee61d8c6ce89f880a71d846a689f880430094010801d29c60084263801d0122131423e802519e209cc83f85df0baa165c33786770cea21f465080b124d20d3c31487db03c2075c29d85f5276e0dac26e808701ae34ec13c8318807f38b404e401d8042132423e866f0cea00fc0298c3700a60084262847d003a0c6a029c02108fa131c18b86750bbe008423e859729ee1dcc337803f098e02d433b802510fa17542c3834f0be6041c02984c518da32840d281e306d61154b0492cb185a074c090924516aa119405141d3804219d4337859708fa00fc65081c986620a2a0d2c0210ee619d443e80b50baa165c23e84c70b0e17cc62281078416076418b835f251e0e3a05ace950041028e81891af1096469a029c03f004211f4337867500a63a5461b4053807e008423e85df0baa165c33786770cea009412c80530b2e35843b984c7098a21f46508aa50c521f6c5e385f3062e0b8c5e287b50db2028c18f93e905d62de45de8b7517362eec2a483972731028e5e28b8910ea2bac8a992a914f1014e01085d50b2e19bc33b8675004a21f42c38ca1154a17ccacb8b7909ce52b201fc021098a1fa2010c03f0026165c909847d0042006c03685df0baa19bc33b8675004a21f405a80530146161c12c8829127e17cc4b98d6725aa041c2fc8acf25962762083cacf0be6178c2cb83c5029a28b452a918f218a0fec8588287063e0ccca8284f6814721f42cb85d5069e00fc00992130cde19dc33a87db0146041c3f487db004a26ac0ee81c90835041e33b866f007e004c2cb9213004a21f42ea834f016a1f6c33a857d14ea177c08385830aa213dc0a48e30820f0e641cf89d91b69028e010801b002621f4051873a816b009443e85970baa) (ReplayFast.packedGroup 6 0xfc08c4705807e2d3a311c03f0c450bde01f82f6823b00fc08e45f7807e17da37dc03f160d104601f84108df300fc50346f7807e1be237ac03f0ec91bb601f8d9c8dcb00fc74146d3807e37f235fc03f19651ab601f8e248d4300fc6ca469f807e2272227c03f089d11c601f84708d3b00fc52a4695807e2942347c03f14891a1e01f8a3e8d0700fc4d9467d807e252a33ac03f243119b601f88b88ccf00fc34f411b807e046a2e8c03f0ba116be01f85ae8a9b00fc2a6446d807e11b2113c03f044d086e368821a8cbf0b8c18a46458a5a08c472e92991ba918d657b85cf15e91866034951f15e917e610e95608bdb08cc9ca45e7846a371a1e9c067009f013c6c5439d9e1a05fc7fe439b807e293a146c22b2821081659285cf08fe3cda099c007073a179c0cb85e7073a08142ef8a69026609b40a3828c8267179c1ce887d000e08142ef8a6901fe32ec14c86d902662bac0128aa5046658e422f8bc70c9a2e240ab8bc10f72156c476887106560cb419f82e31756563c31a89e4853300fc6a2839a840b04cc5758b890bce001c1ce83d305322f0c1028067289a3abc1158bab04da0cfca90888d10e2518c2778bbc8bcf04cc5758007073a2f142f3829917863abc13682791f922e222f3cbc5073a179c2f69601171117b65e2813315d617b45d583450f82009455281571de22f022f6c5e702662bac003839d27e617b49d145e782662bac0128aa504660e742e4802100d2179c5d593f3130617b65c48bc108be0bd22f3c13315d60e743e08345039e490c5c48c4d1779171e4bf848a8aa74f542a982e30d520c522b1c2e327a915461a28c10840b0dcc14c83d301b21c2c8fe8bc300ce2eac10287c506f62f1c39b8c3b0aa10f4e14c813307a658642b1839d17862bac5e08edb17562e24136827b007e0cfc120839d019221f453788ed244a21c417b94631779158eb0c839d04f23b6a2a8c39d17862bac5e28edb0b9e09b413c894917110f4e14c8133073a001c0cd839d000e2f0c5758b8917822f145148eae85330a641ce93f3026650fc868800715d62b445c48bc1178e019c17a8bc5076a1f4410795db059a56fc5cd4133873a04cc145827907a60a542ef85c9290e05cc5528b89178a29e43708b0d178104fe01f823f16c104ce2a8839d07a611f414982790c7e04cc53480ff0b460274245413390ca154422f839d07a611f4149827904f6521c0b9887d154a2eac53c8027027e03446cb81331f322f0403380df29ca581c1b981c1108204dc7674551873a0f4c23e829304f21a0407683d3073a58e4a438173154a29e464944bfac660a246c743d382e60a640b9839d27e64aa468a94750f661f34868837f178a2f0c5688bc117122f1c5cd80670dc215142358e5d0ca222da1cec39d097e50fc5e3439d8e8612fc1ce80250c9a563c60689e4873b0e7425f83d321a2019a1e9c4bf049205cc5ba8aeb178608aca148bc7294a1e5c1d68bc106e60dfc2a2852d10d62e6c474872d03260a9c101815727da2e22038c7bf02b231a4a018f3d07a6060c03880330ac512fe5d58b7505a62a940128ecc894f111472844299c821af2176c21708920bb20ecced103b240a42538fdf2036131426584b7204a0434811874f0d291016265810c88073b442018405007e100c0ec9029204203eca288a0b083a407c80d8e092aea2882202c1d92052101480e83ef204e406c98b84c51ebe10b4812440583b240a480d8b13203e108426290248807406c0128bc31fe207648148659204e100c98b8c9f00ce3d7c768859b0cb605cc06c886524263f7c009931b0b26288c41c8ca7203e1fec7f584990aba53a451585ff097e16f4352873d03ea09e403890070a36244c0df44039fe200940ec8a57205107660ec84c5203507662148ff120363a947af85e7204e3b4406f81d9204219dc249864f049208120ecc03f1fe2406c7528f5f0bce409c76880df0b4210a443e845f01f62af421985ed203e076403a84bf0fea225c20284030bc651042c3869d0d4215442e345ed807e3b4443e844f07da40722f3d01b0bce3a947af84291fe23b4406f83f120422c4c432901f1fbe2c3ca5087f88bcf40741f78ed0840b081455245c7a3ce2aba102c223040910a680d8ea51ebe132c26290250852108c810901f130a13840f186790ef1016631e8059295917163b996428b8708cc99a940c8b070e5c3ec45719e9e10842168fc2807f00fc43287e88ad73a940f94565800e1b2a2b1c3bd02164a922aec977259d01de01d944e8093012403b87d4838f071c24f454f81ce2aba260c10b181d0d2e019802f1d7101460e0803302121a341a58051025d12fe0168a7c894f219480d41dd83ba3f8c0178eec892f00346f0817f167511961fe8f2e88c30f1c18d42658b26099221ec3d90aca2542203ca6b08b902ce63880b287f702049364009a93a002468e40b387f6108405991b910ca428a129c1090d1a2c12059c4c5211e02cc264903681670fec2128fb7083a46ac059917b04a6365c8648407060e44cc43384bf2365101e1fd84251f6e10748d580b322f647043a8825322b2365c30190f707463cc40bf843d15d23834203443da8ea2ee42308492880f2ba4b218cdf1526170c5944253884a3edc20e91ab1e6205cc059917b080e43dc868915902fe094a203d0f7000e00ec8378407078a))) (q (ReplayFast.packedGroup 6 0x8a03ac07512b21d3c21685450a6e238c4858e1b12ce02342ff88e51246070c019859112a2266c2b3896b256e53e43ab41e3806a03c4028895b018e12d44ab40c792de20a42168d4e806b00d425b803509a6086407880c71cc6596c46588c5107623840f18e6509a2219469889271ac9031e01a821901e2151c2a485451626219406381fd040e30fc21683bb1d0a35ac1f49662877715242a2853b0a721422103c48b07762194103965b1196231441d88e103c613142668d6b124e34f2103c4ef1c8e123c6c68257040e3a2c2cd85bd0a161ce42f084c508031bbc28a420787de32c20fec5470a92151462e8b1303f9031e432889f113620ec48188e32cb6078c0638e85124e134469c41fda99621942a385451882302421684ef18ca13c458e820703fa227c44d883b12064c6cb2d8d68840f131472641fd868607f41038787091e2524a2383ef280d00d62698e1501e212942458445080200d2284cc6116c6183404c8c5f004a2b2a200ce0f1c46596c46188990801129610c84b51c5210b4252403581e2356410c84d31c2a102401a8e23085a38a4284966a806b00d4132965a89a703c410c842509a61022252c5470a92151461f84a51881134e212854b29a222ac47196531206596c262883c891f152c2a4848e897b398c58983ef1c8d1006651804d0a9615241f783d91c5e16d41448d8680eb01d42a58547080108660288e37099a351c26280331d36070c10c44018846592c299421980a213346a380f1096e3a3c2c4965a83c710b4b2940c79ad612f46b4405183c603c4063821919ca014469284c9080110260998dae880338a421196451156240c25d965b1c45048671783ef1945031e0f180c71c2901460f180c71c2a03c410c80c703c6339403a896f0a96151c0288837115610242f1812080a325bc67284d300ea152c2a3890f00a222b420485671c4e378a028c83b00a217d4090c9891ab2168c40b8dae80a3214447185331c5215140289263004a36bc65180df155901466cf85471206492471180331bee1fa40e080511ab2019c6e488530b4610041a486270c52048433c869d0dfa5982299c5470a8a108cb2744d392de134c2998d0089a7134c73485338cee165c6d18cd3096217c42a644d380ea38bc33b854b0a8e26746d187430bc6305420487011c4222aa0f1c0c7043203c429987370dc6078c07882190a66031c39b86e328ba21942698d710cee1fe46d144d3924e16842a585471062225c26986771b8239a440b80750bc61022269c837121e20c444b85a109a6189ca7887430d621c0460a8e6900f6369a371c95d1a02219433b8da3133a335460a87430e021b8a39bc737099a333a39bc5a10a96151c43283c70046350c6988d0d1b4601d42ca85e30812208c4564533818e086426685331a62333c39b8423098a34f239bc1331a2d14ce0788219018e20acb1480170026004443285a128ba151c2a284c50e6e21044018d650a6635aa420c5470a8a32b465b8533884614ca401c547190220c446092491006151c41888c12492225cb228423107b12dc742473799de335463e8c811062225c1f7807b19d6336c2fa94f1055218a439b86ac905725740f1c95903c620a6262896c83c7151c2a284232c8a22ac48188e303c6593c01141e38986596c4ab40c7818e25bc270805303c5031e0788829018e16846d740c78be618a43a18c951b5e133443284b71a2e35540638dba905317cc40b85a31b460a5240bc0070a92151431286290cf221f4b3587350dee2f4a406c4b719ed200e25b8e62900312dc4ab47f98be20e6c60a47f789c6129a3f4cd9f1c2a200448b421984321fa42f992832bd91fa610c86270a8e15242a28bd3117a2f6a200c5470a8a463210cc2191d4a36ba10cc219004a10042a2848b265602c4ac795a4843325c420080250a9615140038bcb26560864ad244019d0e088c05885470a9215145e98bdb0e8237a2078c4011d5a03c46848ea51c791f7ea14879281e31fe42008ead01e239bc66489530fbe36a46a88e5b07de373475447df80e6093471e80f11cde33240168953099a2c4c0868e5b077201343fb964d02161f7a078c4011d5a151c71e84cd0b4221940868d750fd2108c74f84bd1d26593407888c51c0e22a4a7b807b1b512006453807a8ffb152c2a284451795100620087f99aea219471e44019c7a332401885930ff234249388953262e3aa42a585470a92225c46083ef1cb62c4c73785e908021024210800b1d3e127425e8e928ff31334086931b10622304b2687f7896e3a4a3f4c1331b851f6623c864a8eb3532c3ac47c1862a2b3414947bd86660f7a3d6c5fd07351e3e03f831a8f1b14e42e343dda51215d49448d4907b91e1649583de830f01a411988ed11de20543158187040617b23c1c00704ed1dde3e582768eeb0bdc90147718bfa11c23b6c11f02650b263db8942858f032413c93e32c023abc1648a130b3a0b1a0d5c87d03551d9e00382cd232d1d9678190dd07de436235bcbb715d22ed40bb8b86807f00fc35b4763807e55d22b4c03f0ad106ae01f81aa810f00fc0434061807e01823aec03f14b516fe01f85be8eb300fc629474d807e3a423a3c03f177d1cee01f8de48e5700fc6334717807e329202ec03f00b9044601f811087bb00fc1ee4285807e0a1215bc03f056d1c4e01f8b1e8233) (q (ReplayFast.packedGroup 6 0xd0cab88067029a06b4555851f297a4bf41b988ed03ab21c44968552835b0d0cab88067035214ec0ea85151bd206b424a8aa91b6e4bf20eac34302ae1efc11b874115420ddca83937f07e2540a0d6d57100ce14ec0d485151bd2125455488d528be1d4c44a88d683572a7c5448701000e386422f81ad154602ac0d5827700ce1f2c55981d50a5204ca0eac343297a4bf451c837311da2a844bd88710ac506b63708a89068650fc55981ad0fa62b420d6c45f251e1e0c1218aaf00ce19842968a868357117c1a18007154655c4559877701572abc8cb91fb0156349a063caad02e62bca03ac69d0c51017603a867100ba167c23885f121a5028e683848a80bb3a9403a867700ba0a5203acea500ea3afc3f640758cde0e6c43e85d306e1018614280ac80bb1f3c01280ed1dca1c8c3d886f30b021c54149401b8c06009443e803500ea028c77281ab211a164c0d6811f018e098c41c880f00360184a4c80ad00ba06dc27b903502ea0012030c6730cf6139c23684e30036180c01a8075014606ac87a85e91dca42340d6811f018e164c7978263106a242441b88790b7621f409d83df00c204842fe83e3063a075492b4061a092009432691bd2c7e45e4030937109a9006e301803500ea028c0d590f50bd23b9484681ad023e031c2c98f2f04c620dc43c8831108e16ec824806d003602043419499218e0a6c15790b307c604ec18e925703aa076c62341d586120c0c81a834704e906b609990f4835700d403a80a31dca108409984210bd206ac486883b20be164c95c8f068357193455f905e8147166c98c84cd0bd216ec33d860310fa193443284cb242a12dc7588b5d00222caca4c84d703561ea40d684251ece028c7bb8fd502161a2c132849e835b04cc6b7906683571b4421081330356164c05a8f8b2b763d620d5c4210266419476f906a80eb180c01a85bb0ce619ec43e807501e2166c26688650996485425b8b5d1d620044595949909ae06ac09981ad212e10b47b841ad804a21f4595860316ba164c1318831118206b40ea8a490e9e15c20ead1d923a634bc81f41ad8b26098c41b890f004a21f4595860316ba19341d585e30b0e199c0d691d908de44ea0d6c6d1149210b42b88fbf197a3d8a0d5d1071fea4414885821b20c103c63b690ee80eb00d498b8ee5210e01d43018035262e43bc09985bb209219cc33d802510fa19342c980c704c60eac41b85670bc6243c07882750242253c8d241218b3219f42c340f1816201860ea8060818f00c439240758c0600d498b90ef0266467c307852f0e9e1d548d28275061a0c0c26784b9210e44ac817919d021e26ea01ecb9717ce2acc5f68af9162e31ca01ac67b06fa111400d81ad09ce078a011c023018e166401e85bb09961c7c4b785e11ac600d433d86731c6e38a443e8daf0cfa161c09984211c2a17dc27384a6807b031c01e8075262e383a063c03d00ea008c06394811c1d031e07880c70242388c2bf82908243031c717812101e235642c78de30262008c06383ba826305fc098412180ea008ca408ca281e306ac6518023061a06ac6fb8121006a38a40e28de301e205fc6d783a300ce4b3496f8ae887d317cc69a95388357008c03a803b0b49048601185a700ea03c498c8d2480a30144090887d138d014660b8cdd00a104860d5875f0b5d01464e385992c3601442c3403d807a12e4011403d818e388c03a8121007a16940114121804604841ddc4cf1a490486085964d118622642478d87024225bc1dd8ca31c6e378c144817f1ab2164ca4e43bb80461c7c33b81ab0ad108664488207900a17b20f1c5f7082901d601184cb00ea00d471481e312de36bc011859f006a38a403a8133084638542f9881683fb10b409941e39c6e10b420440f1861e008a063c4cb004501d601184cb19c901462f885ae806b131c011c035004601d440680350046078c66780f10a8e01441f48cd480a3219403a4023804601d498b805101e2131443284b703fa081c10c8e8b1d1e3a1406384bc843303c4b2d88cb10760eec10c96671d2d0eee0288d7319023a8a10cc0f100ea008cb2c80c71ae235941f78b131abd081e0fe8075004613140f1931700a203c46a38d431a7a031c1f78d31162634aa0fec1e3190601d4432807501e2151cb3283e91911078e2668074807300e4a9c407ba4aa001203ac07b00ea00d402880f10a8e15146728e371c521d3c0f188df03f9078e01a8ce501e2014471b80751c521d3c03d85470a8a078c0fed2550a69078e472892301e22304b2d8e230fae008c0288e3700ea38a40638e151946078c3fb8e0e83c7152c2a4804d0879031e210964880f701ec03a80511c6e38a469280c70976388a063c0f10e9e1644b2d88c108cd01ee6518de302fe05cc01280511c6e36bc03d8e2f0cb22bd203dcca31bc605fc06c80f100a238dc2c880751c52008c0048d590e9e0a246c38e590fd61fbc3eb8909091e48ac70787fd1c2901d607880511c6e01d403d81e91bee1d442a3854517b614f45f3407b80f601d42648d2501e200ec6ac8547096a0fa4711407b80ea132469280511c6e03c42a384b51c46492446288c11152247472a8df707f6367c03d93411c2901d601a8ce4804725bc078803512ba13340118547263216a44af83e9100100d601a80f100a2256c063895703c625b44b780750986) (ReplayFast.packedGroup 6 0x1044fb41538a26116c53584f68083008400d8b27098e009402087cb118e48ec55e841111160982020c5d50042006c772804102a606f41ef415382a606dc26392a7096a13248798ff3021626ec82f4153804a12d4ad690490c7a48ec3e984f10a82031629d854318ee092c286822680831754010801b2092177c01292d507c2432c2788041157a02b43348260808300941428705157a19a49dd8a1a803b00dc0a9401b899a0084012887d08fa485498b84b7098a132c4f9801b008200740624277804a03165528ab30a522ab2020ceb100823b0c75e8ec516423aca020c0411e1207f47a6401d80360314339867b262e133423e8eb10996176c01085d507f6007413b8fdb01be3d5a13bc64d0b2a098c41a890904ee037c1e58ffc84ef16541318837121e21f43268f690e9e0eac23785e304ee3d6a1fdc01b0042132c2629317099a11f475884b70c9a0fec204840f1fb23e447e98593026604c466b440f81be070c63f95bb2235102647f906a87f70c841fd810b0d1610247b68f7b02661d3c2c884db12a214946fa891c8813037c0e190690e9e164426d43fba0ca037c7ba4321924e20d448481530642037c88c83cb8e9e10b430b4321924e20dc4878fd104cb1d3c4a885670755054e4938839101e20c446089252492149c927401b88fa12dc26284cb242a0044062801b262e1ea426685df04ca054a00dc4cd0bbe0084a4c801b09ae42948f591ef20a2249c085868b190d09967a789c104ca249c41888c106420f1e085868b1096127c0ba953c8643445c06f8fce84cb3ddc06f906682a7031422f8025096e177c0a9948709ee532c70c4153818a11f401084c508be009443e84cb13e648540098011096e13342ef85c902a621f45588aa312ea23b44968825153e532c1458a41062e13dc197840e82a7009455640c58042009426584c5242a004c0089317099a11f475884b7018a4b541e38a250f520fec3e98321157a054c822909d23c647948ee91c71592042c34582650796127a1fdc783221e0fb487f43c7896e131426580212b5a009443e89f307f6133498b84b7098a132c90a801100260314010887d13e600840128abd04c20f1c51b929f0376019a1e3c41f0d263f2a062c0212b5a009443e89f308fa176c2ef85d50c7a48ec3e983c707f603146df8de70812324c91d87d310fa103c3a4440989020984083c51d0a522f82062ca9b159e4fdc205810728e6161c10b845b293213c420480c500cd10261e1848919250316a1880c50a5647f4240950687f729246f38a971532561c56a43c7a4761f4c7588025144a0c845568153a5fa0f1c09988f5112611cc0a943c7a23e3fe47c69117223a3c049744153a08a42748f191e5186247742c9810b124a212c0a989ba864300943268abb157211cc887909d10660b8213bc6670b0d098613b81330042444c23e90630bb6175443e864d262e0f1c7c48ff714e24c6c2b385e30bd217ac4188587220642e446094e909f212ac506910c80b704cc23e85db0bbe00842ea80252c66122c59387830fa613dc55e83fb16360c842fc805b04c2186c5268cf287f712d4a1a92a114e50f8e0bf94a329390eee29783aa807b05240128b4d099a0a242ef85db0042175443e85c90992133c4f984f7097613241f183bb09921db426b84bb004a04cc61089471c8248842328a4d1efe00f470c80df1ef23dbc66f85291f9e0c048dd8f9304ca525a1f1c87d146a435c87a83e32b1e39f4567820b16950f8e012864d149a0534ac989e4823f00842ea8599146a251c08f80070cf619f497343bb9a1e04cc86b438d8182019a0e2cf1b1e5e0714769438590fa26c21bec87d1371008e011858286e3008c30343698046486a1a3c0231a7d0c9e0118932863b008ca33430980465232168c02327d90a6e01187e68523008c40d4245804623f20fdc02311f1030636a80c083e7417c01b8ff282730c345e440c18a7e0534060838d06350306b1a838d029a030409c829b03f61b040f9803b062a09143e592690d0d03060a6813903f621f41c596350b460a440609197000e38cc30e873b2a0231d214dd3c7070a50640f94291871a15aa060d635029a07ec43e838d08c6540419d80c10512124c3a2414b847e4b8c0f641478f920c9a09cc53f10fa0e34b1a86c1027209ac0768147142a09f416689a30ef21f2ca7841398a7e0e34360846327d621f418d831313d604e40a59301059e0b3453b877904fa09ec15587cb0ade47da13bc13321e109d60108c00848b0da421a8cd08437059409f41fb8a7e0e340a681fb03c621f412093c5244e595c36a8ea508c6366c75d41e38482193a0b5c2d102d609120edc5dd0e3217420d6ccd30b2e586c1a7839a81fb03f40658eea835304cc50d40ab951208dc05581ad11da155c28d81a915660e2c033852115561cd41eb41a98aae146c435851f00ce2aac0d48a4a835b1b841a181570f7e21c4496832b030b4f9470540ab8686055c3df8237154606b455981d50156205449681db0bce06147058067038a0fc4a8340ab954606b455981e315561cd40ea851b063a1c0411b887d111a23b493e8551274a001c1b9845f01561dec3e5861d0c3e11b43bc86850dee1a5c74041e39546075428e8aa483b70d0c0ab881510e224b40c28125071a154a0eac34302ae52f497e843f06e623b409281d4835b))))) (q (q (q (ReplayFast.packedGroup 6 0x148c83e94c7060641b2030c4b90072000400d80371742016441c8f2f2362203c64c405b897204cc01c800100363b94010860100b6109c8468f2f026246c202dc00100363b948d4908900b300e45d08839101e00dc25c8133000e006c2ea887d0c9a109c02c91a71e5a455433d817f024200142f183ba80b304cc01c8ba11062230401b80070002006c01085d510fa193408580590c0219ec09085e3077626ea02cc10b024a000400d8131137607142928303298e3c4202ac0390002006c77280210c9a43d482f90f91e0e164c01e84b921e604c486b4047818202c201ed05f0b2604940f98263106e243c13290fa807300f4000801b1dca0084012908d20be3f848488133014210b401c8f6e80830eacb1f8474807b006c010803d2072006c01e8ed30062000481a8021008204cc1b380071dca176c2ea887d0c9a109c818867b0916011c2c381210cce0c5a023c5e3081656f41d5403d803600f2020c01b1fe600f601e83de8003006c77285df0042009432684c9096a131c95380010082011c7f990331da6043481c81330d1600c41318839106e20d43f8890f10ba253c02a8b3b1ec2074c06f902d05c201341d0806b02ea3eac1474055808e006c2648041098e04340109039096a40cc3458ed300623b94953802504c620dc487894f20fe406a023c041006e0004326802100363b9425a84c7091619cc95385db0baa21f41318061026601548e191b70216016421b91a5008e17a422e83ab05da1d0c0a14059803612d42638055236e042c1de802123860004020864d0bbe3b942648037254e098c03088311182054c41a885d10721fc4245824d0ce619ec22f851b0bb6175443e81d30892466402687d500da39ec23686d900f2016427c840b00b6128203cc037004a19345ce8fbb00d60b84792817f02f6355c9a28ad280ab006c25a84c7000201042e480210bbe3b942648037254e098c03088311182054c41c880f0a36009402a807903a6464402680ad1f66037c095817502fe3eac4f340ad8002193401085df00363b9426484b5098e01042458037254e098c0308839101e20c4460805500f211248da81530ce619ec2ed85d510fa020c73d846d00b2102c2c391550cce0f8a03cc01b096a00848da85df0992131c00080411dca4a9c13188311182054c41a89090c9a122c33985db0baa21f48ce85e914460eacb1f8fb30e8645dc02381e908ba085c62240619072203c41888c1006e43ec02a90f280b71a242c340598106105c2f1857d07561d0c2a0828503c21372023c001091611342ea9049004a011a02ac68b141a249492784f90875010600d8ee520be0004339867b0042006c77285db0bbe17542e48041091610cc0e9845f098e4a9c25a84c9004a3b9c7f0908b21264244842802f0216013402a8f6f01be3c0402d88cb1186016444c84d90b660f6202dcf6f0d160ef48488791093e13e4a74905d12c217ac03983d12579016601780250c9a1fcc430806b05c205fc3ee94e515a501562648fe1096a422c773802f03a6131c849848b089204cc1fc845f0a360244041842f1cf622bc23688d900b213dc0ba84c11dce00bc1fc84f926d60f7402a81c920d901660418e7b08da421421984d706b23244275905d26560a1419e80ad0e2a416a020c0010ce6008400d8ee5098e12d426485df0baa00943268133263e3f8484590932122421c345810b0bd2010426b849f118a2424b1f907f20f9010624584f7080e01042454047850a02c2020d049089a0184a4c40018042006c77284c7254e12d4264864d00023f84845909321224224345810b008e135c24f88c51212010484388a124b90106020801b1dca000401085d500b641243c187cb0fa6001cad680250189011e020801b1dca00042ea805b20921e0c3e587d3000e0084ad6802507c2031402c40018992006c000800b80620e92000c5d500b641242ef80410f061f2c010801b1dca131c95384b5099219341318831107220d446087f11212054c00091af238604348db80e70216002c26b849f093a159c27c8615083a265c03c91a48017526427b80471b0500062ef801b099212d426380410f06008477292a704c620c44608153106a21742ea805b20920f243e5864d000240c4819903901ce0b8434580e704c620e43fd8831118217244e59631205e002c26b886d2932011c68e400b8936127c27c800b24ca01e47b0400184c620e44078831118220dc2e481c7234e039c000817f22a9071e345810b038d054e7698f2d078e3cd2062c133096a2d4c03c853b015a4b54a4c84f1018901e6041854108261144142405b8bbe01040038021164e12d4264815300363b9448080410f061f2c01084c7254e12d426480250c9a2af40ee805b055a0b7412581332b5a454c1d18d1114d601e499681e91935092e2ef8021164e175427b85f904c101e6535824a80b7010400d8ee51202008426392a70992177c3c18025157a07741318835121220c48d691af096a1f2c3e987b3164e175432683cb00b643142f5963f1a22454c14e84f7125608fc03c429d89da0d647aa4079804a211c0998b2709ee0e3c1a49003053a56945aa806700f222ea02dc04102661e0c3e58021003656b426485d50c36326c02d892b25c608fc0a243cb80360f7a130c13300360084996923700b6326a125d2e3265a186c0a240418036) (q (ReplayFast.packedGroup 6 0x13dc04a802500320004ac7807f01425804010898708be3644ad380710e9254c447488d910f657141a28b992a4e02ec92b82ef05c63bec14080c1068a2ee4396814d1bd22ec40348873033e49e428f935b01220d6c1b983f9052e0c6c0f5808f06bd01c622f80c12b1e009400c8001012a0284b008021130e3644ad3834517722e6439687b513ba549c05d839701ce06dc30187491756156c04d8dd300d221cc47683730e0e024440a88d1114a56a403883c907822eba010d58f004a00646c880e70002025406080a12c0202ac30180ad2a4e0e5c05d80e508be03745748bb9173202d43da872d10ae03c4010848d0c6e0b04122826d0dbe462a010c0c10002563c00c80ab0c0602b404a807f01425804a9380251b22039c05d80e508be03745cc8ae9016a03c41b986790ce213dc0a68021063503c64a08bb90f6a5214908874881bb0d1406e40e7847208cc57440e5800202b40558603004a563c00c8d91018202840728bb917321cb43a48bab08f6374c383911081cb0304ac780a1015602b4301834515ce2be48b6872d16ca4e82056c0252b1e00646c880c101422fb45db91f10e9228c45e240ab8002025403f80a12c0202b4a4f95c5004a02aa056c0010d02117c060958f0032028405680dda2da2ba4ae88748815b0304ac780190142000404a96010d020a4c13680ad004a21f4a3b829504d2275c6c8834516e602ec05a885705760b0414b8bad019e023c062c865085102d622f8025040e3642056c45f004a364457b8bed176e2e048f882330f760ea405d821881570a4c14a828104d209aca9c8211078615fc4e140a1812a000405095c52ad102860d3809500fe0e04ab48cfd2a9617c414088f6812b563c00c8a4c80ff0064ac78a4d00020a5400c824f09ed00e643e86c30dae26c200cc01910fa00042b7857d0aee330a00cc0190072030465d4019800200e443e80190ce20a6437980c1052a168c245809d052501ee432846080f309fc0b6406da84a0e042bc406b80021a02030c5d907350156111934e808f1eb450740418f4e1e6401280410b3a001ca5280f90c460954030805508be18b42e4848b0c8219244e786af00d6011c87c8101078a08dc325805880d709a40b9837306a20f4c95a916d014e16140a68ff321ae17240128f8102fa0e743ec81008083010414540618082015407c848b088e112c93782b50ec6535414585b70f4209542ce82691612001c6ae8acf21e90106280806d01f2009424586410332032c2238799294a05cc0358adf00c20be412b805508be18b42e480791502298c86b8b19037e43e487d8751008101e615a8173283e283c91181a880db1e64a528061051203e43d080f500da1b4c372832f062e0c4cac581e480db03e40358799294a0184144942700fe2904721406b80c20a242db96030916090406592030152029c61e92b10f1d015601288db004a338402a80070b3613142db931724de21f4560848b0b360094a3f84c51a324c5c266926f1bfe21f438089cf10ca2b3c344861080c3009446d405b8f321e9c34e95f880b32f8cae88bb480ab111c245404782e600940d08041184604043328c488083192cae88c24807b017401cc87d04e500d63cf86f10b7d00862d1886519760c7c04e83de80370004149400588da1ce4389400395622a7c0558aac8003000400d8ee50bb600842ea887d0c9a00e40028041006a43d482f8f07146a3e1401e85931ade070c05a85e30bd6000c0788587216e038434b86990d3653a420090f0806b010401c801b000a0d2c0008ee50bb600842ea887d0c9a04cc02389f3254e00d41fe842d04ee3dbc7dd8ba106421d3c41b86a7121e018201ac02100363b9400080050266251c3b68035007242347978fb523260134095817f1a1d011e00d80050042000409989470cf61db42ef8007008200e41a58ee50baa009443e864d0b921aa408f81210bc617dc36c8047211a3ed44b490c707564c6c558885b10621ed438482b3108e24a418492c6808f006c002813300823b942168f6f0b260162020c0050072000400d802121f246ec7998fb901be070c1c68276800b00e400d8ee500420094002909100824a9c5d08839101e01ec01c80050042006c799817f22b50106010801b000a3ccc77290910072456c0bf84b916ae042c8da40058072000400d8ee50042193402392a7000a455c83a915d0e9e00dc5d083ab106e159c3f040058042006c7728047254e0f7c02a8133000e024401c81250002176c2ea864d09aa016c01b8ba1106e243c0028f3504ca3cba002cba1106a242441b8879121e20e4407803702fe294c40880092cf60014082819101ca037414d881d00c218242978041039901861d585670bc61ad4352809480b7000400d812509aa008477292a70bb6177c2ea908d1dce522c8498427005e05fc3a7908904a619ec83686ed0d4a17dc27283311d01011e012804700aa04cc2ef80070072000400d8ee50042175443e84b900b615842c9860f211a3b9ca4590752116109c017817f0216422433d81210cfa17dc0968809101623044418a0d093e13e4292851d09ae392c65a8e8120fa1ef408e8b6a80b7000400d8ee500b6455c02c907480b71754003887d00b619ec09085e3097204cc01c800100363b943268061211a3b9c845802f02fe042c09688091016230448486130eaa) (ReplayFast.packedGroup 6 0x217c30586eb0d9e23a448781fb07aa1c9c3594201800e0374a05839a83fb0904003934f10fa03ec0d9c1b303d71c8406e87191c2106ce03b8294823300947934111800e066c0b981fd172a51340f58def000e066c0fe8b95289a2e1c0f583a3269e0a5c02a887d02221f240f986c90706051c5c2851b1c2e4bf46ad8b8e822304440338007033607f45ca944d170e07ac1d1817315ca00945c98235269e0a5c43e8b970a5a046409282250e3a2e3c5c281b30402037414a4119800e066c5cb811103fa2e54a268eaf04fa09ec9a780c90232082c10082950d3e088418d4201800e066c5cb811100ce07f45ca944d170e07ac1d1802517264d3c14b8eaf04fa09ec02a887d051208045c2838f21ce56ba100c26b053e0a8461c89db08a6161c660835d03ef12bc79f41198222019c003819b03fa2e549a782971d5e09f4064887d244a36145c282a108a601dc9004111800e066c0fe8b95289a2e1c0f583a302e62b9411a802517263abc13e827b019221f406082410eea480c5cb8111244e04cc08c8d0503ee2e3c1358739095907de367831683d7001c0cd8025172607f45ca944d170e1f140b98ae5269e0a5c02a81eb0f9208d40f9837307060e9c5c2888910f64db470b8b8e83d7001c0cd8b9710fa07f45ca817315ca51345c38235004a2e4c0f581f7127507f6a158007033605cc5728b87046a35040128b9310fa07ac60881f7912223c45378b9083e71b2425141eb800e3abc13e827b269e03240cd805506e607ac5ca81f303ee019c1bd8b9719ea325c36283f483ef0e8c1209203073e01ba0f9c373000e066c757827d04f64d3c064805503e6019c120932124061dd491380d1023215742c641eb87460dcc003819b004a2e4c3e2817315ca3abc13e827b269e032402a85cf03d607cc033824124061dd49138b8d01a204642ae864308ba2e2a0f9c12506e606dc1bd8375172e2e1436a96570a720c549008365187107ae003819b004a2e4c2e7817315ca0e8c3e282351d5e09ec0648507171a1dd40338007033600945c98055172255c45cb847f0b9e53941df83730d521df4264806e83cb2e1c16c8b9283bf009422f936f0f01077622f804a830346248c38fa72306162c32c803301ad054e2cc80e0810f0a54000871f00f71664af24061a1e212dc0309115099643c2030c06110ca43c2030c6a921e213342628153221d016e04c80668043561402985c500821dcc3b4876f00c217bc2fa8a910042021c9f4919700f6016a030c0530ee621f43b4876114ea0184aff952480c3271c2c382810525016e2d5829280831d843b48061098a0094020877327921dbc0ef818100b607940ee879d1b1d079607c805503be06043b4876100c2009431285f32d1652e4149418181f21a543b0876900c205cc01281811b79077e2d187731aed01860128597096205b202dc173149901063b4876100b601842cb804080c301842628fac83bb10d4669887d0962189434a85f31e3a0c62030c053092603e434a849302e6016c27b84c509ce009a02dc05b0ed21dbc8fa84c5004e06f4149405b90fa1d8402d866f00c1016e02d839a83932f8c5da957117d5060631386f30df20602028c0511c261ae44ef41c780760fa20e2c6db0e4e1aac3da81fb23f1070e2de80e0806f00dca8741bf8aea15b407041a7846e1efc2ad88ed11a2500c40a86df26c60fbca8640e983ee07fc100806901d206e40c141a18bf603820c8caf515122b8c63c8af2800b0004002416d8736010633680e080231f24463400582da175c24980410916166c9098017002600440c883e72d121c8438c8004832313bc0b6417daa4e2e020b6c8650b365792045c39b01c1012e045800109fa012a045c4c5096e047c0b68f270d0226642888515042e4a34045416d823e3c9c34085a12b66484c89694ac82a7443488a9063003a3fda0a1d1cb23da0fbc7a6411f89d2166c2dd921501c200442779498821b030431340f1806600bc75b40e599f20b3a070c0010bc103766d0839a815b19742a7406f80de131480440578f3e3b2402b80f50da60ccc35040578f3e015c3a391970f7a1c52037d009015a3d747f7806f202a404c099842301ba4032037cfef015a3d74809806f201e038480b8677201204cc21184e1201903867f780ad1eba07f480940dd9d9e01bc8078b1307de402a056d00900de403c98b901529023a9408684b701e101be80480ad0b4201ba056d009202e02b421380e480df01bc7ae9319201101be767900900de21947ee406fa01201bc2ca840480df3fbc06e901510fa0384016900904c60fb44db8839106a402c80687fb117e2174484844f202e197421592651dfe185430b82e100de1794117837b2ae224ec221848681bb117c06e41058b7602d2078c6a9202e3b3c08683ef201624147ee80f110623202078c9051fba0934589900d0bd2404434583bd0b16225c41685b11fce58cc2198edd01cb131480940dd87e2403a05ac00103bd02b60998fee815722ec09940a18c1a04ca04dc0250416090478595651b11025623f94b6811f4a2c099407f993604ca038cbcf15da0d145d640219df60a0418f40198032563c00080250182025405096011b22039c01089872b4e549c1a2839717722e643da872d00e21a0430193a70e922eac23d8dd3079a1c1c38188e9219e0acc0fd40718032))) (q (ReplayFast.packedGroup 6 0x1e545f58cab174a27bc1b68b9305c64fd2071c3a300f1026e04d815917aa13bc04d8157172607fc50089fd17d207c419480e32a0e2ed4a1f83b317d632ac5d2409b82ea03640db8a0113fa03a45f48e0111da23d440a8893049a2ed4a1f8beb19562e941d9809a81d30364118800715a201a42aa88ed11d623bc47a8815252e18ac0748183039a036c18e8347072e2e4c0cb8b7e8137026c5c9410f874201e48cb83450495026e6dc82f480f301b403c86e900cd01e6060957717d501b61d0887d1d1a4bf4a5e88ed06e6047440a810f1726564c1758cfd17aa01e413c91970496026c1e78125062209a4542956500da3c2a087ce8d297a4bf4476811d069221c446883a102722bd41258aaf05a627ec9cb8a3b021e09c209cce8d297a4bf44768871023a001c43e81d517d20374149826d28c6110208ec3a11b122e94060837717d502be5da8d891e160e8c5da811d041608540578af50fca0cfc5f48c07172504765da956517260cfc1a08af5020f13d45f440af842a258a051c0b1083501f6116809903ed00f61818e4e80730094058805709fa0984012803b015e01f443e8581034600e40f0823f0cea00f42bb8c35014500f601d802510fa1604057807d043608fc0d18675034a00f4ae292e12c1249a4a9c84fd169a0bf4083831503d24d8425984d4820f131c09c403d8182078401e803b004a21f433c8cbb0fb629ec2c080af0d3a068c03e8107047e19d410d86fe820f015c27e826080af009401d80af00fa21f46238581034600e49709269103e04cc06081e12a7200f422f84fd034a2d3486889872b4a30cc02b8019047e04fc33a821b02a20bcc5aa82d32af22ebc47688e90dbe234445983df0f0a137ca5c8cbb092a341cae294dd12a9015e62390d104d6009401d80af00fa21f42c081a300724b84934881f026603040f0953908be13f40d2813b0cf232ec53d834f0d3a582414980570e2a0ccc560811d020e453412a860304d604cc012926908be06945a6837304c62ee45518b9904761cb46e986a90f8104ee8688133004a4b8406095c5217e04ecb04851b03d21d1c8a5815104aa0ac41318aa3173208ec1a683970ab20a4447a426385a64e4a12acb7117060ddc5b94029805209ec46441e1804a02c40d2868101da168c27e8039007600945a686850f960094340953910fa49a465d87db17fa56cc0f0801922a5078611f878480732194012803904aa18e431d8b4d062a078413586a509a9078613580250076311c0f08ec9169a00e412a83150c7e06941c282ef0b820a4a130c01921ad095612a8639150629ea12ac1a50f45094e0228daa80ab092c02a424f84964aba07ec45f01f9058e0b1818c80231b1c008424d846a1542125c0351dad09161d085028473120422b4233806a2fea117c65506e10896175865284470bac19a41198232120471c422180b62ac210cc7350a720f5a10bc5291e9108463dc95aa8407120c03493290406170a025c04b04032194002829483fb21940d9404b8266012c03041f78c1a0b22086c025021907d631882bc83cb13cc51941c9892207220edc48b2b6601820e4d1fb00c1071e2498060838b387cb3e41b380020a520cdcab315f22fac7a18bec8303168c0e3416b928e04ca0afc1c51059056e012944d17d104f65da80251545046eadc8dc5004a2ed2088c481030e5192063cbe922622edc063951081eb009406387928193079454f4055a9ce2bd201ac0c7000e3abc13e887d006a076c003805503364d3c75780c7006a0a24012817328522934af2859b09ee03d40998f2722a61e3406440f582e650a4526800709ce04cc06486f51aed0326b2b8d29027500d606380c102e650a40038eaf04fa09ec9a7819b00aa0a5401a8a4d10ca009c7d683e5088a04cc03b800c806b0a5406380071d5e09f413d805510fa1f2401a826b04d21b245ae92130f1a363a01ac7c9037a00d40ad91f4818f50ac07a80c7000e066c92281111d5e09ec13680c910fa05cc01284f70eea019c0e48fc917da2a2c5db40c7a85603d40b98af9023602440888af70dc2009457a80071d5e09ec13680c90336036443e8a4d018e0bdc577946310de24a44c740c795d22be4033920d2a922234448887110420cac0ff8ef7018d046e0648007033605cc0fa920301f62934574806708be473457940f5800e4d3c0b980f515f22bcc08d8081053e2b9c064920302bd046e0b980f515e62be40038eaf04f64d3c064813d15ce046c0afc007269e0a5c03381192b5d04f60038eaf269e05cc07a8af904f6032409e811b8482480c054811a827b21f40038eaf04fa4d3c1508453022205cc2778aef0dd6057ca268ae915e608f40128af504f609b403381190a5a59044768871027a0cb490082e3051209ac4ed8cc103ee57ca07ac0071d5e09ec9a7887d01ea48946f881eb052a00ec0c0811b819221f4014811b0346089c3a5816b0a761cf20c0c0f510fa001c91281b3269d03d6a2680071d5e4d3c02a824103fa03d4100829f011a0e3c0c08289000a35dc3b6418190fa001c757827d269e0804120944d053e0f4c1c7808d03fa03d4105805501b20a5410885a90b5a13342628acf0302100a100c007269e21f410084e904230464a26870102220e54003819b00aa05cc06c82ad09de034401389e3067e3e046f782db17722ebc328865b2a5e) (q (ReplayFast.packedGroup 6 0x11645ff837f024103960308007041e0b3414b803501c23cac14485bd0002095c02a8a890486037c57980671f620b14a1f8af92b5e2b9c1508107240103564178061000e035416680e104f6454c0008257044e039422c8a8506c2053c1d6811d031a0152072c0e104f64b5206ac0e104f6035496a40e185260a2c000859d01c20394a7891ac81c33cac8a990b100c2001c86282cb055e05340ac817315c60474187830b22ea038472241598122454c030800f169a465c08e943f21a22b8cabd8db300ce51d4322837f16e105360308fb101f620fa072c1530512180c030814d0512000401d808101ca0a8c9a5815921a24e246454159a2a60184003919702e65144111839b149903968a98061000e3abc07284ff169a434408e805482a7180c03091ab0d0202ba0a6c499011d052e01280351e2504fe11a815727a2154a09dd165148d04e65788205176655044478af0805705cc1e28aea802f05040a5401383ba080400984fd0b42484c25b87a48027219414a8017099a012c27e84b7098a4854432800503ba004c015909f213641dc7b98fe3213a05fc21184c1212a13e462c401784ba0a5490a8001002e03ba090c0e1063603841d783ad28ea59b43858799041e048465493f304f6384c0a782aa82430a2c090954b0209048651594b9024211740e440e1acda0a242ce83af28ea590c1d6870b19521e5c106833b037e03840cc85bb03360484a9d86468243003cabd8b690356121416b8ae305ea2dba082c1bf054902d63068529181501ee3e186310cd60afc3254037806e3f82028c71f020a009403d870b00a202d42db8599034205cc2de85b909960a2c18383370daa293486b813300f23c4c08dc60d22b501ee38f807a820b1c7c082807b82360c3403d4105820a00042494105820a131c265800100a22b4403080b102d5041605a857b0e3e06fc26381050b32133ca8084b9137a2f2427b411b816a16f408d411d9e5605fc818411b89960f7a08cc6e106861c32088c6cd06f9007600e8fc4821f1ccc3988a0f0f61041e090871b02a50216042808d08b903f6000805081df165c25881ac81d718bc3e188d281d30184539813281c747a403080af8cb201e204dcad1038d01265db817d07460122036c5931839012631881ee801f038c0078aaf00b22bd41158bc300f201a423b80eb0c5623bc9168be2801f2f8c07181b7178614ac036804900b22bd4115800f17aa3c9c2aa88ed11d2234443d80af17d207c404d834318d2500cab383c9179a50a41d994a501962fac5d2879908ba1cb473a819307f2141417340af9786038c5f1852b036e5134036404980b22bd4071822b036e2f0c0078bd502b228044fe8be30a5601b40748beb10d61ee466288ed11d223ac0948127102a21ec490936301de2fa405783930e5a296473a93cd03260de4902924b2922012448e40ef845621ac476881526c624b446887b9087103a65f180e3036e2f0c295806d00b22bd4115807928522abc56881870aa9038e03380e317d203a4b0c8bb481d3019c5e180c117d603a42948be281d3016403380e901822fac43e80e317d22bd419f8b9301de2e941bb807925d22f8a077c38119fa0bacab4828112f61cfc1aa40e980f22f8c08c83fe81c7019c0878be2815f1f44aed8ba480db2ed40078bd500f24ba4057806c80b301641238173155e2f8c1d88beb075a0e1c074806680b32f8c02c8079176a4d3444888f102e62abc083817315a255e202cc059176a05245f18173155e003c5ea807909ea2fa453680af068208fc90f8b9280b30dcca3a400f801e13c457a400f801e01648688bb481372e4c5f482f517c501665f1805917d201e47938a6680b32f8c00780792c322ed43e38059155e01a49ee8633172631345bf4059801e2f8cb0c8bb500f23c9c1ff8059151e564c08e400f801e2fac5f1806709de2fa443b88e910f623b449688710f72026c5c98185288d026e09c9256801f13bc5f18be900ce07c411584d700f2026c5c980fd102a038c47788f50c56224c93e8bb507660864a148ba517ba2abc0078ad1116a01a407781c1267103f603c888d11da49f42988bb504322f7204dc6d500f20d0c088809b11da038e08c953081370d0c40a8871125a48cc14693d50c42049417183f1062a0e2408d407997c6026c03390d1176a01e409d8be901c62e4c19f84f515e9038e09d8be90136019c86880070de64fac8cb80e30152029c14140e38136019c868800702762fa437993eb232e09040608beb0d9e053415c8ba50e5a2dfc5da80e3047a03f45a28bdd033e51ac474887b05a20ac49b6413b8136019c087d0d1176a01e41a2834115ea221c5c9409b81362abc01a8b7f02e62bd4118810f0742056c385942905c22fac42c886b0a5a218c47688e911d621c443d929706fe2e949e6820914b239d41578127288e323a087c87d000e026c5578035176a043c5f4807902e62bd411987ff17d61b3c3798d9b0f8e2dfc11881b710d623a443d88d90272495c19c81c517aa08740b4826f179a11741fc8a2b26ba2f741cc8e4913b60e3c189413985c60bac73a8ba48137036404d8af50272041c8cb8bb500f20d045c98149125e487a09cc09b15ea51d495487cd17d603a650089fd1956560204dc6e901360dcc0718bb52cda026c0718bb517d20dcc50089fd075a0ebcb21820b0f2e) (ReplayFast.packedGroup 6 0x9400780a308be05cc024813900aa1e4ca9780790f362e0203cc63105aa55f45db40498e9205f43188bd72afa0122019cba71bae2eda015d43f0047029c012802b049252941da870b2856322c3d9837300f2028400780670152496c5cd845f1cba23ac490929711d221ec478852d046203641c9846b2b5e19143968193041239d40488073258600cc08480f7013e02dc3fa829b108e218c7028c8f0646008a054c231004a003c5c183b717d902860158249191650ac03c80a7076a52943d9845f004a003c0338ba316fa2f9c318872d07262f944fa8b0306d2244436f86e110f62f4c5c88bd91ce901e6015870b06e652943cb87b30492322ca1583b5014e05cc012807900ce02845ac8ba316fa2bcc5f38be50e5a18c411580a91796030c1938b9105a224e45f38101026606eca4240a98492032c07b8133012207da050c0a700ce08c4012807900561c2c1b994a50f2e1ecc1248c8b28560ed422f8173026614ac2ac88ef122a0284149829504da02a45d48af917da4e2c69380911f362e5a054c2310c1a085c12f878b2af90286295845f0b92193c048938b17522dc45d3860d0c621eba015c02b026600d422f80f50296029c033802500f205cc56f860d01421e2c318821706f62dca050c0f5004a05cc22f814b014e019c72e88ef122a25f403c8adf0cc655f42e480a1018d00ae01580250c4e080487c402b804a003c054802b014e05cc56f820108be03845c18bb915f218c45338df32ba2192c5f68c0507a6172437982250d79038605380670152117c306852d03622eaa054c025020100ae012802b058e08040b9800f01d6435a053c17301c2030401290d1168e21f40f180a9014e039407680f300aa2d9488e40f381c243440b980c1168e078c05480a701da21f4072820101e637bc6028e030a5246ea079c0a70152268436981a3050609fc0b740ed804a003c0b980c108be00ac0758283035250dc3068e6681d703ac60240e5814e02a40798025001e05cc06081e7050a268460280e5005603ae3068e0281cb05cc0608b4704020094072805521f103960b98def149a0094007845f073a00d411980a116e617245cf40e1a1a203041008025001e0434070814b023604ca070c20121ad0286a2680d5004a03940a5807901420382074c30b061e342a070c0e10526080440c89e281cb0a4c10088190d7903865a380d581aa0a4c36480f9073621f408740d581f21b2412b80d5021e0e6a06ac2570f9203e436480d523ea122c0de80cb08ba17cc6b68a7e81ab080427781bd0d7a13bc0de9429040205cc012829503e60154185802713c635fc057817f1e61028e3e28c2f176d004e2658012810702cc8df4081899a00c203fc59b0385010603993e71c0900c6030800701c200c40a991ad00fe020c0308007006201043f6807900fe3cac0a991ad01aa0184003803100821fb407091530102465c13e827b04f207945ff4081808201fc8a98d152cda020454440418082028a06ac0df05ae3ec407681588083018403f8f2b008200c48a980070c9a00949d18685200200e43e58fb101be04f46c88b55074641348ba40a3806246ac030800f014603542e7913081ab028c030807f1e5600c40a991ad0b4646ac06a947525520c2c186876b14d6306c4ef8cdd13262da206ac00f0c6a173c0348ab081470184070807f0062054c8d68007010703ec0c08813097d0206185811c8083454c030800721a20104aa78019028208fc03f802522a600e4795921f1f62037c5aa407f80620a52020c0c10062054c31391ac80630184000800f006201048d681330c1a01fc04080c11b663c4c07d81e90e15020602091ad00c2000400781330c1a00c4040808301f650fc6d94083810201840998041235a454c058945128520f143858249023a1a0c4c6408180fe00c403091530002465c12584c9023901fe0308133008200c400091a902d601fc0608067016214ac3ef407f808201840b580e9010646b4000800f0266183401891531b663c4c1e2870b131a0472020c041235201fc862806101c20a248448f2b01ca20c44238001001e04cc31392830182466c03380a3126e14aca148ef8808300c403080010c4e01042e2919680ff000460c8031145603842de80610002023c04080e900fe05cc8cb94ff048e24aa03fc03100c228ac047808101c20a24844919b1e5646b4511807f099201848a9811d04962fe4385407f8a3600c403091530002003ca7f811d2af62b8c69b8a888063018407082892112454c79580e5000200d413c80d5283600c402891af183201fc1629031023a212c0eb91a681cb4ae449a8593235e03f48d6403180c2001c16680cd043a083c86280e501c23cac06a918f009a0ee4a0d8035055a0a24844803122a600044188837108e243c49b8051235e03ac08e814f103e040c08b8251234e3ec4a7f82df22ea33ec8d440eb801e2a2457680eb15e5039607080611e5603548c7804d006a0a24844800702ea0394166820f043a29aca8282f102563ec2072c0e104f60a2412b810702ea03840308f2b01aa463c02682892112000412b800702563ec468d856d03d6099a06ac0e100c209ec1448257000e035410782cd01ca041c22c92d4820f0a7c09b805124010396030800701aa083c16680e104f209ec01a8f2b22a60004072811d058a3ec402892d501be)))) (q (q (ReplayFast.packedGroup 6 0x21ac475929701120294058c0b11baa036c0a88eee81b7064c1c9852d054e481406d80ce8163503c06940a5a8ea0dcc12381250616072c0c7874c81134aa43cb947502ca0ce418087e2807f017c1238c8b00be091c003803f029e06243ae868f026a00a201fc05f1a2a001c01f828914d60b3c082403f80be1f8c028831700be34541238a6b0002384c01f405f800201642e480070202017c0b8815b059e0a5c064826d051209ec028807525c60224967831703ae0adc28c839b063603e41b981f901b22e645d8936d10fe23c4b068bb28113017c00081710202001c167827b0512041a03ac14f02821afc044811301f605bc0da405f800233e4080405b846208b4072402180ea00ec30180c100be10d404d8f27004609d40588133000e007400780670242060402d852b0462173cabe8ecb23c218c406380210e560674067405f814a0a4c01d802319c61bc40de805e814b00ec052419d807606720d2c03b05f500de82380371ff5068e60980df00250686396839710f607ec15993cc811f008c047419d8046506a0cdc39701760a420c8ceb908563cca01bc65700c1002e0058036825704ac0c841998d6e0362012c3870161000e0128002832f0094a714191804a3a9a036c87d00d901ae012806a830f21f45a5410790fa041a014c87d00510616012957a8307009464240c9804a03220c0c025044105e60128e1c82e700940c840ad804a02b206ec87d01b9011e43e804682e300943b3414790fa051a0b7c87d150905a60128b4c82c300940b8415f804a56920aec02506d5056e0128d1e82b300945b64153804a06720a6c025156d052e0128986827f0094394413d804a3d4a09bc0251b6504ae0128c20824300940e8411d804a364208dc025043d045e0128b54822b00945ff410f804a3712086c87d08a50406012919681fb21f439c40fb90fa058207cc025226103de43e89d681eb009484040f390fa267a077c02512c903b6012896081d7009455940e5804a2ab2070c025151103660128aa281ab009455840d3804a2a82067c0251539032e0128ab4818f009455340bd8c7a1b2a058c0250161026e012809a80273c6c0098f1b017a3adc7828133085a131478f40bd89fa3c6a009c0131e4502de245805c815300eca3b40a7807626d2011c023092502962b980ee806718140af4025804a00cc0118f2700c1007e720801e81430a54432917a813b00ec71f407b800201ea040c48b00a501ee01d8c2680f302f45d6401d80f23ec400e88651ee500767e680811eca3ec426284b7003a3f1a03cc4cb1f6101d601d862680db2a141ed406ba7f60722031c0012619017601d868080a701ac01dc05300ea01b433c863d007601e43bf845d01a6004c03d8cbb00ba1e7c1ef8287123636f202ec09d007601d403c863d08ba08740368cbb00ba01ec00980d3019e19dc43e80630532168c2cf953b04a5027603a806d197601ec009863d007601e422e80d30efe0f7c143958524421bcc031405d80f601d403680130cf218f401d807908ba19dc43e805d09ee0f7c3ac84a928961eaa03dc0750c7a00ec03c845d019e034c43e813714d501e62f995850c5101d6245806d8076000402fc0131b1d012600b8018807700ecb19805e8077000414981b30b4606f4273863d007621f403185a30c5202744b9804880c719e403a405f80260f7a024c26913ad00ee43e861f023e00ec31e83df00be35f4356403b823e58cc1ef40358b2a01b2019c035004603ec012800f0066001c0118049060a2ddc234803b262e00c2024c03b0b9200cc01280230b7633b43c983c9001e11fc3e182290ab623b445183f28077001c0118049052658cc065921d0076060414a403b8046012414996330196001cb288f29297209fc0b98033049e00940078f4722ca0a540ae817f00760454823404982e600cc1278025001e001c01183051b1e2ddc75284691e8e0204823817f22c900ce124802303be13f4018402b96ce018a011c023014e05cc0158adf08be009400780a3014252dc03c88ed15d22edc49685cf1c162e1c019959309ed00ce22f802b00660a5c012800f014e019c0b98adf0046028403c8ae9176e52dc476892d11d221ec05185cf1c162e1c05282c716e6012403d40a58b9e069c7638baf0f12564c92b8b9905c62b0a050c025001e117c0b98749027200d43c94079804a003c0118033052e00ac22f8173274a23a494d84f700f2293416395931df605f4024826d03e901e60b9802308be4e9427b88ed125a21c440a8025001e029c0158adf29ca04e41b98055006a0b541228b812b2604fc5b7402381aa008a019c02301aa008c07c934f014e05cc0158adf004a003c0338079149a1d240be8979012a18c447a889301422c9401940a182e600ac03c802301f24d3c52689790093029c033802b004a003c0b9817d05aa2e640c98adf009202bc02a8749012a23a443d8a4d0c06008c22f86d509ee495c17180a106a60d6c1b9872f0efa14e4a2b40a1812a23b445188e9072e117c158829b02f20fda03cc02b014e05cc56f802301f24d3c0248025001e028c033874308be04e402a8793015e54bc47688e911ea24b443d889300f20b544ee8bb713c21a440d38711014a16445d787890db61b745c3897924ae2e64171819306b617ac942407981462dcc5c083a7119a09144bc8b6e8093) (q (ReplayFast.packedGroup 6 0x1ae0358127122501d616b863110ae246449e93e50cd501b695d88eb12424a5c474887b04761f0c3968dd52a5a0824ad78e7506f2492c961809702123814172884f109a203c487812d0d660196032955c80d74aec475929704760074094820880cb1b841ca92bb11d62484476892d10e2205447487c306864f5491993130232382c346810900ca172ca6d88451086203c4878869025e1ad4174822f2a59018e99581da80030004035400f8002003a02fc00103050156000805480bb00040644059800205e202bc00102e5014e00080ac809b00040cc402f800200ba025c0011c250126000815a808b00040ac40438002299201fc001020100ee00080f880730004a22403580022fc2016c00115f9009e0008bee804700045fa401b8002008a00cc0010135003607580d306ee0362000c039003200040d2805700b2009c016801b004e06cc0fe80190c7e000401f8053007604cc044800c804f07f400c80570002069401d8081004e31bc5318a7921ad00b600b8a4c804f014c00084450d79006601381b300360064029845f005a000401d8035297258cc17c81bd00da309c04e925710ca0c1c87d90f921ae298c3838bab18a2312c3a895d0806b009c0d98019000200fc01686bd0eca010c01a85a5098a12dc024805f1f7a144457087071e1e0fbc88040278366006c00c80530002031200cc07b007607f400c876d000201d403184c9092e04ca00cc00100ea06cc00b815d00a6117c003805d0f66057c2ad88e911b222cc031814b04d2027405483f9004e29340be8019068a03dc9df8e73081a01c2013c0010036014c72081fd004d00d626580a6805b000401d802d006a3f5c27e91be806b00b400d804b000202cc0fe8035007236c201ace4100a500b6000803b005a012c0458f510122011473f8865023e132c26684b7214e050c82a803502610116262808318b6074c4f1402d8002012c0458091003600ec05980531c82567402292131cf23cc48ca802d009a0ee425a84c9098e46cc81b83d502fe042c260812d09f22024a74825121910116025800103fa006c05980531c8200ec0488e79099209a4022408b807645bc8ac842d098a45aa025c1330096000487b4039807206ca044ce41004e16f42ce808a808304cc783401d8a5a4aec4758921252e23a443d88f5090a1ee41c9952d1cea064c6ea872d2b5e024c3ad868d02aa066c14d80b900810046044838307120084364814701fe003c00e80f5098a00440cb84ef003e2124047401d811203fc79386c90042051c1c480c106e6065c876802302360072044c6c90042128a042c64d014501d601d856480db00ec05e4055802e0152031c017049d017e01d926a80b34fc402c405d807619fa02cc03b00c5015e01d8a68807f00ecae2403788f2085a017c0170c3100a60348238803f03445304017807e0a4c01b8007003e00fc14a826909ea00bc02e803b052609f413d805719f20b3403a801700b200a407992e3267a018c71a948700ce0a54134960100be01b461c825907a630ac08b8acf1cd901b617f838f02460a84257882680bf131425a84c702460bfc6854017aa0a005c824853b0b8d016600f800719f20b34046829f007e0a4c13d8075052a00bc02b803b1c6a521c1e9838f002602841f7803703b203c405080130076193452f8fa322fe162c06f80d6805f007c0038089007e0a4c017803789e206f2017c4f1007e4cf400f96010526096c13d807525c609f4793802100b205d4011855f1b1e00dc1f58f47099612dc26280af01c600bc8ef818723c2130420c84fb239d013e3b8810c803f00fc14a801f290e003c0c283b1026e4aa43d99475009e017c033805b10d614b4475929719160c2c058405fa1a2007e01f810100ba117c003803b0d46052c0af801f02824b8c027829500ae07b428d897511da228c1498887098a4b644e994b9061a36c401383d5022e1c1c06f83f6803f00fc14a803f020200eca3b95c5000e38fc351804f0526007c1b9904d06160e3c17f94b902c6063497181af119e059c51580850a2e017c09f80cf0186031a00fc03f0526040401d94772b8a001c71f804f003e0f4c80194b910ca09a401f8d0b01d2058c036401f80ce00fc05082930202015c003803b0d46052c02e80f5009e173400f8149098a132c90f82590346045a00fc0131f4245f400f836322e600b406b404f8452091c0af8021007e001c0808e3f02c2052c619805d08be156c474929b052609b4a3b95c5052a08fc107820b009e41346ec94b9052e28ac22e80a5019e0b0c06340a5807e00840038247020238fc11f804f0416571414a8dd914560bfc1c7837300bf00840b0814b1866019c0af805f16f60514109405f832a02aa027c03f0452091c0af8021000e040471f8161029630cc02e845f0ab623a414a805728ee571411f80670526062c106820b00be4dcc18a836d297212e402784ed0142004c05280df07de3e8a052c0cf01a603ac0a681a080bf08a4123815f004200fc00381011c7e05840a58c3300ba117c2ad88e910f60a5402b823f00ce062c171830700be013c0ec81a3182606e4069946d01d5017e1238101007e0084a3b95c5000e0a4c107820b20060dbca5c8a2b08ba02dc080403f800e00fc02f808999f20b3202fc05f25521ecc1d88247000201640c2813721a2322c033805b0a5a) (ReplayFast.packedGroup 5 0x44390871900a2023c2e481db0036008c031800100821c5c1448316803704ac0ae800f0c62015c3258bb3100e0392008c293005e011c048826d001e008400d813b09160104030802b009e0042015c08900550046095801b02ba00bc048808f052609b400780110052017402a805900be055ca5b8a3d11da036443894e5064a02061b9865e803700bc0488021001e0064018801b1e8d00be00780810031008e0458022805300440144023805e008a031c063004502867068022803f007c01140018002008a02bc2ad00ad027e6378022813b3134011409b94c2008a04ccef50045025e6548022812730e40114091ac02008a01fc2ad007d022e9f1802281074fcc0114081855a03d203ed3e900450186995802280a70334011404784fa008a004c00920bd010e166802280831924011403d84f2008a018c01700610026047825d0012021c18b4009801200146384035817602fc04f403181220152017c1110de6011c699402580a200ba004c25d052a014412e802f011e0c0c0048e3b18e2006401280070b7a09b401f82790112177438c80dd0df60e3c0f4800704da00fc13c808901ba00f2004c021006a0024020801b0061010602980188013097495380350032456c81c8fb902fe037c00440358082006c0c88f2a80570574015402d801e015401d805d009a173c0e7402b8106003a013c485145e01d2011c02716e6008c1bf802716e659b40158b7c804f0e84045402380462b8c68a8b71004600b40138b7c805b2b8c1c586e700ce0dcc5be800f019e064c3e188bb16e9008e011943f1705008e0168b7d04860ed4011402d80ce2dc4007802d019601f45f9402d86f227344e4806b019d00aea1f80279706008e0678b8100c20204013802b005a00d4533847b004500ae0408b73090a009c030823b14ce2bac294860d016a143c383802a804f020403080430476009cb0688f51126221c5b9870f297d009e01a8141047e33a490f80268103434402140618086434401f404380c2010c00c406180c2006203fc37900d50186099800f08f60264296823b042223ac4588430805f023c18d4015847608dc070400590ca0a2c03f8819000a166c03f82890b7a1334028872109fa0c5c04095b300c2001c06e816d01fa484c00a8687096e09e43d2802f02a502062cd807f099a0a2402883170e321c842de81dd00c2001c333808108a900a6095800f021e340c6f9820300522eca047c02102d2006426684c9011d02460348114811f006c0b5408d80b62bcc57388810ab5022e01f80188113003c02e803b1f920152041c12b027102062fb882680d7064c3db84850a5a01aa03dc667008d))) (q (ReplayFast.packedGroup 4 0x34002966d001200641448001000e026200cc00d04d209acb36830d06fe1f4414991f510320062004c00f0f6e009c0048af28033007c24592131b1d0026007812b0f6e0b5c03a80bb040d0016002802505290016007800d071200145f384850f862be40048bed00170bd40138083172d0016043800d001e1edc004801906fe023c18b82e3070e019c095808d06e6005c02d829505161724002804b04da315c0058cbf00722e144ea89d10206007200cc00f09ee027416b8018802f003c5028a09174e2f940358af68013021c00683b5041e0034007808f062e1f4414a80050012001c16b807b008500360068011802e0062006c0110036003401080550076003c042808f00de01442e481bf00460174016804d0dc2315c0bd80811d11008e01f8049007a01f410e805304460aa2010c00521ad003600d80110bae177438c802900aa00fc003802301ba1bec02e815700b2015402f812b147a036400694e48037003c00d811d149a008401d8055007e0b6404f809d175e4ccc0384021803600442e48749149a04740078085004e318c04f862f00e1006e00885c9001e175c2ee87190e42006c02a803f000e011401180dd0df603f41c88115180a017401880e705b21edc0ab8b991762067c02f800f0906025445288e907920a6c04d80788037) (q (ReplayFast.packedGroup 3 0x586403387d10e02000407295db287e034c075872d0d7623ec2c8800f0002039400a872d006e14b40c980e10f8621ac19486bb11d223ac43d929706ae4f3410480730252247a000c011001e0034000943f000a2f9c57c8bed0f8612140054005801a003c0478001000a4344033812b0012020c00b83ad0142025c105829700ee0a240238093000e01a40098ec106f2173c5d34017801a003c095800121a2019c1b9837f002e0064579817717210066007852d00322b940368ae68033003c2968065170a27544e8807e8003003400790d100ce50fcb36837306fe00045f38ba90f86064c45d8bc6800f2bccad78ae68003) (ReplayFast.packedGroup 2 0x2200340078001000a000c0418631072e038407280d5002a1f0c07680ef21a250fc1d9806701d6034c09e88770a5a1cb40c988fb14b223a4475803703f60ca430592970db21b74381820905a200cc09487f500690016006966d06e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39450 : (runProg 6 (evenMask 217) (s39450,get4 s39450 0) p39450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h68 h84 h86 h88 h90 h92 h100 h102 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3394,(R Z7097 u34 34),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R (R Z4303 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1892,(R (R Z5621 u102 102) u112 112),Z1892,Z1892⟩,⟨Z2750,Z6512,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3596,Z7245,(R u65 Z226 65)⟩,⟨(R u84 Z952 84),(R Z4720 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z2048 36),(R Z5958 u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2908 u88 88),Z6648,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3774,(R Z7538 u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1320 90),Z4986,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2317,Z6091,Z2317,Z2317⟩,⟨Z3071,(R Z6792 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z582,Z4052,Z7703,Z582⟩,⟨(R u90 Z1532 90),(R (R Z5325 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2536 113),(R Z6248 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7121,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z4360,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1932,(R Z5720 u102 102),Z1932,Z1932⟩,⟨(R Z2800 u102 102),(R Z6546 u34 34),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z271 u22 22),Z3652,Z7282,(R Z271 u22 22)⟩,⟨Z1064,(R (R Z4787 u22 22) u86 86),Z1064,Z1064⟩,⟨(R Z2108 u42 42),(R (R Z5990 u34 34) u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),Z6700,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3847,(R Z7566 u88 88),(R u65 Z452 65)⟩,⟨Z1345,Z5050,Z1345,Z1345⟩,⟨Z2352,Z6128,Z2352,Z2352⟩,⟨(R u108 Z3114 108),(R Z6836 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z643,Z4116,(R Z7745 u34 34),Z643⟩,⟨Z1606,(R (R Z5358 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z6312 u34 34),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),(R Z6982 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z7149,(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z4512,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2002,(R (R Z5807 u102 102) u112 112),Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z6570,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3697,(R Z7444 u34 34),(R u15 Z317 15)⟩,⟨Z1154,(R Z4871 u102 102),Z1154,Z1154⟩,⟨(R u106 Z2169 106),(R Z6023 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u90 Z2998 90),(R Z6728 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z497 90),Z3878,Z7617,(R u90 Z497 90)⟩,⟨Z1401,(R (R Z5086 u22 22) u86 86),Z1401,Z1401⟩,⟨(R (R Z2398 u102 102) u112 112),Z6158,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6862 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4176 u112 112),(R Z7767 u34 34),Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6391 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),Z7013,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3551,(R Z7207 u88 88),(R Z139 u68 68)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4644,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u36 Z2031 36),(R Z5859 u112 112),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2878,Z6604,Z2878,Z2878⟩⟩,⟨⟨Z366,Z3745,(R (R Z7512 u34 34) u88 88),Z366⟩,⟨(R (R Z1208 u20 20) u22 22),Z4920,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R Z2214 u44 44),Z6060,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6747 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3985 u22 22) u86 86),(R Z7667 u92 92),(R u79 Z539 79)⟩,⟨Z1481,(R Z5164 u102 102),Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6200,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3211,(R Z6891 u34 34),Z3211,Z3211⟩⟩,⟨⟨Z712,(R (R Z4271 u22 22) u86 86),Z7827,Z712⟩,⟨(R Z1812 u100 100),(R (R Z5411 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),(R (R Z6454 u34 34) u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3324,(R Z7043 u34 34),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R (R Z7108 u34 34) u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R Z4307 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z5643 u112 112),Z1897,Z1897⟩,⟨Z2761,Z6532,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z237 65),Z3614,(R Z7250 u34 34),(R u65 Z237 65)⟩,⟨(R u84 Z1000 84),(R (R Z4735 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2066,(R Z5963 u68 68),Z2066,Z2066⟩,⟨Z2912,Z6662,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R Z7544 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),Z5007,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2326,Z6099,Z2326,Z2326⟩,⟨(R Z3092 u44 44),(R (R Z6800 u68 68) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4060 u22 22) u86 86),Z7728,(R u108 Z595 108)⟩,⟨(R u90 Z1539 90),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2541,(R Z6256 u34 34),Z2541,Z2541⟩,⟨(R u63 Z3237 63),(R Z6952 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z7126,(R u65 Z34 65)⟩,⟨Z758,(R Z4436 u102 102),Z758,Z758⟩,⟨Z1939,Z5730,Z1939,Z1939⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6555 u34 34),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3665,(R (R Z7310 u34 34) u88 88),Z284⟩,⟨(R Z1074 u86 86),(R (R Z4793 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2113 106),(R Z5996 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2965,Z6707,Z2965,Z2965⟩⟩,⟨⟨Z470,Z3858,(R Z7588 u34 34),Z470⟩,⟨Z1364,Z5055,Z1364,Z1364⟩,⟨Z2362,Z6134,Z2362,Z2362⟩,⟨(R u63 Z3126 63),(R (R Z6840 u34 34) u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4127 u22 22) u86 86),(R Z7750 u34 34),(R u79 Z648 79)⟩,⟨Z1630,(R (R Z5362 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u113 Z2577 113),Z6347,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3258 127),Z6989,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,Z7156,(R u1 Z89 1)⟩,⟨(R u79 Z792 79),(R Z4592 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2007,(R (R Z5811 u102 102) u112 112),Z2007,Z2007⟩,⟨(R u127 Z2852 127),Z6580,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3704,(R Z7450 u34 34),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),(R Z4879 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6027 u68 68),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u90 Z3004 90),(R Z6733 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z3882,Z7632,(R u106 (R u90 Z501 90) 106)⟩,⟨Z1447,(R Z5123 u112 112),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6164,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3186,(R Z6867 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z693,(R (R Z4253 u22 22) u86 86),Z7780,Z693⟩,⟨Z1765,(R (R Z5391 u22 22) u86 86),Z1765,Z1765⟩,⟨Z2647,(R Z6411 u34 34),Z2647,Z2647⟩,⟨(R u127 Z3291 127),Z7019,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3559,(R Z7213 u88 88),(R u36 Z159 36)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4680 u112 112),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u36 Z2036 36),Z5867,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2883,Z6619,Z2883,Z2883⟩⟩,⟨⟨Z375,Z3758,(R Z7520 u88 88),Z375⟩,⟨(R Z1260 u26 26),(R (R Z4941 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2224 108),Z6066,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3036 63),(R Z6755 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3992,(R Z7672 u92 92),(R u79 Z550 79)⟩,⟨Z1494,(R Z5188 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2524 49),Z6211,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3217,Z6899,Z3217,Z3217⟩⟩,⟨⟨Z717,(R (R (R Z4280 u22 22) u86 86) u102 102),Z7831,Z717⟩,⟨Z1817,(R (R Z5415 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6464 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3345,Z7067,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R Z7112 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4320,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),(R Z5659 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2774,(R Z6536 u34 34),Z2774,Z2774⟩⟩,⟨⟨Z247,Z3618,(R Z7255 u34 34),Z247⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),Z4748,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5970 u68 68),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2929 49),Z6668,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R Z7549 u88 88),(R u65 Z434 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5021 u102 102),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2342,Z6106,Z2342,Z2342⟩,⟨(R Z3096 u44 44),(R (R Z6808 u34 34) u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4076,(R Z7735 u34 34),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6280,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3242 63),(R Z6958 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z7130 u34 34),(R u1 Z38 1)⟩,⟨(R u15 Z762 15),(R Z4456 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1950 u34 34),(R Z5748 u112 112),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u63 Z2815 63),(R Z6560 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3672,(R Z7355 u34 34),(R (R Z297 u86 86) u102 102)⟩,⟨Z1132,(R (R Z4797 u22 22) u86 86),Z1132,Z1132⟩,⟨Z2121,(R Z6007 u68 68),Z2121,Z2121⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6713 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3863,(R Z7593 u34 34),(R (R Z485 u26 26) u42 42)⟩,⟨Z1382,(R (R Z5076 u22 22) u86 86),Z1382,Z1382⟩,⟨(R Z2369 u42 42),Z6139,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z6845 u34 34) u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4144,(R Z7755 u34 34),(R u79 Z659 79)⟩,⟨(R Z1655 u92 92),(R (R Z5368 u22 22) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2598 49),(R (R Z6364 u34 34) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),(R Z6994 u34 34),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,Z7168,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4616 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R Z5816 u102 102),Z2016,Z2016⟩,⟨Z2863,Z6590,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z343 79),Z3719,(R (R Z7491 u34 34) u88 88),(R u79 Z343 79)⟩,⟨Z1181,(R Z4898 u112 112),Z1181,Z1181⟩,⟨(R u106 Z2180 106),Z6032,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),(R Z6737 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z512,Z3886,(R (R Z7644 u34 34) u92 92),Z512⟩,⟨Z1464,(R Z5144 u112 112),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6170,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,(R Z6881 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z702,(R (R Z4261 u22 22) u86 86),Z7801,Z702⟩,⟨(R u36 Z1773 36),(R (R Z5396 u22 22) u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2669 u20 20),Z6418,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u127 Z3297 127),Z7025,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3575,Z7226,(R u1 Z199 1)⟩,⟨Z936,(R Z4694 u112 112),Z936,Z936⟩,⟨Z2040,Z5872,Z2040,Z2040⟩,⟨Z2888,Z6628,Z2888,Z2888⟩⟩,⟨⟨Z379,Z3762,(R (R Z7524 u34 34) u88 88),Z379⟩,⟨(R u90 Z1267 90),(R (R Z4947 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6072,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6762 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4020,(R Z7688 u34 34),(R u79 Z557 79)⟩,⟨Z1499,(R (R Z5315 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6223,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,Z6909,Z3221,Z3221⟩⟩,⟨⟨Z721,(R (R Z4292 u22 22) u86 86),Z7852,Z721⟩,⟨(R u36 Z1837 36),Z5461,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2731 113),(R Z6484 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3357,(R Z7084 u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R Z7117 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4340,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z5701,Z1923,Z1923⟩,⟨(R Z2778 u22 22),(R Z6541 u34 34),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z262,Z3644,Z7269,Z262⟩,⟨(R Z1045 u22 22),(R Z4764 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2096,(R Z5978 u68 68),Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z6692,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R Z7555 u88 88),(R u65 Z446 65)⟩,⟨(R u90 Z1339 90),(R Z5028 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2347,(R Z6116 u88 88),Z2347,Z2347⟩,⟨(R u108 Z3105 108),(R (R Z6822 u68 68) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4092,(R Z7740 u34 34),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5352 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6292,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),(R (R Z6972 u34 34) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R Z7135 u34 34),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),Z4484,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,(R (R Z5792 u102 102) u112 112),Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6564 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3684,(R Z7404 u88 88),(R u15 Z305 15)⟩,⟨Z1148,(R Z4850 u102 102),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6016 u68 68),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2992,(R (R Z6721 u34 34) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u90 Z491 90),Z3873,Z7604,(R u90 Z491 90)⟩,⟨(R Z1390 u92 92),(R (R Z5082 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2380 106),Z6147,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3162 127),(R Z6852 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4168,(R Z7763 u34 34),Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5372 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6376 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3267 63),(R Z6999 u34 34),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,Z7172,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4632,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2027,(R Z5833 u112 112),Z2027,Z2027⟩,⟨Z2872,Z6598,Z2872,Z2872⟩⟩,⟨⟨Z353,Z3733,(R (R Z7503 u88 88) u92 92),Z353⟩,⟨Z1202,Z4910,Z1202,Z1202⟩,⟨Z2203,Z6042,Z2203,Z2203⟩,⟨Z3018,(R Z6741 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R Z3958 u112 112),(R (R Z7649 u34 34) u92 92),(R u15 Z519 15)⟩,⟨Z1471,(R Z5160 u102 102),Z1471,Z1471⟩,⟨Z2478,(R Z6195 u34 34),Z2478,Z2478⟩,⟨Z3199,(R Z6887 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z707,(R (R Z4266 u22 22) u86 86),Z7814,Z707⟩,⟨Z1791,(R (R Z5407 u22 22) u86 86),Z1791,Z1791⟩,⟨Z2684,Z6444,Z2684,Z2684⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3585,(R Z7235 u92 92),(R u1 Z211 1)⟩,⟨(R u84 Z948 84),(R Z4709 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2044,Z5943,Z2044,Z2044⟩,⟨Z2899,Z6639,Z2899,Z2899⟩⟩,⟨⟨(R Z401 u68 68),Z3767,(R (R Z7529 u34 34) u88 88),(R Z401 u68 68)⟩,⟨Z1277,(R (R Z4951 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨(R u127 Z3061 127),(R (R Z6783 u34 34) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z573,(R Z4036 u112 112),(R Z7693 u34 34),Z573⟩,⟨Z1510,(R (R Z5321 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6238 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3226,Z6914,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4299 u22 22) u86 86) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6496 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3376,(R Z7091 u88 88),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,Z7103,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R (R Z4304 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1893,(R Z5623 u102 102),Z1893,Z1893⟩,⟨Z2753,Z6520,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3601,Z7247,(R u65 Z227 65)⟩,⟨(R u84 Z953 84),Z4724,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u36 Z2049 36),(R Z5959 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2909 u88 88),Z6651,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z406,Z3794,(R Z7539 u88 88),Z406⟩,⟨(R u90 Z1321 90),(R Z4987 u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2318,Z6092,Z2318,Z2318⟩,⟨Z3075,(R (R (R Z6794 u68 68) u88 88) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4057 u22 22) u86 86),Z7708,(R Z587 u44 44)⟩,⟨(R u90 Z1533 90),(R (R Z5326 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2537 113),Z6250,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R Z6948 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7122,(R u65 Z29 65)⟩,⟨(R u79 Z754 79),Z4364,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1933,(R (R Z5721 u102 102) u112 112),Z1933,Z1933⟩,⟨(R Z2801 u86 86),(R Z6547 u34 34),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z272 u22 22),Z3654,Z7287,(R Z272 u22 22)⟩,⟨(R Z1070 u86 86),(R (R Z4788 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2109,(R (R Z5991 u34 34) u68 68),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6703,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z3848,(R (R Z7568 u34 34) u92 92),Z455⟩,⟨Z1357,(R Z5051 u112 112),Z1357,Z1357⟩,⟨Z2356,(R Z6130 u34 34),Z2356,Z2356⟩,⟨(R Z3119 u92 92),(R Z6837 u68 68),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z645 79),Z4120,(R Z7746 u34 34),(R u79 Z645 79)⟩,⟨Z1617,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1617,Z1617⟩,⟨(R u113 Z2574 113),Z6318,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3255 127),Z6983,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,Z7151,(R u65 Z71 65)⟩,⟨(R u79 Z787 79),(R Z4538 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2003,(R Z5808 u102 102),Z2003,Z2003⟩,⟨(R u127 Z2847 127),Z6576,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,(R Z7445 u34 34),(R u15 Z320 15)⟩,⟨Z1155,(R (R Z4872 u102 102) u112 112),Z1155,Z1155⟩,⟨(R u106 Z2171 106),(R Z6024 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6729 u68 68),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u106 Z498 106),Z3879,Z7619,(R u106 Z498 106)⟩,⟨Z1404,(R (R Z5087 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2401,Z6159,Z2401,Z2401⟩,⟨Z3177,(R Z6863 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z689,Z4180,(R Z7768 u34 34),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6399 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3272 63),Z7015,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3553,(R Z7208 u88 88),(R u36 Z150 36)⟩,⟨(R (R Z887 u20 20) u22 22),Z4648,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2032,(R Z5863 u112 112),Z2032,Z2032⟩,⟨Z2880,Z6607,Z2880,Z2880⟩⟩,⟨⟨Z369,Z3746,(R Z7515 u88 88),Z369⟩,⟨Z1235,(R (R Z4937 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u108 Z2217 108),(R Z6062 u34 34),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3030 63),(R Z6749 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z3986 u22 22) u86 86),(R Z7669 u92 92),(R u79 Z543 79)⟩,⟨Z1482,(R Z5179 u112 112),Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6202,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3212,Z6893,Z3212,Z3212⟩⟩,⟨⟨Z713,(R (R Z4272 u22 22) u86 86),Z7828,Z713⟩,⟨(R Z1813 u100 100),(R (R (R Z5412 u22 22) u86 86) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R (R Z6455 u34 34) u92 92),Z2700,Z2700⟩,⟨Z3325,Z7046,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R Z7109 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R (R Z4308 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R Z5647 u112 112),Z1911,Z1911⟩,⟨Z2764,(R Z6533 u34 34),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z238 65),Z3615,(R Z7251 u34 34),(R u65 Z238 65)⟩,⟨(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),Z4736,(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5966 u68 68),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3814,(R Z7545 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1331 90),(R Z5008 u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2329,Z6100,Z2329,Z2329⟩,⟨Z3093,(R (R Z6802 u68 68) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z604 108),Z4064,Z7730,(R u108 Z604 108)⟩,⟨Z1542,(R (R Z5344 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2542 49),Z6270,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3238 63),(R Z6953 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3464,Z7127,Z35⟩,⟨(R u15 Z759 15),Z4440,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1940,Z5741,Z1940,Z1940⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6556 u34 34),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3666,(R Z7322 u34 34),(R Z294 u86 86)⟩,⟨Z1075,(R (R Z4794 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u106 Z2115 106),(R Z5998 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2966,Z6708,Z2966,Z2966⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3859,(R Z7589 u34 34),(R (R Z482 u26 26) u42 42)⟩,⟨Z1366,Z5056,Z1366,Z1366⟩,⟨Z2363,Z6135,Z2363,Z2363⟩,⟨(R u63 Z3127 63),(R (R Z6841 u34 34) u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4128 u22 22) u86 86),(R Z7751 u34 34),(R u79 Z656 79)⟩,⟨Z1631,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1631,Z1631⟩,⟨Z2594,(R (R Z6356 u88 88) u92 92),Z2594,Z2594⟩,⟨(R u127 Z3259 127),Z6991,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z7157,(R u1 Z91 1)⟩,⟨(R Z810 u112 112),(R Z4604 u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2009,(R (R Z5812 u102 102) u112 112),Z2009,Z2009⟩,⟨Z2855,Z6586,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3706,(R Z7451 u34 34),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),(R Z4890 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6028 u68 68),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3005 106),(R (R Z6734 u68 68) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u90 Z502 90),Z3883,(R (R Z7633 u34 34) u92 92),(R u90 Z502 90)⟩,⟨Z1452,(R Z5134 u112 112),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6166,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3187,(R Z6870 u68 68),Z3187,Z3187⟩⟩,⟨⟨Z694,(R (R Z4254 u22 22) u86 86),Z7785,Z694⟩,⟨(R u36 Z1770 36),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2658,(R Z6412 u34 34),Z2658,Z2658⟩,⟨(R u127 Z3292 127),Z7020,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3560,(R Z7214 u88 88),(R Z162 u20 20)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4684,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u36 Z2037 36),Z5868,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2884,Z6620,Z2884,Z2884⟩⟩,⟨⟨Z376,Z3759,(R Z7521 u88 88),Z376⟩,⟨(R u90 Z1262 90),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2225 108),Z6067,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3037 63),(R Z6756 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4000,(R Z7682 u92 92),(R u79 Z551 79)⟩,⟨Z1495,(R Z5189 u112 112),Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z6219,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3218,Z6900,Z3218,Z3218⟩⟩,⟨⟨Z718,(R (R Z4282 u22 22) u86 86),Z7838,Z718⟩,⟨(R u36 Z1824 36),(R (R Z5416 u22 22) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),(R Z6466 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3351,Z7071,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z7114 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4324,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),Z5661,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2775 u22 22),(R Z6538 u34 34),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z3619,(R Z7256 u34 34),Z249⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),Z4750,(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5971 u68 68),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2930 49),Z6671,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3827,(R Z7550 u88 88),(R u65 Z437 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5023 u102 102),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2343,Z6108,Z2343,Z2343⟩,⟨(R Z3097 u44 44),(R Z6814 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4080,(R Z7737 u34 34),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5349 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6282,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3247 63),Z6967,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7131 u34 34),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4460,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z5749 u112 112),Z1977,Z1977⟩,⟨(R u63 Z2821 63),(R Z6561 u34 34),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3680,(R Z7358 u34 34),(R (R Z298 u86 86) u102 102)⟩,⟨Z1133,(R (R Z4798 u22 22) u86 86),Z1133,Z1133⟩,⟨Z2135,(R Z6013 u68 68),Z2135,Z2135⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6714 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z486,Z3864,(R Z7594 u34 34),Z486⟩,⟨Z1387,(R (R Z5077 u22 22) u86 86),Z1387,Z1387⟩,⟨(R Z2370 u42 42),Z6140,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z6846 u34 34) u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4154 u102 102),(R Z7756 u34 34),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6368 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3264,(R Z6995 u34 34),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7169,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4617 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R Z5824 u112 112),Z2019,Z2019⟩,⟨Z2866,Z6592,Z2866,Z2866⟩⟩,⟨⟨(R u79 Z344 79),Z3721,(R Z7499 u88 88),(R u79 Z344 79)⟩,⟨Z1190,(R Z4899 u112 112),Z1190,Z1190⟩,⟨(R u106 Z2182 106),Z6034,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u90 Z3009 90),(R (R Z6738 u34 34) u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z513 15),Z3902,(R (R Z7645 u34 34) u92 92),(R u15 Z513 15)⟩,⟨Z1468,Z5147,Z1468,Z1468⟩,⟨(R Z2475 u44 44),Z6172,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3196,(R Z6882 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z704,(R (R Z4262 u22 22) u86 86),Z7804,Z704⟩,⟨(R u36 Z1774 36),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2678,Z6423,Z2678,Z2678⟩,⟨(R u127 Z3299 127),Z7026,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3577,(R Z7227 u92 92),(R u1 Z200 1)⟩,⟨(R Z939 u20 20),(R Z4696 u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u36 Z2041 36),Z5879,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2891,Z6631,Z2891,Z2891⟩⟩,⟨⟨Z383,Z3763,(R (R Z7525 u34 34) u88 88),Z383⟩,⟨(R u90 Z1268 90),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2278 108),Z6075,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3051 127),(R Z6763 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4028,(R Z7689 u34 34),Z562⟩,⟨Z1500,(R (R Z5316 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6227,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3223,Z6910,Z3223,Z3223⟩⟩,⟨⟨Z722,(R (R Z4296 u22 22) u86 86),Z722,Z722⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R Z5477 u102 102) u112 112),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨(R u113 Z2732 113),(R Z6488 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3359,(R (R Z7085 u34 34) u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,(R Z7118 u34 34),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4348,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1926,(R Z5702 u112 112),Z1926,Z1926⟩,⟨(R Z2779 u22 22),(R Z6542 u34 34),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z265,Z3647,Z7272,Z265⟩,⟨(R Z1046 u22 22),Z4767,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2104 u42 42),(R Z5980 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2946 113),Z6695,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R Z7556 u88 88),(R u65 Z447 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5032 u112 112),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨Z3108,(R (R Z6829 u34 34) u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z632 15),Z4104,(R Z7741 u34 34),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6296 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),(R Z6975 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R Z7136 u34 34),(R u65 Z67 65)⟩,⟨(R u15 Z767 15),Z4492,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,(R Z5795 u102 102),Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R Z6566 u34 34),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3686,(R Z7413 u34 34),(R u15 Z308 15)⟩,⟨Z1150,(R Z4855 u112 112),Z1150,Z1150⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6018 u68 68),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z2994 106),(R Z6724 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z492 106),Z3874,Z7608,(R u106 Z492 106)⟩,⟨(R Z1392 u92 92),(R (R Z5083 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z2381 106),Z6148,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3163 127),(R Z6854 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z677,Z4169,(R Z7764 u34 34),Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6379 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3268 63),(R Z7000 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R Z7178 u34 34),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4634 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2028,(R Z5834 u112 112),Z2028,Z2028⟩,⟨Z2874,Z6599,Z2874,Z2874⟩⟩,⟨⟨Z356,Z3735,(R (R Z7505 u88 88) u92 92),Z356⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4912 u102 102),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2204,Z6043,Z2204,Z2204⟩,⟨(R u63 Z3019 63),(R Z6744 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3966,(R (R Z7650 u34 34) u92 92),(R u15 Z524 15)⟩,⟨Z1473,(R (R Z5161 u102 102) u112 112),Z1473,Z1473⟩,⟨(R Z2479 u44 44),(R Z6196 u34 34),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3200,Z6888,Z3200,Z3200⟩⟩,⟨⟨Z708,(R (R Z4268 u22 22) u86 86),Z7816,Z708⟩,⟨Z1808,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1808,Z1808⟩,⟨(R u84 Z2686 84),Z6445,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3320,(R Z7039 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3589,(R Z7237 u92 92),(R u1 Z213 1)⟩,⟨(R u84 Z949 84),(R Z4712 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2045,(R Z5954 u68 68),Z2045,Z2045⟩,⟨Z2902,Z6640,Z2902,Z2902⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3769,(R (R Z7530 u34 34) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1280,Z4955,Z1280,Z1280⟩,⟨Z2300,Z6087,Z2300,Z2300⟩,⟨(R u127 Z3062 127),(R Z6786 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,Z4040,(R Z7694 u34 34),Z576⟩,⟨Z1516,(R (R Z5322 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6242,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3227,Z6915,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,Z5596,Z1873,Z1873⟩,⟨(R u113 Z2743 113),Z6500,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3378,(R Z7092 u88 88),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,Z7106,(R u1 Z5 1)⟩,⟨(R u15 Z736 15),(R (R Z4305 u22 22) u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1894,(R Z5624 u102 102),Z1894,Z1894⟩,⟨Z2755,Z6528,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3602,(R Z7248 u34 34),(R u65 Z232 65)⟩,⟨Z960,Z4732,Z960,Z960⟩,⟨Z2050,(R Z5961 u68 68),Z2050,Z2050⟩,⟨(R Z2910 u88 88),Z6659,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3797,(R Z7540 u88 88),(R u1 Z408 1)⟩,⟨(R u90 Z1322 90),Z4990,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2319,Z6095,Z2319,Z2319⟩,⟨Z3080,(R (R Z6795 u68 68) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4058 u22 22) u86 86),Z7714,(R Z588 u44 44)⟩,⟨Z1536,(R (R Z5340 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z6254 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R (R Z6949 u34 34) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7124,(R u65 Z30 65)⟩,⟨(R u79 Z755 79),Z4368,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1934,(R Z5722 u102 102),Z1934,Z1934⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6548 u34 34),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z273 u22 22),Z3656,Z7288,(R Z273 u22 22)⟩,⟨(R Z1071 u86 86),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2110 106),(R (R Z5992 u34 34) u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2958 113),Z6704,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z3849,(R Z7577 u92 92),Z459⟩,⟨Z1362,(R Z5052 u112 112),Z1362,Z1362⟩,⟨Z2357,(R Z6131 u34 34),Z2357,Z2357⟩,⟨Z3124,(R Z6838 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4125 u22 22) u86 86),(R Z7747 u34 34),(R u79 Z646 79)⟩,⟨Z1627,(R (R Z5360 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u113 Z2575 113),Z6323,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3256 127),Z6985,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3505,Z7154,(R Z87 u68 68)⟩,⟨(R u79 Z789 79),Z4544,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2004,(R Z5809 u102 102),Z2004,Z2004⟩,⟨(R u127 Z2849 127),Z6578,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3701,(R Z7446 u34 34),(R u79 Z328 79)⟩,⟨Z1167,(R Z4873 u102 102),Z1167,Z1167⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6025 u68 68),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3002,(R Z6730 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z499 90),Z3880,Z7629,(R u90 Z499 90)⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6160,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,(R Z6865 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z690,Z4184,Z7769,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6400 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3273 63),Z7016,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z152,Z3555,(R Z7209 u88 88),Z152⟩,⟨(R (R Z888 u20 20) u26 26),Z4676,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2034,(R Z5864 u112 112),Z2034,Z2034⟩,⟨Z2881,Z6615,Z2881,Z2881⟩⟩,⟨⟨Z370,Z3747,(R Z7518 u88 88),Z370⟩,⟨Z1248,(R (R Z4939 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u108 Z2218 108),(R Z6063 u34 34),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3031 63),(R Z6751 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z3987 u22 22) u86 86),(R Z7670 u92 92),(R u79 Z544 79)⟩,⟨Z1490,(R Z5183 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6203,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3213,Z6894,Z3213,Z3213⟩⟩,⟨⟨Z714,(R (R (R Z4277 u22 22) u86 86) u102 102),Z7829,Z714⟩,⟨(R Z1814 u100 100),(R (R (R Z5413 u22 22) u86 86) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),(R (R Z6456 u34 34) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3327,Z7052,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R Z7110 u92 92),(R u1 Z14 1)⟩,⟨(R u79 Z743 79),(R (R Z4310 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R Z5648 u112 112),Z1912,Z1912⟩,⟨Z2767,(R Z6534 u34 34),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z7253 u34 34),(R u65 Z239 65)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4740,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5967 u68 68),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2921 49),Z6664,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3817,(R Z7546 u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1332 90),Z5009,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2330,Z6103,Z2330,Z2330⟩,⟨(R Z3094 u44 44),(R (R Z6804 u68 68) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4070,(R Z7733 u34 34),(R (R Z612 u68 68) u92 92)⟩,⟨(R u90 Z1545 90),(R (R Z5346 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2543 49),Z6271,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3239 63),(R Z6955 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R Z7128 u34 34),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z4448,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,(R Z5743 u112 112),Z1944,Z1944⟩,⟨Z2806,(R Z6558 u34 34),Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z3670,Z7331,(R Z295 u102 102)⟩,⟨Z1129,(R (R (R Z4795 u22 22) u86 86) u112 112),Z1129,Z1129⟩,⟨(R u106 Z2116 106),(R Z5999 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,Z6711,Z2976,Z2976⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3860,(R Z7590 u34 34),(R (R Z483 u26 26) u42 42)⟩,⟨Z1367,(R (R Z5073 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2364,Z6136,Z2364,Z2364⟩,⟨(R u63 Z3128 63),(R (R Z6842 u34 34) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4132,(R Z7752 u34 34),(R u79 Z657 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5365 u22 22) u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2595 49),(R (R Z6362 u34 34) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3260 127),(R Z6992 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,Z7159,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4606 u102 102) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2010,(R (R Z5813 u102 102) u112 112),Z2010,Z2010⟩,⟨Z2859,Z6587,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3716,Z7470,(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z4894 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6030,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u90 Z3006 90),(R Z6735 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z3884,(R Z7639 u92 92),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1455,Z5137,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6167,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3189,(R Z6872 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z695,(R (R Z4255 u22 22) u86 86),Z7794,Z695⟩,⟨(R u36 Z1771 36),(R (R Z5394 u22 22) u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2661 36),Z6414,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 Z3294 127),Z7021,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z194,Z3561,(R Z7217 u34 34),Z194⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨Z2038,(R Z5870 u112 112),Z2038,Z2038⟩,⟨Z2885,Z6624,Z2885,Z2885⟩⟩,⟨⟨Z377,Z3760,(R (R Z7522 u34 34) u88 88),Z377⟩,⟨(R u90 Z1264 90),(R (R Z4944 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z6757 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4008,(R Z7684 u92 92),(R u79 Z555 79)⟩,⟨Z1496,Z5192,Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6220,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3219,(R Z6903 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z719,(R (R Z4284 u22 22) u86 86),Z7840,Z719⟩,⟨(R u36 Z1825 36),(R (R Z5417 u22 22) u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2719 49),(R Z6467 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3352,Z7081,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R Z7115 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4328,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R Z5698 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2776 u22 22),(R Z6539 u34 34),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z256,Z3620,Z7265,Z256⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R (R Z4752 u22 22) u86 86),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92)⟩,⟨Z2083,(R (R Z5975 u68 68) u88 88),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6690,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R Z7551 u88 88),(R u65 Z440 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5024 u102 102),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2344,Z6112,Z2344,Z2344⟩,⟨Z3099,(R Z6817 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R Z4086 u102 102),(R Z7738 u34 34),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5350 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6288,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),Z6970,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R Z7133 u34 34),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4464,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1978,Z5751,Z1978,Z1978⟩,⟨(R u63 Z2824 63),(R Z6562 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3682,Z7379,(R (R Z299 u86 86) u102 102)⟩,⟨Z1135,(R Z4809 u112 112),Z1135,Z1135⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6014 u68 68),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6719 u68 68) u92 92),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u90 Z488 90),Z3866,(R Z7596 u34 34),(R u90 Z488 90)⟩,⟨(R Z1388 u92 92),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2371 u42 42),Z6143,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3153 127),(R (R Z6847 u34 34) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R Z4156 u102 102),(R Z7757 u34 34),Z669⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5370 u22 22) u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2610 49),(R Z6374 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3265 63),(R Z6997 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z113,Z3540,Z7170,Z113⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4620 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2024,(R Z5828 u112 112),Z2024,Z2024⟩,⟨Z2870,Z6594,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3722,(R Z7500 u88 88),(R u79 Z346 79)⟩,⟨Z1191,(R Z4900 u112 112),Z1191,Z1191⟩,⟨(R u106 Z2187 106),Z6035,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6739 u68 68),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z3910 u22 22) u86 86),(R (R Z7646 u34 34) u92 92),(R u15 Z517 15)⟩,⟨Z1469,(R Z5157 u102 102),Z1469,Z1469⟩,⟨(R Z2476 u44 44),(R Z6179 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3197,(R Z6883 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z705,(R (R Z4263 u22 22) u86 86),Z7805,Z705⟩,⟨Z1783,(R (R Z5405 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u84 Z2680 84),Z6436,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3317,Z7033,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3578,(R (R Z7228 u34 34) u92 92),(R u1 Z201 1)⟩,⟨(R Z940 u20 20),Z4704,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z2042 36),(R Z5915 u34 34),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2896,Z6632,Z2896,Z2896⟩⟩,⟨⟨Z394,Z3764,(R (R Z7527 u34 34) u88 88),Z394⟩,⟨Z1273,(R (R Z4949 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6076,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3056 127),(R (R Z6769 u34 34) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4032,(R Z7690 u34 34),Z565⟩,⟨Z1503,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6231,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,Z6911,Z3224,Z3224⟩⟩,⟨⟨Z723,(R (R (R Z4297 u22 22) u86 86) u112 112),Z723,Z723⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5478 u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2733 113),(R Z6494 u34 34),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3372,(R Z7087 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z7119,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4352,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1927,(R Z5704 u112 112),Z1927,Z1927⟩,⟨Z2781,(R Z6543 u34 34),Z2781,Z2781⟩⟩,⟨⟨(R Z268 u22 22),Z3649,Z7274,(R Z268 u22 22)⟩,⟨(R Z1048 u22 22),(R (R Z4784 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2105 u42 42),(R Z5988 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),Z6696,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3842,(R Z7562 u88 88),(R u65 Z449 65)⟩,⟨Z1341,(R Z5047 u112 112),Z1341,Z1341⟩,⟨Z2350,(R Z6124 u92 92),Z2350,Z2350⟩,⟨(R u108 Z3109 108),(R Z6832 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4106 u112 112),(R Z7742 u34 34),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5355 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),(R Z6310 u34 34),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3252 127),(R Z6978 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7144,(R u65 Z68 65)⟩,⟨(R u15 Z768 15),Z4496,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1999,(R Z5802 u102 102),Z1999,Z1999⟩,⟨(R u127 Z2840 127),(R Z6567 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3690,Z7422,(R u15 Z309 15)⟩,⟨Z1151,(R Z4868 u102 102),Z1151,Z1151⟩,⟨(R u106 Z2167 106),(R Z6020 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u90 Z2995 90),(R Z6725 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z3875,Z7611,(R u106 (R u90 Z495 90) 106)⟩,⟨Z1393,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1393,Z1393⟩,⟨Z2384,Z6155,Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R Z6855 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,Z4172,(R Z7765 u34 34),Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6380 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3269 63),Z7009,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R Z7192 u34 34),(R u65 Z129 65)⟩,⟨Z864,(R Z4636 u112 112),Z864,Z864⟩,⟨Z2029,(R Z5853 u112 112),Z2029,Z2029⟩,⟨Z2875,Z6600,Z2875,Z2875⟩⟩,⟨⟨Z359,Z3739,(R (R Z7509 u88 88) u92 92),Z359⟩,⟨(R (R Z1204 u20 20) u22 22),Z4916,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2211 u44 44),Z6050,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6745 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z530 15),Z3976,(R (R Z7651 u34 34) u92 92),(R u15 Z530 15)⟩,⟨Z1478,(R Z5162 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6198,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3201,(R Z6889 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z710,(R (R Z4269 u22 22) u86 86),Z7819,Z710⟩,⟨Z1809,(R (R Z5409 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u84 Z2688 84),Z6446,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3321,(R Z7041 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3591,(R Z7238 u34 34),(R u65 Z221 65)⟩,⟨(R u84 Z950 84),(R Z4714 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2046,(R Z5955 u68 68),Z2046,Z2046⟩,⟨Z2906,Z6644,Z2906,Z2906⟩⟩,⟨⟨(R Z403 u88 88),Z3771,(R Z7533 u88 88),(R Z403 u88 88)⟩,⟨Z1287,Z4963,Z1287,Z1287⟩,⟨Z2305,Z6088,Z2305,Z2305⟩,⟨(R u127 Z3063 127),(R Z6789 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z577,Z4044,(R Z7695 u34 34),Z577⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5323 u22 22) u86 86) u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),Z6244,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3228,Z6916,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4301 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1875,(R Z5604 u112 112),Z1875,Z1875⟩,⟨(R u113 Z2744 113),Z6504,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3380,(R Z7093 u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R Z7107 u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z737 15),(R (R Z4306 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1896,(R Z5628 u112 112),Z1896,Z1896⟩,⟨Z2756,Z6531,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R Z7249 u34 34),(R u65 Z233 65)⟩,⟨Z969,Z4733,Z969,Z969⟩,⟨Z2054,(R Z5962 u68 68),Z2054,Z2054⟩,⟨(R Z2911 u88 88),Z6660,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R Z7542 u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1323 90),(R Z5003 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2321,Z6096,Z2321,Z2321⟩,⟨Z3086,(R (R (R Z6796 u34 34) u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4059 u22 22) u86 86),Z7727,(R Z590 u44 44)⟩,⟨(R u90 Z1538 90),(R (R Z5341 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2540 113),(R Z6255 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),(R Z6951 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,Z7125,(R u65 Z32 65)⟩,⟨(R u79 Z757 79),Z4428,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1938,(R Z5724 u102 102),Z1938,Z1938⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6554 u34 34),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3661,Z7290,Z275⟩,⟨(R Z1072 u86 86),(R (R Z4791 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2112 106),(R Z5994 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2961,Z6706,Z2961,Z2961⟩⟩,⟨⟨Z460,Z3854,Z7587,Z460⟩,⟨Z1363,(R Z5053 u112 112),Z1363,Z1363⟩,⟨Z2358,(R Z6132 u34 34),Z2358,Z2358⟩,⟨(R u63 Z3125 63),(R (R Z6839 u34 34) u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4126 u22 22) u86 86),(R Z7748 u34 34),(R u79 Z647 79)⟩,⟨Z1629,(R (R Z5361 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2576 113),Z6339,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3257 127),Z6988,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z7155,Z88⟩,⟨(R u79 Z790 79),Z4548,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2006,(R Z5810 u102 102),Z2006,Z2006⟩,⟨(R u127 Z2850 127),Z6579,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3703,(R Z7449 u34 34),(R u79 Z331 79)⟩,⟨Z1168,(R Z4875 u102 102),Z1168,Z1168⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6026 u68 68),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6731 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z500 106),Z3881,Z7631,(R u106 Z500 106)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5118 u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6163,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3184,(R Z6866 u68 68),Z3184,Z3184⟩⟩,⟨⟨Z691,Z4188,Z7778,Z691⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2636 113),(R Z6410 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3274 63),Z7018,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3557,(R Z7211 u88 88),(R u36 Z156 36)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4678 u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z2035 36),(R Z5865 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2882,Z6616,Z2882,Z2882⟩⟩,⟨⟨Z372,Z3756,(R Z7519 u88 88),Z372⟩,⟨(R Z1259 u26 26),(R (R Z4940 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2223 108),(R Z6064 u34 34),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3035 63),(R (R Z6754 u34 34) u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z3988 u22 22) u86 86),(R Z7671 u92 92),(R u79 Z545 79)⟩,⟨Z1491,Z5186,Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6207,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,Z6897,Z3214,Z3214⟩⟩,⟨⟨Z715,(R (R (R Z4279 u22 22) u86 86) u102 102),Z7830,Z715⟩,⟨(R Z1815 u100 100),(R (R (R Z5414 u22 22) u86 86) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),(R Z6460 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3342,(R Z7056 u92 92),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R Z7111 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),(R (R Z4312 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,(R Z5649 u112 112),Z1913,Z1913⟩,⟨Z2770,(R Z6535 u34 34),Z2770,Z2770⟩⟩,⟨⟨Z244,Z3617,(R Z7254 u34 34),Z244⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),(R Z4747 u112 112),(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5968 u68 68),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2926 49),Z6667,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3823,(R Z7548 u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1334 90),Z5011,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2338,Z6104,Z2338,Z2338⟩,⟨(R Z3095 u44 44),(R (R Z6805 u68 68) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,Z4072,(R Z7734 u34 34),Z618⟩,⟨(R Z1550 u86 86),(R (R Z5347 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),Z6272,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3241 63),(R Z6957 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R Z7129 u34 34),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z4452,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1946 u34 34),(R Z5747 u112 112),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u63 Z2814 63),(R Z6559 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3671,(R (R Z7333 u34 34) u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨Z1130,(R (R Z4796 u22 22) u86 86),Z1130,Z1130⟩,⟨(R u106 Z2119 106),(R Z6006 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2986 u42 42),Z6712,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3861,(R Z7591 u34 34),(R (R Z484 u26 26) u42 42)⟩,⟨Z1381,(R (R Z5075 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2368,Z6138,Z2368,Z2368⟩,⟨(R u63 Z3140 63),(R (R Z6844 u34 34) u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4140,(R Z7753 u34 34),(R u79 Z658 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5367 u22 22) u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2597 49),(R (R Z6363 u34 34) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3261 127),(R Z6993 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,Z7162,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4608 u102 102) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R Z5815 u102 102),Z2015,Z2015⟩,⟨Z2860,Z6588,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z341 79),Z3718,Z7471,(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z4897,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6031,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z6736 u68 68) u92 92),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z3885,(R (R Z7643 u34 34) u92 92),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1456,(R Z5139 u102 102),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6168,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R Z6880 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z697,(R (R Z4256 u22 22) u86 86),Z7800,Z697⟩,⟨(R u36 Z1772 36),(R (R Z5395 u22 22) u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2664 36),Z6416,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3295 127),Z7023,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3572,Z7223,(R u1 Z195 1)⟩,⟨Z935,Z4692,Z935,Z935⟩,⟨Z2039,(R Z5871 u112 112),Z2039,Z2039⟩,⟨Z2886,Z6627,Z2886,Z2886⟩⟩,⟨⟨Z378,Z3761,(R (R Z7523 u34 34) u88 88),Z378⟩,⟨(R u90 Z1265 90),(R (R Z4946 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6071,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3049 127),(R Z6760 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4016 u102 102),(R Z7685 u92 92),(R u79 Z556 79)⟩,⟨Z1497,(R (R Z5314 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6222,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R Z6907 u34 34),Z3220,Z3220⟩⟩,⟨⟨Z720,(R (R Z4290 u22 22) u86 86),Z7851,Z720⟩,⟨(R u36 Z1828 36),Z5440,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2727 113),(R Z6480 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3353,(R (R Z7083 u88 88) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R Z7116 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R Z4336 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),Z5699,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2777 u22 22),(R Z6540 u34 34),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z258,Z3642,Z7268,Z258⟩,⟨Z1023,(R Z4759 u102 102),Z1023,Z1023⟩,⟨Z2095,(R (R Z5976 u68 68) u88 88),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z6691,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R Z7553 u88 88),(R u65 Z441 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5025 u102 102) u112 112),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2345,(R Z6115 u88 88),Z2345,Z2345⟩,⟨(R u108 Z3100 108),(R (R (R Z6819 u34 34) u68 68) u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4088 u102 102),(R Z7739 u34 34),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5351 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z6290,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),(R Z6971 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R Z7134 u34 34),(R u1 Z43 1)⟩,⟨(R u15 Z765 15),Z4468,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1983,(R Z5791 u102 102),Z1983,Z1983⟩,⟨(R u63 Z2826 63),(R Z6563 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3683,(R (R Z7401 u34 34) u88 88),Z300⟩,⟨Z1136,Z4832,Z1136,Z1136⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6015 u68 68),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6720 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z489 106),Z3868,Z7601,(R u106 Z489 106)⟩,⟨(R Z1389 u92 92),(R (R Z5080 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2374 u42 42),Z6144,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3154 127),(R Z6848 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4160,(R Z7758 u34 34),Z671⟩,⟨Z1659,(R (R Z5371 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6375 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),(R Z6998 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7171,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4628,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2025,(R Z5832 u112 112),Z2025,Z2025⟩,⟨Z2871,Z6596,Z2871,Z2871⟩⟩,⟨⟨Z349,Z3724,(R (R (R Z7502 u34 34) u88 88) u92 92),Z349⟩,⟨Z1192,(R (R Z4905 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6740 u68 68),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3922,(R (R Z7648 u34 34) u92 92),(R u15 Z518 15)⟩,⟨Z1470,(R Z5159 u102 102),Z1470,Z1470⟩,⟨(R Z2477 u44 44),(R Z6194 u34 34),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3198,Z6884,Z3198,Z3198⟩⟩,⟨⟨Z706,(R (R Z4264 u22 22) u86 86),Z7812,Z706⟩,⟨Z1785,(R (R Z5406 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u84 Z2682 84),Z6438,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3579,(R Z7231 u92 92),(R u1 Z206 1)⟩,⟨(R Z941 u20 20),Z4708,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z2043 36),Z5939,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2897,Z6638,Z2897,Z2897⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3765,(R (R Z7528 u34 34) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1274,(R (R Z4950 u22 22) u86 86),Z1274,Z1274⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6079,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3057 127),(R Z6778 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z568,(R Z4034 u112 112),(R Z7691 u34 34),Z568⟩,⟨Z1504,(R (R Z5319 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6234,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3225,Z6913,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),(R Z5484 u112 112),(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨(R u113 Z2738 113),(R Z6495 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3375,(R Z7088 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z7120,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R Z4356 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1928,Z5707,Z1928,Z1928⟩,⟨Z2790,(R Z6544 u34 34),Z2790,Z2790⟩⟩,⟨⟨(R Z270 u22 22),Z3651,Z7277,(R Z270 u22 22)⟩,⟨Z1063,(R (R Z4786 u22 22) u86 86),Z1063,Z1063⟩,⟨(R Z2107 u42 42),(R (R Z5989 u34 34) u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),Z6699,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3845,(R Z7563 u88 88),(R u65 Z450 65)⟩,⟨Z1343,Z5049,Z1343,Z1343⟩,⟨Z2351,Z6125,Z2351,Z2351⟩,⟨(R u108 Z3111 108),(R Z6835 u68 68),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4112,(R Z7744 u34 34),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5357 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6311 u34 34),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),(R Z6981 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,Z7148,(R u65 Z69 65)⟩,⟨(R u79 Z785 79),Z4508,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2001,(R (R Z5803 u102 102) u112 112),Z2001,Z2001⟩,⟨(R u127 Z2841 127),(R Z6568 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3694,(R (R Z7424 u34 34) u92 92),(R u15 Z314 15)⟩,⟨Z1153,(R Z4870 u102 102),Z1153,Z1153⟩,⟨(R u106 Z2168 106),(R Z6022 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2997 106),(R Z6727 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z496,Z3876,Z7614,Z496⟩,⟨Z1400,(R (R Z5085 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u106 Z2393 106),Z6156,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3165 127),(R Z6859 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z684,(R Z4174 u112 112),(R Z7766 u34 34),Z684⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6388 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3270 63),Z7010,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3548,(R (R Z7205 u34 34) u88 88),(R u65 Z130 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4640,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2030,(R Z5857 u112 112),Z2030,Z2030⟩,⟨Z2877,Z6603,Z2877,Z2877⟩⟩,⟨⟨Z365,Z3742,(R (R Z7510 u88 88) u92 92),Z365⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z4917 u112 112),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2212 u44 44),(R Z6056 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6746 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3980,(R Z7660 u92 92),(R u15 Z531 15)⟩,⟨Z1479,(R Z5163 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6199,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,Z6890,Z3208,Z3208⟩⟩,⟨⟨Z711,(R (R Z4270 u22 22) u86 86),Z7820,Z711⟩,⟨Z1811,(R (R Z5410 u22 22) u86 86),Z1811,Z1811⟩,⟨(R u84 Z2691 84),Z6447,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3323,Z7042,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3595,Z7244,(R u65 Z225 65)⟩,⟨(R u84 Z951 84),(R Z4718 u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u36 Z2047 36),(R Z5957 u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2907 u88 88),Z6647,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3773,(R Z7535 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1319 90),Z4965,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2313,Z6090,Z2313,Z2313⟩,⟨Z3068,(R Z6791 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z579,Z4048,Z7697,Z579⟩,⟨(R u90 Z1527 90),(R (R Z5324 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2535 113),(R Z6246 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3229,(R Z6946 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4302 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1879,(R Z5620 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2745 113),Z6507,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3392,(R Z7094 u88 88),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39450 ok39450)
